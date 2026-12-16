From HoTT Require Import Basics Types.
Require Import Join.Core Join.JoinAssoc JoinSusp Suspension.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import Spaces.Nat.Core.
Require Import Spaces.Circle Spaces.Spheres.
Require Import Pointed.Core Pointed.pEquiv Pointed.pSusp.

Local Open Scope pointed_scope.

Definition Join_ind_hprop_l {A : pType} {B : Type} (P : Join A B -> Type)
  `{forall a, IsHProp (P (joinl a))}
  (h : forall a, P (joinl a))
  : forall x, P x.
Proof.
  snapply (Join_ind _ h).
  - intros b.
    exact ((jglue _ _) # (h pt)).
  - intros; cbn beta.
    apply moveR_equiv_M, path_ishprop.
Defined.

Definition Join_ind_hprop_r {A : Type} {B : pType} (P : Join A B -> Type)
  `{forall b, IsHProp (P (joinr b))}
  (h : forall b, P (joinr b))
  : forall x, P x.
Proof.
  snapply (Join_ind _ _ h).
  - intros a.
    exact ((jglue _ _)^ # (h pt)).
  - intros; cbn beta.
    apply path_ishprop.
Defined.

Definition isequiv_contr_map_joinl {A C} {B : pType} `{Funext} (f : A -> Join B C)
  (h : forall b, Contr (hfiber f (joinl b)))
  : IsEquiv f.
Proof.
  apply isequiv_contr_map.
  (* [Funext] is used to show that [Contr] is an hprop. *)
  by rapply Join_ind_hprop_l.
Defined.

(** This is intended to be the reflection you get for the basepoint of [Circle].  Since the equivalence [Circle_to_S1] sends this basepoint to [North], we should choose the reflection parallel to the [North-South] axis, which is the top-level [susp_neg].  (This is homotopic to your choice, but might make some things come out more nicely?) *)
Definition onesphere_equator_reflection
  : (Sphere 1) -> (Sphere 1)
  := susp_neg _.
(*  := functor_susp (susp_neg Empty). *)

Definition onesphere_equator_reflection_homotopy
  : onesphere_equator_reflection == onesphere_equator_reflection.
Proof.
  snapply Susp_ind_FlFr.
  all: simpl.
  - exact ((merid South)^ @ (merid North)).
  - exact ((merid North) @ (merid South)^).
  - intros x.
    lhs napply (whiskerR (Susp_rec_beta_merid x)).
    rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
    revert x; snapply Susp_ind.
    all: simpl.
    3: apply Empty_ind.
    (* The remaining goals lie in a proposition. *)
    2: apply concat_p_pp.
    lhs napply concat_V_pp.
    exact (concat_pp_V _ _)^.
Defined.

Definition onesphere_reflection_circle
  : Circle -> (Sphere 1) -> (Sphere 1).
Proof.
  intros p s; revert p.
  snapply Circle_rec.
  - exact (onesphere_equator_reflection s).
  - exact (onesphere_equator_reflection_homotopy s).
Defined.

Definition onesphere_reflection'
  : Sphere 1 -> (Sphere 1) -> (Sphere 1)
  := onesphere_reflection_circle o S1_to_Circle.

Definition onesphere_reflection (p : Sphere 1)
  : (Sphere 1) -> (Sphere 1).
Proof.
  intro s; revert p.
  snapply Susp_rec.
  all: simpl.
  1,2: exact (susp_neg _ s).
  snapply Susp_rec.
  3: apply Empty_rec.
  - revert s; snapply Susp_ind_FlFr.
    all: simpl.
    1: exact ((merid South)^ @ (merid North)).
    1: exact ((merid North) @ (merid South)^).
    intros x.
    lhs napply (whiskerR (Susp_rec_beta_merid x)).
    rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
    revert x; snapply Susp_ind.
    all: simpl.
    3: apply Empty_ind.
    2: apply concat_p_pp.
    lhs napply concat_V_pp.
    by rhs napply concat_pp_V.
  - revert s; snapply Susp_ind_FlFr.
    all: simpl.
    1: exact ((merid South)^ @ (merid North)).
    1: exact ((merid North) @ (merid South)^).
    intros x.
    lhs napply (whiskerR (Susp_rec_beta_merid x)).
    rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
    revert x; snapply Susp_ind.
    all: simpl.
    3: apply Empty_ind.
    2: apply concat_p_pp.
    lhs napply concat_V_pp.
    by rhs napply concat_pp_V.
Defined.

(** When your goal is [ap f p = ap g p], a equality of paths between functions, you can convert this to an equality of homotopies using:

  apply (equiv_inj ap10).
  apply path_forall.
  lhs' napply (ap10_ap f p).
  rhs' napply (ap10_ap g p).

using the lemma below.  Even with this, I couldn't see how to prove [onesphere_reflection_reflection'] below. *)

Definition ap10_ap {A B C : Type} (f : A -> (B -> C)) {a0 a1 : A} (p : a0 = a1) (b : B)
  : ap10 (ap f p) b = ap (fun a => f a b) p.
Proof.
  by destruct p.
Defined.

 Definition onesphere_reflection_reflection' `{Funext}
  : onesphere_reflection == onesphere_reflection'.
Proof.
  snapply Susp_ind_FlFr.
  1,2: reflexivity.
  simpl.
  intro x.
  apply equiv_p1_1q.
  unfold onesphere_reflection', S1_to_Circle; simpl.
Abort.
(*
  1,3: exact (merid North)^.
  1,2: exact (merid South).
  all: simpl.
  1,2: intros x.
  1,2: lhs napply (whiskerR (Susp_rec_beta_merid x)).
  1,2: rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
  1,2: revert x.
  all: snapply Susp_ind.
  3,6,9: apply Empty_ind.
  all: simpl.
  1,3: reflexivity.
  1,2: exact ((concat_Vp _) @ (concat_Vp _)^). *)

  (* Don't khow to finish this, or if it's even true. I might have messed up the number of rotations in one of the two definitions. *)

Definition two : Sphere 1 -> Sphere 1.
Proof.
  snapply Susp_rec.
  - exact North.
  - exact North.
  - snapply Susp_rec.
    1,2: exact ((merid North) @ (merid South)^).
    exact Empty_rec.
Defined.

Definition wrong : (fun p => onesphere_reflection p North) = two.
Proof.
  unfold onesphere_reflection.
  unfold two.
  simpl.
  (* I think this is true with a simple proof, showing that the unprimed definition differs from the primed one. *)
Abort.

(** Maybe try with the primed version [onesphere_reflection']? *)
Definition twosphere_equator_reflection (p : Sphere 1)
  : Sphere 2 -> Sphere 2
  := functor_susp (onesphere_reflection p).

Definition twosphere_equator_reflection' (p : Sphere 1)
  : Sphere 2 -> Sphere 2
  := functor_susp (onesphere_reflection' p).

Definition twosphere_equator_reflection_two `{Funext}
  : twosphere_equator_reflection o two == twosphere_equator_reflection.
Proof.
  snapply Susp_ind_FlFr.
  all: simpl.
  - apply path_forall.
    snapply Susp_ind_FlFr.
    all: simpl.
    + exact ((merid North) @ (merid South)^). (* Do I need twice that loop? *)
    + exact ((merid South)^ @ (merid North)).
    + intro x.
      lhs napply (whiskerR (Susp_rec_beta_merid x)).
      rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
      revert x; snapply Susp_ind_FlFr.
      all: simpl.
      1: lhs napply concat_p_Vp; exact (concat_pV_p _ _)^.
      1: by apply concat_p_pp.
      snapply Susp_ind.
      all: simpl.
      3: apply Empty_ind.
      all: admit.
Admitted.

Definition ap_lemma_R {A B} {x y : A} {b c d : B} (f : forall a : A, b = c)
  (p : x = y) (q : c = d)
  : ap (fun a => (f a) @ q) p = whiskerR (ap f p) _.
Proof.
  by path_induction.
Defined.

Definition ap_lemma_L {A B} {x y : A} {b c d : B} (f : forall a : A, c = d)
  (p : x = y) (q : b = c)
  : ap (fun a => q @ (f a)) p = whiskerL _ (ap f p).
Proof.
  by path_induction.
Defined.

Definition concat_p_pp_concat_p_Vp_concat_pV_p {A} {x y : A} (p : x = y)
  : concat_p_pp p p^ p = concat_p_Vp p p @ (concat_pV_p p p)^.
Proof.
    by path_induction.
Defined.

Definition idk {A B} {x y : A} {b c : B} (f : forall a : A, b = c)
  (p : x = y)
  : whiskerR (ap f p)^ ((f y)^ @ (f x)) @ concat_p_pp (f x) (f y)^ (f x) =
    concat_p_Vp (f y) (f x) @ (concat_pV_p (f x) (f y))^ @ whiskerL ((f x) @ (f y)^) (ap f p)^.
Proof.
  path_induction; cbn.
  apply equiv_1p_q1.
  apply concat_p_pp_concat_p_Vp_concat_pV_p.
Admitted.

Definition twosphere_equator_reflection_two' `{Funext}
  : twosphere_equator_reflection' o two == twosphere_equator_reflection'.
Proof.
  snapply Susp_ind_FlFr.
  all: simpl.
  - apply path_forall.
    snapply Susp_ind_FlFr.
    all: simpl.
    + exact ((merid North) @ (merid South)^).
    + exact ((merid South)^ @ (merid North)).
    + intro x.
      lhs napply (whiskerR (Susp_rec_beta_merid x)).
      rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
      revert x; snapply Susp_ind_FlFr.
      all: simpl.
      1: lhs napply concat_p_Vp; exact (concat_pV_p _ _)^.
      1: by apply concat_p_pp.
      snapply Susp_ind.
      all: simpl.
      3: apply Empty_ind.
      1,2: lhs napply (whiskerR (ap_lemma_R (fun x => merid (onesphere_reflection' North x)) _ _)).
      1,2: rhs napply (whiskerL _ (ap_lemma_L (fun x => merid (onesphere_reflection' North x)) _ _)).
      1,2: rewrite ap_compose, Susp_rec_beta_merid.
      1,2: rewrite ap_V.
      1,2: apply idk.
  - admit.
  - admit.
Admitted.

Definition twosphere_reflection (p : Join Bool (Sphere 1))
  : Join Bool (Sphere 1) -> Join Bool (Sphere 1).
Proof.
  intro s; revert p.
  snapply Join_rec.
  - (* In this step, [p] is [joinl b] for some [b : Bool]. *)
    intro b; revert s; snapply Join_rec.
    (* Then, the map we define should be [susp_neg]. In particular, the equaator does not change. *)
    1: exact (joinl o negb).
    1: exact joinr.
    intros; apply jglue.
  - (* In this step, [p] is [joinr c] for some [c : Sphere 1]. *)
    intro c; revert s; snapply Join_rec.
    1: (* Reflecting the poles along lines defined by points on the equator does nothing. *)
      exact joinl.
    1: (* Now we can use the reflection on the circle. *)
      exact (joinr o (onesphere_reflection c)).
    intros; apply jglue.
  - (* Now [p] moves along [jglue] from a pole [b] to a point [c] on the equator. *)
    intros b c; revert s; snapply Join_ind_FlFr.
    all: simpl.
    (* This should go along the antipode of c. *)
    1: intro; napply (jglue _ _ @ (jglue _ _)^).
    all: admit.
    (* 2: intro t. Thinking that t needs another induction, since the path doesn't always go through N or S. *)
Admitted.
