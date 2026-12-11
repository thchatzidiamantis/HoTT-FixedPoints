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

Definition onesphere_equator_reflection
  : (Sphere 1) -> (Sphere 1)
  := functor_susp (susp_neg Empty).

Definition onesphere_equator_reflection_homotopy
  : onesphere_equator_reflection == onesphere_equator_reflection.
Proof.
  snapply Susp_ind_FlFr.
  all: simpl.
  - exact ((merid North) @ (merid South)^).
  - exact ((merid South)^ @ (merid North)).
  - intros x.
    lhs napply (whiskerR (Susp_rec_beta_merid x)).
    rhs napply (whiskerL _ (Susp_rec_beta_merid x)).
    revert x; snapply Susp_ind.
    all: simpl.
    3: apply Empty_ind.
    2: apply concat_p_pp.
    lhs napply concat_p_Vp.
    exact (concat_pV_p _ _)^.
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

(* Definition onesphere_reflection_reflection' `{Funext}
  : onesphere_reflection == onesphere_reflection'.
Proof.
  snapply Susp_ind_FlFr.
  1,2: apply path_forall.
  1,2: snapply Susp_ind_FlFr.
  all: simpl.
  1,2,4,5: unfold onesphere_reflection', S1_to_Circle; simpl.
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

Definition twosphere_equator_reflection (p : Sphere 1)
  : Sphere 2 -> Sphere 2
  := functor_susp (onesphere_reflection p).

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
