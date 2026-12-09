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
