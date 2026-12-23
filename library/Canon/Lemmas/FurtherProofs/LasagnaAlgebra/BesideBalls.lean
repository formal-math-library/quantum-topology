/-
Insertions into a link split by the plane `x₀ = 0`.
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces

/-!
# Insertions into split links

When a product for balls is the product of separated links wherever the ball lies right of the
plane `x₀ = 0` and the link left of it, an insertion into a link split by this plane acts on the
factor of its side alone, with the Koszul sign on the left.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.RefinesSplit`: the hypothesis on the product.
* `FurtherProofs.LasagnaAlgebra.exists_rightBall`: a ball round a link right of the plane.
* `FurtherProofs.LasagnaAlgebra.insert_join_left`, `insert_join_right`: the insertions.
-/

open Set Metric
open Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

variable {k : Type} [Field k] {A : SpaceTheory k}

/-- The product for balls is the product of separated links where the link lies left of the plane
`x₀ = 0` and the ball right of it. -/
def RefinesSplit (Bp : LasagnaMachine.BallProduct A) (P : LasagnaMachine.SplitProduct A) : Prop :=
  ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (h : IsSeparated L K),
    (∀ y ∈ L.2.carrier, y 0 < 0) → ρ ≤ o 0 →
      ∀ {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b),
        Bp.mul hs hc x y = P.mul h hc x y

theorem mem_insert_iff (L K : SpaceLink) {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (x : R3) :
    x ∈ (L.insert K hs).2.carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier := by
  show x ∈ (L.2.append K.2 hs.disjoint).carrier ↔ _
  rw [Knot.Link.carrier_append, mem_union]

/-- A compact set right of the plane lies in a ball right of it. -/
theorem exists_rightBall {C : Set R3} (hC : IsCompact C) (h : ∀ x ∈ C, 0 < x 0) :
    ∃ (o : R3) (ρ : ℝ), 0 < ρ ∧ C ⊆ ball o ρ ∧ ρ ≤ o 0 ∧ ∀ x ∈ closedBall o ρ, 0 ≤ x 0 := by
  obtain ⟨η, hη, hCη⟩ := hC.exists_forall_le' (a := (0 : ℝ))
    (by fun_prop : Continuous fun y : R3 => y 0).continuousOn h
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  set S := R ^ 2 / η + 1
  have hS : 0 < S := by positivity
  have key : ∀ x : R3, dist x (EuclideanSpace.single 0 S) ^ 2 =
      ‖x‖ ^ 2 - 2 * S * x 0 + S ^ 2 := fun x => by
    simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring
  refine ⟨EuclideanSpace.single 0 S, S, hS, fun x hx => ?_, by simp, fun x hx => ?_⟩
  · refine mem_ball.2 (abs_lt_of_sq_lt_sq' ?_ hS.le).2
    have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hCR x hx) 2
    have h2 : R ^ 2 < S * η := by
      simp only [S]
      field_simp
      linarith
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left (hCη x hx) hS.le]
  · have h1 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hx) 2
    rw [key] at h1
    by_contra hneg
    nlinarith [mul_pos hS (neg_pos.2 (not_le.1 hneg)), sq_nonneg ‖x‖]

variable {Bp : LasagnaMachine.BallProduct A} {P : LasagnaMachine.SplitProduct A}
  {L₀ L₁ K : SpaceLink} {o : R3} {ρ : ℝ}

/-- **An insertion left of the plane acts on the left factor**, with the Koszul sign. -/
theorem insert_join_left (hP : RefinesSplit Bp P) (h₀ : ∀ x ∈ L₀.2.carrier, x 0 < 0)
    (h₁ : ∀ x ∈ L₁.2.carrier, 0 < x 0) (ho : ∀ x ∈ closedBall o ρ, x 0 < 0)
    (h : IsSeparated L₀ L₁) (hs : IsBallSplit (L₀.join L₁ h) K o ρ) (hs₀ : IsBallSplit L₀ K o ρ)
    (h' : IsSeparated (L₀.insert K hs₀) L₁)
    (C : Knot.LinkCobordism ((L₀.join L₁ h).insert K hs).2 ((L₀.insert K hs₀).join L₁ h').2)
    (hC : IsProductOver C) {a b c ab ac d : ℤ} (hab : a + b = ab) (hac : a + c = ac)
    (e₁ : ab + c = d) (e₂ : ac + b = d) (x : A.space L₀ a) (y : A.space L₁ b) (z : A.space K c) :
    A.map C d (Bp.mul hs e₁ (P.mul h hab x y) z) =
      ((-1 : k) ^ (b * c)) • P.mul h' e₂ (Bp.mul hs₀ hac x z) y := by
  obtain ⟨o', ρ', hρ', hsub, hle, hpos⟩ := exists_rightBall L₁.2.isCompact_carrier h₁
  have hQ : IsBallSplit L₀ L₁ o' ρ' :=
    ⟨hsub, Set.disjoint_left.2 fun x hx hx' => not_le.2 (h₀ x hx) (hpos x hx'), hρ'⟩
  have hins : ∀ x ∈ (L₀.insert K hs₀).2.carrier, x 0 < 0 := fun x hx =>
    ((mem_insert_iff L₀ K hs₀ x).1 hx).elim (h₀ x) fun hx' => ho x (ball_subset_closedBall (hs.1 hx'))
  have h₂ : IsBallSplit (L₀.insert K hs₀) L₁ o' ρ' :=
    ⟨hsub, Set.disjoint_left.2 fun x hx hx' => not_le.2 (hins x hx) (hpos x hx'), hρ'⟩
  have hd : Disjoint (closedBall o' ρ') (closedBall o ρ) :=
    Set.disjoint_left.2 fun x hx hx' => not_le.2 (ho x hx') (hpos x hx)
  rw [← hP hQ h h₀ hle hab x y, ← hP h₂ h' hins hle e₂ (Bp.mul hs₀ hac x z) y]
  exact Bp.mul_comm' hQ hs₀ hs h₂ hd C hC hab hac e₁ e₂ x y z

/-- **An insertion right of the plane acts on the right factor.** -/
theorem insert_join_right (hP : RefinesSplit Bp P) (h₀ : ∀ x ∈ L₀.2.carrier, x 0 < 0)
    (h₁ : ∀ x ∈ L₁.2.carrier, 0 < x 0) (ho : ∀ x ∈ closedBall o ρ, 0 < x 0)
    (h : IsSeparated L₀ L₁) (hs : IsBallSplit (L₀.join L₁ h) K o ρ) (hs₁ : IsBallSplit L₁ K o ρ)
    (h' : IsSeparated L₀ (L₁.insert K hs₁))
    (C : Knot.LinkCobordism ((L₀.join L₁ h).insert K hs).2 (L₀.join (L₁.insert K hs₁) h').2)
    (hC : IsProductOver C) {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (e₁ : ab + c = d) (e₂ : a + bc = d) (x : A.space L₀ a) (y : A.space L₁ b) (z : A.space K c) :
    A.map C d (Bp.mul hs e₁ (P.mul h hab x y) z) = P.mul h' e₂ x (Bp.mul hs₁ hbc y z) := by
  obtain ⟨o', ρ', hρ', hsub, hle, hpos⟩ := exists_rightBall
    (L₁.2.isCompact_carrier.union (isCompact_closedBall o ρ)) fun x hx => hx.elim (h₁ x) (ho x)
  have hd : Disjoint L₀.2.carrier (closedBall o' ρ') :=
    Set.disjoint_left.2 fun x hx hx' => not_le.2 (h₀ x hx) (hpos x hx')
  have hQ : IsBallSplit L₀ L₁ o' ρ' := ⟨subset_union_left.trans hsub, hd, hρ'⟩
  have hins : (L₁.insert K hs₁).2.carrier ⊆ ball o' ρ' := fun x hx =>
    hsub (((mem_insert_iff L₁ K hs₁ x).1 hx).elim Or.inl fun hx' =>
      Or.inr (ball_subset_closedBall (hs.1 hx')))
  have h₂ : IsBallSplit L₀ (L₁.insert K hs₁) o' ρ' := ⟨hins, hd, hρ'⟩
  rw [← hP hQ h h₀ hle hab x y, ← hP h₂ h' h₀ hle e₂ x (Bp.mul hs₁ hbc y z)]
  exact Bp.mul_assoc' hQ hs₁ hs h₂ (subset_union_right.trans hsub) C hC hab hbc e₁ e₂ x y z

end FurtherProofs.LasagnaAlgebra

end
