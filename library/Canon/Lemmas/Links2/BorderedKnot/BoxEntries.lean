import Canon.BorderedKnot.Crossing
import Canon.Lemmas.Links2.BorderedKnot.CanonicalRelation
import Canon.Published2.BorderedKnot.TypeDD
import Canon.Published2.DDBimodule

/-!
# Entries of box tensor products with type `DD` bimodules
-/

namespace Published2.BorderedKnot.Terms

open _root_.BorderedKnot SliceAlgebra
open scoped TensorProduct

variable {m₂ k₂ m₁ k₁ m k i : ℕ} {S₂ S₁ S : Finset ℕ} {G : Type*} [Fintype G] [DecidableEq G]
  (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (left : G → IdemState m₁ k₁) (right : G → IdemState m k)
  (δ : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S))
  (p q : {p : X.Gen × G // X.right p.1 = left p.2})

/-- An entry between generators that only operations without inputs join. -/
theorem boxMatrix_of_nil (h : p.1.2 = q.1.2) (hX : ∀ bs ≠ [], X.op p.1.1 bs q.1.1 = 0) :
    DDBimodule.boxMatrix X left right δ p q =
      X.op p.1.1 [] q.1.1 ⊗ₜ idempotent (right p.1.2) := by
  refine (finsum_eq_single _ [] fun bs hbs => ?_).trans ?_
  · rw [hX bs hbs]
    exact TensorProduct.zero_tmul _ _
  · simp [DDBimodule.iterate, h]

/-- An entry between generators that only operations with one input join, when the type `DD`
bimodule has one arrow there. -/
theorem boxMatrix_of_single {a : PureElement m₁ k₁ S₁} {c : SliceAlgebra m k S}
    (h : δ p.1.2 q.1.2 = basisElem a ⊗ₜ c)
    (hX : ∀ bs : List (PureElement m₁ k₁ S₁), bs.length ≠ 1 → X.op p.1.1 bs q.1.1 = 0) :
    DDBimodule.boxMatrix X left right δ p q =
      X.op p.1.1 [a] q.1.1 ⊗ₜ (idempotent (right p.1.2) * c) := by
  classical
  have e : ∀ b, DDBimodule.iterate right δ [b] p.1.2 q.1.2 =
      if a = b then idempotent (right p.1.2) * c else 0 := fun b => by
    have e' : DDBimodule.iterate right δ [b] p.1.2 q.1.2 =
        idempotent (right p.1.2) * DDBimodule.coefficient b (δ p.1.2 q.1.2) := by
      simp [DDBimodule.iterate]
    rw [e', h, DDBimodule.coefficient, TensorProduct.lift.tmul, extend_basisElem]
    split_ifs
    · rfl
    · exact mul_zero _
  refine (finsum_eq_single _ [a] fun bs hbs => ?_).trans ?_
  · rcases bs with _ | ⟨b, _ | ⟨d, r⟩⟩
    · rw [hX _ (by simp)]
      exact TensorProduct.zero_tmul _ _
    · rw [e, if_neg fun h => hbs (by rw [h])]
      exact TensorProduct.tmul_zero _ _
    · rw [hX _ (by simp)]
      exact TensorProduct.zero_tmul _ _
  · rw [e, if_pos rfl]

/-- The entries of a box tensor product begin with the idempotent of their row. -/
theorem mulHom_boxMatrix {c : IdemState m k} (h : c ≠ right p.1.2) :
    (mulHom (idempotent c)).lTensor _ (DDBimodule.boxMatrix X left right δ p q) = 0 := by
  have key : ∀ bs, (mulHom (idempotent c)).lTensor (SliceAlgebra m₂ k₂ S₂)
      (X.op p.1.1 bs q.1.1 ⊗ₜ[ZMod 2] DDBimodule.iterate right δ bs p.1.2 q.1.2) = 0 := fun bs => by
    rw [LinearMap.lTensor_tmul, DDBimodule.iterate, Matrix.diagonal_mul, ← mul_def, ← mul_assoc,
      idempotent_mul_idempotent, if_neg h, zero_mul, TensorProduct.tmul_zero]
  unfold DDBimodule.boxMatrix
  by_cases hf : (Function.support fun bs : List (PureElement m₁ k₁ S₁) =>
      X.op p.1.1 bs q.1.1 ⊗ₜ[ZMod 2] DDBimodule.iterate right δ bs p.1.2 q.1.2).Finite
  · rw [map_finsum _ hf]
    simp only [key, finsum_zero]
  · rw [finsum_of_infinite_support hf, map_zero]

omit [Fintype G] [DecidableEq G]

/-- The states above and below a crossing of two strands at its north and west corners. -/
theorem states_of_corner (g : CrossingState 2 1 1) :
    (g.corner = .north → g.upper.1 = {1} ∧ g.lower.1 = {1}) ∧
      (g.corner = .west → g.upper.1 = {0} ∧ g.lower.1 = {1}) := by
  obtain ⟨⟨c, u⟩, -, h⟩ := g
  change (c = _ → u.1 = _ ∧ c.lowerState 1 u.1 = _) ∧ (c = _ → u.1 = _ ∧ c.lowerState 1 u.1 = _)
  change c.Fits 1 u.1 at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 u.card
  rw [ha] at h ⊢
  constructor <;> rintro rfl
  · obtain rfl : 1 = a := Finset.mem_singleton.1 h
    decide
  · obtain rfl : 0 = a := Finset.mem_singleton.1 h.2
    decide

theorem moved_one (a b : IdemState 2 1) (ha : a.1 = {0}) (hb : b.1 = {1}) : moved 1 b = a := by
  ext t
  rw [mem_moved (by decide), Equiv.swap_apply_def, ha, hb]
  grind

theorem sandwich_ne_zero (a b : IdemState 2 1) (ha : a.1 = {0}) (hb : b.1 = {1}) :
    (idempotent (complement b) * rightShift 1 * idempotent (complement a) :
      SliceAlgebra 2 (2 + 1 - 1) S) ≠ 0 := by
  have hi : 1 ∈ Finset.Icc 1 2 := by decide
  rw [← moved_one a b ha hb, sandwich_rightShift, if_pos, complement_moved hi]
  · exact mono_ne_zero (possible_moved hi ((canMove_complement hi).2 (by simp [CanMove, hb])))
      (not_vanishes_moved hi) (Finset.empty_subset _)
  · rw [moved_one a b ha hb]
    simp only [complement, ha, hb]
    decide

/-- The arrow of the canonical type `DD` bimodule that moves the interval `1` to `0`. -/
theorem exists_arrow (a b : IdemState 2 1) (ha : a.1 = {0}) (hb : b.1 = {1}) :
    ∃ p : PureElement 2 1 S, (canonicalDD 2 1 S).coefficient b a = basisElem p ⊗ₜ
        (idempotent (complement b) * rightShift 1 * idempotent (complement a)) ∧
      p.left = b ∧ p.right = a ∧ p.weight = Pi.single 1 1 ∧ p.gens = ∅ := by
  have hi : 1 ∈ Finset.Icc 1 2 := by decide
  have hm : CanMove 1 b := by simp [CanMove, hb]
  obtain rfl := moved_one a b ha hb
  obtain ⟨p, hp, h⟩ := exists_mono_eq (S := S) (possible_moved hi hm) (not_vanishes_moved hi)
    (Finset.empty_subset _)
  refine ⟨p, ?_, h⟩
  refine (entry_eq b _).trans ?_
  rw [← hp, entry_moved hi hm, term, sandwich_rightShift, if_pos, complement_moved hi]
  · rfl
  · simp only [complement, ha, hb]
    decide

end Published2.BorderedKnot.Terms
