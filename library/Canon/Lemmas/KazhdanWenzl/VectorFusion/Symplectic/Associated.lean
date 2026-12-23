/-
The fusion categories associated with O(N) and Sp(N) are made of tangles.
-/
import Canon.KazhdanWenzl.AssociatedFusionCategory
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Tangles

/-!
# The fusion categories associated with `O(N)` and `Sp(N)` by tangles

* `TubaWenzl.IsAssociatedFusionCategory.isFusion`, `TubaWenzl.IsAssociatedFusionCategory.one_le`,
  `TubaWenzl.IsAssociatedFusionCategory.isOfFinOrder`: such a category is a fusion category, its
  rank is positive and `q` is a root of unity.
* `TubaWenzl.IsVectorFusionCategory.isAssociatedFusionCategory`: the category of the quantum group
  of `𝔰𝔭_{2N}` is associated with `Sp(N)`.
* `TubaWenzl.isAssociatedFusionCategory_iff`: for both groups it is the quotient of the Kauffman
  category at the parameters of the group.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.AssociatedFusion

universe v u

namespace TubaWenzl

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [BraidedCategory A] {symplectic : Bool} {N : ℕ}
  {q : ℂ} {V : A}

/-- A category associated with a group is a fusion category. -/
theorem IsAssociatedFusionCategory.isFusion (h : IsAssociatedFusionCategory symplectic N q V) :
    IsFusion ℂ A := by
  cases h with
  | symplectic hA => exact hA
  | orthogonal hA => exact hA

/-- The fusion category of the quantum group of `𝔰𝔭_{2N}` is associated with `Sp(N)`. -/
theorem IsVectorFusionCategory.isAssociatedFusionCategory (h : IsVectorFusionCategory .C N q V) :
    IsAssociatedFusionCategory true N q V := by
  obtain ⟨hN, hl, hd, hK⟩ := (isVectorFusionCategory_iff_isKauffmanQuotient rfl).1 h
  have := h.isFusion
  let _ := IsLocallyFinite.toAbelian ℂ A
  obtain ⟨M, S, hS, X, hX, hV⟩ :=
    exists_labels_symplectic hN (IsPrimitiveRoot.orderOf _) hd hl rfl hK
  exact .symplectic h.isFusion hS hX hV hN hl h

/-- **The fusion categories associated with `O(N)` and `Sp(N)`** are the fusion categories made of
tangles at the parameters of the groups. -/
theorem isAssociatedFusionCategory_iff : IsAssociatedFusionCategory symplectic N q V ↔
    IsFusion ℂ A ∧ 1 ≤ N ∧ ∃ (r : ℂ) (l : ℕ), IsPrimitiveRoot (q ^ 2) l ∧ 1 < l ∧
      1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0 ∧
      (symplectic = false ∧ N ≤ l ∧ (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) ∨
        symplectic = true ∧ 2 * N < l ∧ r = -q ^ (2 * N + 1)) ∧
      IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) := by
  constructor
  · intro h
    refine ⟨h.isFusion, ?_⟩
    cases h with
    | symplectic _ _ _ _ _ _ h =>
      obtain ⟨hN, hl, hd, hK⟩ := (isVectorFusionCategory_iff_isKauffmanQuotient rfl).1 h
      exact ⟨hN, _, _, IsPrimitiveRoot.orderOf _, by omega, hd, Or.inr ⟨rfl, hl, rfl⟩, hK⟩
    | @orthogonal N M q r V S X hA hS hX hV hN hN' hq hr hd hK =>
      refine ⟨hN, r, _, IsPrimitiveRoot.orderOf _, ?_, hd, Or.inl ⟨rfl, hN', hr⟩, hK⟩
      exact lt_of_le_of_ne (hN.trans hN') fun h => hq (orderOf_eq_one_iff.1 h.symm)
  · rintro ⟨hA, hN, r, l, hl, hl1, hd, ⟨rfl, hNl, hr⟩ | ⟨rfl, hNl, hr⟩, hK⟩
    · let _ := IsLocallyFinite.toAbelian ℂ A
      obtain ⟨M, S, hS, X, hX, hV⟩ := exists_labels_orthogonal hN
        (GrothendieckRing.finite_simpleClasses ℂ A) hl hd hNl hr hK
      exact .orthogonal hA hS hX hV hN (hl.eq_orderOf ▸ hNl) (hl.ne_one hl1) hr hd hK
    · exact ((isVectorFusionCategory_iff_isKauffmanQuotient hr).2
        ⟨hN, hl.eq_orderOf ▸ hNl, hd, hK⟩).isAssociatedFusionCategory

/-- The rank is positive. -/
theorem IsAssociatedFusionCategory.one_le (h : IsAssociatedFusionCategory symplectic N q V) :
    1 ≤ N :=
  (isAssociatedFusionCategory_iff.1 h).2.1

/-- The parameter is a root of unity. -/
theorem IsAssociatedFusionCategory.isOfFinOrder
    (h : IsAssociatedFusionCategory symplectic N q V) : IsOfFinOrder q := by
  obtain ⟨-, -, -, l, hl, hl1, -⟩ := isAssociatedFusionCategory_iff.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * l, by omega, by rw [pow_mul, hl.pow_eq_one]⟩

end TubaWenzl
