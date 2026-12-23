/-
Quotients of the Kauffman category whose generator has a square with three eigenvalues.
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FusionRegimes
import Canon.Lemmas.StatementNotions.TubaWenzl.FiniteQuotient
import Canon.TensorCat.BraidingEigenvalues

/-!
# Associated fusion categories with three eigenvalues

* `TubaWenzl.exists_associated_of_isFusionParameter`: a fusion parameter gives an associated
  category.
* `TubaWenzl.exists_orthogonal_associated`: examples for `O(N)`, `N` odd.
* `TubaWenzl.exists_symplectic_threeEigenvalues`: for `N, M ≥ 3` there is a fusion category
  associated with `Sp(N)`, labelled by the diagrams of at most `N` rows and `M` columns, on the
  square of whose generator the braiding has three distinct eigenvalues `q`, `-q⁻¹`, `r⁻¹`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- **The category of a fusion parameter is associated with the group.** A fusion parameter of
one of the two families with one row bounded (`o`: orthogonal columns) is realised by a category
associated with `O(N)` or `Sp(N)`, labelled by the diagrams of the family. -/
theorem exists_associated_of_isFusionParameter {o : Bool} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {q : ℂ} (hp : IsFusionParameter (labelSet o false N M) q (familyValue o N q)) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C),
      IsAssociatedFusionCategory (!o) N q (Y oneBox) ∧
      IsKauffmanQuotient ℂ (Y oneBox) (q - q⁻¹) (familyValue o N q)
        (1 + (familyValue o N q - (familyValue o N q)⁻¹) / (q - q⁻¹)) ∧
      IsPrimitiveRoot (q ^ 2) (exponent o N + (2 * M + 1)) ∧
      IsBoxRuleLabelling (labelSet o false N M) Y ∧
      braidingEigenvalues ℂ (Y oneBox) = {q, -q⁻¹, (familyValue o N q)⁻¹} := by
  have h3 := forall_card_three_mem_labelSet (o := o) (o' := false) hN hM
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  obtain ⟨P, hPq, hPr, C, _, _, _, _, _, _, _, X, p, T, Y, hT, -, hgen, hY, ⟨e⟩, hev⟩ :=
    exists_hasModel_fusion.{v, u} h3 q hp
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  obtain rfl : l = exponent o N + (2 * M + 1) := order_eq_exponent_add hl hb hb'
  have := ‹IsTensor ℂ C›.toIsMultitensor
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  classical
  let Y' : YoungDiagram → C := fun μ => if μ = oneBox then X else Y μ
  have hY'1 : Y' oneBox = X := if_pos rfl
  have hY' : IsBoxRuleLabelling (labelSet o false N M) Y' := hY.congr_iso fun μ => by
    by_cases hμ : μ = oneBox
    · subst hμ
      exact ⟨e ≪≫ eqToIso hY'1.symm⟩
    · exact ⟨eqToIso (if_neg hμ).symm⟩
  have hK := hT.isKauffmanQuotient hY' (.of_le mem_labelSet_of_le) hY'1 (one_pow 2) hgen
  have hl2 : 1 < exponent o N + (2 * M + 1) := by omega
  have hη : P.eta ≠ 0 := Param.eta_ne_zero hl2 (hPq.symm ▸ hl)
  have hPd : P.d = 1 + ((P.r : ℂ) - (P.r : ℂ)⁻¹) / P.eta := by
    rw [P.skein, Param.eta] at *
    rw [mul_div_cancel_left₀ _ hη, add_sub_cancel]
  rw [one_mul, one_mul, hPd, Param.eta, hPq, hPr] at hK
  have hd : 1 + (familyValue o N q - (familyValue o N q)⁻¹) / (q - q⁻¹) ≠ 0 := by
    rw [← hPq, ← Param.eta, hPq, ← hPr, ← hPd]
    exact P.d_ne
  have hfin : (GrothendieckRing.simpleClasses C).Finite := by
    have hlab : (labelSet o false N M).Finite :=
      (YoungDiagram.finite_setOf_cells_subset (Finset.range N ×ˢ Finset.range M)).subset
        fun μ hμ => YoungDiagram.cells_subset_of_colLen_le_of_rowLen_le
          ((Nat.le_add_right _ _).trans hμ.1) ((Nat.le_add_right _ _).trans hμ.2)
    refine (hlab.image fun μ => GrothendieckRing.mk (Y' μ)).subset ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨μ, ⟨hμ, ⟨i⟩⟩, -⟩ := hY'.2.2.2.2.1 Z hZ
    exact ⟨μ, hμ, (GrothendieckRing.mk_eq_of_iso i).symm⟩
  have hset : braidingEigenvalues ℂ (Y' oneBox) = {q, -q⁻¹, (familyValue o N q)⁻¹} := by
    rw [braidingEigenvalues, (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY' h₂
      h₁₁).setOf_eigenvalue_eq (hev.of_iso (e ≪≫ eqToIso hY'1.symm)
        (eqToIso (if_neg (YoungDiagram.ne_of_cells_ne (by decide))).symm)
        (eqToIso (if_neg (YoungDiagram.ne_of_cells_ne (by decide))).symm)), hPq, hPr]
  rw [← hY'1] at hK
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Y',
    StatementNotions.isAssociatedFusionCategory_of_bound (by omega) hl hb hd hK hfin, hK, hl, hY',
    hset⟩

/-- **A fusion category associated with `Sp(N)` whose generator has three eigenvalues.** For
`N, M ≥ 3` some category is the quotient of the Kauffman category at `r = -q ^ (2 N + 1)`,
`q ^ 2` of order `2 N + 2 M + 2`; its simple objects are labelled by the diagrams with at most
`N` rows and `M` columns, and the braiding of the generator has the three distinct eigenvalues
`q`, `-q⁻¹` and `r⁻¹`. -/
theorem exists_symplectic_threeEigenvalues {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C) (q r : ℂ),
      IsAssociatedFusionCategory true N q (Y oneBox) ∧
      IsKauffmanQuotient ℂ (Y oneBox) (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) ∧
      IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) ∧ r = -q ^ (2 * N + 1) ∧
      IsBoxRuleLabelling (symplecticLabels N M) Y ∧
      braidingEigenvalues ℂ (Y oneBox) = {q, -q⁻¹, r⁻¹} ∧
      q ≠ -q⁻¹ ∧ q ≠ r⁻¹ ∧ -q⁻¹ ≠ r⁻¹ := by
  obtain ⟨q, -, hp⟩ := exists_isFusionTriple_symplecticLabels (N := N) (M := M) (by omega)
    (by omega)
  rw [← labelSet_false_false] at hp
  obtain ⟨C, _, _, _, _, _, _, _, _, _, Y, hA, hK, hl, hY, hset⟩ :=
    exists_associated_of_isFusionParameter.{v, u} hN hM hp
  replace hl : IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) := by
    rwa [show 2 * N + 2 * M + 2 = exponent false N + (2 * M + 1) by simp only [exponent]; ring]
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Y, q, -q ^ (2 * N + 1),
    hA, hK, hl, rfl, labelSet_false_false N M ▸ hY, hset, ?_, ?_, ?_⟩
  all_goals
    have hq : q ≠ 0 := fun h0 => by
      have h := hl.pow_eq_one
      rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h
      exact zero_ne_one h
    intro h
  · have h4 : (q ^ 2) ^ 2 = 1 := by
      have : q ^ 2 = -1 := by rw [sq]; nth_rw 2 [h]; rw [mul_neg, mul_inv_cancel₀ hq]
      rw [this, neg_one_sq]
    have := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one 2 h4)
    omega
  · have e : q * -q ^ (2 * N + 1) = 1 := by
      nth_rw 1 [h]
      exact inv_mul_cancel₀ (neg_ne_zero.2 (pow_ne_zero _ hq))
    have h4 : (q ^ 2) ^ (2 * N + 2) = 1 := by
      rw [← pow_mul, show 2 * (2 * N + 2) = 2 * N + 2 + (2 * N + 2) by omega, pow_add, pow_succ']
      linear_combination (-(q * q ^ (2 * N + 1)) + 1) * e
    have := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one _ h4)
    omega
  · rw [← inv_neg, inv_inj, neg_inj] at h
    have h4 : (q ^ 2) ^ N = 1 := by
      rw [← pow_mul]
      refine mul_right_cancel₀ hq ?_
      rw [one_mul, ← pow_succ, ← h]
    have := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one _ h4)
    omega

/-- **A fusion category associated with `O(N)` for odd rank.** For odd `N ≥ 3` and `M ≥ 3` some
category is associated with `O(N)` at a `q` with `q ^ 2` of order `N + 2 M`; it is labelled by
the diagrams with at most `N` boxes in the first two columns and `M` in the first row. -/
theorem exists_orthogonal_associated {N M : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C) (q : ℂ),
      IsAssociatedFusionCategory false N q (Y oneBox) ∧ IsPrimitiveRoot (q ^ 2) (N + 2 * M) ∧
      IsBoxRuleLabelling (orthoSymplecticLabels N M) Y := by
  obtain ⟨q, -, hp⟩ := exists_isFusionTriple_orthoSymplecticLabels (N := N) (M := M) hN hodd
    (by omega)
  rw [← labelSet_true_false] at hp
  obtain ⟨C, _, _, _, _, _, _, _, _, _, Y, hA, -, hl, hY, -⟩ :=
    exists_associated_of_isFusionParameter.{v, u} hN hM hp
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Y, q, hA, ?_,
    labelSet_true_false N M ▸ hY⟩
  rwa [show N + 2 * M = exponent true N + (2 * M + 1) by simp only [exponent]; omega]

end TubaWenzl
