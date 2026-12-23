/-
The mixed Hodge structure on the cohomology of a projective variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Transport

/-!
# The mixed Hodge structure of a projective variety

The operator of the types on the complex forms on the levels of a hypercovering gives Deligne's
mixed Hodge structure on the cohomology `H^i(Z; ℚ)` of a projective variety `Z`.  It does not depend
on the hypercovering, and its weight filtration is `FurtherNotions.vanishingFiltration`.

## Main definitions

* `FurtherNotions.WeightFiltration.mixedHodgeStructure hZ i`

## Main results

* `FurtherNotions.WeightFiltration.weight_mixedHodgeStructure`
* `FurtherNotions.WeightFiltration.hodge_mixedHodgeStructure`
-/

open AlgebraicTopology Module Module.Grassmannian
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z) {m : ℕ}
  {X : SmoothTruncation Z m} {i : ℕ}

section

variable (i) [FiniteDimensional ℚ (singularCohomologyB ℚ Z ℚ i)]

variable {i} in
/-- A hypercovering gives a mixed Hodge structure whose weight filtration is that of `Z`. -/
theorem IsHypercovering.exists_mixedHodgeStructure (hX : IsHypercovering X) (hi : i + 1 < m) :
    ∃ M : MixedHodgeStructure (singularCohomologyB ℚ Z ℚ i),
      (∀ k : ℕ, M.weight k = vanishingFiltration Z hZ i k) ∧ M.weight (-1) = ⊥ ∧
        ∀ p, M.hodge p =
          ((formOperators X).hodgeFiltration i p).comap (complexFormsMap X i) := by
  let Φ := LinearEquiv.ofBijective _ (complexFormsMap_bijective hZ hX hi)
  let T := Φ.symm.conj ((formOperators X).typeMap i)
  have hT x : Φ (T x) = (formOperators X).typeMap i (Φ x) := Φ.apply_symm_apply _
  have hσ x : Φ (conjTensor _ x) = (formOperators X).conjMap i (Φ x) :=
    complexFormsMap_conjTensor x
  have hT₀ : Polynomial.aeval T (∏ a ∈ (Finset.range (i + 1)).map Nat.castEmbedding,
      (Polynomial.X - Polynomial.C ((rotationNumber ^ 2) ^ (a : ℤ)))) = 0 := by
    refine LinearMap.ext fun x => Φ.injective ?_
    rw [Finset.prod_map]
    simp only [Nat.castEmbedding_apply, zpow_natCast]
    refine (map_aeval_apply (f := Φ.toLinearMap) hT _ x).trans ?_
    rw [(formOperators X).aeval_typeMap]
    exact (map_zero Φ).symm
  let W (k : ℤ) : Submodule ℚ (singularCohomologyB ℚ Z ℚ i) :=
    if 0 ≤ k then vanishingFiltration Z hZ i k.toNat else ⊥
  have hW (k : ℤ) x : x ∈ (W k).baseChange ℂ ↔
      Φ x ∈ (complexForms X).vanishing i (i - k).toNat := by
    by_cases hk : 0 ≤ k
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [show W q = vanishingFiltration Z hZ i q from if_pos hk,
        show ((i : ℤ) - q).toNat = i - q by omega]
      exact (complexFormsMap_mem_vanishing_iff hZ hX hi x).symm
    · rw [show W k = ⊥ from if_neg hk, Submodule.baseChange_bot, Submodule.mem_bot,
        DoubleComplex.mem_vanishing_iff_of_lt (by omega), Φ.map_eq_zero_iff]
  have hW₀ : Monotone W := by
    intro k l hkl
    dsimp only [W]
    split_ifs with h h'
    · exact (vanishingFiltration Z hZ i).monotone (Int.toNat_le_toNat hkl)
    · omega
    · exact bot_le
    · exact le_rfl
  have hW₁ : W i = ⊤ := by
    rw [show W i = vanishingFiltration Z hZ i i from if_pos (Int.natCast_nonneg i),
      vanishingFiltration_eq_ker hZ hi hX i (by omega)]
    refine eq_top_iff.2 fun c _ => realClass_injective _ _ ?_
    rw [coefficientMap_map, map_zero, ← (firstLevelsHom X _).map_realisation_map,
      ← formsEquiv_mem_vanishing_iff, Nat.sub_self]
    exact DoubleComplex.mem_vanishing_zero _
  have hTW k x (hx : x ∈ (W k).baseChange ℂ) : T x ∈ (W k).baseChange ℂ := by
    rw [hW] at hx ⊢
    rw [hT]
    exact (formOperators X).typeMap_mem_vanishing hx
  have hTσ k x (hx : x ∈ (W k).baseChange ℂ) : T (conjTensor _ x) -
      (rotationNumber ^ 2) ^ k • conjTensor _ (T x) ∈ (W (k - 1)).baseChange ℂ := by
    rw [hW] at hx ⊢
    rw [map_sub, map_smul, hT, hσ, hσ, hT]
    rcases lt_or_ge k 0 with hk | hk
    · rw [(DoubleComplex.mem_vanishing_iff_of_lt (by omega)).1 hx, map_zero, map_zero, map_zero,
        smul_zero, sub_zero]
      exact zero_mem _
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases le_or_gt q i with hq | hq
    · rw [show ((i : ℤ) - q).toNat = i - q by omega] at hx
      rw [show ((i : ℤ) - (q - 1)).toNat = i - q + 1 by omega, zpow_natCast]
      exact (formOperators X).typeMap_conjMap_sub_mem (Nat.sub_add_cancel hq) hx
    · rw [show ((i : ℤ) - (q - 1)).toNat = 0 by omega]
      exact DoubleComplex.mem_vanishing_zero _
  obtain ⟨M, hM, hM'⟩ := WeightFiltration.exists_mixedHodgeStructure hW₀ ⟨-1, i, rfl, hW₁⟩
    injective_rotationNumber_zpow (by rw [map_pow, conj_rotationNumber, inv_pow]) hT₀ hTW hTσ
  refine ⟨M, fun k => ?_, by rw [hM]; rfl, fun p => ?_⟩
  · rw [hM]
    exact if_pos (Int.natCast_nonneg k)
  · have h1 ν : T.eigenspace ν = (End.eigenspace ((formOperators X).typeMap i) ν).map
        Φ.symm.toLinearMap := by
      refine Eq.trans ?_ (Submodule.map_equiv_eq_comap_symm Φ.symm _).symm
      ext x
      rw [Submodule.mem_comap, End.mem_eigenspace_iff, End.mem_eigenspace_iff, ← Φ.injective.eq_iff,
        hT, map_smul]
      rfl
    rw [hM']
    simp only [h1, ← Submodule.map_iSup]
    rw [(formOperators X).iSup_eigenspace_typeMap]
    exact Submodule.map_equiv_eq_comap_symm Φ.symm _

/-- **Deligne's mixed Hodge structure** on the cohomology of a projective variety. -/
def mixedHodgeStructure : MixedHodgeStructure (singularCohomologyB ℚ Z ℚ i) :=
  ((exists_isHypercovering hZ (i + 2)).choose_spec.exists_mixedHodgeStructure hZ
    (Nat.lt_succ_self _)).choose

/-- **The weight filtration is that of Deligne's mixed Hodge structure.** -/
theorem weight_mixedHodgeStructure (k : ℕ) :
    (mixedHodgeStructure hZ i).weight k = vanishingFiltration Z hZ i k :=
  ((exists_isHypercovering hZ (i + 2)).choose_spec.exists_mixedHodgeStructure hZ
    (Nat.lt_succ_self _)).choose_spec.1 k

/-- There are no negative weights. -/
theorem weight_mixedHodgeStructure_neg_one : (mixedHodgeStructure hZ i).weight (-1) = ⊥ :=
  ((exists_isHypercovering hZ (i + 2)).choose_spec.exists_mixedHodgeStructure hZ
    (Nat.lt_succ_self _)).choose_spec.2.1

variable {i} in
/-- The Hodge filtration comes from the types of the forms on the levels of any hypercovering. -/
theorem hodge_mixedHodgeStructure (hX : IsHypercovering X) (hi : i + 1 < m) (p : ℤ) :
    (mixedHodgeStructure hZ i).hodge p =
      ((formOperators X).hodgeFiltration i p).comap (complexFormsMap X i) := by
  have h := (exists_isHypercovering hZ (i + 2)).choose_spec
  have key {r : ℕ} {Y : SmoothTruncation Z r} (hY : IsHypercovering Y) (hr : i + 1 < r) :=
    complexFormsMap_bijective hZ hY hr
  obtain ⟨Y, hY, ⟨f⟩, ⟨f'⟩⟩ := exists_isHypercovering_common h (hX.firstLevels hi)
  rw [comap_hodgeFiltration_eq (firstLevelsHom X hi) (key hX hi).2
      (key (hX.firstLevels hi) (Nat.lt_succ_self _)).1,
    comap_hodgeFiltration_eq f' (key (hX.firstLevels hi) (Nat.lt_succ_self _)).2
      (key hY (Nat.lt_succ_self _)).1,
    ← comap_hodgeFiltration_eq f (key h (Nat.lt_succ_self _)).2 (key hY (Nat.lt_succ_self _)).1]
  exact (h.exists_mixedHodgeStructure hZ (Nat.lt_succ_self _)).choose_spec.2.2 p

/-- The Hodge filtration begins with all of the cohomology. -/
theorem hodge_mixedHodgeStructure_zero : (mixedHodgeStructure hZ i).hodge 0 = ⊤ := by
  obtain ⟨X, hX⟩ := exists_isHypercovering hZ (i + 2)
  rw [hodge_mixedHodgeStructure hZ hX (Nat.lt_succ_self _), HodgeOperators.hodgeFiltration_zero,
    Submodule.comap_top]

variable {i} in
/-- The Hodge filtration of `H^i` ends after `i`. -/
theorem hodge_mixedHodgeStructure_of_lt {p : ℤ} (h : i < p) :
    (mixedHodgeStructure hZ i).hodge p = ⊥ := by
  obtain ⟨X, hX⟩ := exists_isHypercovering hZ (i + 2)
  have hi := Nat.lt_succ_self (i + 1)
  rw [hodge_mixedHodgeStructure hZ hX hi, HodgeOperators.hodgeFiltration_of_lt _ h]
  exact LinearMap.ker_eq_bot.2 (complexFormsMap_bijective hZ hX hi).1

end

end FurtherNotions.WeightFiltration
