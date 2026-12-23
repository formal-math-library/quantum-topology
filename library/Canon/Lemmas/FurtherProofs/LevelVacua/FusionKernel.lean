/-
The number of fusion forms in terms of weight spaces.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.FusionForms
import Canon.Lemmas.FurtherProofs.LevelVacua.WeightSpaces

/-!
# The number of fusion forms

The fusion forms of the weights `x` and `y` on a representation that its weight spaces span are the
linear forms on the weight space of `y - x` that vanish on a subspace, the fusion kernel.

## Main results

* `LieAlgebra.AffineDatum.finrank_fusionForms`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {K : ℕ}

/-- The images in the weight space of `y - x` of the powers of generators that the fusion forms of
`x` and `y` kill. -/
def fusionKernel (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) (x y : D.Label K) : Submodule ℂ V :=
  (⨆ i, (D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) - (y.1 i + 1) • D.gen.A i)).map
    (R (D.gen.e i) ^ (y.1 i + 1))) ⊔
  (D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) - (x.coord none + 1) • D.mark)).map
    (R D.E ^ (x.coord none + 1))

variable {R : g →ₗ⁅ℂ⁆ Module.End ℂ V} {x y : D.Label K}

/-- A form that is zero on all weight spaces but one kills the image of a power as soon as it kills
the image of one weight space. -/
theorem forall_apply_pow_eq_zero_iff (htop : ⨆ μ, D.gen.weightVectors R μ = ⊤) {c m : ι → ℤ}
    {ζ : Dual ℂ V} (hζ : ∀ μ ≠ c, ∀ z ∈ D.gen.weightVectors R μ, ζ z = 0) {a : g}
    (ha : ∀ i, ⁅D.gen.h i, a⁆ = m i • a) {k : ℕ} :
    (∀ z, ζ ((R a ^ k) z) = 0) ↔
      ∀ z ∈ (D.gen.weightVectors R (c - k • m)).map (R a ^ k), ζ z = 0 := by
  refine ⟨fun h => by rintro _ ⟨z, -, rfl⟩; exact h z, fun h z => ?_⟩
  have hz : z ∈ ⨆ μ, D.gen.weightVectors R μ := htop ▸ Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem μ z hz =>
    by_cases hμ : μ + k • m = c
    · exact h _ ⟨z, by rwa [← hμ, add_sub_cancel_right], rfl⟩
    · exact hζ _ hμ _ (Basis.pow_apply_mem_weightVectors ha hz k)
  | zero => simp
  | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, add_zero]

/-- The fusion forms, by weight spaces. -/
theorem mem_fusionForms_iff (htop : ⨆ μ, D.gen.weightVectors R μ = ⊤) {ζ : Dual ℂ V} :
    ζ ∈ fusionForms R x y ↔
      (∀ μ ≠ (fun j => (y.1 j : ℤ) - x.1 j), ∀ z ∈ D.gen.weightVectors R μ, ζ z = 0) ∧
        fusionKernel R x y ≤ LinearMap.ker ζ := by
  have hsup : fusionKernel R x y ≤ LinearMap.ker ζ ↔
      (∀ i, ∀ z ∈ (D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) -
        (y.1 i + 1) • D.gen.A i)).map (R (D.gen.e i) ^ (y.1 i + 1)), ζ z = 0) ∧
      ∀ z ∈ (D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) -
        (x.coord none + 1) • D.mark)).map (R D.E ^ (x.coord none + 1)), ζ z = 0 := by
    rw [fusionKernel, sup_le_iff, iSup_le_iff]
    rfl
  have hpow (hζ : ∀ μ ≠ (fun j => (y.1 j : ℤ) - x.1 j), ∀ z ∈ D.gen.weightVectors R μ, ζ z = 0) :
      fusionKernel R x y ≤ LinearMap.ker ζ ↔ (∀ i z, ζ ((R (D.gen.e i) ^ (y.1 i + 1)) z) = 0) ∧
        ∀ z, ζ ((R D.E ^ (x.coord none + 1)) z) = 0 := by
    rw [hsup]
    exact and_congr (forall_congr' fun i =>
      (forall_apply_pow_eq_zero_iff htop hζ (D.gen.lie_h_e i)).symm)
      (forall_apply_pow_eq_zero_iff htop hζ D.h_lie_E).symm
  constructor
  · rintro ⟨h, h'⟩
    have hζ : ∀ μ ≠ (fun j => (y.1 j : ℤ) - x.1 j), ∀ z ∈ D.gen.weightVectors R μ, ζ z = 0 := by
      intro μ hμ z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      have h1 := h i z
      rw [Basis.mem_weightVectors.1 hz i, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
      refine (mul_eq_zero.1 h1).resolve_left fun h2 => hi ?_
      exact_mod_cast sub_eq_zero.1 h2
    exact ⟨hζ, (hpow hζ).2 h'⟩
  · rintro ⟨hζ, h'⟩
    refine ⟨fun i z => ?_, (hpow hζ).1 h'⟩
    have hz : z ∈ ⨆ μ, D.gen.weightVectors R μ := htop ▸ Submodule.mem_top
    induction hz using Submodule.iSup_induction' with
    | mem μ z hz =>
      rw [Basis.mem_weightVectors.1 hz i, map_smul, smul_eq_mul]
      by_cases hμ : μ = fun j => (y.1 j : ℤ) - x.1 j
      · rw [hμ]
        push_cast
        rfl
      · rw [hζ μ hμ z hz, mul_zero, mul_zero]
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, map_add, hz, hw, mul_add]

/-- The fusion kernel lies in the weight space of `y - x`. -/
theorem fusionKernel_le :
    fusionKernel R x y ≤ D.gen.weightVectors R fun j => (y.1 j : ℤ) - x.1 j := by
  have h {a : g} {m : ι → ℤ} (ha : ∀ i, ⁅D.gen.h i, a⁆ = m i • a) (k : ℕ) (c : ι → ℤ) :
      (D.gen.weightVectors R (c - k • m)).map (R a ^ k) ≤ D.gen.weightVectors R c := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using Basis.pow_apply_mem_weightVectors ha hz k
  exact sup_le (iSup_le fun i => h (D.gen.lie_h_e i) _ _) (h D.h_lie_E _ _)

/-- **The number of fusion forms.** -/
theorem finrank_fusionForms [FiniteDimensional ℂ V] (htop : ⨆ μ, D.gen.weightVectors R μ = ⊤) :
    finrank ℂ (fusionForms R x y) + finrank ℂ (fusionKernel R x y) =
      finrank ℂ (D.gen.weightVectors R fun j => (y.1 j : ℤ) - x.1 j) := by
  set N := ⨆ (μ) (_ : μ ≠ fun j => (y.1 j : ℤ) - x.1 j), D.gen.weightVectors R μ with hN
  have hN' : IsCompl (D.gen.weightVectors R fun j => (y.1 j : ℤ) - x.1 j) N :=
    ⟨Basis.iSupIndep_weightVectors _, codisjoint_iff.2 (by rw [hN, ← iSup_split_single, htop])⟩
  have h : fusionForms R x y = (fusionKernel R x y ⊔ N).dualAnnihilator := by
    ext ζ
    rw [mem_fusionForms_iff htop, and_comm, Submodule.mem_dualAnnihilator]
    change _ ↔ fusionKernel R x y ⊔ N ≤ LinearMap.ker ζ
    rw [sup_le_iff, hN, iSup₂_le_iff]
    rfl
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (fusionKernel R x y ⊔ N)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (fusionKernel R x y) N
  have h3 := Submodule.finrank_add_eq_of_isCompl hN'
  rw [(hN'.disjoint.mono_left fusionKernel_le).eq_bot, finrank_bot] at h2
  rw [h]
  omega

end LieAlgebra.AffineDatum
