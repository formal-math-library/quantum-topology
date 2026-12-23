/-
Existence of differential characters and integral classes with a given curvature.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Characters with a given curvature

A smooth form `Ω` with integral periods whose integral over every boundary is zero is the
curvature of a differential character: the homomorphism `∂B ↦ ∫_B Ω` modulo `ℤ` on boundaries
extends to all chains since `ℝ/ℤ` is divisible, a lift of the extension to real numbers is a
cochain `T`, and `B ↦ ∫_B Ω - T (∂B)` is an integral cocycle.

## Main results

* `Manifold.chainBoundary_chainBoundary`: the boundary of a boundary is zero.
* `Manifold.exists_hasCharacteristicPair`: the existence.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The boundary of a boundary is zero. -/
theorem chainBoundary_chainBoundary (k : ℕ) (B : SmoothSimplex I M (k + 2) →₀ ℤ) :
    chainBoundary k (chainBoundary (k + 1) B) = 0 := by
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((smoothSingularChainComplex I M).d_comp_d (k + 2) (k + 1) k)) B

/-- A smooth form with integral periods and zero integral over boundaries is the curvature of a
differential character, whose characteristic class has that form as real image. -/
theorem exists_hasCharacteristicPair {k : ℕ}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ} (hΩ : IsSmoothForm I Ω)
    (hper : HasIntegralPeriods I Ω)
    (hbd : ∀ P : SmoothSimplex I M (k + 3) →₀ ℤ,
      chainIntegral I Ω (chainBoundary (k + 2) P) = 0) :
    ∃ (α : differentialCharacters I M (k + 1)) (φ : smoothCohomology I M (k + 1)),
      HasCharacteristicPair α Ω φ ∧ HasRealImage φ Ω := by
  classical
  let ψ : (SmoothSimplex I M (k + 2) →₀ ℤ) →+ AddCircle (1 : ℝ) :=
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (chainIntegral I Ω).toAddMonoidHom)
  have hψ : ∀ B, ψ B = (chainIntegral I Ω B : AddCircle (1 : ℝ)) := fun B => rfl
  let d := (chainBoundary (I := I) (M := M) (k + 1)).toAddMonoidHom
  have hker : d.ker ≤ ψ.ker := fun B hB => by
    obtain ⟨n, hn⟩ := hper B hB
    rw [AddMonoidHom.mem_ker, hψ, hn]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
  obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible (AddCircle (1 : ℝ))) d.range.subtype Subtype.val_injective
      ((QuotientAddGroup.lift d.ker ψ hker).comp
        (QuotientAddGroup.quotientKerEquivRange d).symm.toAddMonoidHom)
  have hχd : ∀ B, χ (chainBoundary (k + 1) B) = (chainIntegral I Ω B : AddCircle (1 : ℝ)) := by
    intro B
    have h := DFunLike.congr_fun hχ ⟨d B, B, rfl⟩
    have e : (QuotientAddGroup.quotientKerEquivRange d).symm ⟨d B, B, rfl⟩ =
        (B : (SmoothSimplex I M (k + 2) →₀ ℤ) ⧸ d.ker) := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e] at h
    exact h
  choose t ht using fun σ : SmoothSimplex I M (k + 1) =>
    QuotientAddGroup.mk_surjective (χ (Finsupp.single σ 1))
  let T : (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ t
  have hT : ∀ z, (T z : AddCircle (1 : ℝ)) = χ z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, AddCircle.coe_add, ha, hb, map_add]
    | single σ n =>
      rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_zsmul,
        AddCircle.coe_zsmul, ← ht σ]
      simp [T]
  have hint : ∀ B, ∃ n : ℤ,
      chainIntegral I Ω B - T (chainBoundary (k + 1) B) = n := fun B => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((chainIntegral I Ω B - T (chainBoundary (k + 1) B) : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, hT, hχd, sub_self])
    exact ⟨n, by simpa using hn.symm⟩
  choose c hc using hint
  have hadd : ∀ A B, c (A + B) = c A + c B := fun A B => by
    have h : ((c (A + B) : ℤ) : ℝ) = ((c A + c B : ℤ) : ℝ) := by
      rw [Int.cast_add, ← hc, ← hc, ← hc, map_add, map_add, map_add]
      ring
    exact_mod_cast h
  let cl : (SmoothSimplex I M (k + 2) →₀ ℤ) →ₗ[ℤ] ℤ :=
    (AddMonoidHom.mk' c hadd).toIntLinearMap
  have hcl : cl ∈ smoothCocycles I M (k + 1) := by
    rw [smoothCocycles, LinearMap.mem_ker]
    refine LinearMap.ext fun P => ?_
    have h : ((c (chainBoundary (k + 2) P) : ℤ) : ℝ) = 0 := by
      rw [← hc, hbd, chainBoundary_chainBoundary, map_zero, sub_zero]
    exact_mod_cast h
  let α₀ : ((smoothSingularChainComplex I M).cycles (k + 1) : ModuleCat.{u} ℤ) →+
      AddCircle (1 : ℝ) :=
    χ.comp ((smoothSingularChainComplex I M).iCycles (k + 1)).hom.toAddMonoidHom
  have hα₀ : α₀ ∈ differentialCharacters I M (k + 1) :=
    AddSubgroup.subset_closure ⟨Ω, hΩ, fun B => by
      refine Eq.trans ?_ (hχd B)
      exact congrArg χ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((smoothSingularChainComplex I M).toCycles_i (k + 2) (k + 1))) B)⟩
  refine ⟨⟨α₀, hα₀⟩, smoothCohomology.mk ⟨cl, hcl⟩, ⟨T, ⟨cl, hcl⟩, rfl, fun z hz => ?_,
    fun B => ?_⟩, ⟨cl, hcl⟩, rfl, fun z hz => ?_⟩
  · show χ (((smoothSingularChainComplex I M).iCycles (k + 1)).hom (cycleOfChain z hz)) = _
    rw [iCycles_cycleOfChain, hT]
  · show _ = ((c B : ℤ) : ℝ) + _
    rw [← hc]
    ring
  · show _ = ((c z : ℤ) : ℝ)
    rw [← hc, hz, map_zero, sub_zero]

end Manifold
