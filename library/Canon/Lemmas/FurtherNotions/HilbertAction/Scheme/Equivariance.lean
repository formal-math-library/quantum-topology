import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.ChartSections

/-!
# Equivariant structures from representations

Algebraic representations of the torus on the sections of a quasi-coherent sheaf over the charts of
the space of flags, compatible with functions and restriction, come from an equivariant structure.

## Main results

* `Supplements.HilbertKTheory.exists_equivariance`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GluedSpectra
open AlgebraicGeometry.Scheme.Modules ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions

attribute [local instance] semilatticeSupChartSet

/-- The regular functions on the torus are closed under inversion of the numbers. -/
theorem inv_mem_range (f : ℂˣ × ℂˣ → ℂ) (hf : f ∈ pointFunctions.range) :
    (fun τ => f τ⁻¹) ∈ pointFunctions.range := by
  have h : Submodule.span ℂ (Set.range fun w => (weightHom w : ℂˣ × ℂˣ → ℂ)) ≤
      (Subalgebra.toSubmodule pointFunctions.range).comap (LinearMap.funLeft ℂ ℂ Inv.inv) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have h : (fun τ => weightHom w τ⁻¹) = weightHom (-w) := funext fun τ => by
      simp [weightHom_apply, character]
    exact (congrArg (· ∈ pointFunctions.range) h).mpr (weightHom_mem (-w))
  exact h (mem_span_of_mem_range hf)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {s : Finset ℕ} {E : (flagScheme s).Modules} [hE : E.IsQuasicoherent]
  {ρ : ∀ M : ChartSet s, Representation ℂ (ℂˣ × ℂˣ) (ChartSections E M)}
  (hρ : ∀ M m, (fun τ => ρ M τ m) ∈ regularMaps pointFunctions.range (ChartSections E M))
  (hsmul : ∀ M τ (f : Functions M.1) m, ρ M τ (f • m) = scale (subset_refl M.1) τ f • ρ M τ m)
  (hres : ∀ {M N : ChartSet s} (h : M ≤ N) τ m,
    ChartSections.restrict E h (ρ M τ m) = ρ N τ (ChartSections.restrict E h m))

include hρ hsmul hres in
/-- **Equivariant structures are compatible representations on the sections over the charts.** -/
theorem exists_equivariance :
    ∃ φ : SheafEquivariance torus (flagOver s) E, ∀ M, chartRep M φ = ρ M := by
  have hρ' (M : ChartSet s) (m : ChartSections E M) : (fun τ => ρ M (τ⁻¹)⁻¹ m) ∈
      regularMaps pointFunctions.range (ChartSections E M) := by
    simp only [inv_inv]
    exact hρ M m
  have hsmul' (M : ChartSet s) (τ) (f : Functions M.1) (m : ChartSections E M) :
      ρ M (τ⁻¹)⁻¹ (f • m) = scale (subset_refl M.1) τ f • ρ M (τ⁻¹)⁻¹ m := by
    rw [inv_inv]
    exact hsmul M τ f m
  obtain ⟨φ, hφ⟩ := exists_sheafEquivariance (X := flagOver s) E torusPoint_surjective
    torusFunctionEquiv torusFunctionEquiv_apply (V := openChart) (isAffineOpen_chart _)
    exists_mem_openChart (fun h => chart_mono _ h)
    (fun M N => ⟨M ⊔ N, le_sup_left, le_sup_right, (chart_sup _ M N).ge⟩) isStableOpen_openChart
    (hE := hE) (hM := fun M => (inferInstance : Module ℂ (ChartSections E M)))
    (fun M c m => ChartSections.complex_smul_eq (E := E) (M := M) c m)
    (ρ := fun M => (ρ M).comp invMonoidHom)
    (fun M m => comp_mem_regularMaps Inv.inv inv_mem_range (hρ M m)) hρ'
    (fun M τ a m => by
      obtain ⟨b, rfl⟩ := (chartFunctions M).surjective a
      exact (hsmul' M τ b m).trans (congrArg (· • (show Γ(E, openChart M) from ρ M (τ⁻¹)⁻¹ m))
        (appLE_chartFunctions τ M b).symm))
    (fun {M N} h τ m => (hres h τ⁻¹ m).symm)
  refine ⟨φ, fun M => MonoidHom.ext fun τ => LinearMap.ext fun m => ?_⟩
  rw [chartRep_apply]
  exact (hφ M τ m).trans (congrArg (ρ M · m) (inv_inv τ))

end Supplements.HilbertKTheory

end
