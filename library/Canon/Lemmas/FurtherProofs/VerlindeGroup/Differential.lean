/-
The Lie algebra of the closure of a simply connected compact group of matrices.
-/
import Canon.Lemmas.FurtherProofs.VerlindeGroup.CurveDerivation

/-!
# The Lie algebra of the complexification

Let `ψ` identify a complex Lie algebra with the complex span of the Lie algebra of a simply
connected compact group of matrices.  Then it is the Lie algebra of the Zariski closure.

## Main results

* `FurtherProofs.VerlindeRow.exists_lieEquiv`: the identification.
* `FurtherProofs.VerlindeRow.invariantDerivation_eq_smul`: functions of a given weight.
-/

noncomputable section

open Coalgebra HopfAlgebra Matrix NormedSpace LowDimensionalTopology.Complexification WithConv TensorProduct
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.VerlindeRow

variable {G : Type*} [Group G] {N : ℕ} {ρ : G →* Matrix (Fin N) (Fin N) ℂ}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {ψ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}

/-- **The Lie algebra of the closure.** -/
theorem exists_lieEquiv [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SimplyConnectedSpace G] (hρ : Continuous ρ) (hinj : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ unitaryGroup (Fin N) ℂ) (hψ : ∀ x y, ψ ⁅x, y⁆ = ψ x * ψ y - ψ y * ψ x)
    (hψinj : Function.Injective ψ)
    (hrange : LinearMap.range ψ = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ))) :
    ∃ η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ (ClosureRing ρ), ∀ x, derivMatrix ρ (η x) = ψ x := by
  have hsub : Gauge.lieAlgebra (MonoidHom.mrange ρ) ⊆ Set.range (derivMatrix ρ) := fun X hX => by
    choose γ hγ using hX
    exact ⟨curveDerivation hγ, derivMatrix_curveDerivation hγ⟩
  have h : LinearMap.range ψ = LinearMap.range (derivMatrix ρ) := hrange.trans
    (le_antisymm (Submodule.span_le.2 hsub) (by
      rintro _ ⟨ξ, rfl⟩
      exact derivMatrix_mem_span hρ hinj hu hsub ξ))
  let η : L ≃ₗ[ℂ] PointDerivation ℂ (ClosureRing ρ) :=
    (LinearEquiv.ofInjective ψ hψinj).trans ((LinearEquiv.ofEq _ _ h).trans
      (LinearEquiv.ofInjective (derivMatrix ρ) derivMatrix_injective).symm)
  have hη : ∀ x, derivMatrix ρ (η x) = ψ x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (derivMatrix ρ)
      derivMatrix_injective).apply_symm_apply _)
  exact ⟨{ η with
    map_lie' := fun {x y} => derivMatrix_injective (by
      show derivMatrix ρ (η ⁅x, y⁆) = derivMatrix ρ ⁅η x, η y⁆
      rw [derivMatrix_lie, hη, hη, hη, hψ]) }, hη⟩

/-- A function that is multiplied by `exp (t c)` under a one-parameter group is an eigenvector of
the invariant derivation. -/
theorem invariantDerivation_eq_smul {η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ (ClosureRing ρ)}
    (hη : ∀ x, derivMatrix ρ (η x) = ψ x) {x : L} {γ : ℝ → G}
    (hγ : ∀ t, ρ (γ t) = exp (t • ψ x)) {f : ClosureRing ρ} {c : ℂ}
    (hf : ∀ g t, (toPoints ρ (g * γ t)).ofConv f = Complex.exp (t * c) * (toPoints ρ g).ofConv f) :
    invariantDerivation ℂ _ (η x) f = c • f := by
  have hx : η x = curveDerivation hγ :=
    derivMatrix_injective ((hη x).trans (derivMatrix_curveDerivation hγ).symm)
  refine eval_injective ρ (funext fun g => ?_)
  show (toPoints ρ g).ofConv _ = (toPoints ρ g).ofConv _
  rw [hx, map_smul]
  refine (hasDerivAt_toPoints_mul hγ g f).unique ?_
  simp only [hf]
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * c)) c 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp
    simpa using h
  exact h1.mul_const _

end FurtherProofs.VerlindeRow
