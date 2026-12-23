/-
Fields and phase-space functions for classical Chern–Simons theory on tori.
-/
import Canon.Gauge.ChernSimons
import Canon.Manifold.Framing
import Canon.Geometry.Manifold.ChernSimons.ReducedPhaseSpace
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Lemmas for classical Chern–Simons theory on tori

* `Manifold.isFraming_coordinateFrame`: the coordinate vector fields frame the flat torus.
* `Gauge.chernSimons_flatTorusLinear`: the functional of a connection with constant coefficients
  on the three-torus.
* `ChernSimons.ReducedPhaseSpace.continuous_of_holonomy`: a function of one holonomy that is
  continuous on the group is continuous on the phase space.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Manifold

open Module

/-- The coordinate vector fields of the flat torus `ℝᵈ / ℤᵈ` form a framing for its standard
orientation. -/
theorem isFraming_coordinateFrame (d : ℕ) :
    IsFraming (FlatTorus.orientation d)
      (fun _ : FlatTorus d => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨continuous_iff_continuousAt.2 fun q₀ => ?_, fun p => ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuous_fst.continuousAt, continuous_snd.continuousAt.congr ?_⟩
    filter_upwards [(continuous_fst.continuousAt (x := q₀)).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 d) q₀.1)] with q hq
    have h := FlatTorus.tangentCoordChange_eq_id (x := q.1) (y := q₀.1) (z := q.1)
      (mem_extChartAt_source q.1) hq
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
      L q.2) h).symm
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin d)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))))) _

end Manifold

namespace Gauge

open Manifold

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- On the flat three-torus the connection with the constant coefficients `Xᵢ = Λ eᵢ` has
functional `1 / (4 π²) trace (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem chernSimons_flatTorusLinear
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, Λ v ∈ lieAlgebra G) :
    chernSimons (FlatTorus.orientation 3) (Connection.flatTorusLinear Λ hΛ) =
      1 / (4 * Real.pi ^ 2) *
        (Λ (EuclideanSpace.single 0 1) *
          (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
            Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))).trace := by
  have h := integral_csFormOf_flatTorusLinear Λ hΛ (τ := traceCLM n) traceCLM_mul_comm (2 / 3)
  rw [traceCLM_apply] at h
  unfold chernSimons
  rw [show chernSimons.form (Connection.flatTorusLinear Λ hΛ) =
    (Connection.flatTorusLinear Λ hΛ).csFormOf (traceCLM n) (2 / 3) from rfl, h,
    Complex.real_smul]
  push_cast
  ring

end Gauge

namespace ChernSimons.ReducedPhaseSpace

universe u v

variable {S : Type u} [TopologicalSpace S] {x₀ : S} {G : Type v} [Group G] [TopologicalSpace G]

/-- A function on the phase space that is a continuous function of the holonomy along one loop
is continuous. -/
theorem continuous_of_holonomy {Y : Type*} [TopologicalSpace Y]
    (γ : FundamentalGroup S x₀) (F : G → Y) (hF : Continuous F)
    (f : ReducedPhaseSpace S x₀ G → Y) (hf : ∀ ρ, f (mk ρ) = F (ρ γ)) :
    Continuous f := by
  let t : TopologicalSpace (FundamentalGroup S x₀ →* G) :=
    TopologicalSpace.induced (fun ρ γ => ρ γ) Pi.topologicalSpace
  have hc : Continuous fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ :=
    continuous_induced_dom
  refine continuous_coinduced_dom.2 ?_
  change Continuous (f ∘ mk)
  rw [show f ∘ mk = (F ∘ fun φ : FundamentalGroup S x₀ → G => φ γ) ∘
      fun (ρ : FundamentalGroup S x₀ →* G) (δ : FundamentalGroup S x₀) => ρ δ from funext hf]
  exact (hF.comp (continuous_apply γ)).comp hc

end ChernSimons.ReducedPhaseSpace
