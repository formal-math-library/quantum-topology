/-
Isometries of the sections over an orbifold carry borders and their signs over its cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SquareSpaces

/-!
# Borders over orbifolds which are carried along

An isometry of the sections over an orbifold acts on paths of sections and on square integrable
sections over the cylinder.  So it carries borders and their signs.

## Main result

* `FurtherProofs.Orbifold.IsSquareSpace.isCarried`: isometries of the sections over a slice act on
  paths.
-/

open scoped Manifold ContDiff
open Filter MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F}
  {φ : ℝ → ℝ}

/-- **Isometries of the sections over a slice act on paths** and on square integrable sections over
the cylinder. -/
theorem IsSquareSpace.isCarried (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {a : F.cylinder.jets ≃L[ℝ] F.cylinder.jets}
    {b : Lp V 2 T.cylinder.volume ≃L[ℝ] Lp V 2 T.cylinder.volume}
    (hab : ∀ K, F.cylinder.jetValue (a K) = b (F.cylinder.jetValue K))
    (hb : ∀ f, F.sliceEquiv (b f) =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv f)) {τ τ' : X → X}
    (hτ : ∀ u : U₀, ∃ v : U₀, v = τ u ∧ ∀ t, Φ v t = U (Φ u t))
    (hτ' : ∀ v : U₀, ∃ u : U₀, u = τ' v ∧ ∀ t, Φ v t = U (Φ u t)) :
    (h.weakSpaces hφ).IsCarried (h.weakSpaces hφ) τ τ' a b := by
  have h1 {u v : U₀} (huv : ∀ t, Φ v t = U (Φ u t)) :
      (h.weakSpaces hφ).value v = b ((h.weakSpaces hφ).value u) := by
    refine F.sliceEquiv.injective (Lp.ext ?_)
    rw [hb]
    filter_upwards [h.coeFn_sliceEquiv_value hφ v, h.coeFn_sliceEquiv_value hφ u,
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
        (F.sliceEquiv ((h.weakSpaces hφ).value u))] with t h2 h3 h4
    refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h3).symm.trans h4.symm))
    rw [map_smul, completionCongr_coe, huv]
  exact ⟨hab, fun u => (hτ u).imp fun v hv => ⟨hv.1, h1 hv.2⟩,
    fun v => (hτ' v).imp fun u hu => ⟨hu.1, h1 hu.2⟩⟩

end FurtherProofs.Orbifold
