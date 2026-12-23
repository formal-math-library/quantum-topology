/-
Sections over the cylinder of an orbifold which are cut off are paths which are cut off.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSplit

/-!
# Pieces of paths

Sections over a cylinder are paths of sections over the slice.  If the cylinder is cut in a neck, a
section over a piece of it is a path which is cut off by a function of the time.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.slicePath_cutJets`: the path of a section which is cut off.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- **The path of a section which is cut off** by a function of the time. -/
theorem MetricBundle.slicePath_cutJets {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ c : ℝ}
    {χ χ' : ℝ × N → ℝ} {θ : ℝ → ℝ} (h : T.cylinder.IsSharedCutoff T.cylinder j δ χ χ')
    (hj : F.cylinder.IsIdentification F.cylinder j) (hjc : ∀ p ∈ j.source, j p = (p.1 + c, p.2))
    (hθ : Continuous θ) (hθ1 : ∀ t, |θ t| ≤ 1) (hχ : ∀ p, χ p = θ p.1) (J : F.cylinder.jets)
    (t : ℝ) : F.slicePath (h.cutJets hj J) t = θ t • F.slicePath J (t + c) := by
  have h1 : F.slicePath (h.cutJets hj J) =ᵐ[volume] fun t => θ t • F.slicePath J (t + c) := by
    filter_upwards [coeFn_sliceEquiv_jetValue (h.cutJets hj J),
      coeFn_sliceEquiv_cutLp h hj hjc hθ hθ1 hχ (F.cylinder.jetValue J),
      (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
        (coeFn_sliceEquiv_jetValue J)] with t h2 h3 h4
    rw [← h2, h.jetValue_cutJets, h3, h4]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (F.slicePath _).continuous
    (hθ.smul ((F.slicePath J).continuous.comp (continuous_add_const c)))).1 h1) t

end FurtherProofs.Orbifold
