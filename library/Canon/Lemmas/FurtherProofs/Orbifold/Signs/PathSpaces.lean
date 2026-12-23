/-
Spaces of paths of sections as good sections over a cylinder, over an orbifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.PathSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SquareSpaces

/-!
# Paths of sections and square integrable sections over orbifolds

The paths of smooth sections over a closed manifold that decay fast enough are, after a weight,
square integrable sections over the cylinder.  The operator `d/dt - A + K(t)` on them is realised by
an operator on the sections of class `L²_1`, if weak solutions gain the decay of their right hand
sides.

## Main definition

* `FurtherProofs.Orbifold.IsPathSpace.weakSpaces`: the paths as square integrable sections.

## Main result

* `FurtherProofs.Orbifold.IsPathSpace.realises`: the operator.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot
  (HasSmoothCore IsOrderZero IsPathOperator WeakSpaces coe_mem_weightedBounded weightedPaths)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- The products of test functions of the time with a vector have all weights. -/
private theorem smul_mem_weightedPaths {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : End ℝ S} {hA : SolvableOperator A} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (v : S) (a b : ℝ) :
    (fun t => θ t • v) ∈ weightedPaths hA a b := fun n j => by
  have h := (isBddSmooth_of_hasCompactSupport
    ((contDiff_weightExponent a b).exp.mul hθ) hc.mul_left j).map
      ((1 : ℝ →L[ℝ] ℝ).smulRight (hA.embed n v))
  simpa [smul_smul] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U₀ : Submodule ℝ X} {ι κ : Type*} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {lo hi : ι → κ → ℝ}
  {φ : ℝ → ℝ}

namespace IsPathSpace

variable [Nonempty ι] [Nonempty κ] (h : IsPathSpace hA Φ lo hi) (hφ : ContDiff ℝ ∞ φ)
  (hm : ∀ u, MemLp (fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F))) 2 volume)

omit [T2Space N] [MeasurableSpace N] [BorelSpace N] in
include h hm in
/-- The paths are square integrable. -/
theorem isSquareSpace : IsSquareSpace Φ φ where
  injective := h.injective
  continuous u := by
    obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
    exact (coe_mem_weightedBounded (hi (Classical.arbitrary κ))).1
  memLp := hm
  exists_eq_smul hθ hc v := (h.mem_range_iff _).2
    ⟨Classical.arbitrary ι, fun _ => smul_mem_weightedPaths hθ hc v _ _⟩

/-- **The paths of a space as square integrable sections** after the weight `exp φ`. -/
def weakSpaces : WeakSpaces U₀ F.cylinder.jets (Lp V 2 T.cylinder.volume) :=
  (h.isSquareSpace hm).weakSpaces hφ

variable {K : ℝ → End ℝ (SmoothSection F)}
  {B B' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {D : X → X}
  {L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}

/-- **The operator on a space of paths** is realised by an operator on the sections of class `L²_1`
over the cylinder, if weighted weak solutions gain the weights of their right hand sides. -/
theorem realises (hc : HasSmoothCore hA) (hK : IsOrderZero hA K B) (hD : IsPathOperator A K Φ D)
    (hL : IsTimeOperator A L) (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ _)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded φ → IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k) :
    (h.weakSpaces hφ hm).Realises D (L + F.sliceTerm B' ∘L F.cylinder.jetValue) := by
  refine (h.isSquareSpace hm).realises hφ hA.isSymmetric hL hB' (h.isLinearMap hc hK hD)
    (fun u f hf => hK.isWeak ((h.solvesPath_iff hc hK hD).2 hf)) fun f x hx hw => ?_
  obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨f, rfl⟩
  obtain ⟨i', hi'⟩ := hdecay i _ _ (fun j => coe_mem_weightedBounded (hi j)) hx hw
  obtain ⟨u, hu, hux⟩ := h.exists_apply_eq hc hK hD hi hi' hw
  exact ⟨u, hux, hu⟩

end IsPathSpace

end FurtherProofs.Orbifold
