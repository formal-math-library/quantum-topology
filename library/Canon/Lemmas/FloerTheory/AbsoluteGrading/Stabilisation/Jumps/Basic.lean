/-
The two points beside a curve are eventually in an open set about its point.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Setting

/-!
# The two points beside a curve are eventually in an open set about its point

## Main results

* `FloerTheory.AbsoluteGrading.eventually_sidePoint_mem`: the two points beside a curve are eventually
  in an open set about its point.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.eq_zero`: a periodic domain is constant, zero, on the
  coordinate disc.
-/

open Set Filter Metric Topology FloerAnalysis FloerAnalysis.Stab  HeegaardFloer
  Manifold3

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {f : D.Surface → ℤ}
  {h : AngleTorus → ℤ}

/-- The two points beside a curve are eventually in an open set about its point. -/
theorem eventually_sidePoint_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {γ : Circle → S} {θ : ℝ} {U : Set S} (hU : IsOpen U) (hγ : γ (Circle.exp θ) ∈ U) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint γ θ ε ∈ U ∧ sidePoint γ θ (-ε) ∈ U := by
  have h := (tendsto_sidePoint γ θ).eventually (hU.mem_nhds hγ)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    ((tendsto_sidePoint γ θ).comp ((continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds)).eventually (hU.mem_nhds hγ)] with ε h₁ h₂
  exact ⟨h₁, h₂⟩

variable {z : D.Surface} {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- A periodic domain is constant, zero, on the coordinate disc. -/
theorem IsHandleSetting.eq_zero (hs : IsHandleSetting C z a b c δ) {P : D.Surface → ℤ}
    {ja jb jc : Fin D.d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) {p : D.Surface}
    (hp : p ∈ (C.coord 0).source) : P p = 0 :=
  (hP.1 z (connectedComponentIn_nonempty_iff.1 ⟨p, hs.subset hp⟩) p (hs.subset hp)).trans hP.2.1

end FloerTheory.AbsoluteGrading

end
