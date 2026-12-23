/-
Maps of oriented orbifolds over a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap

/-!
# Maps of oriented orbifolds over a manifold

Let two orbifolds lie over one manifold, such that their frames are positive for its orientation at
the regular points.  Then the maps over the manifold keep the orientation.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.derivMatrix_move`: the points over one point.
* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_over`: maps over the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X}

/-- The derivatives at two points over one point of the orbifold correspond. -/
theorem MetricFrame.derivMatrix_move (T : MetricFrame I X n) (S : InstantonKnot.MetricFrame J M n)
    {r : X → M} {m : Move I X} {c : Cover I X} (h : IsMatched m c)
    (hr : MDifferentiableAt I J (r ∘ proj) (move m c)) :
    T.cover.derivMatrix S (r ∘ proj) (move m c) = T.cover.derivMatrix S (r ∘ proj) c := by
  have h1 : (r ∘ proj) ∘ move m =ᶠ[𝓝 c] r ∘ proj := by
    filter_upwards [(move m).open_source.mem_nhds h.1] with y hy using congrArg r (proj_move m hy)
  have h2 := mfderiv_comp c hr (((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds h.1)).mdifferentiableAt (by simp))
  refine S.eq_of_sum_smul_frame_eq (x := r (proj c)) fun i => ?_
  have h3 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover S (r ∘ proj) (move m c) i
  refine (congrArg (fun y => ∑ l, T.cover.derivMatrix S (r ∘ proj) (move m c) i l •
    (S.frame l y : F)) h1.eq_of_nhds.symm).trans (h3.symm.trans ?_)
  refine Eq.trans ?_ (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover S (r ∘ proj) c i)
  rw [← T.mfderiv_frame i h]
  exact congrArg (fun L : E →L[ℝ] F => L (T.cover.frame i c)) (h2.symm.trans h1.mfderiv_eq)

/-- **Maps over an oriented manifold** keep the orientation. -/
theorem MetricFrame.isPositive_of_over [I'.Boundaryless] {S : InstantonKnot.MetricFrame J M n}
    {r : X → M} {r' : X' → M} (hr : ∀ x ∈ j.source, r (j x) = r' x)
    (hd : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (h : ∀ y ∈ (regular : Set (Cover I X)), 0 < (T.cover.derivMatrix S (r ∘ proj) y).det)
    (h' : ∀ y ∈ (regular : Set (Cover I' X')), 0 < (T'.cover.derivMatrix S (r' ∘ proj) y).det)
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e) :
    T'.IsPositive T j := by
  refine isPositive_of_dense (D := {x | (lift x : Cover I' X') ∈ regular}) ?_ fun x hx => ?_
  · rw [show (proj ⁻¹' {x | (lift x : Cover I' X') ∈ regular} : Set (Cover I' X')) = regular from
      Set.ext fun y => lift_mem_regular_iff]
    exact dense_regular
  · obtain ⟨e, he⟩ := hj x hx
    refine ⟨e, he, fun y hy hy' => ?_⟩
    have hr' : y ∈ regular := lift_mem_regular_iff.1 hy'
    have hey : e y ∈ regular := (he.mem_regular_iff hy).2 hr'
    have h1 : r' ∘ proj =ᶠ[𝓝 y] (r ∘ proj) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
        hr _ (he.proj_mem_source hz)]
    have h2 := h' y hr'
    rw [InstantonKnot.MetricFrame.derivMatrix_congr h1,
      InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover) (hd _ hey)
        ((he.contMDiffAt hy).mdifferentiableAt (by simp)), Matrix.det_mul] at h2
    exact pos_of_mul_pos_left h2 (h _ hey).le

end FurtherProofs.Orbifold
