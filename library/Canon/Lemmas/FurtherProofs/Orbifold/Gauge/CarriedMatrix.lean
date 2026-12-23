/-
The matrices of identified frames along maps to a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver

/-!
# Matrices along identifications

A map of an orbifold to a manifold has a matrix in the frames of both, at each regular point.  It
does not change if the orbifold is identified with another one.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_derivMatrix_eq`
-/

open scoped Manifold ContDiff Topology

namespace FurtherProofs.Orbifold.MetricFrame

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
  {j : OpenPartialHomeomorph X' X} {r : X → M} {r' : X' → M} {y : Cover I' X'}

/-- **Identified frames** have the same matrices along maps to a manifold. -/
theorem IsIdentification.exists_derivMatrix_eq (hj : T'.IsIdentification T j)
    (S : InstantonKnot.MetricFrame J M n)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hjr : ∀ x ∈ j.source, r (j x) = r' x) (hy : y ∈ regular) (hyj : proj y ∈ j.source) :
    ∃ z ∈ (regular : Set (Cover I X)), proj z = j (proj y) ∧
      T'.cover.derivMatrix S (r' ∘ proj) y = T.cover.derivMatrix S (r ∘ proj) z := by
  obtain ⟨e, he⟩ := hj (proj y) hyj
  set c := lift (I := I') (proj y)
  set m := move (base y)
  have hc : c ∈ e.source := he.lift_mem_source
  have hec : e c ∈ regular := (he.mem_regular_iff hc).2 (lift_mem_regular_iff.2 hy)
  have hed := (he.contMDiffAt hc).mdifferentiableAt (by simp)
  have h1 : r' ∘ proj =ᶠ[𝓝 c] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hc] with z hz
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
      hjr _ (he.proj_mem_source hz)]
  -- the points of the cover over one point have the same frames
  have hm : y ∈ m.target := move_base y ▸ m.map_source (lift_mem_source y)
  have hmy : m.symm y = c := by
    conv_lhs => rw [← move_base y]
    exact m.left_inv (lift_mem_source y)
  have h2 : r' ∘ proj =ᶠ[𝓝 y] (r' ∘ proj) ∘ m.symm := by
    filter_upwards [m.open_target.mem_nhds hm] with z hz
    exact congrArg r' ((congrArg proj (m.right_inv hz)).symm.trans
      (proj_move (base y) (m.map_target hz)))
  have h3 : MDifferentiableAt I' J (r' ∘ proj) y := (MDifferentiableAt.comp y
    (hmy.symm ▸ ((hr _ hec).comp _ hed).congr_of_eventuallyEq h1)
    (((contMDiffOn_move_symm (base y)).contMDiffAt (m.open_target.mem_nhds hm)).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq h2
  have h4 := T'.derivMatrix_move S (isMatched_base y) ((move_base y).symm ▸ h3)
  rw [move_base] at h4
  refine ⟨e c, hec, (he.proj_apply hc).trans (congrArg j (proj_lift _)), h4.trans ?_⟩
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h1,
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover) (hr _ hec) hed,
    he.derivMatrix_eq_one, one_mul]

end FurtherProofs.Orbifold.MetricFrame
