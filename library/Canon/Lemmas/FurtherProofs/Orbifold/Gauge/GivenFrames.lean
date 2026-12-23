/-
Orbifolds over a manifold whose frames are given by matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver

/-!
# Orbifolds over manifolds with given frames

The frames of an orbifold are chosen at each point, without continuity.  Over a dense part of a
manifold they may be given by matrices in a frame of the manifold.  If isometric orbifolds have the
same matrices, then the isometry carries frames to frames after a change of the frames over the
other points.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsGivenOver`

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsGivenOver.of_isIdentification`
* `FurtherProofs.Orbifold.MetricFrame.IsGivenOver.exists_regauge`
-/

open scoped Manifold ContDiff Matrix MeasureTheory Topology
open Set

noncomputable section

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
  [IsManifold J ∞ M] {n : ℕ}

/-- At the regular points in `O` the frames of the orbifold go to the frames of the manifold `M`
with the matrices `R` in the frame `S`. -/
def IsGivenOver (T : MetricFrame I X n) (S : InstantonKnot.MetricFrame J M n)
    (R : M → Matrix (Fin n) (Fin n) ℝ) (r : X → M) (O : Set X) : Prop :=
  ∀ y ∈ (regular : Set (Cover I X)), proj y ∈ O →
    T.cover.derivMatrix S (r ∘ proj) y = R (r (proj y))

variable {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {S : InstantonKnot.MetricFrame J M n}
  {R : M → Matrix (Fin n) (Fin n) ℝ} {r : X → M} {r' : X' → M} {O : Set X} {O' : Set X'}
  {j : OpenPartialHomeomorph X' X}

/-- The given frames at the chosen points over the orbifold. -/
private theorem IsGivenOver.derivMatrix_mul (h : T.IsGivenOver S R r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hjr : ∀ x ∈ j.source, r (j x) = r' x) {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e)
    {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ regular) (hO : j (proj y) ∈ O) :
    T'.cover.derivMatrix S (r' ∘ proj) y =
      T'.cover.derivMatrix T.cover e y * R (r' (proj y)) := by
  have hey : e y ∈ regular := (he.mem_regular_iff hy).2 hy'
  have h1 : r' ∘ proj =ᶠ[𝓝 y] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
      hjr _ (he.proj_mem_source hz)]
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h1,
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover) (hr _ hey)
      ((he.contMDiffAt hy).mdifferentiableAt (by simp)),
    h (e y) hey (by rwa [he.proj_apply hy]), he.proj_apply hy, hjr _ (he.proj_mem_source hy)]

/-- Frames which are identified with given ones. -/
theorem IsGivenOver.of_isIdentification (h : T.IsGivenOver S R r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hj : T'.IsIdentification T j) (hjr : ∀ x ∈ j.source, r (j x) = r' x) :
    T'.IsGivenOver S R r' (j.source ∩ j ⁻¹' O) := fun y hy hO => by
  obtain ⟨e, he⟩ := hj (proj y) hO.1
  set c := lift (I := I') (proj y)
  set m := move (base y)
  have hc : c ∈ e.source := he.lift_mem_source
  have hcr : c ∈ regular := lift_mem_regular_iff.2 hy
  have hm : y ∈ m.target := move_base y ▸ m.map_source (lift_mem_source y)
  have hmy : m.symm y = c := by
    conv_lhs => rw [← move_base y]
    exact m.left_inv (lift_mem_source y)
  have h1 : r' ∘ proj =ᶠ[𝓝 c] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hc] with z hz
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
      hjr _ (he.proj_mem_source hz)]
  have h2 : MDifferentiableAt I' J (r' ∘ proj) c :=
    ((hr _ ((he.mem_regular_iff hc).2 hcr)).comp _ ((he.contMDiffAt hc).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq h1
  have h3 : r' ∘ proj =ᶠ[𝓝 y] (r' ∘ proj) ∘ m.symm := by
    filter_upwards [m.open_target.mem_nhds hm] with z hz
    exact congrArg r' ((congrArg proj (m.right_inv hz)).symm.trans
      (proj_move (base y) (m.map_target hz)))
  have h4 : MDifferentiableAt I' J (r' ∘ proj) y := (MDifferentiableAt.comp y (hmy.symm ▸ h2)
    (((contMDiffOn_move_symm (base y)).contMDiffAt (m.open_target.mem_nhds hm)).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq h3
  have h5 := T'.derivMatrix_move S (isMatched_base y) ((move_base y).symm ▸ h4)
  rw [move_base] at h5
  have h6 := h.derivMatrix_mul (T' := T') hr hjr he.toIsLift hc hcr (by rw [proj_lift]; exact hO.2)
  have h7 : T'.cover.derivMatrix T.cover e c = 1 :=
    T.cover.eq_of_sum_smul_frame_eq (x := e c) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e c i).symm.trans
        ((he.mfderiv_frame i hc (mem_insert _ _)).trans (by simp [Matrix.one_apply]))
  rw [h7, one_mul, proj_lift] at h6
  exact h5.trans h6

/-- **Isometric orbifolds with the same given frames** have the same frames after a change of the
frames over the other points. -/
theorem IsGivenOver.exists_regauge [I'.Boundaryless] (h : T.IsGivenOver S R r O)
    (h' : T'.IsGivenOver S R r' O')
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hj : T'.IsIsometry T j) (hjr : ∀ x ∈ j.source, r (j x) = r' x)
    (hR : ∀ x ∈ O, IsUnit (R (r x))) :
    ∃ (U : X → Matrix (Fin n) (Fin n) ℝ)
      (hU : ∀ y, U y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun y => U y i l),
      T'.IsIdentification (T.regauge U hU hm) j ∧
        ∀ y, (∀ x ∈ j.source, j x = y → lift x ∈ (regular : Set (Cover I' X')) ∧ x ∈ O' ∧ y ∈ O) →
          U y = 1 := by
  obtain ⟨U, hU, hm, h1, h2⟩ := hj.exists_regauge
  refine ⟨U, hU, hm, h1, fun y hy => ?_⟩
  by_cases hyj : y ∈ j.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hyj, j.right_inv hyj⟩
    obtain ⟨hxr, hxO', hxO⟩ := hy x hx rfl
    obtain ⟨e, he⟩ := h1 x hx
    have hc : lift x ∈ e.source := he.lift_mem_source
    have h3 : T'.cover.derivMatrix T.cover e (lift x) = U (j x) := by
      refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
          ((he.mfderiv_frame i hc (mem_insert _ _)).trans ?_)
      show ∑ l, U (proj (e (lift x))) i l • T.cover.frame l (e (lift x)) = _
      rw [he.proj_apply hc, proj_lift]
    have h4 := h.derivMatrix_mul (T' := T') hr hjr he.toIsLift hc hxr (by rwa [proj_lift])
    rw [h3, h' _ hxr (by rwa [proj_lift]), proj_lift] at h4
    rw [← hjr x hx] at h4
    exact (hR _ hxO).mul_eq_right.1 h4.symm
  · exact h2 y hyj

end FurtherProofs.Orbifold.MetricFrame
