/-
Charts of a bifold as charts of the manifold over it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.MoveClass
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Chosen

/-!
# Charts of the manifold over a bifold

A change of charts of a bifold is a local diffeomorphism.  So each chart of the bifold is near each
of its points a chart of the manifold over it, in several ways, which differ by local
diffeomorphisms over the identity of the bifold.

## Main definition

* `FurtherProofs.Orbifold.Official.IsChartOver i e`: the local diffeomorphism `e` to the manifold
  over the bifold is the chart `i`.

## Main results

* `FurtherProofs.Orbifold.Official.exists_localInverse`: changes of charts are invertible.
* `FurtherProofs.Orbifold.Official.IsChartOver.exists_isMove`: changes of such charts.
* `FurtherProofs.Orbifold.Official.exists_isChartOver`: the chart along a change of charts.
* `FurtherProofs.Orbifold.Official.exists_chosenChart`: the chart around the chosen point.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A change of charts is a local diffeomorphism. -/
theorem exists_localInverse {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    ∃ e : OpenPartialHomeomorph (Coord n) (Coord n), r ∈ e.source ∧ e.source ⊆ U ∧
      e.target ⊆ A.domain j ∧ (e : Coord n → Coord n) = ψ ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc {x : Coord n} (hx : x ∈ U) : ContDiffAt ℝ ∞ ψ x := h.2.2.2.1.contDiffAt (h.1.mem_nhds hx)
  have hd {x : Coord n} (hx : x ∈ U) : ∃ L : Coord n ≃L[ℝ] Coord n,
      HasFDerivAt ψ (L : Coord n →L[ℝ] Coord n) x :=
    ⟨(fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero (det_fderiv_lift_ne_zero h hx),
      ((hc hx).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L, hL⟩ := hd hr
  let θ := ((hc hr).toOpenPartialHomeomorph ψ hL (by simp)).restrOpen U h.1
  refine ⟨θ, ⟨(hc hr).mem_toOpenPartialHomeomorph_source hL (by simp), hr⟩, inter_subset_right, ?_,
    rfl, fun v hv => ?_⟩
  · intro v hv
    have := h.2.2.1 (θ.map_target hv).2
    have h2 := θ.right_inv hv
    exact h2 ▸ this
  · have h1 := (θ.map_target hv).2
    exact (θ.contDiffAt_symm hv (hd h1).choose_spec (hc h1)).contDiffWithinAt

/-- Composites of changes of charts. -/
theorem isLift_comp {i j l : A.Index} {U V : Set (Coord n)} {ψ φ : Coord n → Coord n}
    (h : A.IsLift i j U ψ) (h' : A.IsLift j l V φ) : A.IsLift i l (U ∩ ψ ⁻¹' V) (φ ∘ ψ) :=
  ⟨h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 h'.1, inter_subset_left.trans h.2.1,
    fun _ hr => h'.2.2.1 hr.2, h'.2.2.2.1.comp (h.2.2.2.1.mono inter_subset_left) fun _ hr => hr.2,
    fun r hr => (h'.2.2.2.2 _ hr.2).trans (h.2.2.2.2 r hr.1)⟩

variable [LindelofSpace M] [T2Space M]

/-- The local diffeomorphism `e` to the manifold over the bifold is the chart `i`. -/
structure IsChartOver (i : A.Index) (e : OpenPartialHomeomorph (Coord n) (Over A)) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ e.symm e.target
  proj_apply {x : Coord n} : x ∈ e.source → (proj (e x) : Bifold A) = A.chart i x

/-- **Two such charts differ by a local diffeomorphism over the identity.** -/
theorem IsChartOver.exists_isMove {i : A.Index} {e e' : OpenPartialHomeomorph (Coord n) (Over A)}
    (h : IsChartOver i e) (h' : IsChartOver i e') :
    ∃ φ, IsMove 𝓘(ℝ, Coord n) (proj : Over A → Bifold A) φ ∧
      ∀ {x}, x ∈ e.source → x ∈ e'.source → e x ∈ φ.source ∧ φ (e x) = e' x := by
  refine ⟨e.symm.trans e', ⟨h'.contMDiffOn.comp' h.contMDiffOn_symm,
    h.contMDiffOn.comp' h'.contMDiffOn_symm, fun {y} hy => ?_⟩, fun {x} hx hx' => ?_⟩
  · have h1 := h.proj_apply (e.map_target hy.1)
    rw [e.right_inv hy.1] at h1
    exact (h'.proj_apply hy.2).trans h1.symm
  · have h1 : e.symm (e x) = x := e.left_inv hx
    exact ⟨⟨e.map_source hx, show e.symm (e x) ∈ e'.source by rwa [h1]⟩, congrArg e' h1⟩

/-- A chart of the manifold over the bifold carries free points to regular ones. -/
theorem IsChartOver.mem_regular {i : A.Index} {e : OpenPartialHomeomorph (Coord n) (Over A)}
    (h : IsChartOver i e) {x : Coord n} (hx : x ∈ e.source) (hd : x ∈ A.domain i)
    (hf : IsFree (A.axes i) x) : e x ∈ (regular : Set (Over A)) := by
  rw [mem_regular_iff]
  by_contra h1
  rw [← A.chart_mem_iff _ _ (Over.coord_mem _), chart_coord, h.proj_apply hx,
    A.chart_mem_iff _ _ hd] at h1
  exact h1 hf

/-- **The chart of the manifold over the bifold** along a change of charts. -/
theorem exists_isChartOver {i : A.Index} {j : charts A} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (h : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    ∃ e, IsChartOver i e ∧ r ∈ e.source ∧ e.source ⊆ U ∧ ∀ x, e x = Over.mk j (ψ x) := by
  obtain ⟨θ, hrθ, hθU, hθd, hθ, hθ'⟩ := exists_localInverse h hr
  let δ := (Over.diffeomorph A j).toOpenPartialHomeomorph
  have he (x : Coord n) : (θ.trans δ) x = Over.mk j (ψ x) := by
    show Over.mk j (θ x) = _
    rw [hθ]
  have hs : (θ.trans δ).source ⊆ U := inter_subset_left.trans hθU
  refine ⟨θ.trans δ, ⟨?_, hθ'.contMDiffOn.comp Over.contMDiff_coord.contMDiffOn fun y hy => hy.2,
    fun hx => ?_⟩, ⟨hrθ, hθd (θ.map_source hrθ)⟩, hs, he⟩
  · exact ((Over.contMDiffOn_mk j).comp (h.2.2.2.1.mono hs).contMDiffOn
      fun x hx => h.2.2.1 (hs hx)).congr fun x _ => he x
  · rw [he, proj_mk_of_isLift h (hs hx)]

/-- **Each chart of the bifold** is near each of its points a chart of the manifold over the bifold
around the chosen point. -/
theorem exists_chosenChart {i : A.Index} {r : Coord n} (hr : r ∈ A.domain i) :
    ∃ e, IsChartOver i e ∧ r ∈ e.source ∧ e r = chosen i r ∧
      A.IsLift i (chosen i r).index e.source (toChosen i r) ∧
        ∀ x, e x = Over.mk (chosen i r).index (toChosen i r x) := by
  obtain ⟨h1, hrU, h3, -⟩ := (exists_toChosen hr).choose_spec.choose_spec
  rw [← show toChosen i r = _ from dif_pos hr] at h1 h3
  obtain ⟨e, he, hre, heU, hea⟩ := exists_isChartOver h1 hrU
  refine ⟨e, he, hre, ?_, ⟨e.open_source, heU.trans h1.2.1, fun x hx => h1.2.2.1 (heU hx),
    h1.2.2.2.1.mono heU, fun x hx => h1.2.2.2.2 x (heU hx)⟩, hea⟩
  rw [hea, h3, Over.mk_coord]

end FurtherProofs.Orbifold.Official
