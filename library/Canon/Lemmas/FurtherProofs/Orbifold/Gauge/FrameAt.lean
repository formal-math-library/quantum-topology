/-
Maps of orbifolds which carry frames to frames near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification

/-!
# Frames which agree near a point

A map of orbifolds is often given on a large set, and it carries frames to frames only near some
points.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.AgreesAt T' T f x`: the frames agree along `f` near `x`.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.of_forall`: frames which agree near each
  point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n}

/-- Near `x` the map `f` is an open embedding which carries the frames of `T'` to those of `T`. -/
def AgreesAt (T' : MetricFrame I' X' n) (T : MetricFrame I X n) (f : X' → X) (x : X') : Prop :=
  ∃ j : OpenPartialHomeomorph X' X, x ∈ j.source ∧ j =ᶠ[𝓝 x] f ∧ T'.IsIdentification T j

theorem IsIdentification.agreesAt {j : OpenPartialHomeomorph X' X} (h : T'.IsIdentification T j)
    {x : X'} (hx : x ∈ j.source) : T'.AgreesAt T j x := ⟨j, hx, .rfl, h⟩

/-- **Frames which agree near each point.** -/
theorem IsIdentification.of_forall {g : OpenPartialHomeomorph X' X}
    (h : ∀ x ∈ g.source, T'.AgreesAt T g x) : T'.IsIdentification T g := fun x hx => by
  obtain ⟨j, hxj, hg, hj⟩ := h x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((g.open_source.eventually_mem hx).and hg)
  obtain ⟨e, he⟩ := hj.restrOpen hUo x ⟨hxj, hxU⟩
  exact ⟨e, he.toIsLift.congr fun y hy =>
    ⟨(hU _ (he.proj_mem_source hy).2).1, (hU _ (he.proj_mem_source hy).2).2.symm⟩, he.mfderiv_frame⟩

namespace AgreesAt

variable {f g : X' → X} {x : X'}

theorem congr (h : T'.AgreesAt T f x) (hg : g =ᶠ[𝓝 x] f) : T'.AgreesAt T g x :=
  h.imp fun _ h1 => ⟨h1.1, h1.2.1.trans hg.symm, h1.2.2⟩

theorem continuousAt (h : T'.AgreesAt T f x) : ContinuousAt f x := by
  obtain ⟨j, hx, h1, -⟩ := h
  exact (j.continuousAt hx).congr h1

theorem comp {a : X'' → X'} {w : X''} (h : T'.AgreesAt T f (a w)) (ha : T''.AgreesAt T' a w) :
    T''.AgreesAt T (f ∘ a) w := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨i, hi, h3, h4⟩ := id ha
  have h5 : i w = a w := h3.eq_of_nhds
  refine ⟨i.trans j, ⟨hi, (h5 ▸ hj : i w ∈ j.source)⟩, ?_, h4.trans h2⟩
  filter_upwards [h3, ha.continuousAt.eventually h1] with z hz hz'
  exact (congrArg j hz).trans hz'

/-- The inverse of a homeomorphism. -/
theorem symm {q : X' ≃ₜ X} (h : T'.AgreesAt T q x) : T.AgreesAt T' q.symm (q x) := by
  obtain ⟨j, hj, h1, h2⟩ := h
  have h3 : j x = q x := h1.eq_of_nhds
  refine ⟨j.symm, h3 ▸ j.map_source hj, ?_, h2.symm⟩
  have h4 : Tendsto j.symm (𝓝 (q x)) (𝓝 x) := by
    have h5 := j.symm.continuousAt (j.map_source hj)
    rwa [ContinuousAt, j.left_inv hj, h3] at h5
  filter_upwards [h4.eventually h1, j.open_target.mem_nhds (h3 ▸ j.map_source hj)] with y hy hy'
  rw [j.right_inv hy'] at hy
  exact (q.symm_apply_eq.2 hy).symm

/-- The frames agree near the point. -/
theorem eventually (h : T'.AgreesAt T f x) : ∀ᶠ y in 𝓝 x, T'.AgreesAt T f y := by
  obtain ⟨j, hx, h1, h2⟩ := h
  filter_upwards [j.open_source.mem_nhds hx, h1.eventuallyEq_nhds] with y hy hy'
    using ⟨j, hy, hy', h2⟩

/-- The time is not changed. -/
theorem prodMap (h : T'.AgreesAt T f x) (t : ℝ) :
    T'.cylinder.AgreesAt T.cylinder (Prod.map id f) (t, x) := by
  obtain ⟨j, hx, h1, h2⟩ := h
  refine ⟨(OpenPartialHomeomorph.refl ℝ).prod j, ⟨mem_univ t, hx⟩, ?_, h2.cylinder⟩
  filter_upwards [(continuous_snd.tendsto (t, x)).eventually h1] with p hp using Prod.ext rfl hp

end AgreesAt

end FurtherProofs.Orbifold.MetricFrame
