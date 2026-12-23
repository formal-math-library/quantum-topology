/-
Maps of orbifolds along which bundles agree near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree

/-!
# Bundles which agree near a point

A map of orbifolds is often given by different formulas on different parts.  It is an open embedding
which keeps bundles if it is injective and has this property near each point.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.AgreesAt F' F f x`: the bundles agree along `f` near `x`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.AgreesAlong.of_forall`: bundles which agree near each
  point.
* `FurtherProofs.Orbifold.MetricBundle.AgreesAt.comp`,
  `FurtherProofs.Orbifold.MetricBundle.AgreesAt.of_comp_eq`: composites.
* `FurtherProofs.Orbifold.MetricBundle.exists_agreesAlong_of_agreesAt`: injective maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

/-- Near `x` the map `f` is an open embedding along which the bundles agree. -/
def AgreesAt (F' : MetricBundle T' V) (F : MetricBundle T V) (f : X' → X) (x : X') : Prop :=
  ∃ j : OpenPartialHomeomorph X' X, x ∈ j.source ∧ j =ᶠ[𝓝 x] f ∧ F'.AgreesAlong F j

theorem AgreesAlong.of_forall {j : OpenPartialHomeomorph X' X}
    (h : ∀ x ∈ j.source, F'.AgreesAt F j x) : F'.AgreesAlong F j where
  isPositive := .of_forall fun x hx =>
    (h x hx).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.isPositive⟩
  isCovered := .of_forall fun x hx => ⟨_, .rfl,
    (h x hx).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.isCovered⟩⟩

theorem AgreesAlong.agreesAt {j : OpenPartialHomeomorph X' X} (h : F'.AgreesAlong F j) {x : X'}
    (hx : x ∈ j.source) : F'.AgreesAt F j x := ⟨j, hx, .rfl, h⟩

namespace AgreesAt

variable {f g : X' → X} {x : X'}

theorem congr (h : F'.AgreesAt F f x) (hg : g =ᶠ[𝓝 x] f) : F'.AgreesAt F g x :=
  h.imp fun _ h1 => ⟨h1.1, h1.2.1.trans hg.symm, h1.2.2⟩

theorem continuousAt (h : F'.AgreesAt F f x) : ContinuousAt f x := by
  obtain ⟨j, hx, h1, -⟩ := h
  exact (j.continuousAt hx).congr h1

theorem comp {a : X'' → X'} {w : X''} (h : F'.AgreesAt F f (a w)) (ha : F''.AgreesAt F' a w) :
    F''.AgreesAt F (f ∘ a) w := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨i, hi, h3, h4⟩ := id ha
  have h5 : i w = a w := h3.eq_of_nhds
  refine ⟨i.trans j, ⟨hi, (h5 ▸ hj : i w ∈ j.source)⟩, ?_, h4.trans h2⟩
  filter_upwards [h3, ha.continuousAt.eventually h1] with z hz hz'
  exact (congrArg j hz).trans hz'

/-- A map is known near the values of another one. -/
theorem of_comp_eq [FiniteDimensional ℝ V] {a : X'' → X'} {w : X''} {b : X'' → X}
    (ha : F''.AgreesAt F' a w) (hb : F''.AgreesAt F b w) (h : ∀ᶠ z in 𝓝 w, f (a z) = b z) :
    F'.AgreesAt F f (a w) := by
  obtain ⟨i, hi, h1, h2⟩ := ha
  obtain ⟨j, hj, h3, h4⟩ := hb
  have h5 : i w = a w := h1.eq_of_nhds
  rw [← h5]
  have h6 : i.symm (i w) = w := i.left_inv hi
  have h8 : i.symm (i w) ∈ j.source := h6.symm ▸ hj
  refine ⟨i.symm.trans j, ⟨i.map_source hi, h8⟩, ?_, h2.symm.trans h4⟩
  have h7 : Tendsto i.symm (𝓝 (i w)) (𝓝 w) := by
    have h8 := i.symm.continuousAt (i.map_source hi)
    rwa [ContinuousAt, h6] at h8
  filter_upwards [h7.eventually (h.and (h1.and h3)), i.open_target.mem_nhds (i.map_source hi)]
    with y hy hy'
  show j (i.symm y) = f y
  rw [hy.2.2, ← hy.1, ← hy.2.1, i.right_inv hy']

/-- The time is not changed. -/
theorem prodMap (h : F'.AgreesAt F f x) (t : ℝ) :
    F'.cylinder.AgreesAt F.cylinder (Prod.map id f) (t, x) := by
  obtain ⟨j, hx, h1, h2⟩ := h
  refine ⟨(OpenPartialHomeomorph.refl ℝ).prod j, ⟨mem_univ _, hx⟩, ?_,
    h2.prod contDiffOn_id contDiffOn_id fun t _ => ?_⟩
  · filter_upwards [continuous_snd.continuousAt.eventually h1] with p hp using Prod.ext rfl hp
  · show 0 < _root_.deriv id t
    rw [deriv_id]
    exact one_pos

end AgreesAt

omit [FiniteDimensional ℝ E] [OrbifoldSpace I X] [FiniteDimensional ℝ E'] [OrbifoldSpace I' X'] in
/-- **Injective maps** which are open embeddings near each point. -/
theorem exists_openPartialHomeomorph [Nonempty X'] {f : X' → X} {U : Set X'} (hU : IsOpen U)
    (hf : InjOn f U)
    (h : ∀ x ∈ U, ∃ j : OpenPartialHomeomorph X' X, x ∈ j.source ∧ j =ᶠ[𝓝 x] f) :
    ∃ j : OpenPartialHomeomorph X' X, j.source = U ∧ ∀ x, j x = f x := by
  have h1 : IsOpenMap (U.domRestrict f) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨j, hx, h1⟩ := h x x.2
    have h2 : map (U.domRestrict f) (𝓝 x) = map f (𝓝 (x : X')) := by
      rw [← map_nhds_subtype_coe_eq_nhds x.2 (hU.mem_nhds x.2), map_map]
      rfl
    rw [h2, ← map_congr h1, j.map_nhds_eq hx, h1.eq_of_nhds]
    rfl
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hf.toPartialEquiv f U)
    (fun x hx => let ⟨j, hx', h2⟩ := h x hx
      ((j.continuousAt hx').congr h2).continuousWithinAt) h1 hU, rfl, fun _ => rfl⟩

/-- **Injective maps** along which bundles agree near each point. -/
theorem exists_agreesAlong_of_agreesAt [Nonempty X'] {f : X' → X} {U : Set X'} (hU : IsOpen U)
    (hf : InjOn f U) (h : ∀ x ∈ U, F'.AgreesAt F f x) :
    ∃ j : OpenPartialHomeomorph X' X, j.source = U ∧ (∀ x, j x = f x) ∧ F'.AgreesAlong F j := by
  obtain ⟨j, hj, h1⟩ := exists_openPartialHomeomorph hU hf fun x hx =>
    (h x hx).imp fun _ h1 => ⟨h1.1, h1.2.1⟩
  exact ⟨j, hj, h1, .of_forall fun x hx => (h x (hj ▸ hx)).congr (.of_forall h1)⟩

end FurtherProofs.Orbifold.MetricBundle
