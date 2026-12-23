/-
Isomorphisms of bundles over maps of orbifolds near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt

/-!
# Isomorphisms of bundles near a point

Bundles over orbifolds often agree along a map up to isomorphisms of the fibres.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsCoveredAt F' F f U x`: the isomorphisms `U` over `f` are
  smooth near `x`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.AgreesAt.comp_isCoveredAt`: composites.
* `FurtherProofs.Orbifold.MetricBundle.exists_isCovered_of_isCoveredAt`: injective maps.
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

/-- Near `x` the map `f` is an open embedding which keeps the orientation, and the isomorphisms `U`
of the fibres over `f` are smooth. -/
def IsCoveredAt (F' : MetricBundle T' V) (F : MetricBundle T V) (f : X' → X)
    (U : X' → V ≃ₗᵢ[ℝ] V) (x : X') : Prop :=
  ∃ j : OpenPartialHomeomorph X' X, x ∈ j.source ∧ j =ᶠ[𝓝 x] f ∧ T'.IsPositive T j ∧
    F'.IsCovered F j U

theorem AgreesAt.isCoveredAt {f : X' → X} {x : X'} (h : F'.AgreesAt F f x) :
    F'.IsCoveredAt F f (fun _ => .refl ℝ V) x :=
  h.imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.isPositive, h1.2.2.isCovered⟩

section

variable {f g : X' → X} {x : X'} {U : X' → V ≃ₗᵢ[ℝ] V}

theorem IsCoveredAt.congr (h : F'.IsCoveredAt F f U x) (hg : g =ᶠ[𝓝 x] f) :
    F'.IsCoveredAt F g U x :=
  h.imp fun _ h1 => ⟨h1.1, h1.2.1.trans hg.symm, h1.2.2⟩

theorem IsCoveredAt.continuousAt (h : F'.IsCoveredAt F f U x) : ContinuousAt f x := by
  obtain ⟨j, hx, h1, -⟩ := h
  exact (j.continuousAt hx).congr h1

theorem AgreesAt.comp_isCoveredAt {a : X'' → X'} {w : X''} {R : X'' → V ≃ₗᵢ[ℝ] V}
    (h : F'.AgreesAt F f (a w)) (ha : F''.IsCoveredAt F' a R w) :
    F''.IsCoveredAt F (f ∘ a) R w := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨i, hi, h3, h4, h5⟩ := id ha
  have h6 : i w = a w := h3.eq_of_nhds
  refine ⟨i.trans j, ⟨hi, (h6 ▸ hj : i w ∈ j.source)⟩, ?_, h4.trans h2.isPositive, ?_⟩
  · filter_upwards [h3, ha.continuousAt.eventually h1] with z hz hz'
    exact (congrArg j hz).trans hz'
  · simpa only [LinearIsometryEquiv.trans_refl] using h5.trans h2.isCovered

/-- The time is not changed. -/
theorem IsCoveredAt.prodMap (h : F'.IsCoveredAt F f U x) (t : ℝ) :
    F'.cylinder.IsCoveredAt F.cylinder (Prod.map id f) (fun p => U p.2) (t, x) := by
  obtain ⟨j, hx, h1, h2, h3⟩ := h
  refine ⟨(OpenPartialHomeomorph.refl ℝ).prod j, ⟨mem_univ _, hx⟩, ?_,
    h2.prod contDiffOn_id contDiffOn_id fun t _ => ?_, h3.prod contDiffOn_id contDiffOn_id⟩
  · filter_upwards [continuous_snd.continuousAt.eventually h1] with p hp using Prod.ext rfl hp
  · show 0 < _root_.deriv id t
    rw [deriv_id]
    exact one_pos

/-- **Injective maps** with isomorphisms of the fibres which are smooth near each point. -/
theorem exists_isCovered_of_isCoveredAt [Nonempty X'] {S : Set X'} (hS : IsOpen S)
    (hf : InjOn f S) (h : ∀ x ∈ S, F'.IsCoveredAt F f U x) :
    ∃ j : OpenPartialHomeomorph X' X, j.source = S ∧ (∀ x, j x = f x) ∧ T'.IsPositive T j ∧
      F'.IsCovered F j U := by
  obtain ⟨j, hj, h1⟩ := exists_openPartialHomeomorph hS hf fun x hx =>
    (h x hx).imp fun _ h1 => ⟨h1.1, h1.2.1⟩
  have h2 (x) (hx : x ∈ j.source) := (h x (hj ▸ hx)).congr (.of_forall h1)
  exact ⟨j, hj, h1, .of_forall fun x hx => (h2 x hx).imp fun _ h3 => ⟨h3.1, h3.2.1, h3.2.2.1⟩,
    .of_forall fun x hx => ⟨U, .rfl, (h2 x hx).imp fun _ h3 => ⟨h3.1, h3.2.1, h3.2.2.2⟩⟩⟩

end

end FurtherProofs.Orbifold.MetricBundle
