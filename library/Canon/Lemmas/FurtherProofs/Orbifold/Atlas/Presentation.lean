/-
Orbifolds from manifolds with local diffeomorphisms over the identity.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.MoveClass
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Section

/-!
# Orbifolds from manifolds over a space

Let `p : N → X` be a continuous open map of a manifold onto a space, such that local diffeomorphisms
of `N` over the identity match any two points over the same point, and finitely many of them suffice
near each point.  Then `X` is an orbifold.  Its regular points are those near which `p` is
injective.

## Main definitions

* `FurtherProofs.Orbifold.IsPresentation`: the hypotheses.
* `FurtherProofs.Orbifold.IsPresentation.orbifoldSpace`: the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Function Module MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N] {X : Type*}
  {p : N → X}

/-- Moves from one point to another one and from there to a third one. -/
theorem _root_.Exists.isMove_trans {y z w : N}
    (h : ∃ φ, IsMove I p φ ∧ y ∈ φ.source ∧ φ y = z)
    (h' : ∃ φ, IsMove I p φ ∧ z ∈ φ.source ∧ φ z = w) :
    ∃ φ, IsMove I p φ ∧ y ∈ φ.source ∧ φ y = w := by
  obtain ⟨φ, hφ, hy, rfl⟩ := h
  obtain ⟨ψ, hψ, hz, rfl⟩ := h'
  exact ⟨φ.trans ψ, hφ.trans hψ, ⟨hy, hz⟩, rfl⟩

/-- The map `p` is injective near `y`. -/
def IsRegularPoint (p : N → X) (y : N) : Prop := ∃ V ∈ 𝓝 y, InjOn p V

omit [ChartedSpace H N] in
theorem isOpen_isRegularPoint : IsOpen {y | IsRegularPoint p y} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨V, hV, hi⟩ =>
    (eventually_mem_nhds_iff.2 hV).mono fun _ hz => ⟨V, hz, hi⟩

theorem IsMove.isRegularPoint {φ : OpenPartialHomeomorph N N} (h : IsMove I p φ) {y : N}
    (hy : y ∈ φ.source) (hφ : IsRegularPoint p (φ y)) : IsRegularPoint p y := by
  obtain ⟨V, hV, hi⟩ := hφ
  refine ⟨φ.source ∩ φ ⁻¹' V, Filter.inter_mem (φ.open_source.mem_nhds hy)
    ((φ.continuousAt hy).preimage_mem_nhds hV), fun a ha b hb e => φ.injOn ha.1 hb.1
      (hi ha.2 hb.2 ?_)⟩
  rw [h.proj_apply ha.1, h.proj_apply hb.1, e]

theorem IsMove.isRegularPoint_iff {φ : OpenPartialHomeomorph N N} (h : IsMove I p φ) {y : N}
    (hy : y ∈ φ.source) : IsRegularPoint p (φ y) ↔ IsRegularPoint p y := by
  refine ⟨h.isRegularPoint hy, fun h1 => h.symm.isRegularPoint (φ.map_source hy) ?_⟩
  rwa [φ.left_inv hy]

/-- The moves `s` map the open set `W` to itself and give all of its points over the same point. -/
structure IsLocalGroup (I : ModelWithCorners ℝ E H) (p : N → X) (W : Set N)
    (s : Finset (OpenPartialHomeomorph N N)) : Prop where
  isOpen : IsOpen W
  isMove {φ : OpenPartialHomeomorph N N} : φ ∈ s → IsMove I p φ
  subset_source {φ : OpenPartialHomeomorph N N} : φ ∈ s → W ⊆ φ.source
  mapsTo {φ : OpenPartialHomeomorph N N} : φ ∈ s → MapsTo φ W W
  surjOn {u : N} : u ∈ W → SurjOn (fun φ : OpenPartialHomeomorph N N => φ u) s (W ∩ p ⁻¹' {p u})
  injOn {u : N} : u ∈ W → IsRegularPoint p u →
    InjOn (fun φ : OpenPartialHomeomorph N N => φ u) s

variable [TopologicalSpace X]

/-- The map `p` of a manifold presents the space `X` as an orbifold. -/
structure IsPresentation [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (p : N → X) :
    Prop where
  continuous : Continuous p
  isOpenMap : IsOpenMap p
  surjective : Surjective p
  exists_isMove {y z : N} : p y = p z → ∃ φ, IsMove I p φ ∧ y ∈ φ.source ∧ φ y = z
  exists_isLocalGroup (y : N) : ∃ W s, y ∈ W ∧ IsLocalGroup I p W s
  null_singular [MeasurableSpace E] [BorelSpace E] (c : N) : (finBasis ℝ E).addHaar
    {z ∈ (extChartAt I c).target | ¬ IsRegularPoint p ((extChartAt I c).symm z)} = 0

namespace IsPresentation

variable [FiniteDimensional ℝ E] (h : IsPresentation I p)
include h

theorem isMoveClass : IsMoveClass I p {φ | IsMove I p φ} {y | IsRegularPoint p y} where
  continuous := h.continuous
  isOpenMap := h.isOpenMap
  refl_mem := isMove_refl
  trans_mem := IsMove.trans
  isMove := id
  isOpen_regular := isOpen_isRegularPoint
  mem_regular_iff h := IsMove.isRegularPoint_iff h
  exists_move := h.exists_isMove
  exists_orbit y := by
    obtain ⟨W, s, hy, hs⟩ := h.exists_isLocalGroup y
    exact ⟨W, hs.isOpen, hy, s, fun φ hφ => ⟨hs.isMove hφ, hs.subset_source hφ, hs.mapsTo hφ⟩,
      fun u => hs.surjOn, fun u hu => hs.injOn hu.1 hu.2⟩
  null_compl_regular := h.null_singular

variable [T2Space N] [SigmaCompactSpace N] [T2Space X]

private theorem exists_lift : ∃ l : X → N, (∀ x, p (l x) = x) ∧ Measurable[borel X, borel N] l := by
  borelize X
  borelize N
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have := Manifold.locallyCompact_of_finiteDimensional I (M := N)
  obtain ⟨l, hl, hpl⟩ := exists_section_of_locally_finite h.continuous h.surjective fun y => by
    obtain ⟨W, s, hy, hs⟩ := h.exists_isLocalGroup y
    refine ⟨W, hs.isOpen.mem_nhds hy, (fun φ : OpenPartialHomeomorph N N => (φ : N → N)) '' s,
      s.finite_toSet.image _, ?_, fun u hu v hv e => ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact φ.continuousOn.mono (hs.subset_source hφ)
    · obtain ⟨φ, hφ, e'⟩ := hs.surjOn hu ⟨hv, e.symm⟩
      exact ⟨φ, ⟨φ, hφ, rfl⟩, e'⟩
  exact ⟨l, hpl, hl⟩

/-- **The orbifold** which is presented by a map. -/
@[implicit_reducible]
def orbifoldSpace [MeasurableSpace N] [BorelSpace N] [IsManifold I ∞ N] : OrbifoldSpace I X :=
  h.isMoveClass.orbifoldSpace h.exists_lift.choose_spec.1 h.exists_lift.choose_spec.2

end IsPresentation

end FurtherProofs.Orbifold
