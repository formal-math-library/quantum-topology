/-
Linear maps between the fibres of two bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Lift

/-!
# Linear maps between the fibres

Let `j` be a partial homeomorphism of orbifolds, and let `P x` be linear maps from the fibre of one
bundle over `j x` to that of another bundle over `x`.  If near each point they are given by a smooth
field of linear maps on the manifolds, at the regular points and at the chosen point over the given
one, then smooth sections are carried to smooth sections, and the sections are those which the field
on the manifolds gives.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsFibreLift`: the field over a lift of `j`.
* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap`: smooth fields of linear maps.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.eventuallyEq`: the sections on the manifold.
* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.isSmoothAt`: smooth sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- A section which is continuous near a point is given there by a differentiable section on the
manifold if it is so at the regular points. -/
theorem eventuallyEq_of_isContinuousAt [FiniteDimensional ℝ V] [I.Boundaryless]
    {F : MetricBundle T V} {s : X → V} {g : Cover I X → V} {x : X}
    (hs : ∀ᶠ y in 𝓝 x, F.IsContinuousAt s y)
    (hg : ContMDiffAt I 𝓘(ℝ, V) 1 (F.cover.read (T.cover.index (lift x)) g) (lift x))
    (h : s ∘ proj =ᶠ[𝓝[regular] lift x] g) : s ∘ proj =ᶠ[𝓝 (lift x)] g := by
  have h1 : F.cover.read (T.cover.index (lift x)) (s ∘ proj) =ᶠ[𝓝[regular] lift x]
      F.cover.read (T.cover.index (lift x)) g :=
    h.mono fun y hy => congrArg (F.cover.turn (T.cover.index (lift x)) y) hy
  have h2 := contMDiffAt_read_of_regular (T.cover.mem_source_index (lift x))
    (by rwa [proj_lift]) hg h1
  exact (eventuallyEq_of_contMDiffAt h2 hg h1).mono fun y hy =>
    (F.cover.turn (T.cover.index (lift x)) y).injective hy

/-- **A section is smooth near a point** if near each chosen point it is given by a smooth section
on the manifold, at the regular points and at the chosen one. -/
theorem eventuallyEq_of_exists [FiniteDimensional ℝ V] [I.Boundaryless] {F : MetricBundle T V}
    {s : X → V} {g : Cover I X → V} {x : X} (h : ∀ᶠ y in 𝓝 x, ∃ g,
      F.cover.IsSmoothAt g (lift y) ∧ s ∘ proj =ᶠ[𝓝[insert (lift y) regular] lift y] g)
    (hg : F.cover.IsSmoothAt g (lift x)) (hs : s ∘ proj =ᶠ[𝓝[regular] lift x] g) :
    s ∘ proj =ᶠ[𝓝 (lift x)] g := by
  refine eventuallyEq_of_isContinuousAt (F := F) ?_ (ContMDiffAt.of_le hg (by simp)) hs
  filter_upwards [h] with y hy
  obtain ⟨g, hg, hy⟩ := hy
  have h1 : F.cover.read (T.cover.index (lift y)) (s ∘ proj)
      =ᶠ[𝓝[insert (lift y) regular] lift y] F.cover.read (T.cover.index (lift y)) g :=
    hy.mono fun z hz => congrArg (F.cover.turn (T.cover.index (lift y)) z) hz
  exact (ContMDiffAt.continuousAt hg).continuousWithinAt.congr_of_eventuallyEq
    (h1.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
    (h1.eq_of_nhdsWithin (mem_insert _ _))

/-- The linear maps `Q` between the fibres over the manifolds are smooth near the chosen point over
`x`, along the lift `e` of `j`.  At the regular points and at the chosen point they are given by
`P`. -/
structure IsFibreLift (F' : MetricBundle T' V') (F : MetricBundle T V)
    (j : OpenPartialHomeomorph X' X) (P : X' → V →L[ℝ] V') (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) (Q : Cover I' X' → V →L[ℝ] V') : Prop
    extends OrbifoldSpace.IsLift j x e where
  exists_read : ∃ L : Cover I' X' → V →L[ℝ] V', ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V') ∞ L (lift x) ∧
    ∀ᶠ y in 𝓝 (lift x), ∀ v, F'.cover.turn (T'.cover.index (lift x)) y (Q y v) =
      L y (F.cover.turn (T.cover.index (lift (j x))) (e y) v)
  apply_eq {y : Cover I' X'} : y ∈ e.source → y ∈ insert (lift x) regular → Q y = P (proj y)

/-- The linear maps `P x` from the fibre of `F` over `j x` to that of `F'` over `x` are smooth. -/
def IsFibreMap (F' : MetricBundle T' V') (F : MetricBundle T V) (j : OpenPartialHomeomorph X' X)
    (P : X' → V →L[ℝ] V') : Prop :=
  ∀ x ∈ j.source, ∃ e Q, F'.IsFibreLift F j P x e Q

variable {F' : MetricBundle T' V'} {F : MetricBundle T V} {j : OpenPartialHomeomorph X' X}
  {P : X' → V →L[ℝ] V'} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
  {Q : Cover I' X' → V →L[ℝ] V'} {s : X → V}

/-- The values at the points where the fibres are matched. -/
theorem IsFibreLift.eventually_apply (h : F'.IsFibreLift F j P x e Q) (s : X → V) :
    ∀ᶠ y in 𝓝[insert (lift x) regular] lift x,
      P (proj y) (s (j (proj y))) = Q y (s (proj (e y))) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h.lift_mem_source)] with y hy hye
  rw [h.apply_eq hye hy, h.proj_apply hye]

/-- Continuous sections are carried to continuous sections. -/
theorem IsFibreLift.isContinuousAt (h : F'.IsFibreLift F j P x e Q)
    (hs : F.IsContinuousAt s (j x)) : F'.IsContinuousAt (fun y => P y (s (j y))) x := by
  obtain ⟨L, hL, hL'⟩ := h.exists_read
  have h1 : Tendsto e (𝓝[regular] lift x) (𝓝[regular] (lift (j x))) :=
    h.apply_lift ▸ (h.map_nhdsWithin h.lift_mem_source).le
  have h2 : ContinuousWithinAt (F.cover.read (T.cover.index (lift (j x))) (s ∘ proj) ∘ e) regular
      (lift x) := by
    rw [ContinuousWithinAt, Function.comp_apply, h.apply_lift]
    exact hs.tendsto.comp h1
  have h3 : F'.cover.read (T'.cover.index (lift x)) ((fun y => P y (s (j y))) ∘ proj)
      =ᶠ[𝓝[insert (lift x) regular] lift x]
        fun y => L y (F.cover.read (T.cover.index (lift (j x))) (s ∘ proj) (e y)) := by
    filter_upwards [h.eventually_apply s, mem_nhdsWithin_of_mem_nhds hL'] with y hy hyL
    exact (congrArg (F'.cover.turn (T'.cover.index (lift x)) y) hy).trans (hyL _)
  exact (hL.continuousAt.continuousWithinAt.clm_apply h2).congr_of_eventuallyEq
    (h3.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
    (h3.eq_of_nhdsWithin (mem_insert _ _))

/-- The section on the manifold. -/
private theorem IsFibreLift.contMDiffAt_read (h : F'.IsFibreLift F j P x e Q) {a : WithTop ℕ∞}
    (ha : a ≤ ∞) (hs : ContMDiffAt I 𝓘(ℝ, V) a
      (F.cover.read (T.cover.index (lift (j x))) (s ∘ proj)) (lift (j x))) :
    ContMDiffAt I' 𝓘(ℝ, V') a (F'.cover.read (T'.cover.index (lift x))
      fun y => Q y (s (proj (e y)))) (lift x) := by
  obtain ⟨L, hL, hL'⟩ := h.exists_read
  exact ((hL.of_le ha).clm_apply (hs.comp_of_eq ((h.contMDiffAt h.lift_mem_source).of_le ha)
    h.apply_lift)).congr_of_eventuallyEq (hL'.mono fun y hy => hy _)

variable [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V] [I.Boundaryless] [I'.Boundaryless]

namespace IsFibreMap

variable (h : F'.IsFibreMap F j P)
include h

/-- **The sections are those on the manifold.** -/
theorem eventuallyEq (he : F'.IsFibreLift F j P x e Q) (hs : F.IsDiffAt s (j x)) :
    (fun y => P y (s (j y))) ∘ proj =ᶠ[𝓝 (lift x)] fun y => Q y (s (proj (e y))) := by
  refine eventuallyEq_of_isContinuousAt ?_ (he.contMDiffAt_read (by simp) hs)
    ((he.eventually_apply s).filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
  filter_upwards [(j.continuousAt he.mem_source).eventually hs.eventually,
    j.open_source.mem_nhds he.mem_source] with y hy hyj
  obtain ⟨e₁, Q₁, h₁⟩ := h y hyj
  exact h₁.isContinuousAt hy.isContinuousAt

/-- Differentiable sections are carried to differentiable sections. -/
theorem isDiffAt (hx : x ∈ j.source) (hs : F.IsDiffAt s (j x)) :
    F'.IsDiffAt (fun y => P y (s (j y))) x := by
  obtain ⟨e, Q, he⟩ := h x hx
  exact ContMDiffAt.congr_of_eventuallyEq (he.contMDiffAt_read (by simp) hs)
    ((h.eventuallyEq he hs).mono fun y hy =>
      congrArg (F'.cover.turn (T'.cover.index (lift x)) y) hy)

/-- **Smooth sections are carried to smooth sections.** -/
theorem isSmoothAt (hx : x ∈ j.source) (hs : F.IsSmoothAt s (j x)) :
    F'.IsSmoothAt (fun y => P y (s (j y))) x := by
  obtain ⟨e, Q, he⟩ := h x hx
  exact ContMDiffAt.congr_of_eventuallyEq (he.contMDiffAt_read le_rfl hs)
    ((h.eventuallyEq he hs.isDiffAt).mono fun y hy =>
      congrArg (F'.cover.turn (T'.cover.index (lift x)) y) hy)

end IsFibreMap

end FurtherProofs.Orbifold.MetricBundle
