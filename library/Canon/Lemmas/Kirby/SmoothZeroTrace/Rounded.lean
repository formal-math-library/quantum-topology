/-
The 0-trace of a knot with its corner straightened in collar coordinates.
-/
import Canon.Lemmas.Kirby.SmoothZeroTrace.Unique
import Canon.Lemmas.Kirby.SmoothZeroTraceExistence
import Canon.Lemmas.Kirby.ZeroTrace.RoundedSmoothTrace

/-!
# The 0-trace with its corner straightened

Continue the coordinates `(a, b)` of the handle `D² × D²` into the ball by the collar
`(a, b) ↦ (2 - ‖a‖) • T (arg a, b)` of its boundary.  Near the handle the ball with the handle is
then the region where `1 ≤ ‖a‖` or `‖b‖ ≤ 1`, with a corner along the torus `‖a‖ = ‖b‖ = 1`.  The
homeomorphism `Kirby.HandleRounding.roundCorner` of `ℂ × ℂ` straightens the angle there: it moves
only the radii `‖a‖`, `‖b‖`, is a diffeomorphism off the torus and the identity away from it, and
carries the region to a smooth domain.
The 0-trace of a knot is the ball with a handle along a tube of framing zero, with the smooth
structure in which this is a chart.

## Main definitions

* `Kirby.IsRoundedZeroTrace K W o`: the oriented manifold `(W, o)` is this 0-trace of the knot `K`.

## Main results

* `Kirby.isRoundedZeroTrace_iff`: it is the 0-trace of `Kirby.IsSmoothZeroTrace`, whose corner is
  rounded in another way.
* `Kirby.IsZeroTrace.exists_unique_rounded`: it exists, is unique and is in the wider relation
  `Kirby.IsZeroTrace`.
-/

open Metric Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

/-- At the points of a smooth domain the differential within the domain is unique. -/
theorem Manifold.DomainChart.uniqueDiffWithinAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Set V}
    (c : Manifold.DomainChart I A) (hE : finrank ℝ E = finrank ℝ V) {x : V} (hx : x ∈ A)
    (hxs : x ∈ c.source) : UniqueDiffWithinAt ℝ A x := by
  have hz := c.coord_mem x ⟨hx, hxs⟩
  have hu : UniqueDiffWithinAt ℝ (c.domain ∩ range I) (c.coord x) := by
    rw [inter_comm]
    exact (I.uniqueDiffOn _ hz.2).inter (c.isOpen_domain.mem_nhds hz.1)
  have hp : HasFDerivAt c.param (fderiv ℝ c.param (c.coord x)) (c.coord x) :=
    ((c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hz.1)).differentiableAt
      (by simp)).hasFDerivAt
  have hxe := c.param_coord x ⟨hx, hxs⟩
  have hc : HasFDerivAt c.coord (fderiv ℝ c.coord x) (c.param (c.coord x)) := by
    rw [hxe]
    exact ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hxs)).differentiableAt
      (by simp)).hasFDerivAt
  have hid := hu.eq ((hc.comp (c.coord x) hp).hasFDerivWithinAt (s := c.domain ∩ range I))
    ((hasFDerivWithinAt_id _ _).congr c.coord_param (c.coord_param _ hz))
  have hinj : Injective (fderiv ℝ c.param (c.coord x)) := fun v w e => by
    have h1 := congrArg (fun L : E →L[ℝ] E => L v) hid
    have h2 := congrArg (fun L : E →L[ℝ] E => L w) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, e]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ c.param (c.coord x)).toLinearMap) hE).1 hinj
  have h := hp.hasFDerivWithinAt.uniqueDiffWithinAt hu hsurj.denseRange
  rw [hxe] at h
  exact h.mono (image_subset_iff.2 fun z hz => (c.param_mem z hz).1)

namespace Kirby

open HandleRounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The maps `φ`, `g`, `k` exhibit `(W, o)` as the ball with a 2-handle `D² × D²` attached along
the tube `T`, its corner straightened:

* the homeomorphism `φ` of the trace of `T` with `W` is `g` on the ball and `k ∘ roundCorner` on the
  handle; off the corner both are smooth with bijective differential, and in the open ball `g`
  carries the standard orientation to `o`;
* in the collar `(a, b) ↦ (2 - ‖a‖) • T (arg a, b)` of the sphere `g` is `k ∘ roundCorner` too, so
  that `k` is defined on the straightened region near the handle;
* this region is a smooth part of `W`: there `k` is smooth with bijective differential, up to the
  boundary and at the points of the corner.

In the plane of the radii `‖a‖`, `‖b‖` the map `roundCorner` opens the angle `3π/2` of the corner to
a straight one; it keeps the arguments of `a` and `b`. -/
def IsRoundedTraceData {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (k : ℂ × ℂ → W) : Prop :=
  IsZeroTraceData o T φ g (k ∘ roundCorner) ∧
  (∀ q : ℂ × ℂ, 1 ≤ ‖q.1‖ → ‖q.1‖ < 5 / 4 → k (roundCorner q) = g (collarMap T 0 q)) ∧
  ∀ q ∈ region, IsLocalDiffeomorphWithinAt I k region q

/-- The oriented manifold `(W, o)` is the **0-trace** of the knot `K` of the three-sphere, its
corner straightened in collar coordinates: `W` is smooth, and it is the ball `B⁴` with a 2-handle
`D² × D²` attached, as in `Kirby.IsRoundedTraceData`, along a tube `T` of `K` whose parallel
`t ↦ T 0 (t, 1)` has linking number `0` with `K`.

See more: beke-hayden-tour-dimension-four p.24
See more: piccirillo-conway-knot-not p.2 -/
def IsRoundedZeroTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
    ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W) (k : ℂ × ℂ → W),
      IsRoundedTraceData o T φ g k

/-- The manifold glued from the ball and the straightened region is the ball with the handle. -/
theorem isRoundedTraceData_roundedGluing (T : Knot.Tube K)
    {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p) :
    IsRoundedTraceData o T (roundedTraceHomeomorph T) (roundedBall T)
      fun q => (roundedGluing T).inl (0, toRegion q) := by
  refine ⟨⟨fun p => rfl, fun q => rfl, fun p hp => ?_, fun q hq => ?_, ho⟩, fun q h1 h2 => ?_,
    fun q hq => ?_⟩
  · refine isLocalDiffeomorphWithinAt_roundedBall T hp.1 fun h => hp.2 ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rwa [Subsingleton.elim i 0] at hi
  · exact isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩
  · exact (roundedBall_collarMap T 0 ⟨by linarith, h2⟩).symm
  · have hV : finrank ℝ (ℂ × ℂ) = 4 := by rw [finrank_prod, Complex.finrank_real_complex]
    obtain ⟨c, hc⟩ := exists_domainChart ⟨q, hq⟩
    refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart hV
      (isLocalDiffeomorphAt_inl_roundedGluing T 0) (G := toRegion) (F := id)
      (c.uniqueDiffWithinAt (finrank_euclideanSpace_fin.trans hV.symm) hq hc)
      (Eventually.of_forall fun _ => rfl) rfl ?_ (val_toRegion hq) contDiffAt_id ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using val_toRegion hx
    · rw [fderiv_id]
      exact fun v w e => e

section Transport

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- A map that is a local diffeomorphism within a smooth domain is smooth with bijective
differential on the domain as a manifold. -/
theorem IsLocalDiffeomorphWithinAt.comp_val {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Set V} (h : ∀ x : A, ∃ c : Manifold.DomainChart (𝓡∂ 4) A,
      (x : V) ∈ c.source) (hV : finrank ℝ V = 4) {k : V → W} {x : A}
    (hk : IsLocalDiffeomorphWithinAt (𝓡∂ 4) k A x) :
    letI := Manifold.DomainChart.chartedSpace h
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun z : A => k z) x ∧
      Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun z : A => k z) x) := by
  let _ := Manifold.DomainChart.chartedSpace h
  obtain ⟨hs, A', hA, hb⟩ := hk
  have hv := Manifold.DomainChart.contMDiff_val h x
  have hm : MapsTo (Subtype.val : A → V) univ A := fun z _ => z.2
  refine ⟨(hs.comp x hv.contMDiffWithinAt hm).contMDiffAt univ_mem, ?_⟩
  have hd := (hA.comp x (hv.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    hm).hasMFDerivAt univ_mem
  rw [show (fun z : A => k z) = k ∘ Subtype.val from rfl, hd.mfderiv]
  exact hb.comp (Manifold.DomainChart.bijective_mfderiv_val h
    (finrank_euclideanSpace_fin.trans hV.symm) x)

/-- A map is smooth with bijective differential at a point if it is so after a local
diffeomorphism onto a neighbourhood. -/
theorem contMDiffAt_and_bijective_of_comp {A X : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {ι : A → X} {ψ : X → W} {f : A → W} {x : A}
    (hι : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ ι x)
    (hf : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧ Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x))
    (he : ψ ∘ ι = f) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ ψ (ι x) ∧ Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ (ι x)) := by
  subst he
  have hψ := hι.contMDiffAt_comp_iff.1 hf.1
  refine ⟨hψ, ?_⟩
  have h := hf.2
  rw [mfderiv_comp x (hψ.mdifferentiableAt (by simp))
    (hι.contMDiffAt.mdifferentiableAt (by simp))] at h
  exact (Function.Bijective.of_comp_iff _ (hι.bijective_mfderiv (by simp))).1 h

variable [IsManifold (𝓡∂ 4) 1 W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube K}
  {φ : Trace (attachingMap T) ≃ₜ W} {g : EuclideanSpace ℝ (Fin 4) → W} {k : ℂ × ℂ → W}

/-- The identity of the trace is smooth with bijective differential from the glued manifold to any
other one with the corner straightened. -/
theorem IsRoundedTraceData.exists_homeomorph (h : IsRoundedTraceData o T φ g k) :
    ∃ ψ : (roundedGluing T).Space ≃ₜ W,
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ (roundedBall T p) = g p) ∧
      ∀ x, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ ψ x ∧ Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ x) := by
  obtain ⟨⟨hg, hk, hgd, -, -⟩, hc, hkd⟩ := h
  let ψ := (roundedTraceHomeomorph T).symm.trans φ
  have hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ (roundedBall T p) = g p :=
    fun p hp => by
      show φ ((roundedTraceHomeomorph T).symm (roundedTraceHomeomorph T
        (Trace.ball (attachingMap T) ⟨p, hp⟩))) = g p
      rw [Homeomorph.symm_apply_apply]
      exact (hg ⟨p, hp⟩).symm
  have hh : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ψ (roundedHandle T 0 q) = k (roundCorner q) := fun q hq => by
    show φ ((roundedTraceHomeomorph T).symm (roundedTraceHomeomorph T
      (Trace.handle (attachingMap T) 0 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact (hk (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)).symm
  refine ⟨ψ, hb, fun x => ?_⟩
  have hV : finrank ℝ (ℂ × ℂ) = 4 := by rw [finrank_prod, Complex.finrank_real_complex]
  obtain ⟨⟨i, r⟩ | p, rfl⟩ := (roundedGluing T).surjective_proj x
  · obtain rfl := Subsingleton.elim i 0
    refine contMDiffAt_and_bijective_of_comp (ι := fun z => (roundedGluing T).inl (0, z))
      (isLocalDiffeomorphAt_inl_roundedGluing T 0 r)
      ((hkd r r.2).comp_val exists_domainChart hV) (funext fun z => ?_)
    obtain ⟨q, hq⟩ := surjective_roundCorner (z : ℂ × ℂ)
    have hz : roundCorner q ∈ region := hq.symm ▸ z.2
    have he : roundedHandle T 0 q = (roundedGluing T).inl (0, z) :=
      congrArg (fun y : region => (roundedGluing T).inl (0, y))
        (Subtype.ext ((val_toRegion hz).trans hq))
    obtain ⟨h1, h2⟩ := (roundCorner_mem_region_iff q).1 hz
    show ψ ((roundedGluing T).inl (0, z)) = k z
    rw [← he, ← hq]
    by_cases hx : 1 ≤ ‖q.1‖
    · have hs : q ∈ shell := ⟨by linarith, h1⟩
      rw [← roundedBall_collarMap T 0 hs, hb _ (mem_closedBall_zero_iff.2
        (by rw [norm_collarMap T 0 (by linarith)]; linarith)), hc q hx h1]
    · exact hh q ⟨mem_closedBall_zero_iff.2 (le_of_not_ge hx),
        mem_closedBall_zero_iff.2 (h2.resolve_left hx)⟩
  · refine contMDiffAt_and_bijective_of_comp (ι := (roundedGluing T).inr)
      (isLocalDiffeomorphAt_inr_roundedGluing T p)
      (IsLocalDiffeomorphWithinAt.comp_val (k := g) (exists_domainChart_ballRegion T)
        finrank_euclideanSpace_fin ?_) (funext fun z => ?_)
    · have ht : (p : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' T.boundaryTorus 0 := ?_
      · obtain ⟨hs, A, hA, hbA⟩ := hgd p ⟨p.2.1, ht⟩
        exact ⟨hs.mono fun _ hz => hz.1, A, hA.mono fun _ hz => hz.1, hbA⟩
      rintro ⟨x, ⟨⟨t, b⟩, ⟨-, hb⟩, hx⟩, hxp⟩
      refine p.2.2 ?_
      have hu : ‖(Circle.exp t : ℂ)‖ = 1 := Circle.norm_coe _
      refine mem_iUnion.2 ⟨0, ((Circle.exp t : ℂ), b), ⟨hu.ge, by rw [hu]; norm_num,
        (mem_sphere_zero_iff_norm.1 hb).trans_le (by norm_num)⟩, ?_⟩
      rw [← hxp, ← hx, collarMap, hu, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      exact congrArg Subtype.val (T.apply_eq_iff.2 ⟨rfl, rfl, m, by rw [hm]; ring⟩)
    · show ψ ((roundedGluing T).inr z) = g z
      rw [← hb z z.2.1, roundedBall_eq_inr T z.2]
      exact congrArg (fun y => ψ ((roundedGluing T).inr y))
        (Subtype.ext (val_toBallRegion T z.2)).symm

/-- The ball with a handle of framing zero, its corner straightened, is the 0-trace. -/
theorem IsRoundedTraceData.isSmoothZeroTrace [IsManifold (𝓡∂ 4) ∞ W]
    (h : IsRoundedTraceData o T φ g k) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0) :
    IsSmoothZeroTrace K W o := by
  obtain ⟨ψ, hb, hψ⟩ := h.exists_homeomorph
  have hψ1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 ψ := fun x => (hψ x).1.of_le (by simp)
  obtain ⟨o₁, ho₁, -⟩ := Manifold.Orientation.existsUnique_preserves o hψ1 fun x => (hψ x).2
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hX : IsSmoothZeroTrace K (roundedGluing T).Space o₁ := by
    refine isSmoothZeroTrace_roundedGluing T hT fun p hp => ?_
    refine (ho₁ _).of_comp_left ((h.1.2.2.2.2 p hp).congr_of_eventuallyEq ?_)
      ((hψ _).1.mdifferentiableAt (by simp)) ?_
    · filter_upwards [hnh p hp] with x hx using (hb x hx).symm
    · refine ((isLocalDiffeomorphWithinAt_roundedBall T (ball_subset_closedBall hp)
        fun hu => ?_).1.contMDiffAt (hnh p hp)).mdifferentiableAt (by simp)
      obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
      exact (mem_ball_zero_iff.1 hp).ne (hx ▸ mem_sphere_zero_iff_norm.1 x.2)
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : V → (roundedGluing T).Space} {s : Set V} {p : V},
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s p → IsLocalDiffeomorphWithinAt (𝓡∂ 4) (ψ ∘ f) s p := by
    rintro V _ _ f s p ⟨hs, A, hA, hbA⟩
    exact ⟨(hψ _).1.comp_contMDiffWithinAt p hs, _,
      ((hψ _).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hA,
      (hψ _).2.comp hbA⟩
  obtain ⟨-, T', hT', φ', g', h', ⟨hg, hη, hgd, hηd, hor⟩, hgs, hhs⟩ := hX
  refine ⟨inferInstance, T', hT', φ'.trans ψ, ψ ∘ g', ψ ∘ h', ⟨fun p => congrArg ψ (hg p),
    fun q => congrArg ψ (hη q), fun p hp => hcomp (hgd p hp), fun q hq => hcomp (hηd q hq),
    fun p hp => ?_⟩, fun p hp => hcomp (hgs p hp), fun q hq => ?_⟩
  · exact (ho₁ (g' p)).comp (hor p hp) ((hψ _).1.mdifferentiableAt (by simp))
      (((hgs p (ball_subset_closedBall hp)).1.contMDiffAt (hnh p hp)).mdifferentiableAt (by simp))
  · filter_upwards [hhs q hq] with p hp
    refine ⟨hcomp hp.1, ?_⟩
    rw [← Filter.map_map, hp.2]
    exact ψ.map_nhds_eq _

end Transport

/-- **The 0-trace of a knot is the ball with a 2-handle of framing zero, its corner straightened in
collar coordinates.** -/
theorem isRoundedZeroTrace_iff {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} :
    IsRoundedZeroTrace K W o ↔ IsSmoothZeroTrace K W o := by
  constructor
  · rintro ⟨-, T, hT, φ, g, k, h⟩
    exact h.isSmoothZeroTrace hT
  · intro h
    obtain ⟨T, -, hT⟩ :=
      Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K fun _ => 0
    obtain ⟨o₀, ho₀⟩ := exists_orientation_roundedBall T
    obtain ⟨F, hF⟩ := (isSmoothZeroTrace_roundedGluing T (hT 0) ho₀).orientedDiffeomorphic h
    obtain ⟨⟨hg, hη, hgd, hηd, hor⟩, hc, hk⟩ := isRoundedTraceData_roundedGluing T ho₀
    refine ⟨inferInstance, T, hT 0, (roundedTraceHomeomorph T).trans F.toHomeomorph,
      F ∘ roundedBall T, F ∘ fun q => (roundedGluing T).inl (0, toRegion q),
      ⟨fun p => congrArg F (hg p), fun q => congrArg F (hη q),
        fun p hp => (hgd p hp).comp_diffeomorph F, fun q hq => (hηd q hq).comp_diffeomorph F,
        fun p hp => ?_⟩, fun q h1 h2 => congrArg F (hc q h1 h2),
      fun q hq => (hk q hq).comp_diffeomorph F⟩
    refine (hF _).comp (hor p hp) (F.contMDiff.mdifferentiableAt (by simp)) ?_
    refine ((isLocalDiffeomorphWithinAt_roundedBall T (ball_subset_closedBall hp)
      fun hu => ?_).1.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hp)
        ball_subset_closedBall)).mdifferentiableAt (by simp)
    obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
    exact (mem_ball_zero_iff.1 hp).ne (hx ▸ mem_sphere_zero_iff_norm.1 x.2)

/-- **Every knot `K` has one 0-trace `X`**: the ball `B⁴` with a 2-handle attached along a tube of
framing zero, the corner straightened in collar coordinates, exists and is unique up to oriented
diffeomorphism.  Rounding the corner as in `Kirby.IsSmoothZeroTrace` gives the same manifold. -/
theorem IsZeroTrace.exists_unique_rounded
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X), IsZeroTrace K X o ∧
      ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o' : Manifold.Orientation (𝓡∂ 4) W),
        (IsRoundedZeroTrace K W o' ↔ o.Diffeomorphic o') ∧
          (IsSmoothZeroTrace K W o' ↔ o.Diffeomorphic o') := by
  obtain ⟨X, _, _, _, o, hX⟩ := exists_isSmoothZeroTrace K
  refine ⟨X, _, _, ‹_›, o, hX.isZeroTrace, fun W _ _ _ o' => ?_⟩
  have h : IsSmoothZeroTrace K W o' ↔ o.Diffeomorphic o' :=
    ⟨hX.orientedDiffeomorphic, hX.of_diffeomorphic⟩
  exact ⟨isRoundedZeroTrace_iff.trans h, h⟩

end Kirby

end
