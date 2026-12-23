import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Lemmas.Links.Proofs.Skein.ArcTubes
import Canon.Lemmas.Links.Proofs.Skein.LoopTubes
import Canon.Lemmas.Links.Proofs.Skein.OpenMarkedSurface
import Canon.Skein.Stated.Basic

/-!
# Smooth stated tangles and their tubes

A stated tangle over a surface is given in the library in two ways: by smooth framed curves, as
`Canon.Skein.StatedTangle`, and by tubes, as `ArcMarkedSurface.StatedTangle`. The tubes of a
thickening have the framed curves as middle lines, and their ribbons leave these lines on the side
of the framing. Every smooth stated tangle over the open surface of an oriented surface with marked
arcs has a thickening.

The heights of the smooth tangles are between `0` and `1`, those of the tubes between `-1` and `1`.

## Main definitions and results

* `Published.Links.ThickenedTangle.Thickening`: a tangle made of tubes about a smooth tangle.
* `Published.Links.ThickenedTangle.exists_thickening`: existence.
-/

noncomputable section

open Set Filter Function unitInterval
open Canon.Skein (thickeningModel FramedPoint arcVelocity endTime)
open Skein.MarkedBridge (inclMap inclPoint tubeDom Vec3)
open Published.Links.MarkedArcs Published.Links.TangleTubes
open scoped Manifold ContDiff Topology

namespace Published.Links.ThickenedTangle

section Heights

variable {F : Type*}

/-- A point of the thickening `F × [-1, 1]` as a point of `F × [0, 1]`. -/
def halve (x : F × Icc (-1 : ℝ) 1) : F × ℝ := (x.1, ((x.2 : ℝ) + 1) / 2)

/-- A point of the thickening `F × [0, 1]` as a point of `F × [-1, 1]`. -/
def double (p : F × ℝ) : F × Icc (-1 : ℝ) 1 := (p.1, projIcc (-1) 1 (by norm_num) (2 * p.2 - 1))

theorem coe_double_snd {p : F × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    ((double p).2 : ℝ) = 2 * p.2 - 1 := by
  rw [double, projIcc_of_mem _ (⟨by linarith [hp.1], by linarith [hp.2]⟩ :
    2 * p.2 - 1 ∈ Icc (-1 : ℝ) 1)]

theorem halve_double {p : F × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) : halve (double p) = p := by
  refine Prod.ext rfl ?_
  rw [halve, coe_double_snd hp]
  ring

theorem double_injOn {p q : F × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    (h : double p = double q) : p = q := by
  rw [← halve_double hp, h, halve_double hq]

theorem continuous_double [TopologicalSpace F] : Continuous (double : F × ℝ → _) :=
  continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))

theorem double_mem_interior [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {p : F × ℝ}
    (hF : (𝓡∂ 2).IsInteriorPoint p.1) (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    double p ∈ ((𝓡∂ 2).prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1) := by
  rw [ModelWithCorners.interior_prod]
  refine ⟨hF, ?_⟩
  rw [← ModelWithCorners.compl_boundary, boundary_Icc]
  have h := coe_double_snd hp
  rintro (h' | h')
  · rw [h'] at h
    have : (-1 : ℝ) = 2 * p.2 - 1 := h
    linarith [hp.1]
  · rw [mem_singleton_iff.1 h'] at h
    have : (1 : ℝ) = 2 * p.2 - 1 := h
    linarith [hp.2]

end Heights

/-- Thin tubes about a compact set stay in a neighbourhood of it. -/
theorem eventually_forall_mem {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {g : X × (ℝ × ℝ) → Y} (hg : Continuous g) {W : Set Y} (hW : IsOpen W)
    (h : ∀ x, g (x, 0) ∈ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x a b, |a| ≤ ε → |b| ≤ ε → g (x, a, b) ∈ W := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_singleton (x := (0 : ℝ × ℝ))) (hW.preimage hg) (by
      rintro ⟨x, y⟩ ⟨-, rfl⟩
      exact h x)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε x a b ha hb
  refine huv ⟨hu trivial, hball ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (ha.trans_lt hε.2) (hb.trans_lt hε.2)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {S : ArcMarkedSurface (𝓡∂ 2) F}

/-- The stated tangle `L`, made of tubes, is a thickening of the smooth stated tangle `α`: the arcs
and the loops of `α` are the middle lines of the tubes, the ribbons in the tubes leave these lines
on the side of the framing, and the signs at the ends are the same. -/
structure Thickening (L : S.StatedTangle) (α : Canon.Skein.StatedTangle (openSurface S)) where
  /-- The bijection of the arcs. -/
  arcs : Fin α.numArcs ≃ L.κ
  /-- The bijection of the loops. -/
  loops : Fin α.numLoops ≃ L.link.ι
  arc_core : ∀ i (t : I),
    halve (L.arc (arcs i) (half, t, half)) = inclMap (openSurface S) (α.arc i t).proj
  loop_core : ∀ i (t : ℝ),
    halve (L.link.toFun (loops i) (Circle.exp (2 * Real.pi * t), half, half)) =
      inclMap (openSurface S) (α.loop i t).proj
  arc_framed : ∀ i (t : I), ∃ D : ℝ →L[ℝ] Vec3, HasMFDerivAt 𝓘(ℝ) thickeningModel
      (fun s => halve (L.arc (arcs i) (projIcc 0 1 zero_le_one (1 / 2 + s), t, half))) 0 D ∧
    SameSide (arcVelocity (fun u => (α.arc i u).proj) t) (α.arc i t).vector (D 1)
  loop_framed : ∀ i (t : ℝ), ∃ D : ℝ →L[ℝ] Vec3, HasMFDerivAt 𝓘(ℝ) thickeningModel
      (fun s => halve (L.link.toFun (loops i) (Circle.exp (2 * Real.pi * t),
        projIcc 0 1 zero_le_one (1 / 2 + s), half))) 0 D ∧
    SameSide (Canon.curveVelocity thickeningModel (fun u => (α.loop i u).proj) t : Vec3)
      (α.loop i t).vector (D 1)
  state : ∀ i b, L.state (arcs i) b = α.state (i, b)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem isInteriorPoint_coe_iff {U : TopologicalSpace.Opens F} (x : U) :
    (𝓡∂ 2).IsInteriorPoint (x : F) ↔ (𝓡∂ 2).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr (Manifold.mem_boundary_opens_iff U x).symm

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
theorem injective_inclMap (U : TopologicalSpace.Opens F) : Injective (inclMap U) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : F × ℝ => z.2) h)

theorem arcVelocity_inclPoint {U : TopologicalSpace.Opens F} (α : Canon.Skein.Tangle U)
    (i : Fin α.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (inclPoint (α.arc i u)).proj) t =
      arcVelocity (fun u => (α.arc i u).proj) t :=
  Skein.MarkedBridge.arcVelocity_inclMap ht (((Bundle.contMDiff_proj _).comp_contMDiffOn
    (α.isTangleBand.smooth i) t ht).mdifferentiableWithinAt (by simp))

/-- The arcs of a tangle over an open subset are framed arcs of the surface. -/
theorem isFramedArc_inclPoint {U : TopologicalSpace.Opens F} (α : Canon.Skein.Tangle U)
    (i : Fin α.numArcs) : IsFramedArc fun t => inclPoint (α.arc i t) := by
  have h := α.isTangleBand
  refine ⟨Skein.MarkedBridge.contMDiff_inclPoint.comp_contMDiffOn (h.smooth i),
    fun t ht => (isInteriorPoint_coe_iff _).2 (h.arc_interior i t ht),
    fun b => (Manifold.mem_boundary_opens_iff U _).1 (h.end_boundary i b), fun b => ?_,
    fun t ht => ?_, h.vertical i⟩
  · rw [arcVelocity_inclPoint α i (Skein.MarkedBridge.endTime_mem_Icc b)]
    exact h.transverse i b
  · rw [arcVelocity_inclPoint α i ht]
    exact h.independent i t ht

/-- The position across a band of width `2 ε`. -/
def across (ε : ℝ) (s : I) : ℝ := ε * (2 * s - 1)

theorem abs_across_le {ε : ℝ} (hε : 0 ≤ ε) (s : I) : |across ε s| ≤ ε := by
  rw [across, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)

theorem across_injective {ε : ℝ} (hε : 0 < ε) : Injective (across ε) := fun s t h => by
  have h' := mul_left_cancel₀ hε.ne' h
  exact Subtype.ext (by linarith)

@[simp] theorem across_half (ε : ℝ) : across ε half = 0 := by simp [across]

/-- **Existence of thickenings**: a smooth stated tangle over the open surface of an oriented
surface with marked arcs is the framed core of a stated tangle made of tubes. -/
theorem exists_thickening (o : Canon.ManifoldOrientation (𝓡∂ 2) F)
    (α : Canon.Skein.StatedTangle (openSurface S)) :
    ∃ L : S.StatedTangle, Nonempty (Thickening L α) := by
  have := S.compactSpace
  have := S.t2Space
  have hb := α.isTangleBand
  set A : Fin α.numArcs → ℝ → FramedPoint F := fun i t => inclPoint (α.arc i t)
  obtain ⟨T, hT⟩ := exists_isArcTubes o (isFramedArc_inclPoint α.toTangle) fun i j s hs t ht h =>
    hb.injective i j s hs t ht (injective_inclMap _ h)
  -- the loops
  set K : Canon.FramedLink thickeningModel (F × ℝ) :=
    α.closedPart.map (f := inclMap (openSurface S)) Skein.MarkedBridge.contMDiff_inclMap
      (injective_inclMap _) fun y => by
        rw [Skein.MarkedBridge.mfderiv_inclMap]
        exact injective_id
  have hK : ∀ i t, K.band i t = inclPoint (α.loop i t) := fun i t =>
    Skein.MarkedBridge.tangentMap_inclMap _
  obtain ⟨f, hf⟩ := exists_isLoopTubes o K fun i t => by
    rw [hK]
    exact (isInteriorPoint_coe_iff _).2 (hb.loop_interior i t)
  -- the tubes, with their middle lines at zero
  set ga : Fin α.numArcs → I × (ℝ × ℝ) → F × ℝ := fun i z => T i (z.1, z.2.1, z.2.2)
  have hga : ∀ i, Continuous (ga i) := fun i =>
    (hT.continuousOn i).comp_continuous (by fun_prop) fun z => ⟨z.1.2, trivial⟩
  have hga0 : ∀ i (t : I), ga i (t, 0) = inclMap (openSurface S) (α.arc i t).proj :=
    fun i t => hT.core i t
  set gl : Fin α.numLoops → Circle × (ℝ × ℝ) → F × ℝ := fun i z =>
    f i (z.1, projIcc 0 1 zero_le_one (1 / 2 + z.2.1), projIcc 0 1 zero_le_one (1 / 2 + z.2.2))
  have hgl : ∀ i, Continuous (gl i) := fun i => (f i).continuous.comp (by fun_prop)
  have hhalf : projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 0) = half := by
    rw [add_zero, projIcc_of_mem _ (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  have hgl0 : ∀ i (t : ℝ), gl i (Circle.exp (2 * Real.pi * t), 0) =
      inclMap (openSurface S) (α.loop i t).proj := fun i t => by
    simp only [gl, Prod.fst_zero, Prod.snd_zero, hhalf]
    exact (hf.core i t).trans (congrArg _ (hK i t))
  have hcirc : ∀ i (θ : Circle), ∃ t, gl i (θ, 0) = inclMap (openSurface S) (α.loop i t).proj :=
    fun i θ => by
      obtain ⟨t, rfl⟩ := SharedLemmasB.exists_circleExp_eq θ
      exact ⟨t, hgl0 i t⟩
  obtain ⟨WA, WB, hWA, hWB, hAW, hBW, hAB⟩ : SeparatedNhds (⋃ i, range fun t => ga i (t, 0))
      (⋃ i, range fun θ => gl i (θ, 0)) := by
    refine SeparatedNhds.of_isCompact_isCompact
      (isCompact_iUnion fun i => isCompact_range ((hga i).comp (by fun_prop)))
      (isCompact_iUnion fun i => isCompact_range ((hgl i).comp (by fun_prop))) ?_
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, θ, h⟩ := mem_iUnion.1 hp'
    obtain ⟨s, hs⟩ := hcirc j θ
    exact hb.disjoint j i s t t.2 (injective_inclMap _ (hs.symm.trans (h.trans (hga0 i t))))
  -- thin tubes
  have hH : IsOpen {p : F × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have hI : IsOpen {p : F × ℝ | (𝓡∂ 2).IsInteriorPoint p.1} :=
    ((𝓡∂ 2).isOpen_interior (M := F) (n := ∞) (by simp)).preimage continuous_fst
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i x a b, |a| ≤ ε → |b| ≤ ε →
      ga i (x, a, b) ∈ WA ∩ {p | p.2 ∈ Ioo (0 : ℝ) 1} :=
    eventually_all.2 fun i => eventually_forall_mem (hga i) (hWA.inter hH) fun t =>
      ⟨hAW (mem_iUnion.2 ⟨i, t, rfl⟩), by rw [hga0]; exact hb.arc_height i t t.2⟩
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i x a b, |a| ≤ ε → |b| ≤ ε →
      gl i (x, a, b) ∈ WB ∩ ({p | p.2 ∈ Ioo (0 : ℝ) 1} ∩ {p | (𝓡∂ 2).IsInteriorPoint p.1}) :=
    eventually_all.2 fun i => eventually_forall_mem (hgl i) (hWB.inter (hH.inter hI)) fun θ => by
      refine ⟨hBW (mem_iUnion.2 ⟨i, θ, rfl⟩), ?_⟩
      obtain ⟨t, ht⟩ := hcirc i θ
      rw [ht]
      exact ⟨hb.loop_height i t, (isInteriorPoint_coe_iff _).2 (hb.loop_interior i t)⟩
  choose c hc hup using hT.upward
  obtain ⟨η, hη, hinj⟩ := hT.injective
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p q : Fin α.numArcs × Bool,
      (α.endPoint p).height ≠ (α.endPoint q).height → ε * (c p.1 p.2 + c q.1 q.2) <
        |(α.endPoint p).height - (α.endPoint q).height| := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases h : (α.endPoint p).height = (α.endPoint q).height
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have ht : Tendsto (fun ε : ℝ => ε * (c p.1 p.2 + c q.1 q.2)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun ε : ℝ => ε * (c p.1 p.2 + c q.1 q.2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (ht.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 h))).mono fun _ h _ => h
  obtain ⟨ε, hA, hB, hε3, hε0, hεη⟩ :=
    (e1.and (e2.and (e3.and (Ioo_mem_nhdsGT (lt_min hη (one_half_pos (α := ℝ))))))).exists
  have hac := abs_across_le hε0.le
  have hεη' : ε ≤ η := hεη.le.trans (min_le_left _ _)
  set arc : Fin α.numArcs → C(I × I × I, F × Icc (-1 : ℝ) 1) := fun i =>
    ⟨fun y => double (ga i (y.2.1, across ε y.1, across ε y.2.2)),
      continuous_double.comp ((hga i).comp (by unfold across; fun_prop))⟩
  set loop : Fin α.numLoops → C(Circle × I × I, F × Icc (-1 : ℝ) 1) := fun i =>
    ⟨fun y => double (gl i (y.1, across ε y.2.1, across ε y.2.2)),
      continuous_double.comp ((hgl i).comp (by unfold across; fun_prop))⟩
  have harc : ∀ i (y : I × I × I), ga i (y.2.1, across ε y.1, across ε y.2.2) ∈
      WA ∩ {p | p.2 ∈ Ioo (0 : ℝ) 1} := fun i y => hA i _ _ _ (hac _) (hac _)
  have hloop : ∀ i (y : Circle × I × I), gl i (y.1, across ε y.2.1, across ε y.2.2) ∈
      WB ∩ ({p | p.2 ∈ Ioo (0 : ℝ) 1} ∩ {p | (𝓡∂ 2).IsInteriorPoint p.1}) :=
    fun i y => hB i _ _ _ (hac _) (hac _)
  have hend : ∀ i (b : Bool) (s : I), ga i (cond b 1 0, across ε s, 0) =
      (((α.endPoint (i, b)).proj.1 : F), (α.endPoint (i, b)).height + across ε s * c i b) := by
    intro i b s
    have h := hup i b (across ε s)
    cases b <;> exact h
  have hinjA : Injective fun p : Fin α.numArcs × (I × I × I) => arc p.1 p.2 := by
    rintro ⟨i, y⟩ ⟨j, y'⟩ h
    have h' := double_injOn (harc i y).2 (harc j y').2 h
    obtain ⟨rfl, h''⟩ := hinj i j _ ⟨y.2.1.2, trivial⟩ _ ⟨y'.2.1.2, trivial⟩ ((hac _).trans hεη')
      ((hac _).trans hεη') ((hac _).trans hεη') ((hac _).trans hεη') h'
    simp only [Prod.mk.injEq] at h''
    exact Prod.ext rfl (Prod.ext (across_injective hε0 h''.2.1)
      (Prod.ext (Subtype.ext h''.1) (across_injective hε0 h''.2.2)))
  have hinjB : Injective fun p : Fin α.numLoops × (Circle × I × I) => loop p.1 p.2 := by
    rintro ⟨i, y⟩ ⟨j, y'⟩ h
    have h' := hf.injective (a₁ := (i, _)) (a₂ := (j, _))
      (double_injOn (hloop i y).2.1 (hloop j y').2.1 h)
    have hp : ∀ s : I, 1 / 2 + across ε s ∈ Icc (0 : ℝ) 1 := fun s => by
      obtain ⟨h1, h2⟩ := abs_le.1 ((hac s).trans (hεη.le.trans (min_le_right _ _)))
      exact ⟨by linarith, by linarith⟩
    have hp' : ∀ s s' : I, projIcc 0 1 zero_le_one (1 / 2 + across ε s) =
        projIcc 0 1 zero_le_one (1 / 2 + across ε s') → s = s' := fun s s' e => by
      rw [projIcc_of_mem _ (hp s), projIcc_of_mem _ (hp s')] at e
      exact across_injective hε0 (add_left_cancel (congrArg Subtype.val e))
    have h1 : i = j := congrArg (fun z => z.1) h'
    have h2 : y.1 = y'.1 := congrArg (fun z => z.2.1) h'
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext (hp' _ _ (congrArg (fun z => z.2.2.1) h'))
      (hp' _ _ (congrArg (fun z => z.2.2.2) h'))))
  have hedge : ∀ p : α.End, ∃ a, ((α.endPoint p).proj.1 : F) ∈ range (S.edge a) := fun p =>
    exists_mem_edge (α.endPoint p).proj.1.2
      ((Manifold.mem_boundary_opens_iff _ _).1 (hb.end_boundary p.1 p.2))
  have hcoe : ∀ i (b : Bool) (s : I), ((arc i (s, cond b 1 0, half)).2 : ℝ) =
      2 * ((α.endPoint (i, b)).height + across ε s * c i b) - 1 := by
    intro i b s
    have h := coe_double_snd (harc i (s, cond b 1 0, half)).2
    simp only [across_half, hend] at h
    simpa only [arc, ContinuousMap.coe_mk, across_half, hend] using h
  have hfst : ∀ i (b : Bool) (s : I),
      (arc i (s, cond b 1 0, half)).1 = (α.endPoint (i, b)).proj.1 := by
    intro i b s
    simp only [arc, ContinuousMap.coe_mk, across_half, hend]
    rfl
  have hht : ∀ i (y : I × I × I), |((arc i y).2 : ℝ)| < 1 := fun i y => by
    have h := coe_double_snd (harc i y).2
    rw [show ((arc i y).2 : ℝ) = _ from h, abs_lt]
    exact ⟨by linarith [(harc i y).2.1], by linarith [(harc i y).2.2]⟩
  let L : S.StatedTangle :=
    { link := ⟨Fin α.numLoops, loop, hinjB⟩
      κ := Fin α.numArcs
      arc := arc
      injective := hinjA
      disjoint := fun k x a y h => disjoint_left.1 hAB (harc a y).1
        (double_injOn (hloop k x).2.1 (harc a y).2 h ▸ (hloop k x).1)
      link_mem := fun k x => double_mem_interior (hloop k x).2.2 (hloop k x).2.1
      arc_mem := fun a y h0 h1 => double_mem_interior (by
        rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
        intro h
        have h' := (hT.boundary a _).1 h
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((isInteriorPoint_coe_iff _).2 (hb.arc_interior a y.2.1 ⟨h0, h1⟩)) h') (harc a y).2
      end_mem := fun a e s => ⟨hfst a e s ▸ hedge (a, e), hht a _⟩
      end_vertical := fun a e s => (hfst a e s).trans (hfst a e half).symm
      end_up := fun a e s s' h => by
        have h1 : across ε s < across ε s' := mul_lt_mul_of_pos_left
          (by linarith [show (s : ℝ) < s' from h]) hε0
        have h2 := mul_lt_mul_of_pos_right h1 (hc a e)
        simp only [hcoe]
        linarith
      heights_ne := fun a e a' e' b hne h h' s s' heq => by
        rw [hfst] at h h'
        have h1 := hb.heights_ne (a, e) (a', e') hne
          ((sameBoundaryEdge_iff ((Manifold.mem_boundary_opens_iff _ _).1 (hb.end_boundary a e))).2
            ⟨b, h, h'⟩)
        have h2 := hε3 (a, e) (a', e') h1
        have h3 := congrArg (fun z : Icc (-1 : ℝ) 1 => (z : ℝ)) heq
        simp only [hcoe] at h3
        have h4 : ∀ (a : Fin α.numArcs) (e : Bool) (s : I), |across ε s * c a e| ≤ ε * c a e :=
          fun a e s => by
            rw [abs_mul, abs_of_pos (hc a e)]
            exact mul_le_mul_of_nonneg_right (hac s) (hc a e).le
        have h5 : (α.endPoint (a, e)).height - (α.endPoint (a', e')).height =
            across ε (FramedLink.band s') * c a' e' - across ε (FramedLink.band s) * c a e := by
          linarith
        rw [h5] at h2
        linarith [abs_sub (across ε (FramedLink.band s') * c a' e')
          (across ε (FramedLink.band s) * c a e), h4 a e (FramedLink.band s),
          h4 a' e' (FramedLink.band s')]
      state := fun i b => α.state (i, b) }
  -- the direction of the ribbons
  have hscale : HasFDerivAt (fun s : ℝ => 2 * ε * s) ((2 * ε) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_mul (2 * ε)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), across ε (projIcc 0 1 zero_le_one (1 / 2 + s)) = 2 * ε * s := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (one_half_pos (α := ℝ))] with s hs
    obtain ⟨h1, h2⟩ := abs_le.1 (show |s| ≤ 1 / 2 by simpa using hs)
    rw [across, projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 1 / 2 + s ∈ Icc (0 : ℝ) 1)]
    ring
  have hrib : ∀ {r : ℝ → F × ℝ} {D : ℝ →L[ℝ] Vec3} {v w : Vec3},
      HasMFDerivAt 𝓘(ℝ) thickeningModel r 0 D → SameSide v w (D 1) →
      ∃ D' : ℝ →L[ℝ] Vec3, HasMFDerivAt 𝓘(ℝ) thickeningModel
        (fun s => r (across ε (projIcc 0 1 zero_le_one (1 / 2 + s)))) 0 D' ∧
        SameSide v w (D' 1) := by
    intro r D v w hr h
    have hr' : HasMFDerivAt 𝓘(ℝ) thickeningModel r (2 * ε * 0) D := by rwa [mul_zero]
    refine ⟨_, (HasMFDerivAt.comp (0 : ℝ) hr' hscale.hasMFDerivAt).congr_of_eventuallyEq
      (hnear.mono fun s hs => congrArg r hs), ?_⟩
    show SameSide v w (D ((2 * ε) • (1 : ℝ)))
    rw [map_smul]
    exact h.smul (by positivity)
  refine ⟨L, ⟨⟨Equiv.refl _, Equiv.refl _, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    fun i t => ?_, fun _ _ => rfl⟩⟩⟩
  · refine (halve_double (harc i (half, t, half)).2).trans ?_
    simp only [across_half]
    exact hga0 i t
  · refine (halve_double (hloop i (Circle.exp (2 * Real.pi * t), half, half)).2.1).trans ?_
    simp only [across_half]
    exact hgl0 i t
  · obtain ⟨D, hD, hs⟩ := hT.framed i t t.2
    rw [arcVelocity_inclPoint α.toTangle i t.2] at hs
    obtain ⟨D', hD', hs'⟩ := hrib hD hs
    refine ⟨D', hD'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), hs'⟩
    refine (halve_double (harc i (_, t, half)).2).trans ?_
    simp only [across_half]
    rfl
  · obtain ⟨D, hD, k, hk, hD1⟩ := hf.framed i t
    have hD2 : D 1 = k • (α.loop i t).vector :=
      hD1.trans (congrArg (fun p : FramedPoint F => k • p.vector) (hK i t))
    obtain ⟨D', hD', hs'⟩ := hrib hD (hD2 ▸ (sameSide_self (hb.loops.independent i t)).smul hk)
    refine ⟨D', hD'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), hs'⟩
    refine (halve_double (hloop i (_, _, half)).2.1).trans ?_
    simp only [across_half, gl, hhalf]

end Published.Links.ThickenedTangle
