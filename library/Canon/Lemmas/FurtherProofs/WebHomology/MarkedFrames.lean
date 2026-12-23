/-
Marked bundles in the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.HopfMarking
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialBifold
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Marked bundles in the charts of a bifold

A bundle over the orbifold of a bifold may be marked on a ball with a Hopf link.  Its fibres over
the ball are frames of the bifold bundle which become continuous when they are turned by the signs
of the roots of the two functions of the link.

## Main result

* `FurtherProofs.WebHomology.IsMarked.exists_isHopfFrame`: the frames.
-/

open scoped Manifold Topology RealInnerProductSpace
open Metric InstantonWeb.FlatModel GaugeAnalysis
open InstantonWeb hiding Space
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.EmptyWebFlat hiding rootSign
open FurtherProofs.InstantonKnot.Official (imTurn isRotation_imTurn imTurn_trans contDiff_imTurn)

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official Orbifold.OrbifoldSpace TightWeb

/-! ### Roots of two functions which point to the same side -/

/-- Both numbers are zero, or they point to the same side. -/
private def PointsAlong (a b : ℂ) : Prop := a = 0 ∧ b = 0 ∨ 0 < ⟪a, b⟫

/-- Whether roots of `a` change their sign when they are multiplied with the principal root of
`b / a`. -/
private def rootShift (a b : ℂ) : Bool :=
  Bool.xor (rootSign (mainRoot a) = -1) (rootSign (mainRoot a * mainRoot (b / a)) = -1)

private theorem mainRoot_ne_zero {a : ℂ} (ha : a ≠ 0) : mainRoot a ≠ 0 := fun h =>
  ha (by rw [← mainRoot_sq a, h, zero_pow two_ne_zero])

section

variable {b r : ℂ} (h : PointsAlong (r ^ 2) b)
include h

private theorem mul_mainRoot_sq : (r * mainRoot (b / r ^ 2)) ^ 2 = b := by
  rw [mul_pow, mainRoot_sq]
  obtain ⟨h, rfl⟩ | h := h
  · rw [h, zero_mul]
  · exact mul_div_cancel₀ b fun h' => by simp [h'] at h

private theorem xor_rootShift : Bool.xor (rootShift (r ^ 2) b)
    (rootSign (r * mainRoot (b / r ^ 2)) = -1) = decide (rootSign r = -1) := by
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (mainRoot_sq (r ^ 2))
  · rw [rootShift, e, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  obtain ⟨h, -⟩ | h := h
  · rw [rootShift, e, eq_zero_of_pow_eq_zero h, neg_zero, zero_mul, Bool.xor_self, Bool.false_xor]
  have h1 {u : ℂ} (hu : u ≠ 0) : rootSign (-u) = -rootSign u := by
    simpa using rootSign_mul (a := -1) (.inr hu)
  have h2 : r ^ 2 ≠ 0 := fun h' => by simp [h'] at h
  have h3 : b ≠ 0 := fun h' => by simp [h'] at h
  rw [rootShift, e, neg_mul, h1 (mul_ne_zero (ne_zero_pow two_ne_zero h2)
    (mainRoot_ne_zero (div_ne_zero h3 h2))), h1 (ne_zero_pow two_ne_zero h2)]
  obtain h4 | h4 := Int.units_eq_one_or (rootSign r) <;>
    obtain h5 | h5 := Int.units_eq_one_or (rootSign (r * mainRoot (b / r ^ 2))) <;> simp [h4, h5]

end

/-- The new roots are continuous, also where both functions are zero. -/
private theorem continuousAt_mul_mainRoot {X : Type*} [TopologicalSpace X] {x : X} {b r : X → ℂ}
    (hr : ContinuousAt r x) (hb : ContinuousAt b x)
    (h : ∀ᶠ y in 𝓝 x, PointsAlong (r y ^ 2) (b y)) :
    ContinuousAt (fun y => r y * mainRoot (b y / r y ^ 2)) x := by
  obtain ⟨h1, -⟩ | h1 := h.self_of_nhds
  · have h2 : ∀ᶠ y in 𝓝 x, √‖b y‖ = ‖r y * mainRoot (b y / r y ^ 2)‖ := by
      filter_upwards [h] with y h2
      rw [show ‖b y‖ = _ from congrArg norm (mul_mainRoot_sq h2).symm, norm_pow,
        Real.sqrt_sq (norm_nonneg _)]
    have h3 := (Real.continuous_sqrt.continuousAt.comp hb.norm).congr h2
    rw [ContinuousAt, eq_zero_of_pow_eq_zero h1, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    convert h3.tendsto using 2
    rw [eq_zero_of_pow_eq_zero h1, zero_mul, norm_zero]
  · have h2 : r x ^ 2 ≠ 0 := fun h' => by simp [h'] at h1
    refine hr.mul (ContinuousAt.comp (g := mainRoot) (continuousAt_mainRoot (.inl ?_))
      (hb.div (hr.pow 2) h2))
    have h3 : (b x / r x ^ 2).re = ⟪r x ^ 2, b x⟫ / Complex.normSq (r x ^ 2) := by
      rw [Complex.div_re, Complex.inner]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    exact h3 ▸ div_pos h1 (Complex.normSq_pos.2 h2)

/-- From the roots of two functions to those of two other ones which point to the same side. -/
private theorem exists_roots {X : Type*} [TopologicalSpace X] {x : X} {r h : X → ℂ × ℂ}
    (hr : ContinuousAt r x) (hh : ContinuousAt h x) (h' : ∀ᶠ y in 𝓝 x,
      PointsAlong ((r y).1 ^ 2) (h y).1 ∧ PointsAlong ((r y).2 ^ 2) (h y).2) :
    ∃ ρ : X → ℂ × ℂ, ContinuousAt ρ x ∧ (∀ᶠ y in 𝓝 x, ((ρ y).1 ^ 2, (ρ y).2 ^ 2) = h y) ∧
      ∀ᶠ y in 𝓝 x, kleinTurn (rootShift ((r y).1 ^ 2) (h y).1) (rootShift ((r y).2 ^ 2) (h y).2) *
        kleinTurn (rootSign (ρ y).1 = -1) (rootSign (ρ y).2 = -1) =
          kleinTurn (rootSign (r y).1 = -1) (rootSign (r y).2 = -1) := by
  exact ⟨fun y => ((r y).1 * mainRoot ((h y).1 / (r y).1 ^ 2),
    (r y).2 * mainRoot ((h y).2 / (r y).2 ^ 2)),
    (continuousAt_mul_mainRoot hr.fst hh.fst (h'.mono fun _ h => h.1)).prodMk
      (continuousAt_mul_mainRoot hr.snd hh.snd (h'.mono fun _ h => h.2)),
    h'.mono fun y h => Prod.ext (mul_mainRoot_sq h.1) (mul_mainRoot_sq h.2),
    h'.mono fun y h => by rw [kleinTurn_mul, xor_rootShift h.1, xor_rootShift h.2]⟩

/-- The rotation of two signs. -/
private theorem imTurn_signTurn (a b : ℤˣ) :
    imTurn (signTurn a b) = kleinTurn (a = -1) (b = -1) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : imTurn (signTurn a b) v = vecPart (signTurn a b (imQuaternion v)) := rfl
  rw [h, kleinTurn, conjTurn_apply, signTurn_apply]
  obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
    ext k <;> fin_cases k <;> simp [vecPart, kleinLift_apply, im_re, im_imI, im_imJ, im_imK,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-! ### Frames of marked bundles -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [T2Space M] [CompactSpace M]
  {S : Set M} {A : BifoldAtlas 3 (𝓡 3) M S} {T : MetricFrame (𝓡 3) (Bifold A) 3}
  {F : QuaternionBundle T} {φ : OpenPartialHomeomorph M Space}

/-- The points over an open part of the bifold near a regular point of a chart, and the bundle
there. -/
private theorem exists_points (F : QuaternionBundle T) {O : TopologicalSpace.Opens (Bifold A)}
    {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ O) :
    ∃ (j : charts A) (B : Set (Coord 3)) (θ : Coord 3 → Coord 3) (z : Coord 3 → Cover (𝓡 3) O),
      A.IsLift i j B θ ∧ x ∈ B ∧ ContinuousAt z x ∧ z x = lift ⟨A.chart i x, hm⟩ ∧
        (∀ k, Over.mk j (θ x) ∈ T.cover.source k → z x ∈ (T.onPart O).cover.source k) ∧
          ∀ᶠ y in 𝓝 x, z y ∈ regular ∧
            (∀ k, (F.onPart O).cover.turn k (z y) = F.cover.turn k (Over.mk j (θ y))) ∧
              ∃ h : A.chart i y ∈ O, proj (z y) = ⟨A.chart i y, h⟩ := by
  classical
  obtain ⟨B, θ, hθ, hxB, hθx, -⟩ := exists_toChosen hx.1
  have hz : ContinuousAt (fun y => Over.mk (chosen i x).index (θ y)) x :=
    ((Over.contMDiffOn_mk _).continuousOn.comp hθ.2.2.2.1.continuousOn hθ.2.2.1).continuousAt
      (hθ.1.mem_nhds hxB)
  have hz0 : Over.mk (chosen i x).index (θ x) = chosen i x := by rw [hθx, Over.mk_coord]
  let l : coverOver (𝓡 3) O := lift (I := 𝓡 3) (⟨A.chart i x, hm⟩ : O)
  let z (y : Coord 3) : coverOver (𝓡 3) O :=
    if h : Over.mk (chosen i x).index (θ y) ∈ coverOver (𝓡 3) O then ⟨_, h⟩ else l
  have hlO : Over.mk (chosen i x).index (θ x) ∈ coverOver (𝓡 3) O := by
    rw [hz0]
    exact l.2
  have hzv : ∀ᶠ y in 𝓝 x, (z y).1 = Over.mk (chosen i x).index (θ y) :=
    (hz.eventually ((coverOver (𝓡 3) O).2.mem_nhds hlO)).mono fun y hy =>
      congrArg Subtype.val (dif_pos hy)
  have hr : Over.mk (chosen i x).index (θ x) ∈ (regular : Set (Over A)) := by
    rw [hz0]
    exact (lift_mem_regular_iff_notMem (A.chart i x)).2 fun h => (A.chart_mem_iff i x hx.1).1 h hx.2
  refine ⟨_, B, θ, z, hθ, hxB, Topology.IsInducing.subtypeVal.continuousAt_iff.2
    (hz.congr (hzv.mono fun _ h => h.symm)), Subtype.ext (hzv.self_of_nhds.trans hz0),
      fun k hk => ?_, ?_⟩
  · show (z x).1 ∈ T.cover.source k
    rwa [hzv.self_of_nhds]
  filter_upwards [hzv, hθ.1.mem_nhds hxB, hz.eventually (isOpen_regular.mem_nhds hr)]
    with y h1 h2 h3
  have h4 : proj (z y).1 = (A.chart i y : Bifold A) :=
    (congrArg proj h1).trans (proj_mk_of_isLift hθ h2)
  refine ⟨?_, fun k => congrArg (F.cover.turn k) h1, h4 ▸ (z y).2, Subtype.ext h4⟩
  show (z y).1 ∈ regular
  rwa [h1]

/-- **A marked bundle in the frames of charts.** -/
theorem IsMarked.exists_isHopfFrame [ChartedSpace Space (Bifold A)]
    (hm : IsMarked (N := Bifold A) F φ) {W : FrameZeroForm A}
    (hW : ∀ i, IsChartFrame F i (W i)) {P : BifoldBundle A}
    (hP : P.transition = fun i j x y => W j y * star (W i x)) :
    ∃ G, IsHopfFrame P (φ.source ∩ φ ⁻¹' ball 0 1) (hopfFunctions ∘ φ) G := by
  classical
  obtain ⟨ψ, -, hψ, U, hU⟩ := hm
  let R (m : Bifold A) : End3 := if h : m ∈ unitPart φ then
    imTurn (U ⟨m, h⟩) * kleinTurn (rootShift (ψ ⟨m, h⟩).1 (hopfFunctions (φ m)).1)
      (rootShift (ψ ⟨m, h⟩).2 (hopfFunctions (φ m)).2) else 1
  have hR {m} (h : m ∈ unitPart φ) : R m = imTurn (U ⟨m, h⟩) * kleinTurn
      (rootShift (ψ ⟨m, h⟩).1 (hopfFunctions (φ m)).1)
        (rootShift (ψ ⟨m, h⟩).2 (hopfFunctions (φ m)).2) := dif_pos h
  refine ⟨fun i x => W i x * R (A.chart i x), fun {i x} _ hm => ?_, fun {i j x y} _ _ e _ => ?_,
    fun {i x} hx hm => ?_⟩
  · rw [hR hm]
    exact isRotation_mul ((hW i).isRotation x)
      (isRotation_mul (isRotation_imTurn (hU.map_mul _)) (isRotation_kleinTurn _ _))
  · rw [hP, e, mul_assoc, ← mul_assoc (star (W i x)), ((hW i).isRotation x).1, one_mul]
  obtain ⟨D, r, V, hD, hr, hV, hVU⟩ := hU.exists_frame ⟨A.chart i x, hm⟩
  obtain ⟨j, B, θ, z, hθ, hxB, hz, hzx, hzk, hzy⟩ := exists_points F hx (O := unitPart φ) hm
  have hzD : ∀ᶠ y in 𝓝 x, z y ∈ D := hz.eventually (hr.isOpen.mem_nhds (hzx ▸ hD))
  have hrz : ContinuousAt (fun y => r (z y)) x :=
    (hr.contMDiffOn.continuousOn.continuousAt (hr.isOpen.mem_nhds hzD.self_of_nhds)).comp hz
  have hh : ContinuousAt (fun y => hopfFunctions (φ (A.chart i y))) x :=
    isHopfMap_hopfFunctions.contMDiff.continuous.continuousAt.comp ((φ.continuousAt hm.1).comp
      ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx.1)))
  have hψr : ∀ᶠ y in 𝓝 x, ∃ h : A.chart i y ∈ unitPart φ,
      ((r (z y)).1 ^ 2, (r (z y)).2 ^ 2) = ψ ⟨A.chart i y, h⟩ := by
    filter_upwards [hzy, hzD] with y ⟨_, _, h1, h2⟩ h3
    exact ⟨h1, (hr.sq_eq h3).trans (congrArg ψ h2)⟩
  obtain ⟨ρ, hρ, hρ2, hρr⟩ := exists_roots hrz hh (by
    filter_upwards [hψr] with y ⟨h1, h2⟩
    have h3 := hψ.1 ⟨A.chart i y, h1⟩
    have h4 := hψ.2 ⟨A.chart i y, h1⟩
    rw [← h2] at h3 h4
    exact ⟨h3, h4⟩)
  refine ⟨ρ, hρ, hρ2, ?_⟩
  -- the fibres in a gauge of the bundle
  have hk := T.cover.mem_source_index (Over.mk j (θ x))
  set k := T.cover.index (Over.mk j (θ x))
  obtain ⟨B', c, hB', hxB', hc, hcW⟩ := (hW i).isSmoothChange hθ hxB hk
  have hVc : ContinuousAt (fun y => imTurn ((V (z y)).trans
      ((F.onPart (unitPart φ)).cover.turn k (z y)))) x :=
    contDiff_imTurn.continuous.continuousAt.comp (continuousAt_clm_apply.2 fun p =>
      (((F.onPart (unitPart φ)).cover.isSmoothAt_iff (hzk k hk)).1
        (hV p (z x) hzD.self_of_nhds)).continuousAt.comp hz)
  refine ((hc.continuousOn.continuousAt (hB'.mem_nhds hxB')).mul hVc).congr ?_
  filter_upwards [hρr, hψr, hzy, hzD, hB'.mem_nhds hxB', (isOpen_isRegularPoint A i).mem_nhds hx]
    with y h1 ⟨h2, h3⟩ ⟨h4, h5, h6, h7⟩ h8 h9 h10
  have h11 := hVU (z y) h8 (.inr h4)
  rw [h7] at h11
  have h12 : c y * imTurn (F.cover.turn k (Over.mk j (θ y))) = W i y := hcW y ⟨h9, h10.2⟩
  show c y * imTurn _ = W i y * R (A.chart i y) * _
  rw [hR h2, ← h3, mul_assoc, mul_assoc, h1, ← imTurn_signTurn, ← h12, h5 k, h11]
  rw [imTurn_trans fun p q => ?_, imTurn_trans (signTurn_map_mul _ _), mul_assoc]
  rw [LinearIsometryEquiv.trans_apply, signTurn_map_mul, hU.map_mul]
  rfl

end FurtherProofs.WebHomology
