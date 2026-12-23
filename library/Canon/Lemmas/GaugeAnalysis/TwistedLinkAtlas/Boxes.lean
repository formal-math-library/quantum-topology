/-
The atlas of boxes around a link in an oriented three-manifold, and a metric on it.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.GaugeAnalysis.WebAtlas.EdgeLift
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Lifts
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Transverse

/-!
# The bifold of a link

Two functions cutting out a link transversely complete to positive coordinates at each of its
points, and any two such coordinate systems have the same last two coordinates.  The charts
`(t, w) ↦ (t, w²)` over small boxes of these systems, with balls of positive charts off the link,
form a positive bifold atlas with convex domains.  Its charts are smooth maps to the manifold also
at the singular points, so bump functions give it a metric.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_boxCover`, `nonempty_metric_linkAtlas`: covering boxes, and
  a metric on their atlas.
* `GaugeAnalysis.TwistedLinkAtlas.frameSign_linkAtlas`: the charts are positive at the regular points.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel Module

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

/-! ### The branched double cover of space along the axis -/

/-- The transverse complex coordinate as a linear map. -/
def wCoord : Coord 3 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (WebAtlas.split : Coord 3 →L[ℝ] ℝ × ℂ)

@[simp] theorem wCoord_re (x : Coord 3) : (wCoord x).re = x 1 := rfl

@[simp] theorem wCoord_im (x : Coord 3) : (wCoord x).im = x 2 := rfl

/-- The squaring map in coordinates. -/
theorem sq_eq_pt (x : Coord 3) :
    WebAtlas.sq x = pt (x 0) (x 1 ^ 2 - x 2 ^ 2) (2 * (x 1 * x 2)) := by
  ext k
  fin_cases k
  · rfl
  · show ((⟨x 1, x 2⟩ : ℂ) ^ 2).re = x 1 ^ 2 - x 2 ^ 2
    simp [pow_two]
  · show ((⟨x 1, x 2⟩ : ℂ) ^ 2).im = 2 * (x 1 * x 2)
    simp [pow_two]
    ring

theorem wCoord_sq (x : Coord 3) : wCoord (WebAtlas.sq x) = wCoord x ^ 2 := by
  rw [sq_eq_pt]
  apply Complex.ext <;> simp [pow_two]
  ring

/-- The derivative of the squaring map. -/
theorem fderiv_sq_apply (x v : Coord 3) : fderiv ℝ WebAtlas.sq x v =
    pt (v 0) (2 * x 1 * v 1 - 2 * x 2 * v 2) (2 * (x 1 * v 2 + x 2 * v 1)) := by
  have hd : DifferentiableAt ℝ WebAtlas.sq x := WebAtlas.contDiff_sq.differentiable (by simp) x
  have hp : ∀ a : Fin 3, HasFDerivAt (fun y : Coord 3 => y a)
      (EuclideanSpace.proj a : Coord 3 →L[ℝ] ℝ) x := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
  have key : ∀ k v, fderiv ℝ WebAtlas.sq x v k = fderiv ℝ (fun y => WebAtlas.sq y k) x v :=
    fun k v => by
    rw [show (fun y => WebAtlas.sq y k) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ WebAtlas.sq from rfl,
      fderiv_comp x (EuclideanSpace.proj k).differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  have h0 : ∀ v, fderiv ℝ WebAtlas.sq x v 0 = v 0 := fun v => by
    rw [key, show (fun y => WebAtlas.sq y 0) = fun y : Coord 3 => y 0 from
      funext fun y => by simp [sq_eq_pt], (hp 0).fderiv]
    rfl
  have h1 : ∀ v, fderiv ℝ WebAtlas.sq x v 1 = 2 * x 1 * v 1 - 2 * x 2 * v 2 := fun v => by
    rw [key, show (fun y => WebAtlas.sq y 1) = fun y : Coord 3 => y 1 ^ 2 - y 2 ^ 2 from
      funext fun y => by simp [sq_eq_pt],
      (show HasFDerivAt (fun y : Coord 3 => y 1 ^ 2 - y 2 ^ 2) _ x from
        ((hp 1).pow 2).sub ((hp 2).pow 2)).fderiv]
    simp
  have h2 : ∀ v, fderiv ℝ WebAtlas.sq x v 2 = 2 * (x 1 * v 2 + x 2 * v 1) := fun v => by
    rw [key, show (fun y => WebAtlas.sq y 2) = fun y : Coord 3 => 2 * (y 1 * y 2) from
      funext fun y => by simp [sq_eq_pt],
      (show HasFDerivAt (fun y : Coord 3 => 2 * (y 1 * y 2)) _ x from
        ((hp 1).mul (hp 2)).const_mul 2).fderiv]
    simp
    ring
  ext k
  fin_cases k
  · exact h0 v
  · exact h1 v
  · exact h2 v

theorem det_fderiv_sq (x : Coord 3) :
    (fderiv ℝ WebAtlas.sq x).det = 4 * (x 1 ^ 2 + x 2 ^ 2) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_sq_apply]
  ring

theorem isFree_axes_iff (x : Coord 3) :
    IsFree ({1, 2} : Finset (Fin 3)) x ↔ ¬ (x 1 = 0 ∧ x 2 = 0) := by
  simp [WebAtlas.isFree_pair, WebAtlas.split_apply, Complex.ext_iff]

theorem signGroup_empty {s : Fin 3 → ℤˣ} : s ∈ signGroup (∅ : Finset (Fin 3)) ↔ s = 1 :=
  ⟨fun h => funext fun k => h.1 k (by simp), by rintro rfl; exact ⟨fun _ _ => rfl, by simp⟩⟩

/-! ### Boxes -/

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]

/-- A box in positive coordinates whose last two are the functions `f` and `g` cutting out `K`. -/
structure LinkBox (o : Manifold.Orientation (𝓡 3) Y) (K : Set Y) (f g : Y → ℝ) where
  /-- The coordinates. -/
  φ : OpenPartialHomeomorph Y (Coord 3)
  /-- They are positive. -/
  isPos : IsPosChart o φ
  /-- The last two are the functions. -/
  coord : ∀ y ∈ φ.source, φ y 1 = f y ∧ φ y 2 = g y
  /-- The set is the axis. -/
  mem_iff : ∀ y ∈ φ.source, y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0
  /-- The middle of the box on the axis. -/
  mid : ℝ
  /-- Its radius. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The box lies in the target. -/
  subset : ∀ r : Coord 3, |r 0 - mid| < radius → r 1 ^ 2 + r 2 ^ 2 < radius ^ 2 → r ∈ φ.target

/-- A ball in positive coordinates away from `K`. -/
structure FreeBox (o : Manifold.Orientation (𝓡 3) Y) (K : Set Y) where
  /-- The coordinates. -/
  φ : OpenPartialHomeomorph Y (Coord 3)
  /-- They are positive. -/
  isPos : IsPosChart o φ
  /-- The centre. -/
  centre : Coord 3
  /-- The radius. -/
  radius : ℝ
  /-- The ball lies in the target. -/
  subset : Metric.ball centre radius ⊆ φ.target
  /-- It misses the set. -/
  notMem : ∀ r ∈ Metric.ball centre radius, φ.symm r ∉ K

variable {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}

/-- The axes of a box. -/
def boxAxes : LinkBox o K f g ⊕ FreeBox o K → Finset (Fin 3)
  | .inl _ => {1, 2}
  | .inr _ => ∅

/-- The coordinates of a box. -/
def boxCoord : LinkBox o K f g ⊕ FreeBox o K → OpenPartialHomeomorph Y (Coord 3)
  | .inl b => b.φ
  | .inr b => b.φ

/-- The map to the coordinates. -/
def boxMap : LinkBox o K f g ⊕ FreeBox o K → Coord 3 → Coord 3
  | .inl _ => WebAtlas.sq
  | .inr _ => fun x => x

/-- The domain of the chart of a box. -/
def boxDomain : LinkBox o K f g ⊕ FreeBox o K → Set (Coord 3)
  | .inl b => {x | |x 0 - b.mid| < b.radius ∧ x 1 ^ 2 + x 2 ^ 2 < b.radius}
  | .inr b => Metric.ball b.centre b.radius

/-- The chart of a box. -/
def boxChart (i : LinkBox o K f g ⊕ FreeBox o K) (x : Coord 3) : Y :=
  (boxCoord i).symm (boxMap i x)

variable (i : LinkBox o K f g ⊕ FreeBox o K)

theorem isPos_boxCoord : IsPosChart o (boxCoord i) := by
  cases i with
  | inl b => exact b.isPos
  | inr b => exact b.isPos

theorem contDiff_boxMap : ContDiff ℝ ∞ (boxMap i) := by
  cases i with
  | inl _ => exact WebAtlas.contDiff_sq
  | inr _ => exact contDiff_id

theorem isOpenMap_boxMap : IsOpenMap (boxMap i) := by
  cases i with
  | inl _ => exact WebAtlas.isOpenMap_sq
  | inr _ => exact IsOpenMap.id

theorem isOpen_boxDomain : IsOpen (boxDomain i) := by
  cases i with
  | inl b =>
    exact (isOpen_lt (f := fun x : Coord 3 => |x 0 - b.mid|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun x : Coord 3 => x 1 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const)
  | inr b => exact Metric.isOpen_ball

theorem convex_boxDomain : Convex ℝ (boxDomain i) := by
  cases i with
  | inl b =>
    intro x hx y hy u v hu hv huv
    have hcomb : ∀ k, (u • x + v • y : Coord 3) k = u * x k + v * y k := fun k => by simp
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    obtain rfl : v = 1 - u := by linarith
    refine ⟨?_, ?_⟩
    · rw [hcomb, abs_lt] at *
      constructor <;> rcases eq_or_lt_of_le hu with rfl | hu' <;>
        nlinarith [hx0.1, hx0.2, hy0.1, hy0.2]
    · show (u • x + (1 - u) • y : Coord 3) 1 ^ 2 + (u • x + (1 - u) • y : Coord 3) 2 ^ 2 < b.radius
      rw [hcomb, hcomb]
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simpa using hy1
      · nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x 1 - y 1)),
          mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x 2 - y 2)),
          mul_lt_mul_of_pos_left hx1 hu', mul_le_mul_of_nonneg_left hy1.le hv]
  | inr b => exact convex_ball _ _

theorem boxMap_mem {x : Coord 3} (hx : x ∈ boxDomain i) : boxMap i x ∈ (boxCoord i).target := by
  cases i with
  | inl b =>
    refine b.subset _ (by simpa [boxMap, sq_eq_pt] using hx.1) ?_
    show WebAtlas.sq x 1 ^ 2 + WebAtlas.sq x 2 ^ 2 < b.radius ^ 2
    simp only [sq_eq_pt, pt_one, pt_two]
    nlinarith [hx.2, sq_nonneg (x 1), sq_nonneg (x 2)]
  | inr b => exact b.subset hx

theorem boxMap_eq_iff (x y : Coord 3) :
    boxMap i x = boxMap i y ↔ ∃ s ∈ signGroup (boxAxes i), y = signAct s x := by
  cases i with
  | inl _ => exact WebAtlas.sq_eq_iff x y
  | inr _ =>
    simp only [boxMap, boxAxes, signGroup_empty, exists_eq_left]
    exact ⟨fun h => by ext k; simp [signAct, h], fun h => by ext k; simp [signAct, h]⟩

theorem stable_boxDomain {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (boxAxes i)) :
    MapsTo (signAct s) (boxDomain i) (boxDomain i) := by
  cases i with
  | inl b =>
    intro x hx
    have h0 : s 0 = 1 := hs.1 0 (by simp [boxAxes])
    have hsq : ∀ k, ((s k : ℤ) : ℝ) ^ 2 = 1 := fun k => by
      rw [pow_two, WebAtlas.sign_mul_self']
    simpa [boxDomain, signAct, h0, mul_pow, hsq] using hx
  | inr b =>
    intro x hx
    obtain rfl := signGroup_empty.1 hs
    simpa [show signAct (1 : Fin 3 → ℤˣ) x = x by ext k; simp [signAct]] using hx

theorem boxChart_mem_iff {x : Coord 3} (hx : x ∈ boxDomain i) :
    boxChart i x ∈ K ↔ ¬ IsFree (boxAxes i) x := by
  cases i with
  | inl b =>
    have h : WebAtlas.sq x ∈ b.φ.target := boxMap_mem (.inl b) hx
    rw [show boxAxes (.inl b) = ({1, 2} : Finset (Fin 3)) from rfl, isFree_axes_iff, not_not]
    show b.φ.symm (WebAtlas.sq x) ∈ K ↔ _
    refine (b.mem_iff _ (b.φ.map_target h)).trans ?_
    show b.φ (b.φ.symm (WebAtlas.sq x)) 1 = 0 ∧ b.φ (b.φ.symm (WebAtlas.sq x)) 2 = 0 ↔ _
    rw [b.φ.right_inv h]
    constructor
    · rintro ⟨h1, h2⟩
      have : wCoord (WebAtlas.sq x) = 0 := by
        apply Complex.ext <;> simp [h1, h2]
      rw [wCoord_sq, sq_eq_zero_iff] at this
      exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
    · rintro ⟨h1, h2⟩
      simp [sq_eq_pt, h1, h2]
  | inr b =>
    refine iff_of_false (b.notMem x hx) (not_not.2 ?_)
    exact WebAtlas.isFree_iff.2 fun i hi => by simp [boxAxes] at hi

theorem det_fderiv_boxMap_pos {x : Coord 3} (hx : IsFree (boxAxes i) x) :
    0 < (fderiv ℝ (boxMap i) x).det := by
  cases i with
  | inl _ =>
    rw [show boxMap (.inl _) = WebAtlas.sq from rfl, det_fderiv_sq]
    rcases not_and_or.1 ((isFree_axes_iff x).1 hx) with h | h <;> positivity
  | inr _ =>
    rw [show boxMap (.inr _) = fun x : Coord 3 => x from rfl, fderiv_fun_id]
    simp [ContinuousLinearMap.det]

theorem contMDiffOn_boxChart : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (boxChart i) (boxDomain i) :=
  (isPos_boxCoord i).smooth_symm.comp (contDiff_boxMap i).contMDiff.contMDiffOn
    fun _ hx => boxMap_mem i hx

theorem bijective_mfderiv_boxChart {x : Coord 3} (hx : x ∈ boxDomain i)
    (hf : IsFree (boxAxes i) x) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x) := by
  have h := isPos_boxCoord i
  have hdet : (fderiv ℝ (boxMap i) x).det ≠ 0 := (det_fderiv_boxMap_pos i hf).ne'
  have hbij : Function.Bijective (fderiv ℝ (boxMap i) x) :=
    (LinearMap.equivOfDetNeZero _ hdet).bijective
  rw [show boxChart i = (boxCoord i).symm ∘ boxMap i from rfl, mfderiv_comp x
    ((h.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((boxCoord i).open_target.mem_nhds (boxMap_mem i hx)))
    ((contDiff_boxMap i).differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
  exact (bijective_mfderiv_symm h.smooth h.smooth_symm (boxMap_mem i hx)).comp hbij

/-- The changes of charts lift to smooth maps. -/
theorem exists_boxLift (j : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3} (hx : x ∈ boxDomain i)
    {y : Coord 3} (hy : y ∈ boxDomain j) (he : boxChart i x = boxChart j y) :
    ∃ (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3), IsOpen U ∧ x ∈ U ∧ U ⊆ boxDomain i ∧ ψ x = y ∧
      MapsTo ψ U (boxDomain j) ∧ ContDiffOn ℝ ∞ ψ U ∧
        ∀ r ∈ U, boxChart j (ψ r) = boxChart i r := by
  let V := boxDomain i ∩ boxChart i ⁻¹' (boxCoord j).source
  have hV : IsOpen V :=
    (contMDiffOn_boxChart i).continuousOn.isOpen_inter_preimage (isOpen_boxDomain i)
      (boxCoord j).open_source
  let Z : Coord 3 → Coord 3 := fun r => boxCoord j (boxChart i r)
  have hZ : ContDiffOn ℝ ∞ Z V := contMDiffOn_iff_contDiffOn.1
    ((isPos_boxCoord j).smooth.comp ((contMDiffOn_boxChart i).mono inter_subset_left)
      fun r hr => hr.2)
  have hxV : x ∈ V := ⟨hx, by
    show boxChart i x ∈ (boxCoord j).source
    rw [he]
    exact (boxCoord j).map_target (boxMap_mem j hy)⟩
  have hZx : Z x = boxMap j y := by
    show boxCoord j (boxChart i x) = _
    rw [he, boxChart, (boxCoord j).right_inv (boxMap_mem j hy)]
  suffices h : ∃ ψ : Coord 3 → Coord 3, ψ x = y ∧ WebAtlas.SmoothNear ψ x ∧
      ∀ᶠ r in 𝓝 x, boxMap j (ψ r) = Z r by
    obtain ⟨ψ, hψx, hψs, hψe⟩ := h
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (((hψs.and hψe).and
      (hV.mem_nhds hxV)).and (hψs.contDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_boxDomain j).mem_nhds (hψx ▸ hy))))
    refine ⟨U, ψ, hUo, hxU, fun r hr => (hU r hr).1.2.1, hψx, fun r hr => (hU r hr).2,
      fun r hr => ((hU r hr).1.1.1).contDiffWithinAt, fun r hr => ?_⟩
    show (boxCoord j).symm (boxMap j (ψ r)) = boxChart i r
    rw [(hU r hr).1.1.2]
    exact (boxCoord j).left_inv (hU r hr).1.2.2
  cases j with
  | inr b =>
    exact ⟨Z, hZx, WebAtlas.SmoothNear.of_contDiffOn hV hZ hxV, Eventually.of_forall fun _ => rfl⟩
  | inl b =>
    have hlast : ∀ r ∈ V, Z r 1 = f (boxChart i r) ∧ Z r 2 = g (boxChart i r) := fun r hr =>
      b.coord _ hr.2
    -- the lift is given by a square root of the transverse coordinate
    suffices h : ∃ d : Coord 3 → ℂ, WebAtlas.SmoothNear d x ∧ d x = wCoord y ∧
        ∀ᶠ r in 𝓝 x, d r ^ 2 = wCoord (Z r) by
      obtain ⟨d, hds, hdx, hde⟩ := h
      have hψ : WebAtlas.SmoothNear (fun r => pt (Z r 0) (d r).re (d r).im) x := by
        filter_upwards [hds, hV.mem_nhds hxV] with r hr hrV
        refine contDiffAt_euclidean.2 fun k => ?_
        fin_cases k
        · exact contDiffAt_euclidean.1 (hZ.contDiffAt (hV.mem_nhds hrV)) 0
        · exact Complex.reCLM.contDiff.contDiffAt.comp r hr
        · exact Complex.imCLM.contDiff.contDiffAt.comp r hr
      refine ⟨_, ?_, hψ, hde.mono fun r hr => ?_⟩
      · ext k
        fin_cases k
        · show Z x 0 = y 0
          rw [hZx]
          rfl
        · show (d x).re = y 1
          simp [hdx]
        · show (d x).im = y 2
          simp [hdx]
      · have h1 := congrArg Complex.re hr
        have h2 := congrArg Complex.im hr
        simp [pow_two] at h1 h2
        ext k
        fin_cases k <;> simp [boxMap, sq_eq_pt]
        · linarith
        · linarith
    cases i with
    | inl a =>
      have hsq : ∀ r ∈ V, wCoord (Z r) = wCoord r ^ 2 := fun r hr => by
        have h := boxMap_mem (.inl a) hr.1
        obtain ⟨e1, e2⟩ := a.coord _ (a.φ.map_target h)
        rw [a.φ.right_inv h] at e1 e2
        rw [← wCoord_sq]
        apply Complex.ext
        · simp [(hlast r hr).1]
          exact e1.symm
        · simp [(hlast r hr).2]
          exact e2.symm
      have hxy : wCoord x ^ 2 = wCoord y ^ 2 := by
        rw [← hsq x hxV, hZx]
        exact wCoord_sq y
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy with e | e
      · exact ⟨fun r => wCoord r, WebAtlas.SmoothNear.of_contDiff wCoord.contDiff, e,
          eventually_of_mem (hV.mem_nhds hxV) fun r hr => (hsq r hr).symm⟩
      · exact ⟨fun r => -wCoord r, WebAtlas.SmoothNear.of_contDiff wCoord.contDiff.neg,
          by simp [e], eventually_of_mem (hV.mem_nhds hxV) fun r hr => by simp [(hsq r hr)]⟩
    | inr a =>
      have hne : wCoord (Z x) ≠ 0 := by
        intro h0
        rw [hZx, show boxMap (.inl b) y = WebAtlas.sq y from rfl, wCoord_sq, sq_eq_zero_iff] at h0
        have : ¬ IsFree (boxAxes (.inl b : LinkBox o K f g ⊕ FreeBox o K)) y := by
          rw [show boxAxes (.inl b) = ({1, 2} : Finset (Fin 3)) from rfl, isFree_axes_iff, not_not]
          exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩
        exact a.notMem x hx (show boxChart (.inr a : LinkBox o K f g ⊕ FreeBox o K) x ∈ K by
          rw [he]; exact (boxChart_mem_iff (.inl b) hy).2 this)
      obtain ⟨d, hd, hdne, hde⟩ := WebAtlas.exists_smooth_sqrt
        (c := fun r => wCoord (Z r)) (x := x)
        (WebAtlas.SmoothNear.of_contDiffOn hV (wCoord.contDiff.comp_contDiffOn hZ) hxV) hne
      have hdy : d x ^ 2 = wCoord y ^ 2 := by
        rw [hde.self_of_nhds, hZx]
        exact wCoord_sq y
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdy with e | e
      · exact ⟨d, hd, e, hde⟩
      · exact ⟨fun r => -d r, hd.map contDiff_neg, by simp [e],
          hde.mono fun r hr => by simpa using hr⟩

omit i

/-- The boxes that cover give a bifold atlas. -/
def linkAtlas (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K,
    ∃ x ∈ boxDomain i, boxChart i x = p) : BifoldAtlas 3 (𝓡 3) Y K where
  Index := LinkBox o K f g ⊕ FreeBox o K
  axes := boxAxes
  card_axes i := (Finset.card_le_univ _).trans (by simp)
  domain := boxDomain
  isOpen_domain := isOpen_boxDomain
  stable_domain i _ hs := stable_boxDomain i hs
  chart := boxChart
  continuousOn_chart i := (contMDiffOn_boxChart i).continuousOn
  isOpen_image i U hU hsub := by
    rw [show boxChart i = (boxCoord i).symm ∘ boxMap i from rfl, image_comp]
    exact (boxCoord i).isOpen_image_symm_of_subset_target (isOpenMap_boxMap i U hU)
      (image_subset_iff.2 fun x hx => boxMap_mem i (hsub hx))
  chart_eq_iff i x hx y hy := by
    rw [← boxMap_eq_iff i]
    exact ⟨fun h => (boxCoord i).symm.injOn (boxMap_mem i hx) (boxMap_mem i hy) h,
      fun h => congrArg (boxCoord i).symm h⟩
  chart_mem_iff i _ hx := boxChart_mem_iff i hx
  exists_chart := hcov
  contMDiffAt_chart i _ hx _ :=
    (contMDiffOn_boxChart i).contMDiffAt ((isOpen_boxDomain i).mem_nhds hx)
  bijective_mfderiv i _ hx hf := bijective_mfderiv_boxChart i hx hf
  exists_lift i j _ hx _ hy he := exists_boxLift i j hx hy he

/-- At the regular points the charts of the boxes carry the standard orientation to the given
one. -/
theorem frameSign_linkAtlas (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K,
    ∃ x ∈ boxDomain i, boxChart i x = p) (i : (linkAtlas hcov).Index) (x : Coord 3)
    (hx : (linkAtlas hcov).IsRegularPoint i x) :
    Manifold.frameSign (o.toFun ((linkAtlas hcov).chart i x))
      (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) ((linkAtlas hcov).chart i) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  have h := isPos_boxCoord (o := o) (K := K) (f := f) (g := g) i
  have ht := boxMap_mem i hx.1
  have hpos := det_fderiv_boxMap_pos i hx.2
  have hs := sign_comp o (g := (boxCoord i).symm) (g' := boxChart i) (ψ := boxMap i) (r := x)
    (Eventually.of_forall fun _ => rfl)
    ((h.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((boxCoord i).open_target.mem_nhds ht))
    (bijective_mfderiv_symm h.smooth h.smooth_symm ht)
    ((contDiff_boxMap i).differentiable (by simp) x) hpos.ne'
  rw [h.pos _ ht, mul_one, sign_pos hpos] at hs
  simp only [sgnAt, stdBasis_apply] at hs
  exact hs

/-- Near a point of the link the two functions are the last coordinates of a box around it. -/
theorem exists_linkBox {n : ℕ} {γ : Fin n → ℝ → Y} (hK : ∀ y ∈ K, f y = 0 ∧ g y = 0)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {p : Y} (hp : p ∈ K)
    {φ : OpenPartialHomeomorph Y (Coord 3)} (hφ : IsStraightChart o K γ φ) (hpφ : p ∈ φ.source)
    (hpos : 0 < partialDeriv f φ (φ p) 1 * partialDeriv g φ (φ p) 2 -
      partialDeriv f φ (φ p) 2 * partialDeriv g φ (φ p) 1) :
    ∃ (b : LinkBox o K f g) (x : Coord 3), x ∈ boxDomain (.inl b : LinkBox o K f g ⊕ FreeBox o K) ∧
      boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) x = p := by
  let G : Coord 3 → Coord 3 := fun r => pt (r 0) (f (φ.symm r)) (g (φ.symm r))
  have hG : ContDiffOn ℝ ∞ G φ.target := by
    refine contDiffOn_euclidean.2 fun k => ?_
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
    · exact hφ.toIsPosChart.contDiffOn_comp_symm hf
    · exact hφ.toIsPosChart.contDiffOn_comp_symm hg
  have hdG : ∀ r ∈ φ.target, (fderiv ℝ G r).det = partialDeriv f φ r 1 * partialDeriv g φ r 2 -
      partialDeriv f φ r 2 * partialDeriv g φ r 1 := by
    intro r hr
    have hd : DifferentiableAt ℝ G r :=
      (hG.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds hr)
    have key : ∀ k v, fderiv ℝ G r v k = fderiv ℝ (fun y => G y k) r v := fun k v => by
      rw [show (fun y => G y k) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ G from rfl,
        fderiv_comp r (EuclideanSpace.proj k).differentiableAt hd, ContinuousLinearMap.fderiv]
      rfl
    have k0 : ∀ v, fderiv ℝ G r v 0 = v 0 := fun v => by
      rw [key, show (fun y => G y 0) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) from rfl,
        ContinuousLinearMap.fderiv]
      rfl
    have k1 : ∀ b, fderiv ℝ G r (EuclideanSpace.single b 1) 1 = partialDeriv f φ r b := fun b => by
      rw [key]
      rfl
    have k2 : ∀ b, fderiv ℝ G r (EuclideanSpace.single b 1) 2 = partialDeriv g φ r b := fun b => by
      rw [key]
      rfl
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, k0, k1, k2]
  set r₀ := φ p with hr₀def
  have hr₀ : r₀ ∈ φ.target := φ.map_source hpφ
  have hdiff : WebAtlas.IsDiffeoAt G r₀ := by
    refine ⟨WebAtlas.SmoothNear.of_contDiffOn φ.open_target hG hr₀, ?_⟩
    exact (LinearMap.equivOfDetNeZero _
      (by rw [← ContinuousLinearMap.det, hdG r₀ hr₀]; exact hpos.ne')).bijective
  obtain ⟨e, he, hr₀e, hed, hedsymm⟩ := hdiff.exists_chart
  have hWo : IsOpen (φ.target ∩ (fun r => (fderiv ℝ G r).det) ⁻¹' Ioi 0) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hG.continuousOn_fderiv_of_isOpen φ.open_target (by simp))).isOpen_inter_preimage
      φ.open_target isOpen_Ioi
  let P : Coord 3 → Coord 3 := fun r => EuclideanSpace.single 0 (r 0)
  let W := φ.target ∩ (fun r => (fderiv ℝ G r).det) ⁻¹' Ioi 0
  let W' := (e.source ∩ W) ∩ P ⁻¹' (e.source ∩ W)
  have hW' : IsOpen W' := (e.open_source.inter hWo).inter
    ((e.open_source.inter hWo).preimage contDiff_axisProj.continuous)
  obtain ⟨e1, e2⟩ := (hφ.mem_iff p hpφ).1 hp
  have hPr₀ : P r₀ = r₀ := by ext k; fin_cases k <;> simp [P, hr₀def, e1, e2]
  have hr₀W : r₀ ∈ W' := by
    have h : r₀ ∈ e.source ∩ W := ⟨hr₀e, hr₀, by
      show 0 < (fderiv ℝ G r₀).det
      rw [hdG r₀ hr₀]
      exact hpos⟩
    exact ⟨h, by rw [mem_preimage, hPr₀]; exact h⟩
  let e' := e.restrOpen W' hW'
  let ψ := φ.trans e'
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ ψ.source := by
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e'.source := fun r hr => by
      have h : ContDiffAt ℝ ∞ e r := (hed r hr.1).smooth.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall he)
      exact h.contMDiffAt.contMDiffWithinAt
    exact h1.comp (hφ.smooth.mono fun y hy => hy.1) fun y hy => hy.2
  have hsm' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ.symm ψ.target := by
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := fun r hr =>
      (hedsymm r hr).smooth.contDiffAt.contMDiffAt.contMDiffWithinAt
    exact hφ.smooth_symm.comp (h1.mono fun r hr => hr.1.1) fun r hr => hr.2
  have hψpos : IsPosChart o ψ := by
    refine ⟨hsm, hsm', fun s hs => ?_⟩
    have hes : e.symm s ∈ W' := hs.1.2
    have hdpos : 0 < (fderiv ℝ e.symm s).det := by
      have hev : (fun r => G (e.symm r)) =ᶠ[𝓝 s] fun r => r := by
        filter_upwards [e.open_target.mem_nhds hs.1.1] with r hr
        rw [← he]
        exact e.right_inv hr
      have hpos' : 0 < (fderiv ℝ G (e.symm s)).det := hes.1.2.2
      have h := congrArg ContinuousLinearMap.det (hev.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_fun_id, fderiv_fun_comp (g := G) s (hed _ (e.map_target hs.1.1)).differentiableAt
        (hedsymm s hs.1.1).differentiableAt, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.det] at h
      simp only [ContinuousLinearMap.det] at hpos' ⊢
      replace h := h.trans (by simp : LinearMap.det ((ContinuousLinearMap.id ℝ (Coord 3)) :
        Coord 3 →ₗ[ℝ] Coord 3) = 1)
      exact (pos_iff_pos_of_mul_pos (h ▸ one_pos)).1 hpos'
    have h := sign_comp o (g := φ.symm) (g' := ψ.symm) (ψ := e.symm) (r := s)
      (Eventually.of_forall fun _ => rfl)
      ((hφ.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
        (φ.open_target.mem_nhds hs.2))
      (bijective_mfderiv_symm hφ.smooth hφ.smooth_symm hs.2)
      (hedsymm s hs.1.1).differentiableAt hdpos.ne'
    rw [h, show sgnAt o φ.symm (e.symm s) = 1 from hφ.pos _ hs.2, sign_pos hdpos]
    simp
  have hval : ∀ y ∈ ψ.source, ψ y = pt (φ y 0) (f y) (g y) := fun y hy => by
    show e (φ y) = _
    rw [he]
    show pt (φ y 0) (f (φ.symm (φ y))) (g (φ.symm (φ y))) = _
    rw [φ.left_inv hy.1]
  have hmem : ∀ y ∈ ψ.source, y ∈ K ↔ ψ y 1 = 0 ∧ ψ y 2 = 0 := by
    intro y hy
    rw [hval y hy, pt_one, pt_two]
    refine ⟨hK y, fun ⟨h1, h2⟩ => ?_⟩
    have hW : φ y ∈ W' := hy.2.2
    have hPK : φ.symm (P (φ y)) ∈ K :=
      (single_mem_target hφ hW.2.2.1 (by simp [P]) (by simp [P])).2
    have heq : e (φ y) = e (P (φ y)) := by
      rw [he, he]
      show pt _ _ _ = pt _ _ _
      rw [φ.left_inv hy.1, h1, h2, (hK _ hPK).1, (hK _ hPK).2]
      simp [P]
    have h := e.injOn hW.1.1 hW.2.1 heq
    rw [hφ.mem_iff y hy.1, h]
    simp [P]
  have hpψ : p ∈ ψ.source := ⟨hpφ, hr₀e, hr₀W⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ p) (ψ.map_source hpψ)
  have hψp : ψ p = pt (φ p 0) 0 0 := by rw [hval p hpψ, (hK p hp).1, (hK p hp).2]
  let b : LinkBox o K f g :=
    { φ := ψ
      isPos := hψpos
      coord := fun y hy => by rw [hval y hy]; simp
      mem_iff := hmem
      mid := φ p 0
      radius := ε / 2
      radius_pos := by positivity
      subset := fun r h0 h12 => hball <| by
        rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε, hψp, Fin.sum_univ_three]
        simp only [pt_zero, pt_one, pt_two, Real.dist_eq, sq_abs, sub_zero]
        have : (r 0 - φ p 0) ^ 2 < (ε / 2) ^ 2 := by
          rw [sq_lt_sq, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
          exact h0
        nlinarith }
  refine ⟨b, pt (φ p 0) 0 0, ⟨by simp [b, pt, hε], by simp [b, pt, hε]⟩, ?_⟩
  show ψ.symm (WebAtlas.sq (pt (φ p 0) 0 0)) = p
  rw [show WebAtlas.sq (pt (φ p 0) 0 0) = ψ p by
    rw [hψp, sq_eq_pt]
    ext k
    fin_cases k <;> simp]
  exact ψ.left_inv hpψ

/-- Around a link two smooth functions give boxes that, with balls off it, cover the manifold. -/
theorem exists_boxCover [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {K : Set Y}
    (hK : InstantonFloer.IsSmoothLink K) :
    ∃ f g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧
      ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p := by
  obtain ⟨f, g, n, γ, hf, hg, hzero, htr⟩ := exists_transverse (o := o) hK
  have hKc : IsClosed K := by
    obtain ⟨m, e, he, -, hU⟩ := hK
    exact hU ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  refine ⟨f, g, hf, hg, fun p => ?_⟩
  by_cases hp : p ∈ K
  · obtain ⟨φ, hφ, hpφ, hpos⟩ := htr p hp
    obtain ⟨b, x, hx, e⟩ := exists_linkBox hzero hf hg hp hφ hpφ hpos
    exact ⟨.inl b, x, hx, e⟩
  · obtain ⟨φ, hφ, hpφ, -, -⟩ := exists_isPosChart (o := o)
      (contMDiffOn_chart (x := p)) (contMDiffOn_chart_symm (x := p)) (mem_chart_source _ p) 0
    have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' Kᶜ) :=
      φ.isOpen_inter_preimage_symm hKc.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (φ p)
      ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hp⟩
    exact ⟨.inr ⟨φ, hφ, φ p, ε, fun r hr => (hball hr).1, fun r hr => (hball hr).2⟩, φ p,
      Metric.mem_ball_self hε, φ.left_inv hpφ⟩

/-- Bump functions give the atlas of covering boxes a metric. -/
theorem nonempty_metric_linkAtlas [T2Space Y] [CompactSpace Y]
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p) :
    Nonempty (BifoldMetric (linkAtlas hcov)) := by
  let A := linkAtlas hcov
  -- bump functions in the charts
  have hbump : ∀ p : Y, ∃ (i : A.Index) (χ : C^(⊤ : ℕ∞)⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯),
      (∀ q, 0 ≤ χ q) ∧ χ p = 1 ∧ tsupport χ ⊆ A.chart i '' A.domain i := by
    intro p
    obtain ⟨i, x, hx, e⟩ := A.exists_chart p
    have ho : IsOpen (A.chart i '' A.domain i) :=
      A.isOpen_image i _ (A.isOpen_domain i) subset_rfl
    obtain ⟨χ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
      ho.isClosed_compl (isClosed_singleton (x := p))
      (disjoint_singleton_right.2 fun h => h ⟨x, hx, e⟩)
    refine ⟨i, χ, fun q => (h01 q).1, h1.self_of_nhdsSet p rfl, fun q hq => ?_⟩
    by_contra hq'
    obtain ⟨U, hUo, hsub, hU⟩ := eventually_nhdsSet_iff_exists.1 h0
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.eventually_of_mem (hUo.mem_nhds (hsub hq')) hU)) hq
  choose idx χ hχ0 hχ1 hχs using hbump
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => χ p ⁻¹' Ioi 0)
    (fun p => isOpen_Ioi.preimage (χ p).contMDiff.continuous)
    fun p _ => mem_iUnion.2 ⟨p, by simp [hχ1 p]⟩
  refine WebAtlas.nonempty_metric A (ι := t) (fun a => idx a) (fun a => χ a)
    (fun a => hχ0 a) (fun p => ?_) (fun a => hχs a) fun a i => contMDiffOn_iff_contDiffOn.1
      ((χ a).contMDiff.comp_contMDiffOn (contMDiffOn_boxChart i))
  obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact ⟨⟨q, hqt⟩, hq⟩

end GaugeAnalysis.TwistedLinkAtlas

end
