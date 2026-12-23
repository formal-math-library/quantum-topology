/-
The legs of the coupon in a foot in the coordinates of a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameFigure
import Canon.Lemmas.FurtherNotions.KirbyValue.HookCurves
import Canon.Lemmas.FurtherNotions.KirbyValue.InsideCone

/-!
# The legs of a coupon in a box

The ball of an upright foot of a 1-handle contains a box round the coupon.  The coupon has two legs
in this ball: either both are vertical, or one of them is vertical and the other one is turned round
the coupon.  Outside of the box the legs are the same.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsCrossFrame`: the frames of two vertical legs.
* `FurtherNotions.RelativeHandlebody.IsHookFrame`: the frames of a vertical leg and a turned one.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHookAngle.map_footBox`: the drawing of the coupon with a turned
  leg, in the ball of the foot.
* `FurtherNotions.RelativeHandlebody.isHookFrame_iff_isCrossFrame`: outside of the box the legs agree.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {φ : AttachingMap} {e : Bool} {r₀ H : ℝ} {β : ℝ → ℝ} {μ : ℝ} {d : Bool → Bool}

/-- An upright foot maps the mirror image of a vector to a multiple of the vector, from its centre.
-/
theorem IsUprightFoot.apply_mirror (hφ : IsUprightFoot φ e r₀) {v : Space} (hv : ‖v‖ ≤ 2) :
    φ e (mirror e v) = φ e 0 + r₀ • v := by
  rw [hφ.2 (mirror e v) (mem_closedBall_zero_iff.2 ((norm_mirror e v).trans_le hv)), mirror_mirror]

/-- The box in the ball of an upright foot. -/
theorem footBox_eq (hφ : IsUprightFoot φ e r₀) (H : ℝ) {q : ℝ × ℝ × ℝ} (hq : ‖footBoxPoint q‖ ≤ 2) :
    footBox H (φ e 0) r₀ q = toCube H (φ e (mirror e (footBoxPoint q))) := by
  rw [hφ.apply_mirror hq, footBox]

/-! ### The frames of the legs -/

/-- The directions of the two legs. -/
def hookDirection (e : Bool) (d : Bool → Bool) (i : Fin 2) : Bool :=
  if i = turnedRibbon e then !d false else d true

/-- The frames of the coupon with one vertical and one turned leg. -/
def IsHookFrame (φ : AttachingMap) (e : Bool) (β : ℝ → ℝ) (d : Bool → Bool) (I : Set ℝ)
    (p τ ν : Space) : Prop :=
  ∃ x ∈ I, ν = EuclideanSpace.single 1 (-1) ∧
    (p = φ e (EuclideanSpace.single 2 x) ∧ τ = EuclideanSpace.single 2 (outward (d true)) ∨
      p = φ e (turnedLeg β x) ∧ τ = -outward (d false) • mirror e (deriv (turnedLeg β) x))

/-- The frames of the coupon with two vertical legs. -/
def IsCrossFrame (φ : AttachingMap) (e : Bool) (d : Bool → Bool) (I : Set ℝ) (p τ ν : Space) :
    Prop :=
  ∃ top : Bool, ∃ x ∈ I, p = φ e (EuclideanSpace.single 2 (outward top * x)) ∧
    τ = EuclideanSpace.single 2 (outward (d top)) ∧ ν = EuclideanSpace.single 1 (-1)

/-- The frames of the coupon with a turned leg are the frames of its two legs. -/
theorem isHookFrame_iff (hβ : ContDiff ℝ ∞ β) {I : Set ℝ} {p τ ν : Space} :
    IsHookFrame φ e β d I p τ ν ↔ ∃ i : Fin 2, ∃ x ∈ I, p = φ e (mirror e (footLeg β e i x)) ∧
      τ = outward (hookDirection e d i) • deriv (footLeg β e i) x ∧
        ν = EuclideanSpace.single 1 (-1) := by
  have e1 : ∀ x, mirror e (footLeg β e (turnedRibbon e) x) = turnedLeg β x := fun x => by
    rw [footLeg, if_pos rfl, mirror_mirror]
  have e2 : ∀ x, mirror e (footLeg β e (turnedRibbon !e) x) = EuclideanSpace.single 2 x :=
    fun x => by rw [footLeg, if_neg (ne_turnedRibbon_iff.2 rfl), mirror_mirror]
  have e3 : ∀ x, outward (hookDirection e d (turnedRibbon e)) •
      deriv (footLeg β e (turnedRibbon e)) x =
        -outward (d false) • mirror e (deriv (turnedLeg β) x) := fun x => by
    have h1 : HasDerivAt (footLeg β e (turnedRibbon e)) (mirror e (deriv (turnedLeg β) x)) x := by
      have h2 := (((contDiff_mirror e).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x
        ((contDiff_turnedLeg hβ).differentiable (by simp) x).hasDerivAt
      rw [fderiv_mirror] at h2
      refine h2.congr_of_eventuallyEq (.of_forall fun x => ?_)
      rw [footLeg, if_pos rfl]
      rfl
    rw [h1.deriv, hookDirection, if_pos rfl]
    cases d false <;> simp [outward]
  have e4 : ∀ x, outward (hookDirection e d (turnedRibbon !e)) •
      deriv (footLeg β e (turnedRibbon !e)) x = EuclideanSpace.single 2 (outward (d true)) :=
    fun x => by
      have h1 : HasDerivAt (footLeg β e (turnedRibbon !e)) (EuclideanSpace.single 2 1) x := by
        have h2 := (hasDerivAt_id x).smul_const (EuclideanSpace.single 2 1 : Space)
        rw [one_smul] at h2
        refine h2.congr_of_eventuallyEq (.of_forall fun x => ?_)
        rw [footLeg, if_neg (ne_turnedRibbon_iff.2 rfl)]
        ext j
        fin_cases j <;> simp [mirror]
      rw [h1.deriv, hookDirection, if_neg (ne_turnedRibbon_iff.2 rfl)]
      ext j
      simp
  constructor
  · rintro ⟨x, hx, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨turnedRibbon !e, x, hx, by rw [e2], (e4 x).symm, rfl⟩
    · exact ⟨turnedRibbon e, x, hx, by rw [e1], (e3 x).symm, rfl⟩
  · rintro ⟨i, x, hx, rfl, rfl, rfl⟩
    obtain rfl | rfl : i = turnedRibbon e ∨ i = turnedRibbon !e :=
      (em _).imp_right ne_turnedRibbon_iff.1
    · exact ⟨x, hx, rfl, Or.inr ⟨by rw [e1], e3 x⟩⟩
    · exact ⟨x, hx, rfl, Or.inl ⟨by rw [e2], e4 x⟩⟩

/-- Far from the centre the turned leg is vertical. -/
theorem isHookFrame_iff_isCrossFrame (h : IsHookAngle β μ) {I : Set ℝ} (hI : I ⊆ Ioi (141 / 100))
    {p τ ν : Space} : IsHookFrame φ e β d I p τ ν ↔ IsCrossFrame φ e d I p τ ν := by
  have h1 : ∀ x ∈ I, turnedLeg β =ᶠ[𝓝 x] fun y => EuclideanSpace.single 2 (-y) := fun x hx => by
    filter_upwards [lt_mem_nhds (hI hx)] with y hy
    ext j
    fin_cases j <;> simp [turnedLeg, h.eq_zero hy.le]
  have h2 : ∀ x ∈ I, -outward (d false) • mirror e (deriv (turnedLeg β) x) =
      EuclideanSpace.single 2 (outward (d false)) := fun x hx => by
    have h3 := (hasDerivAt_neg x).smul_const (EuclideanSpace.single 2 1 : Space)
    rw [(h3.congr_of_eventuallyEq ((h1 x hx).trans (.of_forall fun y => by
      ext j
      fin_cases j <;> simp))).deriv]
    ext j
    fin_cases j <;> simp [mirror]
  constructor
  · rintro ⟨x, hx, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨true, x, hx, by simp [outward], rfl, rfl⟩
    · exact ⟨false, x, hx, by simp [outward, (h1 x hx).self_of_nhds], h2 x hx, rfl⟩
  · rintro ⟨top, x, hx, rfl, rfl, rfl⟩
    cases top
    · exact ⟨x, hx, rfl, Or.inr ⟨by simp [outward, (h1 x hx).self_of_nhds], (h2 x hx).symm⟩⟩
    · exact ⟨x, hx, rfl, Or.inl ⟨by simp [outward], rfl⟩⟩

/-! ### Points of the box -/

/-- The points of the ball of the foot that lie in the box. -/
theorem mem_footBox_iff (hφ : IsUprightFoot φ e r₀) (hH : 0 < H) {v : Space} (hv : ‖v‖ ≤ 2) :
    toCube H (φ e v) ∈ footBox H (φ e 0) r₀ '' Icc 0 1 ↔
      ∃ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footBoxPoint q = mirror e v := by
  have h1 : φ e v = φ e 0 + r₀ • mirror e v := hφ.2 v (mem_closedBall_zero_iff.2 hv)
  refine exists_congr fun q => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := congrArg (fromCube H) h
    rw [footBox, fromCube_toCube hH, fromCube_toCube hH, h1, add_right_inj] at h2
    exact smul_right_injective _ hφ.1.ne' h2
  · rw [footBox, h1, h]

/-- The points over the centre of the foot. -/
theorem footBoxPoint_middle (s : ℝ) :
    footBoxPoint (1 / 2, 1 / 2, s) = EuclideanSpace.single 2 (141 / 100 * (2 * s - 1)) := by
  ext j
  fin_cases j
  · simp [footBoxPoint]
  · simp [footBoxPoint]
  · show boxHeight (141 / 100 * (2 * (1 / 2) - 1)) _ = _
    rw [show (141 / 100 * (2 * (1 / 2) - 1) : ℝ) = 0 by norm_num, boxHeight_zero]
    simp

/-- On the vertical line through the centre of an upright foot the box reaches as far as
`141 / 100`. -/
theorem mem_footBox_single_iff (hφ : IsUprightFoot φ e r₀) (hH : 0 < H) (top : Bool) {x : ℝ}
    (hx : x ∈ Ico (1 : ℝ) 2) : toCube H (φ e (EuclideanSpace.single 2 (outward top * x))) ∈
      footBox H (φ e 0) r₀ '' Icc 0 1 ↔ x ≤ 141 / 100 := by
  have h1 : |outward top * x| = x := by
    cases top <;> simp [outward, abs_of_pos (zero_lt_one.trans_le hx.1)]
  rw [mem_footBox_iff hφ hH (by
    rw [PiLp.norm_single, Real.norm_eq_abs, h1]
    exact hx.2.le)]
  constructor
  · rintro ⟨q, ⟨⟨-, -, h2⟩, -, -, h3⟩, h⟩
    have h4 : boxHeight (141 / 100 * (2 * q.2.1 - 1)) (141 / 100 * (2 * q.2.2 - 1)) =
        outward top * x := by
      rw [mirror_single_two] at h
      exact (congrArg (fun v : Space => v 2) h).trans (by simp)
    have h5 := abs_boxHeight_le (141 / 100 * (2 * q.2.1 - 1)) (141 / 100 * (2 * q.2.2 - 1))
    have h6 : |141 / 100 * (2 * q.2.2 - 1)| ≤ 141 / 100 := by
      simp only [Prod.snd_zero, Prod.snd_one] at h2 h3
      rw [abs_le]
      constructor <;> linarith
    rw [h4, h1] at h5
    exact h5.trans h6
  · intro h
    refine ⟨(1 / 2, 1 / 2, 1 / 2 + 50 / 141 * (outward top * x)), ?_, ?_⟩
    · rw [← h1, abs_le] at h
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [h.1, h.2]
    · rw [footBoxPoint_middle, mirror_single_two]
      congr 1
      ring

/-- The vertical legs inside and outside of the box. -/
theorem frameFigure_isCrossFrame {C : Type*} {X : C} (hφ : IsUprightFoot φ e r₀) (hH : 0 < H) :
    {z | z ∈ frameFigure H X (IsCrossFrame φ e d (Ico 1 2)) ∧
      z.1 ∈ footBox H (φ e 0) r₀ '' Icc 0 1} =
        frameFigure H X (IsCrossFrame φ e d (Icc 1 (141 / 100))) ∧
    {z | z ∈ frameFigure H X (IsCrossFrame φ e d (Ico 1 2)) ∧
      z.1 ∉ footBox H (φ e 0) r₀ '' Icc 0 1} =
        frameFigure H X (IsCrossFrame φ e d (Ioo (141 / 100) 2)) := by
  constructor <;> ext z <;> constructor
  · rintro ⟨⟨_, τ, ν, ⟨top, x, hx, rfl, hτ⟩, a, ha, b, hb, k, rfl⟩, hz⟩
    exact ⟨_, τ, ν, ⟨top, x, ⟨hx.1, (mem_footBox_single_iff hφ hH top hx).1 hz⟩, rfl, hτ⟩,
      a, ha, b, hb, k, rfl⟩
  · rintro ⟨_, τ, ν, ⟨top, x, hx, rfl, hτ⟩, a, ha, b, hb, k, rfl⟩
    have hx' : x ∈ Ico (1 : ℝ) 2 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
    exact ⟨⟨_, τ, ν, ⟨top, x, hx', rfl, hτ⟩, a, ha, b, hb, k, rfl⟩,
      (mem_footBox_single_iff hφ hH top hx').2 hx.2⟩
  · rintro ⟨⟨_, τ, ν, ⟨top, x, hx, rfl, hτ⟩, a, ha, b, hb, k, rfl⟩, hz⟩
    have hx' : 141 / 100 < x :=
      not_le.1 fun h => hz ((mem_footBox_single_iff hφ hH top hx).2 h)
    exact ⟨_, τ, ν, ⟨top, x, ⟨hx', hx.2⟩, rfl, hτ⟩, a, ha, b, hb, k, rfl⟩
  · rintro ⟨_, τ, ν, ⟨top, x, hx, rfl, hτ⟩, a, ha, b, hb, k, rfl⟩
    have hx' : x ∈ Ico (1 : ℝ) 2 := ⟨le_trans (by norm_num) hx.1.le, hx.2⟩
    exact ⟨⟨_, τ, ν, ⟨top, x, hx', rfl, hτ⟩, a, ha, b, hb, k, rfl⟩,
      fun h => hx.1.not_ge ((mem_footBox_single_iff hφ hH top hx').1 h)⟩

/-- The square of the coupon in the box. -/
theorem footBox_square (hφ : IsUprightFoot φ e r₀) (H : ℝ) (β : ℝ → ℝ) (d : Fin 2 → Bool)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    footBox H (φ e 0) r₀ (1 / 2, (hookCurves β e d).square (0 : Fin 1) q) =
      toCube H (φ e (couponSquare 1 e q)) := by
  have h1 := footBoxPoint_square β e d 0 hq
  have h2 := norm_couponSquare_le zero_le_one false hq
  rw [footBox_eq hφ H (by rw [h1]; linarith), h1, ← couponSquare_eq]

/-- The square of the coupon is upright. -/
theorem fderiv_footBox_square_pos (hφ : IsUprightFoot φ e r₀) (hH : 0 < H) (β : ℝ → ℝ)
    (d : Fin 2 → Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) : 0 < (fderiv ℝ (fun q =>
      footBox H (φ e 0) r₀ (1 / 2, (hookCurves β e d).square (0 : Fin 1) q)) q (0, 1)).2.2 := by
  have h1 := fderiv_toCube_couponSquare_pos hφ hH one_pos one_lt_two hq
  have h2 : DifferentiableAt ℝ (fun q => toCube H (φ e (couponSquare 1 e q))) q := by
    by_contra h2
    rw [fderiv_zero_of_not_differentiableAt h2] at h1
    exact h1.false
  have h3 : Differentiable ℝ fun q => ((1 / 2 : ℝ), (hookCurves β e d).square (0 : Fin 1) q) := by
    show Differentiable ℝ fun q : ℝ × ℝ => ((1 / 2 : ℝ),
      1 / 2 + 50 / 141 * Real.sin ((2 * q.1 - 1) * (Real.pi / 4)), 41 / 282 + 100 / 141 * q.2)
    fun_prop
  have h4 : DifferentiableAt ℝ (fun q =>
      footBox H (φ e 0) r₀ (1 / 2, (hookCurves β e d).square (0 : Fin 1) q)) q :=
    ((contDiff_footBox H (φ e 0) r₀).differentiable (by simp) _).comp q (h3 q)
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  rw [← h4.fderivWithin hu, fderivWithin_congr (fun q hq => footBox_square hφ H β d hq)
    (footBox_square hφ H β d hq), h2.fderivWithin hu]
  exact h1

end

/-! ### Drawings in the box -/

variable {C : Type u₀} [Category.{v₀} C] {φ : AttachingMap} {e : Bool} {r₀ H : ℝ}

/-- **Ribbons in the plane of the centres of the box**, in the ball of an upright foot. -/
theorem map_footBox_curve (hφ : IsUprightFoot φ e r₀) {γ : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ)
    {I : Set ℝ} (hI : ∀ s ∈ I, ‖footBoxPoint (1 / 2, γ s)‖ ≤ 2) (d : Bool) (X : C) :
    ((curveFigureOn I (fun s => ((1 / 2 : ℝ), γ s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward d) X).map (footBox H (φ e 0) r₀)).1 = frameFigure H X fun p τ ν => ∃ s ∈ I,
        p = φ e (mirror e (footBoxPoint (1 / 2, γ s))) ∧
          τ = outward d • deriv (fun s => footBoxPoint (1 / 2, γ s)) s ∧
            ν = EuclideanSpace.single 1 (-1) := by
  have hb := contDiff_footBoxPoint.differentiable (by simp)
  have h3 : ∀ q w, fderiv ℝ (footBox H (φ e 0) r₀) q w =
      r₀ • fderiv ℝ (toCube H) (φ e 0 + r₀ • footBoxPoint q) (fderiv ℝ footBoxPoint q w) := by
    intro q w
    have h4 : HasFDerivAt (footBox H (φ e 0) r₀) ((fderiv ℝ (toCube H)
        (φ e 0 + r₀ • footBoxPoint q)).comp (r₀ • fderiv ℝ footBoxPoint q)) q :=
      ((contDiff_toCube H).differentiable (by simp) _).hasFDerivAt.comp q
        (((hb q).hasFDerivAt.const_smul r₀).const_add (φ e 0))
    rw [h4.fderiv]
    simp
  have h4 : ∀ s, fderiv ℝ footBoxPoint (1 / 2, γ s) (1, 0, 0) =
      (3 / 10 : ℝ) • EuclideanSpace.single 1 (-1) := fun s => by
    have h5 := (hb (1 / 2, γ s)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, γ s)) (1 / 2)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (γ s)))
    have h6 := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).smul_const
      ((3 / 10 : ℝ) • EuclideanSpace.single 1 (-1) : Space)).const_add (footBoxPoint (1 / 2, γ s))
    rw [one_smul] at h6
    refine h5.unique (h6.congr_of_eventuallyEq (.of_forall fun x => ?_))
    ext j
    fin_cases j <;> simp [footBoxPoint]
    ring
  have h5 : ∀ s, fderiv ℝ footBoxPoint (1 / 2, γ s) (0, deriv γ s) =
      deriv (fun s => footBoxPoint (1 / 2, γ s)) s := fun s =>
    ((hb (1 / 2, γ s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hγ s).hasDerivAt)).deriv.symm
  have h6 : ∀ s ∈ I, φ e 0 + r₀ • footBoxPoint (1 / 2, γ s) =
      φ e (mirror e (footBoxPoint (1 / 2, γ s))) :=
    fun s hs => (hφ.apply_mirror (hI s hs)).symm
  have h7 : ∀ s, deriv (fun s => ((1 / 2 : ℝ), γ s)) s = (0, deriv γ s) := fun s =>
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hγ s).hasDerivAt).deriv
  have hd := outward_mul_self d
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, k, rfl⟩, rfl⟩
    refine ⟨_, _, _, ⟨s, hs, rfl, rfl, rfl⟩, a * r₀, mul_pos ha hφ.1, b * (r₀ * (3 / 10)),
      by have := hφ.1; positivity, k * r₀ * outward d, ?_⟩
    simp only [h3, h7, map_add, map_smul, h4, h5, ← h6 s hs]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show _ = _ • _ • _
      module
    · rw [smul_smul (k * r₀ * outward d), mul_assoc _ (outward d), hd]
      module
  · rintro ⟨_, _, _, ⟨s, hs, rfl, rfl, rfl⟩, a, ha, b, hb, k, rfl⟩
    have hr := hφ.1.ne'
    refine ⟨_, ⟨s, hs, a / r₀, div_pos ha hφ.1, b / (r₀ * (3 / 10)),
      div_pos hb (by have := hφ.1; positivity), k / r₀ * outward d, rfl⟩, ?_⟩
    simp only [h3, h7, map_add, map_smul, h4, h5, ← h6 s hs]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> match_scalars <;> field_simp

variable {β : ℝ → ℝ} {μ : ℝ} {d : Bool → Bool}

/-- **The drawing of the coupon with a turned leg**, in the ball of an upright foot. -/
theorem IsHookAngle.map_footBox (h : IsHookAngle β μ) (hφ : IsUprightFoot φ e r₀) (H : ℝ)
    [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {F : Diagram A B}
    {col : (crownGraph (hookDirection e d)).Colouring C} {X : C}
    (hcol : ∀ i : Fin 2, col.ribbon i = X)
    (hF : F.shape = (hookCurves β e (hookDirection e d)).shape col) :
    F.figure.map (footBox H (φ e 0) r₀) =
      (frameFigure H X (IsHookFrame φ e β d (Icc 1 (141 / 100))),
        {(unitSquare.domRestrict fun q => toCube H (φ e (couponSquare 1 e q)),
          Arrow.mk (col.coupon (0 : Fin 1)))}) := by
  set P := hookCurves β e (hookDirection e d) with hP
  have h1 : F.figure.1 = ⋃ i : Fin 2, (curveFigureOn (Icc 0 1) (fun s => ((1 / 2 : ℝ), P.curve i s))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (hookDirection e d i)) X).1 := by
    rw [← F.ofShape_eq _ hF]
    ext z
    rw [mem_iUnion]
    exact exists_congr fun i => by rw [← hcol i]; exact Iff.rfl
  have h2 : ∀ (i : Fin 2) (s : ℝ), deriv (fun s => footBoxPoint (1 / 2, P.curve i s)) s =
      (41 / 100 : ℝ) • deriv (footLeg β e i) (1 + 41 / 100 * s) := fun i s => by
    have h3 := ((contDiff_footLeg h.contDiff e i).differentiable (by simp)
      (1 + 41 / 100 * s)).hasDerivAt.scomp s (((hasDerivAt_id s).const_mul (41 / 100)).const_add 1)
    rw [mul_one] at h3
    rw [← h3.deriv]
    exact congrArg (deriv · s) (funext fun s => footBoxPoint_curve β e _ i s)
  have h3 : ∀ i : Fin 2, ((curveFigureOn (Icc 0 1) (fun s => ((1 / 2 : ℝ), P.curve i s))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (hookDirection e d i)) X).map
        (footBox H (φ e 0) r₀)).1 = frameFigure H X fun p τ ν => ∃ x ∈ Icc (1 : ℝ) (141 / 100),
          p = φ e (mirror e (footLeg β e i x)) ∧
            τ = outward (hookDirection e d i) • deriv (footLeg β e i) x ∧
              ν = EuclideanSpace.single 1 (-1) := fun i => by
    rw [map_footBox_curve hφ ((contDiff_curve h.contDiff e _ i).differentiable (by simp))
      fun s hs => by
        rw [norm_footBoxPoint_curve β e _ i (by linarith [hs.1])]
        linarith [hs.2]]
    refine (frameFigure_subset ?_).antisymm (frameFigure_subset ?_)
    · rintro _ _ _ ⟨s, hs, rfl, rfl, rfl⟩
      refine ⟨100 / 41, by norm_num, 1, one_pos, 0, 1 + 41 / 100 * s,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, by rw [footBoxPoint_curve], ?_, by simp⟩
      rw [h2]
      match_scalars
      ring
    · rintro _ _ _ ⟨x, hx, rfl, rfl, rfl⟩
      have e1 : 1 + 41 / 100 * (100 / 41 * (x - 1)) = x := by ring
      refine ⟨41 / 100, by norm_num, 1, one_pos, 0, 100 / 41 * (x - 1),
        ⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [footBoxPoint_curve, e1], ?_, by simp⟩
      rw [h2, e1]
      match_scalars
      ring
  refine Prod.ext ?_ ?_
  · show _ '' F.figure.1 = _
    rw [h1, image_iUnion]
    refine (iUnion_congr h3).trans (Set.ext fun z => mem_iUnion.trans ?_)
    constructor
    · rintro ⟨i, p, τ, ν, hS, hz⟩
      exact ⟨p, τ, ν, (isHookFrame_iff h.contDiff).2 ⟨i, hS⟩, hz⟩
    · rintro ⟨p, τ, ν, hS, hz⟩
      obtain ⟨i, hS⟩ := (isHookFrame_iff h.contDiff).1 hS
      exact ⟨i, p, τ, ν, hS, hz⟩
  · rw [← F.ofShape_eq _ hF]
    show _ '' range (fun c : Fin 1 => (unitSquare.domRestrict fun q => ((1 / 2 : ℝ), P.square c q),
      Arrow.mk (col.coupon c))) = _
    rw [range_unique, image_singleton]
    exact singleton_eq_singleton_iff.2
      (Prod.ext (funext fun q => footBox_square hφ H β _ q.2) rfl)

end FurtherNotions.RelativeHandlebody

end
