/-
Tangles with one strand over the square and circles in the annulus, for the tests of braids and
closures.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Skein.Planar.Tangle
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.Knot.BallTangleCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One strand over the square

A straight strand, a strand that turns back, a strand with a twisted parallel and a strand beside a
circle, as tangles of the square; the circles of radius `2` in the annulus, with vertical parallel or
with a parallel that turns once round.
-/

noncomputable section

namespace Homfly.OneStrand

open Set Metric Knot.BallCurve
open scoped ContDiff

lemma mem_thickening_box {p : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 ∈ Ioo (0 : ℝ) 2)
    (h1 : p 1 ∈ Ioo (0 : ℝ) 1) : p ∈ thickening (PlanarAlgebra.standardBox 1) := by
  rw [thickening, mem_preimage, PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  norm_num
  exact ⟨h0, h1⟩

/-- One strand, with the circles `C` beside it. -/
lemma strand_mem {n : ℕ} {γ f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {C : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0 ∧ ∀ a : ℝ, f t ≠ a • deriv γ t)
    (hi : InjOn γ (Icc 0 1)) (hx : ∀ t, t ∈ Ioo (0 : ℝ) 1 → γ t 0 ∈ Ioo (0 : ℝ) 2)
    (hy : ∀ t, t ∈ Ioo (0 : ℝ) 1 → γ t 1 ∈ Ioo (0 : ℝ) 1) (h0 : γ 0 = vec 1 1 0)
    (h1 : γ 1 = vec 1 0 0) (hf0 : f 0 = vertical) (hf1 : f 1 = vertical)
    (hC : ∀ j, ContDiff ℝ ∞ (C j) ∧ Function.Periodic (C j) 1 ∧
      ∀ t, deriv (C j) t ≠ 0 ∧ ∀ a : ℝ, vertical ≠ a • deriv (C j) t)
    (hCi : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      C j t = C j' t' → j = j' ∧ t = t')
    (hCb : ∀ j t, C j t 0 ∈ Ioo (0 : ℝ) 2 ∧ C j t 1 ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', γ t ≠ C j t') :
    IsSurfaceTangle (PlanarAlgebra.standardBox 1) {⟨1, 1⟩} {⟨1, 0⟩}
      ⟨1, n, fun _ => (γ, f), fun j => (C j, fun _ => vertical)⟩ := by
  refine ⟨fun _ => ⟨hγ, hf, hd⟩,
    fun j => ⟨(hC j).1, contDiff_const, (hC j).2.1, fun _ => rfl, (hC j).2.2⟩,
    fun i i' t ht t' ht' e => ⟨Subsingleton.elim (α := Fin 1) _ _, hi ht ht' e⟩, hCi,
    fun _ => hne, fun _ t ht => mem_thickening_box (hx t ht) (hy t ht),
    fun j t => mem_thickening_box (hCb j t).1 (hCb j t).2, ?_, ?_, fun _ => ⟨hf0, hf1⟩⟩
  · rw [image_singleton, range_const]
    congr 1
    rw [h0]; ext k; fin_cases k <;> simp [onPlane]
  · rw [image_singleton, range_const]
    congr 1
    rw [h1]; ext k; fin_cases k <;> simp [onPlane]

/-- The straight strand, parametrised downwards. -/
def down (t : ℝ) : EuclideanSpace ℝ (Fin 3) := vec 1 (1 - t) 0

lemma deriv_down (t : ℝ) : deriv down t = vec 0 (-1) 0 :=
  (hasDerivAt_vec (hasDerivAt_const t 1) ((hasDerivAt_id t).const_sub 1)
    (hasDerivAt_const t 0)).deriv

/-- The straight strand with vertical parallel. -/
def straightCurves : FramedCurves :=
  ⟨1, 0, fun _ => (down, fun _ => vertical), fun j => (Fin.elim0 j, fun _ => vertical)⟩

lemma straight_mem : IsSurfaceTangle (PlanarAlgebra.standardBox 1) {⟨1, 1⟩} {⟨1, 0⟩} straightCurves :=
    strand_mem (n := 0) (γ := down) (C := Fin.elim0)
      (contDiff_vec contDiff_const (contDiff_const.sub contDiff_id) contDiff_const) contDiff_const
      (fun t _ => ⟨by rw [deriv_down, ← vec_zero, Ne, vec_eq_iff]; norm_num,
        fun a h => by
          have := congrArg (fun p => p 2) h
          simp [deriv_down, vertical] at this⟩)
      (fun s _ t _ h => by simpa [down, vec_eq_iff] using h)
      (fun t _ => by norm_num [down]) (fun t ht => by
        simp [down]; constructor <;> linarith [ht.1, ht.2])
      (by simp [down]) (by simp [down]) rfl rfl (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)

/-- The height of the strand that turns back. -/
def backHeight (t : ℝ) : ℝ := (1 - t) * (1 - 4 * t * (1 - 2 * t))

/-- A strand that turns back up between its ends. -/
def back (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (1 + t * (1 - t)) (backHeight t) (t * (1 - t) ^ 2)

lemma hasDerivAt_back (t : ℝ) : HasDerivAt back
    (vec (1 - 2 * t) (-(1 - 4 * t * (1 - 2 * t)) + (1 - t) * (16 * t - 4))
      ((1 - t) ^ 2 - 2 * t * (1 - t))) t := by
  have hid := hasDerivAt_id' t
  refine hasDerivAt_vec ?_ ?_ ?_
  · exact ((hid.mul (hid.const_sub 1)).const_add 1).congr_deriv (by ring)
  · exact ((hid.const_sub 1).fun_mul
      (((hid.const_mul 4).fun_mul ((hid.const_mul 2).const_sub 1)).const_sub 1)).congr_deriv
        (by ring)
  · exact (hid.fun_mul ((hid.const_sub 1).fun_pow 2)).congr_deriv (by push_cast; ring)

/-- The strand that turns back, with vertical parallel. -/
def backCurves : FramedCurves :=
  ⟨1, 0, fun _ => (back, fun _ => vertical), fun j => (Fin.elim0 j, fun _ => vertical)⟩

lemma back_mem : IsSurfaceTangle (PlanarAlgebra.standardBox 1) {⟨1, 1⟩} {⟨1, 0⟩} backCurves :=
    strand_mem (n := 0) (γ := back) (C := Fin.elim0)
      (contDiff_vec (by fun_prop) (by unfold backHeight; fun_prop) (by fun_prop)) contDiff_const
      (fun t _ => by
        rw [(hasDerivAt_back t).deriv]
        refine ⟨fun h => ?_, fun a h => ?_⟩
        · rw [← vec_zero, vec_eq_iff] at h
          obtain ⟨h1, h2, -⟩ := h
          obtain rfl : t = 1 / 2 := by linarith
          norm_num at h2
        · have h0 := congrArg (fun p => p 0) h
          have h1 := congrArg (fun p => p 1) h
          have h2 := congrArg (fun p => p 2) h
          simp [vertical] at h0 h1 h2
          rcases h0 with rfl | h0
          · simp at h2
          · obtain rfl : t = 1 / 2 := by linarith
            norm_num at h1
            simp [h1] at h2)
      (fun s hs t ht h => by
        obtain ⟨hx, hy, hz⟩ := vec_eq_iff.1 h
        by_contra hne
        have hst : s + t = 1 := by
          have : (s - t) * (1 - s - t) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (by linarith) hne
          · linarith
        obtain rfl : s = 1 - t := by linarith
        have : t * (1 - t) * (2 * t - 1) = 0 := by ring_nf at hz ⊢; linarith
        rcases mul_eq_zero.1 this with h | h
        · rcases mul_eq_zero.1 h with h | h
          · subst h; norm_num [backHeight] at hy
          · obtain rfl : t = 1 := by linarith
            norm_num [backHeight] at hy
        · exact hne (by linarith))
      (fun t ht => by
        simp [back]; constructor <;> nlinarith [ht.1, ht.2])
      (fun t ht => by
        simp [back, backHeight]
        constructor
        · exact mul_pos (by linarith [ht.2]) (by nlinarith [sq_nonneg (4 * t - 1)])
        · have : 0 < t * (1 - 4 * (1 - t) * (2 * t - 1)) :=
            mul_pos ht.1 (by nlinarith [sq_nonneg (4 * t - 3)])
          nlinarith)
      (by simp [back, backHeight]) (by simp [back, backHeight]) rfl rfl (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

/-- The straight strand with a full turn of its parallel. -/
def twistedCurves : FramedCurves :=
  ⟨1, 0, fun _ => (down, fun t => vec (Real.sin (2 * Real.pi * t)) 0 (Real.cos (2 * Real.pi * t))),
    fun j => (Fin.elim0 j, fun _ => vertical)⟩

lemma twisted_mem : IsSurfaceTangle (PlanarAlgebra.standardBox 1) {⟨1, 1⟩} {⟨1, 0⟩} twistedCurves :=
    strand_mem (n := 0) (γ := down) (C := Fin.elim0)
      (contDiff_vec contDiff_const (contDiff_const.sub contDiff_id) contDiff_const)
      (contDiff_vec (Real.contDiff_sin.comp (by fun_prop)) contDiff_const
        (Real.contDiff_cos.comp (by fun_prop)))
      (fun t ht => ⟨(straight_mem.1 (0 : Fin 1)).2.2 t ht |>.1, fun a h => by
        rw [deriv_down, smul_vec, vec_eq_iff] at h
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
        simp [h.1, h.2.2] at this⟩)
      (fun s _ t _ h => by simpa [down, vec_eq_iff] using h)
      (fun t _ => by norm_num [down]) (fun t ht => by
        simp [down]; constructor <;> linarith [ht.1, ht.2])
      (by simp [down]) (by simp [down]) (by ext k; fin_cases k <;> simp [vertical])
      (by ext k; fin_cases k <;> simp [vertical]) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)

/-- A small circle to the left of the straight strand. -/
def side (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (1 / 2 + Real.cos (2 * Real.pi * s) / 4) (1 / 2 + Real.sin (2 * Real.pi * s) / 4) 0

lemma deriv_side (s : ℝ) : deriv side s = vec (-(Real.pi / 2) * Real.sin (2 * Real.pi * s))
    (Real.pi / 2 * Real.cos (2 * Real.pi * s)) 0 := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  exact (hasDerivAt_vec (((h.cos.div_const 4).const_add _).congr_deriv (by ring))
    (((h.sin.div_const 4).const_add _).congr_deriv (by ring)) (hasDerivAt_const s 0)).deriv

/-- The straight strand with a circle beside it. -/
def withCircleCurves : FramedCurves :=
  ⟨1, 1, fun _ => (down, fun _ => vertical), fun _ => (side, fun _ => vertical)⟩

lemma withCircle_mem : IsSurfaceTangle (PlanarAlgebra.standardBox 1) {⟨1, 1⟩} {⟨1, 0⟩} withCircleCurves :=
    strand_mem (n := 1) (γ := down) (C := fun _ => side)
      (contDiff_vec contDiff_const (contDiff_const.sub contDiff_id) contDiff_const) contDiff_const
      (fun t ht => (straight_mem.1 (0 : Fin 1)).2.2 t ht)
      (fun s _ t _ h => by simpa [down, vec_eq_iff] using h)
      (fun t _ => by norm_num [down]) (fun t ht => by
        simp [down]; constructor <;> linarith [ht.1, ht.2])
      (by simp [down]) (by simp [down]) rfl rfl
      (fun _ => ⟨contDiff_vec
          (contDiff_const.add ((Real.contDiff_cos.comp (by fun_prop)).div_const _))
          (contDiff_const.add ((Real.contDiff_sin.comp (by fun_prop)).div_const _)) contDiff_const,
        fun s => by simp [side, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi],
        fun s => ⟨fun h => by
            rw [deriv_side, ← vec_zero, vec_eq_iff] at h
            have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
            simp [Real.pi_ne_zero] at h
            simp [h.1, h.2] at this,
          fun a h => by
            have := congrArg (fun p => p 2) h
            simp [deriv_side, vertical] at this⟩⟩)
      (fun j j' s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) _ _, by
        simp [side, vec_eq_iff] at h
        exact Knot.PlaneCurve.roundCircle_injOn 0 one_ne_zero hs ht (Complex.ext
          (by simpa [Knot.PlaneCurve.roundCircle_re] using h.1)
          (by simpa [Knot.PlaneCurve.roundCircle_im] using h.2))⟩)
      (fun _ s => by
        have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
        have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
        simp [side]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      (fun _ t _ s h => by
        simp [down, side, vec_eq_iff] at h
        linarith [Real.cos_le_one (2 * Real.pi * s), h.1])

/-- The circle of radius `2` run through clockwise in the angle. -/
def clockwise (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (2 * Real.cos θ) (-(2 * Real.sin θ)) 0

lemma deriv_clockwise (θ : ℝ) :
    deriv clockwise θ = vec (-(2 * Real.sin θ)) (-(2 * Real.cos θ)) 0 :=
  (hasDerivAt_vec (((Real.hasDerivAt_cos θ).const_mul 2).congr_deriv (by ring))
    ((Real.hasDerivAt_sin θ).const_mul 2).neg (hasDerivAt_const θ 0)).deriv

/-- The circle of radius `2` in the annulus, clockwise for `σ = 1`, with vertical parallel. -/
def ringAt (σ : ℝ) : FramedCurves :=
  ⟨0, 1, Fin.elim0, fun _ => (fun s => clockwise (σ * (2 * Real.pi * s)), fun _ => vertical)⟩

lemma mem_thickening_annulus (θ : ℝ) : clockwise θ ∈ thickening (closedBall 0 3 \ ball 0 1) := by
  refine mem_interior.2 ⟨ball 0 3 \ closedBall 0 1, fun w hw => ⟨ball_subset_closedBall hw.1,
    fun h => hw.2 (ball_subset_closedBall h)⟩, isOpen_ball.sdiff isClosed_closedBall, ?_⟩
  have : ‖shadow (clockwise θ)‖ = 2 := by
    rw [Complex.norm_def]
    have := Real.sin_sq_add_cos_sq θ
    rw [Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (by norm_num)]
    simp [Complex.normSq_apply, shadow, clockwise]
    linarith
  norm_num [this]

lemma hasDerivAt_clockwise (σ s : ℝ) : HasDerivAt (fun u => clockwise (σ * (2 * Real.pi * u)))
    ((σ * (2 * Real.pi)) • deriv clockwise (σ * (2 * Real.pi * s))) s := by
  have hd : DifferentiableAt ℝ clockwise (σ * (2 * Real.pi * s)) :=
    ((contDiff_vec (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul
      Real.contDiff_sin).neg contDiff_const).differentiable (by simp)).differentiableAt
  exact hd.hasDerivAt.scomp s
    (by simpa using ((hasDerivAt_id' s).const_mul (2 * Real.pi)).const_mul σ)

lemma ringAt_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsSurfaceTangle (closedBall 0 3 \ ball 0 1) ∅ ∅ (ringAt σ) := by
  have hσ0 : σ * (2 * Real.pi) ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp [Real.pi_ne_zero]
  refine ⟨fun i => i.elim0, fun _ => ⟨?_, contDiff_const, fun s => ?_, fun _ => rfl,
    fun s => ?_⟩, fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0,
    fun _ _ => mem_thickening_annulus _, ?_, ?_, fun i => i.elim0⟩
  · exact (contDiff_vec (contDiff_const.mul Real.contDiff_cos)
      (contDiff_const.mul Real.contDiff_sin).neg contDiff_const).comp (by fun_prop)
  · rcases hσ with rfl | rfl
    · simp [ringAt, clockwise, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · simp [ringAt, clockwise, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · show deriv (fun u => clockwise (σ * (2 * Real.pi * u))) s ≠ 0 ∧
      ∀ a : ℝ, vertical ≠ a • deriv (fun u => clockwise (σ * (2 * Real.pi * u))) s
    rw [(hasDerivAt_clockwise σ s).deriv]
    refine ⟨smul_ne_zero hσ0 fun h => ?_, fun a h => ?_⟩
    · rw [deriv_clockwise, ← vec_zero, vec_eq_iff] at h
      have := Real.sin_sq_add_cos_sq (σ * (2 * Real.pi * s))
      simp at h
      simp [h.1, h.2] at this
    · have := congrArg (fun p => p 2) h
      simp [ringAt, deriv_clockwise, vertical] at this
  · intro j j' s hs t ht h
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    have e : ∀ u, σ * (2 * Real.pi * u) = 2 * Real.pi * u ∨
        σ * (2 * Real.pi * u) = -(2 * Real.pi * u) := fun u => by
      rcases hσ with rfl | rfl <;> simp
    refine Knot.PlaneCurve.roundCircle_injOn 0 one_ne_zero hs ht (Complex.ext ?_ ?_) <;>
      rcases hσ with rfl | rfl <;>
      simp [ringAt, clockwise, vec_eq_iff] at h <;>
      simp [Knot.PlaneCurve.roundCircle_re, Knot.PlaneCurve.roundCircle_im, h.1, h.2]
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _

/-- The clockwise circle of radius `2` with a parallel that makes one full turn round it: at the
angle `θ` it is `cos θ` times the vertical plus `sin θ` times the radial vector. -/
def twistedRing : FramedCurves :=
  ⟨0, 1, Fin.elim0, fun _ => (fun s => clockwise (1 * (2 * Real.pi * s)), fun s =>
    vec (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s))
      (-(Real.sin (2 * Real.pi * s) ^ 2)) (Real.cos (2 * Real.pi * s)))⟩

lemma twistedRing_mem : IsSurfaceTangle (closedBall 0 3 \ ball 0 1) ∅ ∅ twistedRing := by
  obtain ⟨-, hc, -, hi, -, -, hin, h0, h1, -⟩ := ringAt_mem (σ := 1) (Or.inl rfl)
  refine ⟨fun i => i.elim0, fun j => ⟨(hc j).1, ?_, (hc j).2.2.1, fun s => ?_,
    fun s => ⟨((hc j).2.2.2.2 s).1, fun a h => ?_⟩⟩, fun i => i.elim0, hi, fun i => i.elim0,
    fun i => i.elim0, hin, h0, h1, fun i => i.elim0⟩
  · exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)
  · simp [twistedRing, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hv : deriv (fun u => clockwise (1 * (2 * Real.pi * u))) s = _ :=
      (hasDerivAt_clockwise 1 s).deriv
    simp only [twistedRing] at h
    rw [hv, deriv_clockwise] at h
    have h1 := congrArg (fun p => p 1) h
    have h2 := congrArg (fun p => p 2) h
    simp at h1 h2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h2] at this h1
    simp at this h1
    rcases this with e | e <;> simp [e] at h1

end Homfly.OneStrand
