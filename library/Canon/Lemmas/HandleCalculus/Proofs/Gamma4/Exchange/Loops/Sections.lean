/-
The sections of the slab of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Band
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Crossing

/-!
# The sections of two saddles

A section with weights `±1/100` is a compact regular zero set, which in each box consists of two
connected branches, one through each of two of the four vertices `±1/10`, `±i/10`, and agrees off
the boxes with the zeros of the function of the plane.  A circle of a section which avoids a box
is a circle of the section with the other weight there.

## Main definitions

* `HandleCalculus.Gamma4.branch`: a branch of the standard saddle moved off the centre.
* `HandleCalculus.Gamma4.SaddlePair.sectionZeros`, `circleAt`, `vertex`, `box`.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_circleAt`
* `HandleCalculus.Gamma4.SaddlePair.mem_circleAt_of_box`
* `HandleCalculus.Gamma4.SaddlePair.circleAt_congr`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The standard saddle with a bump of weight `c`. -/
def bumpedForm (c : ℝ) (w : ℂ) : ℝ :=
  saddleForm w + c * saddleBump w

/-- The right branch of the zeros of the saddle with a bump of weight `1/100`, in the unit disc. -/
def branch : Set ℂ :=
  {w | ‖w‖ ≤ 1 ∧ 0 < w.re ∧ bumpedForm (1 / 100) w = 0}

theorem saddleForm_mul_of_sq {u : ℂ} {e : ℝ} (hu : u ^ 2 = (e : ℂ)) (w : ℂ) :
    saddleForm (u * w) = e * saddleForm w := by
  have h : ∀ v : ℂ, saddleForm v = -(v ^ 2).re := fun v => by
    simp [saddleForm, sq, Complex.mul_re]
  rw [h, h, mul_pow, hu, Complex.re_ofReal_mul]
  ring

theorem saddleBump_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    saddleBump (u * w) = saddleBump w := by
  simp [saddleBump, hu]

theorem bumpedForm_mul {u : ℂ} {e : ℝ} (hu : ‖u‖ = 1) (he : u ^ 2 = (e : ℂ)) (c : ℝ) (w : ℂ) :
    bumpedForm c (u * w) = e * saddleForm w + c * saddleBump w := by
  rw [bumpedForm, saddleForm_mul_of_sq he, saddleBump_mul_of_norm_eq_one hu]

theorem bumpedForm_ofReal {x : ℝ} (c : ℝ) (hx : |x| ≤ 1 / 2) :
    bumpedForm c (x : ℂ) = c - x ^ 2 := by
  rw [bumpedForm, saddleBump_eq_one (by simpa using hx)]
  simp [saddleForm]
  ring

theorem bumpedForm_I_mul_ofReal {y : ℝ} (c : ℝ) (hy : |y| ≤ 1 / 2) :
    bumpedForm c (Complex.I * (y : ℂ)) = c + y ^ 2 := by
  rw [bumpedForm, saddleBump_eq_one (by simpa using hy)]
  simp [saddleForm]
  ring

/-- With a positive weight the imaginary axis holds no zero. -/
theorem bumpedForm_ne_zero_of_re {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w.re = 0) :
    bumpedForm c w ≠ 0 := fun h => by
  rw [bumpedForm, saddleForm, hw] at h
  have hb := saddleBump_mem_Icc w
  have h1 : w.im = 0 := by nlinarith [hb.1, sq_nonneg w.im, mul_nonneg hc.le hb.1]
  rw [show w = 0 from Complex.ext hw h1, saddleBump_eq_one (by norm_num)] at h
  simp at h
  exact hc.ne' h

theorem branch_or {w : ℂ} (hw : ‖w‖ ≤ 1) (h : bumpedForm (1 / 100) w = 0) :
    w ∈ branch ∨ -w ∈ branch := by
  rcases lt_trichotomy w.re 0 with h1 | h1 | h1
  · refine Or.inr ⟨by rwa [norm_neg], by simpa using h1, ?_⟩
    rw [← h, ← neg_one_mul w, bumpedForm_mul (e := 1) (by simp) (by simp)]
    simp [bumpedForm]
  · exact absurd h (bumpedForm_ne_zero_of_re (by norm_num) h1)
  · exact Or.inl ⟨hw, h1, h⟩

theorem one_tenth_mem_branch : ((1 : ℂ) / 10) ∈ branch := by
  have e : ((1 : ℂ) / 10) = ((1 / 10 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine ⟨by rw [Complex.norm_real]; norm_num, by simp,
    by rw [bumpedForm_ofReal _ (by norm_num)]; norm_num⟩

theorem isPreconnected_branch : IsPreconnected branch := by
  set S : ℝ → ℝ := fun ρ => Real.smoothTransition (4 / 3 * (1 - ρ)) with hS
  set p : ℝ → ℝ → ℂ := fun σ ρ =>
    ⟨√((ρ + 1 / 100 * S ρ) / 2), σ * √((ρ - 1 / 100 * S ρ) / 2)⟩ with hp
  have hSc : Continuous S := Real.smoothTransition.continuous.comp (by fun_prop)
  have hpc : ∀ σ, Continuous (p σ) := fun σ =>
    Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun ρ => (√((ρ + 1 / 100 * S ρ) / 2),
        σ * √((ρ - 1 / 100 * S ρ) / 2))))
  have hS1 : ∀ ρ, S ρ ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hbump : ∀ w : ℂ, saddleBump w = S (w.re ^ 2 + w.im ^ 2) := fun w => by
    simp only [saddleBump, hS, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf
  have heq : branch = p 1 '' Icc (1 / 100) 1 ∪ p (-1) '' Icc (1 / 100) 1 := by
    apply Subset.antisymm
    · rintro w ⟨hw, hre, h⟩
      rw [bumpedForm, saddleForm, hbump] at h
      set ρ := w.re ^ 2 + w.im ^ 2
      have hn : ρ = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hρ : ρ ∈ Icc (1 / 100 : ℝ) 1 := by
        refine ⟨?_, by nlinarith [norm_nonneg w]⟩
        by_contra hlt
        push Not at hlt
        have : S ρ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [this] at h
        nlinarith [sq_nonneg w.im]
      have e1 : √((ρ + 1 / 100 * S ρ) / 2) = w.re := by
        rw [show (ρ + 1 / 100 * S ρ) / 2 = w.re ^ 2 by linarith, Real.sqrt_sq hre.le]
      have e2 : √((ρ - 1 / 100 * S ρ) / 2) = |w.im| := by
        rw [show (ρ - 1 / 100 * S ρ) / 2 = w.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rcases le_total 0 w.im with him | him
      · exact Or.inl ⟨ρ, hρ, Complex.ext e1 ((one_mul _).trans (e2.trans (abs_of_nonneg him)))⟩
      · exact Or.inr ⟨ρ, hρ, Complex.ext e1
          (by show -1 * _ = w.im; rw [e2, abs_of_nonpos him]; ring)⟩
    · have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ ρ ∈ Icc (1 / 100 : ℝ) 1, p σ ρ ∈ branch := by
        intro σ hσ ρ hρ
        have ha : 0 < (ρ + 1 / 100 * S ρ) / 2 := by linarith [hρ.1, (hS1 ρ).1]
        have hb : 0 ≤ (ρ - 1 / 100 * S ρ) / 2 := by linarith [hρ.1, (hS1 ρ).2]
        have e1 : (p σ ρ).re ^ 2 = (ρ + 1 / 100 * S ρ) / 2 := Real.sq_sqrt ha.le
        have e2 : (p σ ρ).im ^ 2 = (ρ - 1 / 100 * S ρ) / 2 := by
          simp only [p]
          rw [mul_pow, hσ, one_mul, Real.sq_sqrt hb]
        have hsum : (p σ ρ).re ^ 2 + (p σ ρ).im ^ 2 = ρ := by rw [e1, e2]; ring
        refine ⟨?_, Real.sqrt_pos.2 ha, ?_⟩
        · have : ‖p σ ρ‖ ^ 2 = ρ := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith [hsum]
          nlinarith [norm_nonneg (p σ ρ), hρ.2]
        · rw [bumpedForm, saddleForm, hbump, hsum, e1, e2]; ring
      rintro w (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩)
      · exact key 1 (by norm_num) ρ hρ
      · exact key (-1) (by norm_num) ρ hρ
  have h0 : p 1 (1 / 100) = p (-1) (1 / 100) := by
    have : S (1 / 100) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [p, this, mul_one, sub_self, zero_div, Real.sqrt_zero, mul_zero]
  rw [heq]
  exact IsPreconnected.union (p 1 (1 / 100)) ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
    ⟨_, ⟨le_rfl, by norm_num⟩, h0.symm⟩ (isPreconnected_Icc.image _ (hpc 1).continuousOn)
    (isPreconnected_Icc.image _ (hpc (-1)).continuousOn)

namespace SaddlePair

variable (X : SaddlePair)

/-- The box at a saddle. -/
def box (i : Fin 2) : Set ℂ :=
  X.chart i '' closedBall 0 1

/-- The point at distance `1/10` from a saddle in the direction `u` of its chart. -/
def vertex (i : Fin 2) (u : ℂ) : ℂ :=
  X.chart i (u / 10)

/-- The zeros of the section with given weights. -/
def sectionZeros (c : Fin 2 → ℝ) : Set ℂ :=
  {v | X.sectionFun (c 0) (c 1) v = 0}

/-- The circle of a section through a point. -/
def circleAt (c : Fin 2 → ℝ) (v : ℂ) : Set ℂ :=
  connectedComponentIn (X.sectionZeros c) v

theorem isCompact_box (i : Fin 2) : IsCompact (X.box i) :=
  (isCompact_closedBall _ _).image (X.chart i).continuous

theorem isPreconnected_box (i : Fin 2) : IsPreconnected (X.box i) :=
  (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (X.chart i).continuous.continuousOn

theorem chart_mem_box (i : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1) : X.chart i w ∈ X.box i :=
  ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩

theorem vertex_mem_box (i : Fin 2) {u : ℂ} (hu : ‖u‖ = 1) : X.vertex i u ∈ X.box i :=
  X.chart_mem_box i (by rw [norm_div, hu]; norm_num)

theorem vertex_notMem_box {i j : Fin 2} (hij : i ≠ j) {u : ℂ} (hu : ‖u‖ = 1) :
    X.vertex i u ∉ X.box j :=
  X.chart_notMem hij (by rw [norm_div, hu]; norm_num)

/-- Only the weights at the boxes through a point matter. -/
theorem sectionFun_congr {c c' : Fin 2 → ℝ} {v : ℂ} (h : ∀ i, v ∈ X.box i → c i = c' i) :
    X.sectionFun (c 0) (c 1) v = X.sectionFun (c' 0) (c' 1) v := by
  have hi : ∀ i, c i * (X.factor i * saddleBump ((X.chart i).symm v)) =
      c' i * (X.factor i * saddleBump ((X.chart i).symm v)) := fun i => by
    by_cases hv : v ∈ X.box i
    · rw [h i hv]
    · rw [saddleBump_eq_zero (not_lt.1 fun hlt => hv ?_)]
      · simp
      · exact (X.chart i).apply_symm_apply v ▸ X.chart_mem_box i hlt.le
  simp only [sectionFun, hi 0, hi 1]

theorem sectionFun_bumped (c : Fin 2 → ℝ) (i : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    X.sectionFun (c 0) (c 1) (X.chart i w) = X.factor i * bumpedForm (c i) w :=
  X.sectionFun_chart c i hw

theorem vertex_mem_sectionZeros {c : Fin 2 → ℝ} {i : Fin 2} {u : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) : X.vertex i u ∈ X.sectionZeros c := by
  have h1 := (one_tenth_mem_branch).2.2
  show X.sectionFun (c 0) (c 1) (X.chart i (u / 10)) = 0
  rw [X.sectionFun_bumped c i (by rw [norm_div, hu]; norm_num), div_eq_mul_one_div,
    bumpedForm_mul hu he]
  have h2 : (100 * c i) * bumpedForm (1 / 100) (1 / 10) = 0 := by rw [h1, mul_zero]
  rw [bumpedForm] at h2
  rw [show 100 * c i * saddleForm (1 / 10) + c i * saddleBump (1 / 10) = 0 by linarith, mul_zero]

/-- The zeros of a section are regular, off the boxes of weight zero. -/
theorem fderiv_sectionFun_ne_zero {c : Fin 2 → ℝ} (hle : ∀ i, |c i| ≤ 1 / 100) {v : ℂ}
    (hc : ∀ i, v ∈ X.box i → c i ≠ 0) (hv : v ∈ X.sectionZeros c) :
    fderiv ℝ (X.sectionFun (c 0) (c 1)) v ≠ 0 := fun h0 => by
  rcases X.eq_centre_of_sectionFun (hle 0) (hle 1) hv h0 with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact hc 0 (X.chart_mem_box 0 (by simp)) e
  · exact hc 1 (X.chart_mem_box 1 (by simp)) e

/-- The weights are `1/100` or its negative. -/
def IsWeight (c : Fin 2 → ℝ) : Prop :=
  ∀ i, c i = 1 / 100 ∨ c i = -(1 / 100)

theorem IsWeight.ne_zero {c : Fin 2 → ℝ} (h : IsWeight c) (i : Fin 2) : c i ≠ 0 := by
  rcases h i with e | e <;> rw [e] <;> norm_num

theorem IsWeight.abs_le {c : Fin 2 → ℝ} (h : IsWeight c) (i : Fin 2) : |c i| ≤ 1 / 100 := by
  rcases h i with e | e <;> rw [e] <;> norm_num

theorem isCompact_sectionZeros (c : Fin 2 → ℝ) : IsCompact (X.sectionZeros c) := by
  obtain ⟨R, hR⟩ := X.exists_outside
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (X.contDiff_sectionFun _ _).continuous continuous_const)
    ((((isBounded_closedBall (x := (0 : ℂ)) (r := R)).union (X.isCompact_box 0).isBounded).union
      (X.isCompact_box 1).isBounded).subset fun v hv => ?_)
  by_contra hcon
  simp only [mem_union, mem_closedBall_zero_iff, not_or, not_le] at hcon
  have := hR v hcon.1.1.le
  rw [← X.sectionFun_of_notMem hcon.1.2 hcon.2 (c 0) (c 1), show _ = (0 : ℝ) from hv,
    mul_zero] at this
  exact lt_irrefl _ this

/-- The circle through a zero of a regular section is a circle, open in the section. -/
theorem exists_circleAt {c : Fin 2 → ℝ} (hc : IsWeight c) {v : ℂ}
    (hv : v ∈ X.sectionZeros c) :
    ∃ ψ : ℂ ≃ₘ[ℝ] ℂ, ψ '' sphere 0 1 = X.circleAt c v ∧
      ∃ N : Set ℂ, IsOpen N ∧ N ∩ X.sectionZeros c = X.circleAt c v :=
  exists_circle (X.contDiff_sectionFun _ _) (X.isCompact_sectionZeros c)
    (fun _ h => X.fderiv_sectionFun_ne_zero hc.abs_le (fun i _ => hc.ne_zero i) h) hv

theorem circleAt_eq {c : Fin 2 → ℝ} {v w : ℂ} (h : w ∈ X.circleAt c v) :
    X.circleAt c w = X.circleAt c v :=
  connectedComponentIn_eq h |>.symm

theorem circleAt_symm {c : Fin 2 → ℝ} {v w : ℂ} (hv : v ∈ X.sectionZeros c)
    (h : w ∈ X.circleAt c v) : v ∈ X.circleAt c w :=
  X.circleAt_eq h ▸ mem_connectedComponentIn hv

theorem mem_circleAt_trans {c : Fin 2 → ℝ} {v w x : ℂ} (h : w ∈ X.circleAt c v)
    (h' : x ∈ X.circleAt c w) : x ∈ X.circleAt c v :=
  X.circleAt_eq h ▸ h'

/-- The zeros in a box lie on two branches. -/
theorem mem_branch {c : Fin 2 → ℝ} {i : Fin 2} {u v : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) (hc : c i = 1 / 100 ∨ c i = -(1 / 100))
    (hv : v ∈ X.sectionZeros c) (hb : v ∈ X.box i) :
    (∃ w ∈ branch, v = X.chart i (u * w)) ∨ ∃ w ∈ branch, v = X.chart i (-u * w) := by
  obtain ⟨w, hw, rfl⟩ := hb
  rw [mem_closedBall_zero_iff] at hw
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have hwn : ‖w / u‖ ≤ 1 := by rw [norm_div, hu, div_one]; exact hw
  have h0 : bumpedForm (c i) (u * (w / u)) = 0 := by
    rw [mul_div_cancel₀ _ hu0]
    have : X.factor i * bumpedForm (c i) w = 0 := by
      rw [← X.sectionFun_bumped c i (by linarith)]; exact hv
    exact (mul_eq_zero.1 this).resolve_left (X.factor_pos i).ne'
  have h1 : bumpedForm (1 / 100) (w / u) = 0 := by
    rw [bumpedForm_mul hu he] at h0
    rw [bumpedForm]
    rcases hc with e | e <;> rw [e] at h0 <;> linarith
  rcases branch_or hwn h1 with h | h
  · exact Or.inl ⟨_, h, by rw [mul_div_cancel₀ _ hu0]⟩
  · exact Or.inr ⟨_, h, by rw [neg_mul_neg, mul_div_cancel₀ _ hu0]⟩

theorem chart_branch_subset_sectionZeros {c : Fin 2 → ℝ} {i : Fin 2} {u : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) :
    (fun w => X.chart i (u * w)) '' branch ⊆ X.sectionZeros c := by
  rintro _ ⟨w, ⟨hw, -, h⟩, rfl⟩
  show X.sectionFun (c 0) (c 1) (X.chart i (u * w)) = 0
  rw [X.sectionFun_bumped c i (by rw [norm_mul, hu]; linarith), bumpedForm_mul hu he]
  have h2 : (100 * c i) * bumpedForm (1 / 100) w = 0 := by rw [h, mul_zero]
  rw [bumpedForm] at h2
  rw [show 100 * c i * saddleForm w + c i * saddleBump w = 0 by linarith, mul_zero]

/-- A branch lies on one circle. -/
theorem chart_mem_circleAt {c : Fin 2 → ℝ} {i : Fin 2} {u w : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) (hw : w ∈ branch) :
    X.chart i (u * w) ∈ X.circleAt c (X.vertex i u) :=
  (isPreconnected_branch.image _ (((X.chart i).continuous.comp
    (continuous_const.mul continuous_id)).continuousOn)).subset_connectedComponentIn
      ⟨1 / 10, one_tenth_mem_branch, by simp [vertex, div_eq_mul_one_div u]⟩
      (X.chart_branch_subset_sectionZeros hu he) ⟨w, hw, rfl⟩

/-- A circle which meets a box runs through one of its two vertices there. -/
theorem mem_circleAt_of_box {c : Fin 2 → ℝ} {i : Fin 2} {u v p : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) (hc : c i = 1 / 100 ∨ c i = -(1 / 100))
    (hp : p ∈ X.circleAt c v) (hb : p ∈ X.box i) :
    X.vertex i u ∈ X.circleAt c v ∨ X.vertex i (-u) ∈ X.circleAt c v := by
  have key : ∀ u' : ℂ, ‖u'‖ = 1 → u' ^ 2 = ((100 * c i : ℝ) : ℂ) → ∀ w ∈ branch,
      p = X.chart i (u' * w) → X.vertex i u' ∈ X.circleAt c v := by
    rintro u' hu' he' w hw rfl
    refine X.mem_circleAt_trans hp (X.circleAt_symm ?_ (X.chart_mem_circleAt hu' he' hw))
    exact X.vertex_mem_sectionZeros hu' he'
  rcases X.mem_branch hu he hc (connectedComponentIn_subset _ _ hp) hb with
    ⟨w, hw, e⟩ | ⟨w, hw, e⟩
  · exact Or.inl (key u hu he w hw e)
  · exact Or.inr (key (-u) (by rwa [norm_neg]) (by rwa [neg_sq]) w hw e)

/-- A circle through neither vertex of a box avoids it. -/
theorem circleAt_notMem_box {c : Fin 2 → ℝ} {i : Fin 2} {u v : ℂ} (hu : ‖u‖ = 1)
    (he : u ^ 2 = ((100 * c i : ℝ) : ℂ)) (hc : c i = 1 / 100 ∨ c i = -(1 / 100))
    (h : X.vertex i u ∉ X.circleAt c v) (h' : X.vertex i (-u) ∉ X.circleAt c v) :
    ∀ p ∈ X.circleAt c v, p ∉ X.box i := fun _ hp hb =>
  (X.mem_circleAt_of_box hu he hc hp hb).elim h h'

/-- A circle avoiding a box does not depend on the weight there. -/
theorem circleAt_congr {c c' : Fin 2 → ℝ} {i : Fin 2} (hc : IsWeight c)
    (hcc : ∀ j, j ≠ i → c j = c' j) {v : ℂ} (hv : v ∈ X.sectionZeros c)
    (h : ∀ p ∈ X.circleAt c v, p ∉ X.box i) : X.circleAt c' v = X.circleAt c v := by
  obtain ⟨ψ, hψ, N, hN, hNe⟩ := X.exists_circleAt hc hv
  have hfun : ∀ p, p ∉ X.box i →
      X.sectionFun (c 0) (c 1) p = X.sectionFun (c' 0) (c' 1) p := fun p hp =>
    X.sectionFun_congr fun j hj => hcc j fun e => hp (e ▸ hj)
  have hsub : X.circleAt c v ⊆ X.sectionZeros c' := fun p hp =>
    (hfun p (h p hp)).symm.trans (connectedComponentIn_subset (X.sectionZeros c) v hp)
  have hvv : v ∈ X.circleAt c v := mem_connectedComponentIn hv
  refine (?_ : X.circleAt c' v ⊆ X.circleAt c v).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hvv hsub)
  intro p hp
  by_contra hpc
  have hcl : IsClosed (X.circleAt c v) := hψ ▸ ((isCompact_sphere _ _).image ψ.continuous).isClosed
  obtain ⟨q, hq, ⟨hqN, hqb⟩, hqc⟩ := isPreconnected_connectedComponentIn (N \ X.box i)
    (X.circleAt c v)ᶜ (hN.sdiff (X.isCompact_box i).isClosed) hcl.isOpen_compl
    (fun x _ => (em (x ∈ X.circleAt c v)).imp (fun hx => ⟨(hNe.symm.subset hx).1, h x hx⟩) id)
    ⟨v, mem_connectedComponentIn (hsub hvv), (hNe.symm.subset hvv).1, h v hvv⟩ ⟨p, hp, hpc⟩
  exact hqc (hNe.subset ⟨hqN,
    (hfun q hqb).trans (connectedComponentIn_subset (X.sectionZeros c') v hq)⟩)

end SaddlePair

end HandleCalculus.Gamma4

end
