/-
The linking integral of two stretched knots is carried by the pairs of points of equal height.
-/
import Canon.Lemmas.Kontsevich.Pushoff.ArcIntegral
import Canon.Lemmas.Kontsevich.Pushoff.Peak

/-!
# The pairs of points of equal height

Let `K` and `K'` be disjoint Morse knots. If all heights are multiplied by a large number `l`, the
kernel of the linking integral of Gauss is carried by the pairs of points of almost equal height.
Here one half of the integrand is followed to the limit `l → ∞`: it becomes a sum of integrals over
the common heights of an edge of `K` and an edge of `K'`.

## Main definitions

* `Kontsevich.Pushoff.gap`: the horizontal part of the vector from a point of `K'` to one of `K`.
* `Kontsevich.Pushoff.pairKernel`: the kernel of two points after the multiplication of the heights.

## Main result

* `Kontsevich.Pushoff.tendsto_integral_stretchPart`: the limit of one half of the integrand.
-/

open MeasureTheory Set Filter Topology ComplexConjugate

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {K K' : Knot3} {M M' : Picture} {s : Fin (M.c + 1) → ℝ} {s' : Fin (M'.c + 1) → ℝ} {δ : ℝ}

/-- The horizontal part of the vector from the point `K' y` to the point `K x`. -/
def gap (K K' : Knot3) (x y : ℝ) : ℂ := integral.planar K 0 x - integral.planar K' 0 y

/-- The kernel of the points `K x` and `K' y` after multiplication of all heights by `l`. -/
def pairKernel (K K' : Knot3) (l x y : ℝ) : ℝ :=
  stretchKernel l (‖gap K K' x y‖ ^ 2) (K.height 0 x - K'.height 0 y)

/-- The distance of two points by their horizontal distance and the difference of their heights. -/
theorem norm_sub_sq (K K' : Knot3) (x y : ℝ) :
    ‖K 0 x - K' 0 y‖ ^ 2 = ‖gap K K' x y‖ ^ 2 + (K.height 0 x - K'.height 0 y) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Fin.sum_univ_three]
  simp only [gap, integral.planar, Knot.Link.height, Complex.sub_re, Complex.sub_im,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- The horizontal vector between two points depends continuously on the points. -/
theorem continuous_gap (K K' : Knot3) : Continuous fun p : ℝ × ℝ => gap K K' p.1 p.2 :=
  ((contDiff_planar_knot K).continuous.comp continuous_fst).sub
    ((contDiff_planar_knot K').continuous.comp continuous_snd)

/-- The horizontal distances of the points of two knots are bounded. -/
theorem exists_norm_gap_le (K K' : Knot3) : ∃ C, 0 ≤ C ∧ ∀ x y, ‖gap K K' x y‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := ((periodic_planar K).isBounded_of_continuous Real.two_pi_pos.ne'
    (contDiff_planar_knot K).continuous).exists_norm_le
  obtain ⟨C₂, h₂⟩ := ((periodic_planar K').isBounded_of_continuous Real.two_pi_pos.ne'
    (contDiff_planar_knot K').continuous).exists_norm_le
  refine ⟨C₁ + C₂, ?_, fun x y => ?_⟩
  · exact add_nonneg ((norm_nonneg _).trans (h₁ _ (mem_range_self 0)))
      ((norm_nonneg _).trans (h₂ _ (mem_range_self 0)))
  · exact (norm_sub_le _ _).trans (add_le_add (h₁ _ (mem_range_self x)) (h₂ _ (mem_range_self y)))

/-- After multiplication of the heights by `l ≥ 1` two disjoint knots are still disjoint. -/
theorem le_stretched_sq (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ} (hl : 1 ≤ l)
    (x y : ℝ) : δ ^ 2 ≤ ‖gap K K' x y‖ ^ 2 + (l * (K.height 0 x - K'.height 0 y)) ^ 2 := by
  have h1 := pow_le_pow_left₀ hδ.le (hd x y) 2
  rw [norm_sub_sq] at h1
  have h2 : (K.height 0 x - K'.height 0 y) ^ 2 ≤ (l * (K.height 0 x - K'.height 0 y)) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)
  linarith

/-- The kernel is a continuous function of the two points. -/
theorem continuous_pairKernel (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : Continuous fun p : ℝ × ℝ => pairKernel K K' l p.1 p.2 := by
  have h1 := continuous_gap K K'
  have h2 : Continuous fun p : ℝ × ℝ => K.height 0 p.1 - K'.height 0 p.2 :=
    ((K.contDiff_height 0).continuous.comp continuous_fst).sub
      ((K'.contDiff_height 0).continuous.comp continuous_snd)
  refine continuous_const.div (((h1.norm.pow 2).add ((h2.const_mul l).pow 2)).sqrt.pow 3)
    fun p => (pow_pos (Real.sqrt_pos.2 ?_) 3).ne'
  exact (pow_pos hδ 2).trans_le (le_stretched_sq hδ hd hl p.1 p.2)

/-- The integral over the first knot in one half of the integrand. -/
def stretchPart (K K' : Knot3) (l y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi,
    pairKernel K K' l x y • (deriv (K.height 0) x • conj (gap K K' x y))

/-- The integral over the first knot is a continuous function of the point of the second one. -/
theorem continuous_stretchPart (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {l : ℝ}
    (hl : 1 ≤ l) : Continuous (stretchPart K K' l) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y x =>
    pairKernel K K' l x y • (deriv (K.height 0) x • conj (gap K K' x y))) ?_ _ _
  exact ((continuous_pairKernel hδ hd hl).comp continuous_swap).smul
    ((((K.contDiff_height 0).continuous_deriv (by simp)).comp continuous_snd).smul
      (Complex.continuous_conj.comp ((continuous_gap K K').comp continuous_swap)))

/-- The integral over the first knot does not change after one turn along the second one. -/
theorem periodic_stretchPart (K K' : Knot3) (l : ℝ) :
    Function.Periodic (stretchPart K K' l) (2 * Real.pi) := fun y => by
  simp only [stretchPart, pairKernel, gap, (periodic_planar K') y, (K'.periodic_height 0) y]

/-- The integral over the first knot as a sum of integrals over the heights of its edges. -/
theorem stretchPart_eq (hP : M.PresentsBy K s) (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖)
    {l : ℝ} (hl : 1 ≤ l) (y : ℝ) :
    stretchPart K K' l y = ∑ e, ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
      ∫ t in Ioo (M.lo e) (M.hi e),
        stretchKernel l (‖M.pos e t - integral.planar K' 0 y‖ ^ 2) (t - K'.height 0 y) •
          conj (M.pos e t - integral.planar K' 0 y) := by
  have hy : Continuous fun x : ℝ => (x, y) := by fun_prop
  have hc : Continuous fun x => pairKernel K K' l x y •
      (deriv (K.height 0) x • conj (gap K K' x y)) :=
    ((continuous_pairKernel hδ hd hl).comp hy).smul
      (((K.contDiff_height 0).continuous_deriv (by simp)).smul
        (Complex.continuous_conj.comp ((continuous_gap K K').comp hy)))
  refine (hP.integral_eq_sum_arcs hc fun x => ?_).trans (Finset.sum_congr rfl fun e _ =>
    hP.integral_arc e fun x hx => ?_)
  · simp only [pairKernel, gap, (periodic_planar K) x, (K.periodic_height 0) x,
      (periodic_deriv_height K) x]
  · rw [hP.pos e x hx, smul_comm]
    rfl

/-- The data of an edge of `K` that the kernel needs: the points of the edge are at a positive
distance from the point `K' y`. -/
theorem le_edge_sq (hP : M.PresentsBy K s) (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖)
    (e : Fin M.c) (y t : ℝ) (ht : t ∈ Ioo (M.lo e) (M.hi e)) :
    δ ^ 2 ≤ ‖M.pos e t - integral.planar K' 0 y‖ ^ 2 + (t - K'.height 0 y) ^ 2 := by
  have h1 := hP.pos e _ (hP.edgeParam_mem ht)
  have h2 := le_stretched_sq hδ hd le_rfl (edgeParam K s e t) y
  rw [hP.height_edgeParam ht] at h1 h2
  rw [h1]
  simpa only [one_mul, gap] using h2

/-- The horizontal distances of the points of an edge from the points of `K'` are bounded. -/
theorem norm_pos_sub_le (hP : M.PresentsBy K s) {C : ℝ} (hC : ∀ x y, ‖gap K K' x y‖ ≤ C)
    (e : Fin M.c) (y t : ℝ) (ht : t ∈ Ioo (M.lo e) (M.hi e)) :
    ‖conj (M.pos e t - integral.planar K' 0 y)‖ ≤ C := by
  have h1 := hP.pos e _ (hP.edgeParam_mem ht)
  rw [hP.height_edgeParam ht] at h1
  rw [h1, RCLike.norm_conj]
  exact hC _ _

/-- The integral over the first knot is bounded, uniformly in `l ≥ 1`. -/
theorem exists_norm_stretchPart_le (hP : M.PresentsBy K s) (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) :
    ∃ B, ∀ l, 1 ≤ l → ∀ y, ‖stretchPart K K' l y‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gap_le K K'
  refine ⟨∑ _e : Fin M.c, (∫ x : ℝ, 1 / Real.sqrt (1 / 2 * x ^ 2 + 2 * 0 * x + δ ^ 2 / 2) ^ 3) * C,
    fun l hl y => ?_⟩
  rw [stretchPart_eq hP hδ hd hl]
  refine norm_sum_le_of_le _ fun e _ => ?_
  have h1 : ‖((bif M.up e then 1 else -1 : ℤ) : ℂ)‖ = 1 := by cases M.up e <;> simp
  rw [norm_mul, h1, one_mul]
  exact norm_integral_stretchKernel_le (pow_pos hδ 2) (fun t _ => sq_nonneg _)
    (le_edge_sq hP hδ hd e y) (norm_pos_sub_le hP hC e y) hC0 hl

open Classical in
/-- The integral over the first knot tends to a sum over the edges that pass the height of the
point `K' y`, unless this is a critical level of `K`. -/
theorem tendsto_stretchPart (hP : M.PresentsBy K s) (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {y : ℝ} (hlo : ∀ e, K'.height 0 y ≠ M.lo e)
    (hhi : ∀ e, K'.height 0 y ≠ M.hi e) :
    Tendsto (fun l => stretchPart K K' l y) atTop (𝓝 (∑ e, ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
      if M.Alive e (K'.height 0 y) then
        2 / (M.pos e (K'.height 0 y) - integral.planar K' 0 y) else 0)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gap_le K K'
  refine Tendsto.congr' (f₁ := fun l => ∑ e, ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
      ∫ t in Ioo (M.lo e) (M.hi e),
        stretchKernel l (‖M.pos e t - integral.planar K' 0 y‖ ^ 2) (t - K'.height 0 y) •
          conj (M.pos e t - integral.planar K' 0 y)) ?_ (tendsto_finsetSum _ fun e _ => ?_)
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (stretchPart_eq hP hδ hd hl y).symm
  · have hcp := (hP.contDiffOn_pos e).continuousOn.sub
      (continuousOn_const (c := integral.planar K' 0 y))
    have h1 := tendsto_integral_stretchKernel (τ := K'.height 0 y) (pow_pos hδ 2)
      (fun t _ => sq_nonneg _) (le_edge_sq hP hδ hd e y) (norm_pos_sub_le hP hC e y)
      (hcp.norm.pow 2) (Complex.continuous_conj.comp_continuousOn hcp) (hlo e) (hhi e)
    have h2 : (if M.Alive e (K'.height 0 y) then
        2 / (M.pos e (K'.height 0 y) - integral.planar K' 0 y) else 0) =
        if K'.height 0 y ∈ Ioo (M.lo e) (M.hi e) then
          (2 / ‖M.pos e (K'.height 0 y) - integral.planar K' 0 y‖ ^ 2) •
            conj (M.pos e (K'.height 0 y) - integral.planar K' 0 y) else 0 := by
      refine if_congr Iff.rfl ?_ rfl
      rw [div_eq_mul_inv 2 (_ : ℂ), Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.real_smul]
      push_cast
      ring
    rw [h2]
    exact h1.const_mul _

/-- Two points of equal height on two knots are at the positive distance of the knots. -/
theorem le_norm_pos_sub_pos (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s') (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {e : Fin M.c} {f : Fin M'.c} {t : ℝ} (he : M.Alive e t)
    (hf : M'.Alive f t) : δ ≤ ‖M.pos e t - M'.pos f t‖ := by
  have h1 := le_edge_sq hP hδ hd e (edgeParam K' s' f t) t he
  have h2 := hP'.pos f _ (hP'.edgeParam_mem hf)
  rw [hP'.height_edgeParam hf] at h1 h2
  rw [h2]
  rw [sub_self, zero_pow two_ne_zero, add_zero] at h1
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- The slope of an edge of `K'`, divided by the distance to an edge of `K`, is integrable over the
common heights. -/
theorem integrableOn_deriv_pos_div (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s')
    (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) (e : Fin M.c) (f : Fin M'.c) :
    IntegrableOn (fun t => deriv (M'.pos f) t / (M.pos e t - M'.pos f t))
      (Ioo (M'.lo f) (M'.hi f) ∩ Ioo (M.lo e) (M.hi e)) := by
  have hm : MeasurableSet (Ioo (M'.lo f) (M'.hi f) ∩ Ioo (M.lo e) (M.hi e)) :=
    measurableSet_Ioo.inter measurableSet_Ioo
  have hle := fun t (ht : t ∈ Ioo (M'.lo f) (M'.hi f) ∩ Ioo (M.lo e) (M.hi e)) =>
    le_norm_pos_sub_pos hP hP' hδ hd ht.2 ht.1
  have hc : ContinuousOn (fun t => (M.pos e t - M'.pos f t)⁻¹)
      (Ioo (M'.lo f) (M'.hi f) ∩ Ioo (M.lo e) (M.hi e)) :=
    (((hP.contDiffOn_pos e).continuousOn.mono inter_subset_right).sub
      ((hP'.contDiffOn_pos f).continuousOn.mono inter_subset_left)).inv₀
        fun t ht => norm_pos_iff.1 (hδ.trans_le (hle t ht))
  have hb : ∀ᵐ t ∂volume.restrict (Ioo (M'.lo f) (M'.hi f) ∩ Ioo (M.lo e) (M.hi e)),
      ‖(M.pos e t - M'.pos f t)⁻¹‖ ≤ δ⁻¹ :=
    (ae_restrict_iff' hm).2 (Eventually.of_forall fun t ht => by
      rw [norm_inv]
      exact inv_anti₀ hδ (hle t ht))
  have h := ((hP'.integrableOn_deriv_pos f).mono_set
    (inter_subset_left (t := Ioo (M.lo e) (M.hi e)))).mul_bdd (hc.aestronglyMeasurable hm) hb
  exact h.congr (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)

/-- **The limit of one half of the linking integral** of two knots whose heights are multiplied by
`l → ∞`: a sum of integrals over the common heights of an edge of `K` and an edge of `K'`. -/
theorem tendsto_integral_stretchPart (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s')
    (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) :
    Tendsto (fun l => ∫ y in (0 : ℝ)..2 * Real.pi,
      stretchPart K K' l y * deriv (integral.planar K' 0) y) atTop
      (𝓝 (2 * ∑ e, ∑ f, ((bif M.up e then 1 else -1 : ℤ) : ℂ) *
        ((bif M'.up f then 1 else -1 : ℤ) : ℂ) *
          ∫ t in {t | M.Alive e t ∧ M'.Alive f t},
            deriv (M'.pos f) t / (M.pos e t - M'.pos f t))) := by
  classical
  obtain ⟨B, hB⟩ := exists_norm_stretchPart_le hP hδ hd
  -- the integral over the second knot as a sum over its edges
  have hsum : ∀ l, 1 ≤ l → ∫ y in (0 : ℝ)..2 * Real.pi,
      stretchPart K K' l y * deriv (integral.planar K' 0) y =
      ∑ f, ((bif M'.up f then 1 else -1 : ℤ) : ℂ) * ∫ t in Ioo (M'.lo f) (M'.hi f),
        stretchPart K K' l (edgeParam K' s' f t) * deriv (M'.pos f) t := fun l hl => by
    refine (hP'.integral_eq_sum_arcs ((continuous_stretchPart hδ hd hl).mul
      ((contDiff_planar_knot K').continuous_deriv (by simp))) fun y => ?_).trans
      (Finset.sum_congr rfl fun f _ => hP'.integral_arc f fun y hy => ?_)
    · simp only [Pi.mul_apply, periodic_stretchPart K K' l y, periodic_deriv_planar K' y]
    · rw [Pi.mul_apply, hP'.edgeParam_height hy, hP'.deriv_planar_eq hy, mul_smul_comm]
  -- the limit of the summand of an edge
  have hlim : ∀ f, Tendsto (fun l => ∫ t in Ioo (M'.lo f) (M'.hi f),
      stretchPart K K' l (edgeParam K' s' f t) * deriv (M'.pos f) t) atTop
      (𝓝 (∫ t in Ioo (M'.lo f) (M'.hi f), ∑ e, ((bif M.up e then 1 else -1 : ℤ) : ℂ) * 2 *
        indicator (Ioo (M.lo e) (M.hi e))
          (fun t => deriv (M'.pos f) t / (M.pos e t - M'.pos f t)) t)) := fun f => by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * ‖deriv (M'.pos f) t‖)
      ?_ ?_ ((hP'.integrableOn_deriv_pos f).norm.const_mul B) ?_
    · filter_upwards [eventually_ge_atTop 1] with l hl
      exact (((continuous_stretchPart hδ hd hl).comp_continuousOn
        (hP'.contDiffOn_edgeParam f).continuousOn).aestronglyMeasurable measurableSet_Ioo).mul
        (hP'.integrableOn_deriv_pos f).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with l hl
      exact Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB l hl _) (norm_nonneg _)
    · have hfin : (range M.lo ∪ range M.hi).Finite := (finite_range _).union (finite_range _)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.2 (hfin.measure_zero volume)] with t ht htf
      have h1 := hP'.height_edgeParam htf
      have h2 := hP'.pos f _ (hP'.edgeParam_mem htf)
      rw [h1] at h2
      have h3 := tendsto_stretchPart (y := edgeParam K' s' f t) hP hδ hd
        (fun e h => ht (Or.inl ⟨e, by rw [← h, h1]⟩)) (fun e h => ht (Or.inr ⟨e, by rw [← h, h1]⟩))
      rw [h1, ← h2] at h3
      convert h3.mul_const (deriv (M'.pos f) t) using 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : M.Alive e t
      · rw [if_pos he, indicator_of_mem (by exact he)]
        ring
      · rw [if_neg he, indicator_of_notMem (by exact he)]
        ring
  refine Tendsto.congr' (f₁ := fun l => ∑ f, ((bif M'.up f then 1 else -1 : ℤ) : ℂ) *
      ∫ t in Ioo (M'.lo f) (M'.hi f),
        stretchPart K K' l (edgeParam K' s' f t) * deriv (M'.pos f) t) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (hsum l hl).symm
  convert tendsto_finsetSum Finset.univ fun f _ =>
    (hlim f).const_mul ((bif M'.up f then 1 else -1 : ℤ) : ℂ) using 2
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hint : ∀ e, IntegrableOn (fun t => ((bif M.up e then 1 else -1 : ℤ) : ℂ) * 2 *
      indicator (Ioo (M.lo e) (M.hi e))
        (fun t => deriv (M'.pos f) t / (M.pos e t - M'.pos f t)) t) (Ioo (M'.lo f) (M'.hi f)) :=
    fun e => Integrable.const_mul ((integrable_indicator_iff measurableSet_Ioo).2 (by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, inter_comm]
      exact integrableOn_deriv_pos_div hP hP' hδ hd e f)) _
  rw [integral_finsetSum _ fun e _ => hint e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_comm]
  have hset : Ioo (M.lo e) (M.hi e) ∩ Ioo (M'.lo f) (M'.hi f) =
      {t | M.Alive e t ∧ M'.Alive f t} := rfl
  rw [hset]
  ring

end Pushoff

end Kontsevich

end
