/-
Elements of a discrete group next to a loxodromic one share no single fixed point with it.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.Cocompact

/-!
# No half-shared axes

Let a cobounded discrete group contain the dilation `z ↦ exp u * z` with `re u ≠ 0`.  No element
fixes one of `0` and `∞` without fixing the other, and some element maps `{0, ∞}` off itself.

## Main results

* `Hyperbolic.corners_eq_zero_iff`: the upper right and lower left entries vanish together.
* `Hyperbolic.exists_entries_ne_zero`: some element has a matrix without vanishing entries.
-/

open Matrix Filter Topology

namespace Hyperbolic

open UpperHalfSpace

/-- Conjugating by a dilation multiplies the two corner entries by reciprocal factors. -/
theorem affineMatrix_conj_apply (s : ℂ) (K : SpecialLinearGroup (Fin 2) ℂ) :
    let L := affineMatrix s 0 * K * affineMatrix (-s) 0
    L 0 0 = K 0 0 ∧ L 0 1 = K 0 1 * Complex.exp s ∧ L 1 0 = K 1 0 * Complex.exp (-s) ∧
      L 1 1 = K 1 1 := by
  have h : ((affineMatrix s 0 * K * affineMatrix (-s) 0 : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp (s / 2) * K 0 0 * Complex.exp (-(s / 2)),
          Complex.exp (s / 2) * K 0 1 * Complex.exp (s / 2);
          Complex.exp (-(s / 2)) * K 1 0 * Complex.exp (-(s / 2)),
          Complex.exp (-(s / 2)) * K 1 1 * Complex.exp (s / 2)] := by
    obtain ⟨a00, a01, a10, a11⟩ := affineMatrix_apply s 0
    obtain ⟨b00, b01, b10, b11⟩ := affineMatrix_apply (-s) 0
    rw [neg_div] at b00 b11
    rw [neg_neg] at b11
    rw [zero_mul] at a01 b01
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11,
        b00, b01, b10, b11]
  have h1 : Complex.exp (s / 2) * Complex.exp (-(s / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (s / 2) * Complex.exp (s / 2) = Complex.exp s := by
    rw [← Complex.exp_add]; ring_nf
  have h3 : Complex.exp (-(s / 2)) * Complex.exp (-(s / 2)) = Complex.exp (-s) := by
    rw [← Complex.exp_add]; ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp
  · linear_combination (K 0 0) * h1
  · linear_combination (K 0 1) * h2
  · linear_combination (K 1 0) * h3
  · linear_combination (K 1 1) * h1

/-- The powers of a dilation are dilations. -/
theorem moebius_affineMatrix_pow (u : ℂ) (n : ℕ) :
    moebius (affineMatrix u 0) ^ n = moebius (affineMatrix (n * u) 0) := by
  induction n with
  | zero => simp [affineMatrix_zero_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← map_mul, affineMatrix_mul, mul_zero, add_zero]
    congr 2
    push_cast
    ring

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D : ℝ}

/-- In a discrete group containing a dilation an element fixing one of `0`, `∞` fixes both. -/
theorem false_of_corner {a g : G} {u : ℂ} (hu : u.re ≠ 0)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (ha : φ a = moebius (affineMatrix u 0)) {K : SpecialLinearGroup (Fin 2) ℂ}
    (hg : φ g = moebius K) (hK : (K 1 0 = 0 ∧ K 0 1 ≠ 0 ∧ u.re < 0) ∨
      (K 0 1 = 0 ∧ K 1 0 ≠ 0 ∧ 0 < u.re)) : False := by
  -- a continuous family through the conjugates
  have hdet := Geodesic.det_eq K
  have hprod : K 0 1 * K 1 0 = 0 := by
    rcases hK with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
  let F : ℂ → SpecialLinearGroup (Fin 2) ℂ := fun w =>
    ⟨!![K 0 0, K 0 1 * w; K 1 0 * w, K 1 1], by
      rw [det_fin_two_of]; linear_combination hdet + (1 - w ^ 2) * hprod⟩
  let w : ℕ → ℂ := fun n => if K 1 0 = 0 then Complex.exp (n * u) else Complex.exp (-(n * u))
  have hF : ∀ n : ℕ, affineMatrix (n * u) 0 * K * affineMatrix (-(n * u)) 0 = F (w n) := by
    intro n
    obtain ⟨e00, e01, e10, e11⟩ := affineMatrix_conj_apply (n * u) K
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp only [F, w]
    · simpa using e00
    · rcases hK with ⟨h, -⟩ | ⟨h, h', -⟩
      · simpa [h] using e01
      · simpa [h] using e01
    · rcases hK with ⟨h, -⟩ | ⟨h, h', -⟩
      · simpa [h] using e10
      · simpa [h'] using e10
    · simpa using e11
  have hw : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rcases hK with ⟨h, -, hneg⟩ | ⟨-, h, hpos⟩
    · simp only [w, if_pos h, Complex.norm_exp, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)
    · simp only [w, if_neg h, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
  have hinj : Function.Injective w := fun m n h => by
    have h1 := congrArg norm h
    simp only [w] at h1
    split_ifs at h1
    · simpa [Complex.norm_exp, hu] using h1
    · simpa [Complex.norm_exp, hu] using h1
  have hcont : ContinuousAt (fun w => F w • o) 0 := by
    refine continuousAt_smul_of_entries (fun i j => ?_) o
    fin_cases i <;> fin_cases j <;> simp [F] <;> fun_prop
  have hlim := (tendsto_const_nhds (x := o)).dist (hcont.tendsto.comp hw)
  obtain ⟨r, hr⟩ := hlim.bddAbove_range
  let c : ℕ → G := fun n => a ^ n * g * (a ^ n)⁻¹
  have hc : ∀ n, φ (c n) = moebius (F (w n)) := by
    intro n
    rw [← hF]
    simp only [c, map_mul, map_inv, map_pow, ha, hg, moebius_affineMatrix_pow]
    congr 1
    rw [inv_eq_iff_mul_eq_one, ← map_mul, affineMatrix_mul, mul_zero, add_zero, add_neg_cancel,
      affineMatrix_zero_zero, map_one]
  have hmem : ∀ n, c n ∈ {g : G | dist o (φ g o) ≤ r} := fun n => by
    rw [Set.mem_ofPred_eq, hc]
    exact hr ⟨n, rfl⟩
  refine Set.infinite_of_injective_forall_mem (fun m n h => hinj ?_) hmem (hfin r)
  have h1 := congrArg φ h
  rw [hc, hc] at h1
  have h2 := eq_or_eq_neg_of_forall_smul_eq (F (w m)) (F (w n))
    fun p => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h1
  have h00 : K 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hprod, sub_zero] at hdet
    exact zero_ne_one hdet
  rcases h2 with h2 | h2
  · rcases hK with ⟨_, hne, _⟩ | ⟨_, hne, _⟩
    · simpa [F, hne] using congrFun (congrFun h2 0) 1
    · simpa [F, hne] using congrFun (congrFun h2 1) 0
  · exfalso
    have h3 : K 0 0 = -K 0 0 := by simpa [F] using congrFun (congrFun h2 0) 0
    exact h00 (CharZero.eq_neg_self_iff.1 h3)

/-- An element fixes `0` exactly when it fixes `∞`. -/
theorem corners_eq_zero_iff {a g : G} {u : ℂ} (hu : 0 < u.re)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (ha : φ a = moebius (affineMatrix u 0)) {K : SpecialLinearGroup (Fin 2) ℂ}
    (hg : φ g = moebius K) : K 1 0 = 0 ↔ K 0 1 = 0 := by
  refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
  · refine false_of_corner φ (a := a⁻¹) (u := -u) (by simp; linarith) hfin ?_ hg
      (Or.inl ⟨h, h', by simp; linarith⟩)
    rw [map_inv, ha, inv_eq_iff_mul_eq_one, ← map_mul, affineMatrix_mul, mul_zero, add_zero,
      add_neg_cancel, affineMatrix_zero_zero, map_one]
  · exact false_of_corner φ hu.ne' hfin ha hg (Or.inr ⟨h, h', hu⟩)

/-- Some element has a matrix without vanishing entries. -/
theorem exists_entries_ne_zero (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D) {a : G} {u : ℂ}
    (hu : 0 < u.re) (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (ha : φ a = moebius (affineMatrix u 0)) :
    ∃ (g : G) (K : SpecialLinearGroup (Fin 2) ℂ), φ g = moebius K ∧
      K 0 0 ≠ 0 ∧ K 0 1 ≠ 0 ∧ K 1 0 ≠ 0 ∧ K 1 1 ≠ 0 := by
  obtain ⟨D', hD'⟩ := exists_moebius_cobounded φ hD
  set R := D' + dist o basePoint with hR
  -- an orbit point far from the axis
  set T := Real.exp (|R| + 1) with hT
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (|R| + 1), abs_nonneg R]
  obtain ⟨g, K, hK, hg⟩ := hD' (mk ((2 * T : ℝ) : ℂ) 1 one_pos)
  have hgb : dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) (K • basePoint) ≤ R := by
    have h := dist_triangle (mk ((2 * T : ℝ) : ℂ) 1 one_pos) (φ g o) (φ g basePoint)
    rw [(φ g).dist_eq, hK, moebius_apply, moebius_apply] at h
    rw [hK, moebius_apply] at hg
    linarith
  have hz : (K • basePoint).z ≠ 0 := by
    intro h0
    set q := K • basePoint with hq
    have h1 : |Real.log 1 - Real.log q.t| ≤ R := le_trans
      (abs_log_t_sub_log_t_le (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q) hgb
    have h2 : dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos).z q.z ≤
        q.t * (Real.exp (dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q) - 1) := dist_z_le _ _
    rw [mk_z, h0, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h2
    have hqt : q.t ≤ Real.exp R := by
      rw [Real.log_one, zero_sub, abs_neg] at h1
      rw [← Real.exp_log q.t_pos]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans h1)
    have hd : Real.exp (dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q) ≤ Real.exp R :=
      Real.exp_le_exp.2 hgb
    -- but the axis point is then too far from the axis
    have h4 : 2 * T ≤ Real.exp R * Real.exp R := by
      refine h2.trans (mul_le_mul hqt (by linarith) ?_ (Real.exp_pos R).le)
      linarith [Real.one_le_exp (dist_nonneg (x := mk ((2 * T : ℝ) : ℂ) 1 one_pos) (y := q))]
    have h5 : Real.cosh (dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q) ≤ Real.exp R :=
      le_trans (by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.2 (show -dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q ≤
          dist (mk ((2 * T : ℝ) : ℂ) 1 one_pos) q by
            linarith [dist_nonneg (x := mk ((2 * T : ℝ) : ℂ) 1 one_pos) (y := q)])]) hd
    rw [cosh_dist, mk_z, mk_t, h0, sub_zero, Complex.normSq_ofReal] at h5
    have h6 : Real.exp R ≤ T := Real.exp_le_exp.2 (by linarith [le_abs_self R])
    have hqpos := q.t_pos
    -- `(4 T² + (1 - t)²) / (2 t)` exceeds `T`
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)] at h5
    nlinarith [sq_nonneg (1 - q.t), sq_nonneg (2 * T - q.t)]
  have hab : ¬ (K 1 0 = 0 ∧ K 0 1 = 0) := fun ⟨h10, h01⟩ => hz (by
    simp [smul_z_eq, h10, h01, basePoint_z])
  have had : ¬ (K 0 0 = 0 ∧ K 1 1 = 0) := fun ⟨h00, h11⟩ => hz (by
    simp [smul_z_eq, h00, h11, basePoint_z])
  have h01 : K 0 1 ≠ 0 := fun h =>
    hab ⟨(corners_eq_zero_iff φ hu hfin ha hK).2 h, h⟩
  have h10 : K 1 0 ≠ 0 := fun h =>
    hab ⟨h, (corners_eq_zero_iff φ hu hfin ha hK).1 h⟩
  -- the conjugate of the dilation
  have hzeta : Complex.exp (u / 2) - Complex.exp (-(u / 2)) ≠ 0 := sub_ne_zero.2 fun h => by
    have := congrArg norm h
    simp [Complex.norm_exp] at this
    linarith
  have hconj : φ (g * a * g⁻¹) = moebius (K * affineMatrix u 0 * K⁻¹) := by
    rw [map_mul, map_mul, map_inv, ha, hK, map_mul, map_mul, map_inv]
  have hiff := corners_eq_zero_iff φ hu hfin ha hconj
  have e : (K * affineMatrix u 0 * K⁻¹) 1 0 =
        K 1 0 * K 1 1 * (Complex.exp (u / 2) - Complex.exp (-(u / 2))) ∧
      (K * affineMatrix u 0 * K⁻¹) 0 1 =
        -(K 0 0 * K 0 1 * (Complex.exp (u / 2) - Complex.exp (-(u / 2)))) := by
    obtain ⟨a00, a01, a10, a11⟩ := affineMatrix_apply u 0
    rw [zero_mul] at a01
    constructor <;>
      simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.adjugate_fin_two, a00, a01, a10, a11] <;> ring
  rw [e.1, e.2] at hiff
  simp only [mul_eq_zero, neg_eq_zero, h01, h10, hzeta, or_false, false_or] at hiff
  refine ⟨g, K, hK, fun h => had ⟨h, hiff.2 h⟩, h01, h10, fun h => had ⟨hiff.1 h, h⟩⟩

end Hyperbolic
