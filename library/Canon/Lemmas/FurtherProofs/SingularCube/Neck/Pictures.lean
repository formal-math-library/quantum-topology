/-
The curves in which the neck meets the pictures.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Still
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TwoCurves

/-!
# The neck and the pictures

The static neck meets each of the three pictures in the ball in two unlinked circles.  For two of
the pictures these are the curves round two strands.  The strands of the third picture cross each
other: there the curves lie in two planes, and one of them lies inside the other where the planes
meet.  So the planes can be turned while the curves move apart.

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_ballPoint`: the two circles.
-/

open Function Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The strand over the line `x 2 = x 1` is the graph of a smooth function. -/
private theorem exists_strand_height : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ s, 0 < η s) ∧
    (∀ s, η s ≤ |s| + 2) ∧
      ∀ s y, y ^ 2 - s ^ 2 = bend (2 - (y ^ 2 + s ^ 2)) ↔ y ^ 2 = η s ^ 2 := by
  let W (σ : ℝ) : ℝ := (σ - bend (2 - σ)) / 2
  have hW : ContDiff ℝ ∞ W :=
    (contDiff_id.sub (contDiff_bend.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hm : StrictMono W := fun a b h => by
    have := monotone_bend (sub_le_sub_left h.le 2)
    simp only [W]
    linarith
  have hs : Surjective W := by
    refine hW.continuous.surjective ?_ ?_
    · refine (tendsto_id.atTop_div_const two_pos).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with σ h
      simp only [W, bend_of_le (show 2 - σ ≤ 1 / 4 by linarith), sub_zero, id]
    · refine tendsto_atBot_mono (fun σ => ?_) (tendsto_id.atBot_div_const two_pos)
      simp only [W, id]
      linarith [bend_nonneg (2 - σ)]
  let e := (hm.orderIsoOfSurjective W hs).toHomeomorph
  have heW (w : ℝ) : W (e.symm w) = w := e.apply_symm_apply w
  have he : ContDiff ℝ ∞ e.symm := by
    refine e.contDiff_symm_deriv (f' := fun σ => (1 + deriv bend (2 - σ)) / 2) (fun σ => ?_)
      (fun σ => ?_) hW
    · linarith [monotone_bend.deriv_nonneg (x := 2 - σ)]
    · have h1 := (contDiff_bend.differentiable (by simp) (2 - σ)).hasDerivAt
      exact (((hasDerivAt_id σ).sub (h1.comp σ ((hasDerivAt_id σ).const_sub 2))).div_const
        2).congr_deriv (by ring)
  have h0 (s : ℝ) : 0 < e.symm (s ^ 2) - s ^ 2 := by
    have h1 := heW (s ^ 2)
    have h2 : 0 ≤ e.symm (s ^ 2) := by
      by_contra! h
      simp only [W] at h1
      linarith [sq_nonneg s, bend_nonneg (2 - e.symm (s ^ 2))]
    have h3 := shear_radicand_pos h2
    simp only [W] at h1
    linarith
  refine ⟨fun s => √(e.symm (s ^ 2) - s ^ 2), ?_, fun s => Real.sqrt_pos.2 (h0 s), fun s => ?_,
    fun s y => ?_⟩
  · exact ((he.comp (contDiff_id.pow 2)).sub (contDiff_id.pow 2)).sqrt fun s => (h0 s).ne'
  · have h1 := heW (s ^ 2)
    have h2 := bend_le (2 - e.symm (s ^ 2))
    have h3 : max (2 - e.symm (s ^ 2)) 0 ≤ 2 :=
      max_le (by linarith [h0 s, sq_nonneg s]) zero_le_two
    simp only [W] at h1
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [sq_abs s, abs_nonneg s]
  · rw [Real.sq_sqrt (h0 s).le, eq_sub_iff_add_eq, ← hm.injective.eq_iff (b := e.symm _), heW]
    simp only [W]
    constructor <;> intro h <;> linarith

/-- The equation of one of the two curves (`e = 1` or `e = -1`) on the path from parallel circles
(`r = 0`) to the curves in a crossing (`r = 1`). -/
private def crossingCurve (η : ℝ → ℝ) (K e r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨9 - ‖x‖ ^ 2 - e * K * r * η (x 1), x 2 - e * (r * x 1 + 2 * (1 - r))⟩

private theorem contDiff_crossingCurve {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (K e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => crossingCurve η K e p.1 p.2 := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  exact Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
    ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).sub ((contDiff_const.mul contDiff_fst).mul
      (hη.comp (hc 1))))
    ((hc 2).sub (contDiff_const.mul ((contDiff_fst.mul (hc 1)).add (contDiff_const.mul
      (contDiff_const.sub contDiff_fst))))))

private theorem hasLineDerivAt_crossingCurve {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (K e r : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : HasLineDerivAt ℝ (crossingCurve η K e r)
      ⟨-(2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) - e * K * r * (deriv η (x 1) * v 1),
        v 2 - e * (r * v 1)⟩ x v := by
  have hX (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2)
      (2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) 0 := by
    refine (((((hX 0).pow 2).add ((hX 1).pow 2)).add ((hX 2).pow 2)).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp
      ring
    · simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hd : HasDerivAt (fun t : ℝ => η (x 1 + t * v 1)) (deriv η (x 1) * v 1) 0 :=
    HasDerivAt.comp (h₂ := η) (0 : ℝ) (by
      simpa using (hη.differentiable (by simp) (x 1)).hasDerivAt) (hX 1)
  refine (hasDerivAt_equiv_symm ((hn.const_sub 9).sub (hd.const_mul (e * K * r)))
    ((hX 2).sub ((((hX 1).const_mul r).add_const (2 * (1 - r))).const_mul e))).congr_deriv ?_
  apply Complex.ext <;> simp

/-- The curves lie between two spheres. -/
private theorem norm_of_crossingCurve {η : ℝ → ℝ} (h0 : ∀ s, 0 < η s) (h2 : ∀ s, η s ≤ |s| + 2)
    {K e r : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 10) (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : crossingCurve η K e r x = 0) :
    8 ≤ ‖x‖ ^ 2 ∧ ‖x‖ < 7 / 2 := by
  have hre : 9 - ‖x‖ ^ 2 - e * K * r * η (x 1) = 0 := congrArg Complex.re hx
  have h1 : |e * K * r * η (x 1)| ≤ 1 / 10 * (‖x‖ + 2) := by
    have h3 : |e| = 1 := by obtain rfl | rfl := he <;> simp
    rw [abs_mul, abs_mul, abs_mul, h3, one_mul, abs_of_nonneg hK0, abs_of_nonneg hr.1,
      abs_of_pos (h0 _)]
    exact mul_le_mul ((mul_le_of_le_one_right hK0 hr.2).trans hK)
      ((h2 _).trans (add_le_add_left (PiLp.norm_apply_le x 1) 2)) (h0 _).le (by norm_num)
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  have h5 : ‖x‖ < 7 / 2 := by
    by_contra! h
    nlinarith
  exact ⟨by linarith, h5⟩

/-- The curves are regular. -/
private theorem surjective_fderiv_crossingCurve {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {K e r : ℝ} (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : crossingCurve η K e r x = 0) (hn : 8 ≤ ‖x‖ ^ 2) (hK : |K * deriv η (x 1)| ≤ 1) :
    Surjective (fderiv ℝ (crossingCurve η K e r) x) := by
  have hd := ((contDiff_crossingCurve hη K e).comp (contDiff_prodMk_right r)).differentiable
    (by simp) x
  have hw := hasLineDerivAt_crossingCurve hη K e r x !₂[0, 0, 1]
  by_cases hx0 : x 0 = 0
  · refine surjective_fderiv_of_lines hd (hasLineDerivAt_crossingCurve hη K e r x !₂[0, 1, e * r])
      hw ?_ (fun h => ?_) (by simp)
    · simp
    · have him : x 2 - e * (r * x 1 + 2 * (1 - r)) = 0 := congrArg Complex.im hx
      simp only [Matrix.cons_val] at h
      have he1 : e ^ 2 = 1 := by obtain rfl | rfl := he <;> norm_num
      have he2 : |e| = 1 := by obtain rfl | rfl := he <;> simp
      have h1 : |2 * (x 1 + e * r * x 2)| ≤ 1 := by
        rw [show 2 * (x 1 + e * r * x 2) = -(e * (r * (K * deriv η (x 1)))) by
          linear_combination -h, abs_neg, abs_mul, he2, one_mul, abs_mul, abs_of_nonneg hr.1]
        exact mul_le_one₀ hr.2 (abs_nonneg _) hK
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hx0] at hn
      have h2 := (sq_le_one_iff_abs_le_one _).2 h1
      have h3 : (x 1 + e * r * x 2) ^ 2 = (1 + r ^ 2) * (x 1 ^ 2 + x 2 ^ 2) - 4 * (1 - r) ^ 2 := by
        linear_combination (-x 2 + e * r * x 1 - 2 * e * (1 - r)) * him +
          (r ^ 2 * x 1 ^ 2 + r ^ 2 * x 2 ^ 2 - 4 * (1 - r) ^ 2) * he1
      nlinarith [hr.1, hr.2, sq_nonneg r]
  · refine surjective_fderiv_of_lines hd (hasLineDerivAt_crossingCurve hη K e r x !₂[1, 0, 0])
      hw ?_ ?_ (by simp)
    · simp
    · simpa using hx0

private theorem surjective_fderiv_mul {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0 : f x = 0) (h1 : g x ≠ 0) (h : Surjective (fderiv ℝ f x)) :
    Surjective (fderiv ℝ (fun y => f y * g y) x) := fun c => (h (c / g x)).imp fun v hv => by
  simp [fderiv_fun_mul hf hg, h0, hv, mul_div_cancel₀ _ h1]

/-- For small `K` the curves in a crossing are isotopic to two parallel circles. -/
private theorem exists_areIsotopic_crossing {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h0 : ∀ s, 0 < η s)
    (h2 : ∀ s, η s ≤ |s| + 2) : ∃ K₀ > 0, ∀ K, 0 < K → K ≤ K₀ →
      AreIsotopic (fun x => crossingCurve η K 1 1 x * crossingCurve η K (-1) 1 x)
        fun x => ⟨9 - ‖x‖ ^ 2, x 2 ^ 2 - 4⟩ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv η)
    (s := Icc (-(7 / 2)) (7 / 2)) (hη.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  refine ⟨min (1 / 10) (1 / (C + 1)), by positivity, fun K hK hK' => ?_⟩
  have hK1 := hK'.trans (min_le_left _ _)
  have hK2 := (le_div_iff₀ (by positivity)).1 (hK'.trans (min_le_right _ _))
  have hd (e r : ℝ) : Differentiable ℝ (crossingCurve η K e r) :=
    ((contDiff_crossingCurve hη K e).comp (contDiff_prodMk_right r)).differentiable (by simp)
  have hn {e r : ℝ} (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
      (hx : crossingCurve η K e r x = 0) := norm_of_crossingCurve h0 h2 hK.le hK1 he hr hx
  have hs {e r : ℝ} (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
      (hx : crossingCurve η K e r x = 0) : Surjective (fderiv ℝ (crossingCurve η K e r) x) := by
    refine surjective_fderiv_crossingCurve hη he hr hx (hn he hr hx).1 ?_
    have h3 : |deriv η (x 1)| ≤ C :=
      hC _ (abs_le.1 ((PiLp.norm_apply_le x 1).trans (hn he hr hx).2.le))
    rw [abs_mul, abs_of_pos hK]
    linarith [mul_le_mul_of_nonneg_left h3 hK.le]
  have hne {r : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : crossingCurve η K 1 r x = 0)
      (h' : crossingCurve η K (-1) r x = 0) : False := by
    have h3 : 9 - ‖x‖ ^ 2 - 1 * K * r * η (x 1) = 0 := congrArg Complex.re h
    have h4 : 9 - ‖x‖ ^ 2 - -1 * K * r * η (x 1) = 0 := congrArg Complex.re h'
    have h5 : x 2 - 1 * (r * x 1 + 2 * (1 - r)) = 0 := congrArg Complex.im h
    have h6 : x 2 - -1 * (r * x 1 + 2 * (1 - r)) = 0 := congrArg Complex.im h'
    obtain rfl : r = 0 := by
      have h7 : K * η (x 1) * r = 0 := by linear_combination (h4 - h3) / 2
      exact (mul_eq_zero.1 h7).resolve_left (mul_pos hK (h0 _)).ne'
    linarith
  refine (areIsotopic_of_path ((contDiff_crossingCurve hη K 1).mul
    (contDiff_crossingCurve hη K (-1))) (fun r hr x hx => ?_) fun r hr x hx => ?_).congr
      (fun x => Iff.rfl) fun x => ?_
  · exact (mul_eq_zero.1 hx).elim (fun h => (hn (.inl rfl) hr h).2) fun h => (hn (.inr rfl) hr h).2
  · obtain h | h := mul_eq_zero.1 hx
    · exact surjective_fderiv_mul (hd 1 r x) (hd (-1) r x) h (hne h) (hs (.inl rfl) hr h)
    · have h3 := surjective_fderiv_mul (hd (-1) r x) (hd 1 r x) h (fun h' => hne h' h)
        (hs (.inr rfl) hr h)
      simp_rw [mul_comm (crossingCurve η K (-1) r _)] at h3
      exact h3
  · simp only [mul_eq_zero, crossingCurve, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    constructor
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact ⟨by linarith, by linear_combination (x 2 + 2) * h4⟩
      · exact ⟨by linarith, by linear_combination (x 2 - 2) * h4⟩
    · rintro ⟨h3, h4⟩
      have h5 : x 2 = 2 ∨ x 2 = -2 := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
      exact h5.imp (fun h => ⟨by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith⟩

/-- The picture with the crossing. -/
private theorem turnEquation_zero_iff {η : ℝ → ℝ} (h0 : ∀ s, 0 < η s)
    (h : ∀ s y, y ^ 2 - s ^ 2 = bend (2 - (y ^ 2 + s ^ 2)) ↔ y ^ 2 = η s ^ 2) {K : ℝ} (hK : 0 < K)
    (x : EuclideanSpace ℝ (Fin 3)) : turnEquation 0 (0, (ballPoint K x).2) = 0 ↔
      crossingCurve η K 1 1 x * crossingCurve η K (-1) 1 x = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, y = (9 - ‖x‖ ^ 2) / K := ⟨_, rfl⟩
  have h1 : √3 • (Knot.saddleTurn 0).symm (ballPoint K x).2 = !₂[y, x 2, x 1] := by
    change √3 • Knot.thirdTurn.symm (Knot.thirdTurn.symm (ballPoint K x).2) = _
    rw [Knot.thirdTurn_symm_apply, Knot.thirdTurn_symm_apply, ballPoint, ← hy]
    ext i
    fin_cases i <;> simp
  have h2 (e : ℝ) : crossingCurve η K e 1 x = 0 ↔ y = e * η (x 1) ∧ x 2 = e * x 1 := by
    rw [eq_div_iff hK.ne'] at hy
    simp only [crossingCurve, Complex.ext_iff, Complex.zero_re, Complex.zero_im, ← hy]
    refine and_congr ⟨fun h3 => ?_, fun h3 => by rw [h3]; ring⟩
      ⟨fun h3 => by linarith, fun h3 => by rw [h3]; ring⟩
    exact mul_right_cancel₀ hK.ne' (by linear_combination h3)
  rw [turnEquation, ballEquation, h1, saddleEquation_eq_zero_iff_first (by norm_num), mul_eq_zero,
    h2, h2]
  simp only [radSq, Matrix.cons_val, h, sq_eq_sq_iff_eq_or_eq_neg, one_mul, neg_one_mul]
  have h3 : 0 ≤ η (x 1) * x 1 ^ 2 := mul_nonneg (h0 _).le (sq_nonneg _)
  have h4 (h5 : η (x 1) * x 1 ^ 2 ≤ 0) : x 1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (le_antisymm h5 h3)).resolve_left (h0 _).ne')
  constructor
  · rintro ⟨h5 | h5, h6 | h6, h7⟩ <;> rw [h5, h6] at h7
    · exact .inl ⟨h5, h6⟩
    · exact .inl ⟨h5, by rw [h6, h4 (by linarith), neg_zero]⟩
    · exact .inr ⟨h5, by rw [h6, h4 (by linarith), neg_zero]⟩
    · exact .inr ⟨h5, h6⟩
  · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩) <;> rw [h5, h6]
    · exact ⟨.inl rfl, .inl rfl, by linarith⟩
    · exact ⟨.inr rfl, .inr rfl, by linarith⟩

/-- The pictures without crossings. -/
private theorem ballEquation_ballPoint_iff {K : ℝ} (hK : 0 < K) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ballEquation (t, (ballPoint K x).2) = 0 ↔ strandCurve K (saddleTime t) x = 0 := by
  have h1 : √3 • (ballPoint K x).2 = !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2] :=
    smul_inv_smul₀ (by positivity) _
  rw [ballEquation, h1, saddleEquation_eq_zero, planeEquation, levelEquation, strandCurve,
    Complex.ext_iff]
  simp only [radSq, Matrix.cons_val, Complex.zero_re, Complex.zero_im]
  refine and_congr_left' ?_
  rw [sub_eq_zero, div_eq_iff hK.ne', sub_eq_zero, mul_comm K]

/-- **The neck meets each picture in two unlinked circles.** -/
theorem exists_diffeomorph_ballPoint : ∃ K₀ > 0, ∀ K, 0 < K → K ≤ K₀ → ∀ j : ZMod 3,
    ∃ ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      (∀ x, 4 ≤ ‖x‖ → ψ x = x) ∧ ∀ x, turnEquation j (0, (ballPoint K (ψ x)).2) = 0 ↔
        x 2 = 0 ∧ ((x 1 - 2) ^ 2 + x 0 ^ 2 = 1 ∨ (x 1 + 2) ^ 2 + x 0 ^ 2 = 1) := by
  obtain ⟨η, hη, h0, h2, hη'⟩ := exists_strand_height
  obtain ⟨K₁, hK₁, h₁⟩ := exists_areIsotopic_crossing hη h0 h2
  obtain ⟨K₂, hK₂, h₂⟩ := exists_isotopy_strandCurve
  refine ⟨min K₁ K₂, lt_min hK₁ hK₂, fun K hK hK' j => ?_⟩
  -- the circles beside the first and beside the second axis
  obtain ⟨φ, -, hφ4, hφ⟩ := areIsotopic_circles
  obtain ⟨θ, hθ4, hθ⟩ : ∃ θ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3), (∀ x, 4 ≤ ‖x‖ → θ x = x) ∧
        ∀ x, circleEquation 2 0 1 (θ x) * circleEquation (-2) 0 1 (θ x) = 0 ↔
          x 2 = 0 ∧ ((x 1 - 2) ^ 2 + x 0 ^ 2 = 1 ∨ (x 1 + 2) ^ 2 + x 0 ^ 2 = 1) := by
    let σ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
    have hσ (x) : σ (σ x) = x := by
      ext i
      fin_cases i <;> rfl
    let σ' := σ.toContinuousLinearEquiv.toDiffeomorph
    refine ⟨((σ'.trans (φ 1)).trans σ').trans (φ 1).symm, fun x hx => ?_, fun x => ?_⟩
    · change (φ 1).symm (σ (φ 1 (σ x))) = x
      rw [hφ4 1 (σ x) (by rwa [σ.norm_map]), hσ]
      exact (φ 1).symm_apply_eq.2 (hφ4 1 x hx).symm
    · refine (hφ _).symm.trans (Iff.trans (iff_of_eq (congrArg (· = 0) ?_)) ((hφ (σ x)).trans ?_))
      · refine (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (⟨9 - ‖y‖ ^ 2, y 2 ^ 2 - 4⟩ : ℂ))
          ((φ 1).apply_symm_apply (σ (φ 1 (σ x))))).trans ?_
        rw [σ.norm_map]
        rfl
      · rw [mul_eq_zero, circleEquation_eq_zero_iff, circleEquation_eq_zero_iff, sub_neg_eq_add]
        exact and_or_left.symm
  suffices AreIsotopic (fun x => turnEquation j (0, (ballPoint K x).2))
      fun x => circleEquation 2 0 1 x * circleEquation (-2) 0 1 x by
    obtain ⟨ψ, -, hψ4, hψ⟩ := this
    refine ⟨θ.trans (ψ 1), fun x hx => ?_, fun x => (hψ (θ x)).trans (hθ x)⟩
    exact (congrArg (ψ 1) (hθ4 x hx)).trans (hψ4 1 x hx)
  have hs {s : ℝ} (hs : s = 1 ∨ s = -1) : AreIsotopic (strandCurve K s)
      fun x => circleEquation 2 0 1 x * circleEquation (-2) 0 1 x := by
    obtain ⟨ψ, hψ, hψ4, hψ1⟩ := h₂ K (by
      rw [abs_of_pos hK]
      exact hK'.trans (min_le_right _ _)) s hs
    refine ⟨ψ, hψ, hψ4, fun x => (hψ1 x).trans ?_⟩
    rw [mul_eq_zero, circleEquation_eq_zero_iff, circleEquation_eq_zero_iff, sub_neg_eq_add,
      and_or_left]
  fin_cases j
  · exact ((h₁ K hK (hK'.trans (min_le_left _ _))).trans areIsotopic_circles).congr
      (turnEquation_zero_iff h0 hη' hK) fun x => .rfl
  · refine (hs (.inl rfl)).congr (fun x => ?_) fun x => .rfl
    refine (ballEquation_of_ge le_rfl _).symm.trans ?_
    rw [ballEquation_ballPoint_iff hK, saddleTime_of_ge le_rfl]
  · refine (hs (.inr rfl)).congr (fun x => ?_) fun x => .rfl
    rw [← saddleTime_of_le (t := 0) (by norm_num), ← ballEquation_ballPoint_iff hK]
    rfl

end FurtherProofs.SingularCube
