import Canon.Lemmas.Hyperbolic.FrameFlow.Energy

/-!
# Horospherical averages of flowed vectors are uniformly equicontinuous

Relative to the size of an earlier average, and up to an exponentially small error, the average of a
flowed vector at a suitable time in each unit interval moves little under small group elements.
-/

noncomputable section

open MeasureTheory Matrix Complex Filter
open scoped RealInnerProductSpace Topology

namespace Hyperbolic.FrameFlow

/-- The parameters of the big cell tend to zero at the identity. -/
lemma tendsto_bigCell_coords :
    Tendsto (fun g : G => (‖g.1 1 0 / g.1 0 0‖, |2 * (Complex.log (g.1 0 0)).re|,
      |2 * (Complex.log (g.1 0 0)).im|, ‖g.1 0 1 / g.1 0 0‖)) (𝓝 1) (𝓝 (0, 0, 0, 0)) := by
  have h : ∀ i j, Continuous fun g : G => g.1 i j := fun i j => by fun_prop
  have h1 : ((1 : G).1 0 0) ∈ Complex.slitPlane := by simp
  have hlog : ContinuousAt (fun g : G => Complex.log (g.1 0 0)) 1 :=
    (h 0 0).continuousAt.clog h1
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
  · have := (((h 1 0).continuousAt (x := (1 : G))).div (h 0 0).continuousAt (by simp)).norm.tendsto
    simpa using this
  · have := ((continuous_re.continuousAt.comp hlog).const_mul 2).abs.tendsto
    simpa using this
  · have := ((continuous_im.continuousAt.comp hlog).const_mul 2).abs.tendsto
    simpa using this
  · have := (((h 0 1).continuousAt (x := (1 : G))).div (h 0 0).continuousAt (by simp)).norm.tendsto
    simpa using this

/-- Upper translations fix the upper direction. -/
lemma conjMat_upper_eMat (w c : ℂ) : conjMat (upper w) (c • eMat) = c • eMat := by
  rw [conjMat, ← upper_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMat, mul_apply, Fin.sum_univ_two]

namespace SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : SmoothRep E)

/-- A shorter average is the average at an earlier time. -/
lemma norm_heat_half_rep_flow_le (x : E) (t : ℝ) :
    ‖S.heat (1 / 2) (S.rep (flow t) x)‖ ≤ ‖S.flowAvg x (t - 1)‖ := by
  have h : S.flowAvg x (t - 1) =
      S.rep (flow (-1)) (S.heat (1 * Real.exp (2 * (-1))) (S.rep (flow t) x)) := by
    rw [← heat_rep_flow, ← rep_mul_apply, ← flow_add, neg_add_eq_sub]; rfl
  rw [h, norm_rep]
  refine S.norm_heat_mono (by positivity) ?_ _
  rw [one_mul, mul_neg_one, Real.exp_neg, one_div]
  refine inv_anti₀ two_pos ?_
  linarith [Real.add_one_le_exp (2 : ℝ)]

lemma norm_rep_lower_flowAvg_sub_le (x : E) (t : ℝ) (u : ℂ) :
    ‖S.rep (lower u) (S.flowAvg x t) - S.flowAvg x t‖ ≤
      ‖u‖ / (1 / 2) * (12 * √(1 / 2) + 4 * ‖u‖) * ‖S.flowAvg x (t - 1)‖ := by
  have e : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
  have h1 := integrable_gauss (by norm_num : (0 : ℝ) < 1 / 2)
  have hsplit : ∀ y : E, S.heat 1 y = S.heat (1 / 2) (S.heat (1 / 2) y) := fun y => by
    rw [S.heat_heat (by norm_num) (by norm_num), ← e]
  have h : S.rep (lower u) (S.flowAvg x t) =
      S.heat (1 / 2) (S.rep (lower u) (S.heat (1 / 2) (S.rep (flow t) x))) := by
    simp only [flowAvg]
    rw [hsplit]
    simp only [heat, S.rep_lower_horo h1]
  rw [h, flowAvg, hsplit]
  exact (S.norm_heat_rep_lower_sub_le (by norm_num) u _).trans
    (mul_le_mul_of_nonneg_left (S.norm_heat_half_rep_flow_le x t) (by positivity))

lemma norm_rep_flow_flowAvg_sub_le (x : E) (t : ℝ) {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖S.rep (flow s) (S.flowAvg x t) - S.flowAvg x (t + s)‖ ≤
      |(Real.exp (-(2 * s)) - 1 / 2)⁻¹ - (1 / 2 : ℝ)⁻¹| *
        (Real.exp (-(2 * s)) - 1 / 2 + 4 * (Real.exp (-(2 * s)) - 1 / 2) ^ 2 / (1 / 2) + 4 * (1 / 2))
        * ‖S.flowAvg x (t + s - 1)‖ := by
  have hc : 0 < Real.exp (-(2 * s)) - 1 / 2 := by
    linarith [Real.add_one_le_exp (-(2 * s)), (abs_le.1 hs).2]
  have h : S.rep (flow s) (S.flowAvg x t) =
      S.heat (Real.exp (-(2 * s))) (S.rep (flow (t + s)) x) := by
    rw [add_comm t s, flow_add, rep_mul_apply, heat_rep_flow, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]; rfl
  have hsplit : ∀ c : ℝ, 0 < c → ∀ y : E, S.heat (c + 1 / 2) y = S.heat c (S.heat (1 / 2) y) :=
    fun c hc y => (S.heat_heat hc (by norm_num) y).symm
  have e1 : ∀ y : E, S.heat 1 y = S.heat (1 / 2) (S.heat (1 / 2) y) := fun y => by
    rw [← hsplit _ (by norm_num)]; norm_num
  have e2 : ∀ y : E, S.heat (Real.exp (-(2 * s))) y =
      S.heat (Real.exp (-(2 * s)) - 1 / 2) (S.heat (1 / 2) y) := fun y => by
    rw [← hsplit _ hc, sub_add_cancel]
  rw [h, flowAvg, e1, e2]
  refine (S.norm_heat_sub_heat_le hc (by norm_num) _).trans
    (mul_le_mul_of_nonneg_left (S.norm_heat_half_rep_flow_le x (t + s)) ?_)
  exact mul_nonneg (abs_nonneg _) (by positivity)

lemma norm_rep_rot_flowAvg_sub_le (v : S.dom) (t θ : ℝ) :
    ‖S.rep (rot θ) (S.flowAvg v t) - S.flowAvg v t‖ ≤
      |θ| * ‖S.flowAvg (S.deriv (I • hMat) v : E) t‖ := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => S.rep (rot r) (S.flowAvg v t))
      (S.rep (rot r) (S.flowAvg (S.deriv (I • hMat) v : E) t)) r := fun r => by
    have := ((S.horoCLM (integrable_gauss one_pos)).comp
      (S.rep (flow t)).toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt r
      (S.hasDerivAt_rep_rot v r)
    simp only [← flowAvg_rot]
    exact this
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => (S.norm_rep _ _).le)
    (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [mul_comm] using h

/-- Weak bound for the expanded direction. -/
lemma exists_abs_inner_flowAvg_deriv_eMat_le {c : ℂ} {i : Fin 6} (hi : lieBasis i = c • eMat) :
    ∃ C, 0 ≤ C ∧ ∀ (v u : S.dom) (t : ℝ),
      |⟪S.flowAvg v t, (S.deriv (c • eMat) u : E)⟫| ≤
        C * (Real.exp (-t) * S.sobolev v + ‖S.flowAvg (S.deriv hMat v : E) (t - 1)‖ +
          ‖S.flowAvg (S.deriv (I • hMat) v : E) (t - 1)‖ + ‖S.flowAvg v (t - 1)‖) * ‖(u : E)‖ := by
  obtain ⟨C₃, hC₃, h₃⟩ := S.exists_norm_horo_deriv_fMat_le (n := 2) le_rfl c 1
  obtain ⟨C₄, hC₄, h₄⟩ := S.exists_norm_horo_deriv_fMat_le (n := 2) le_rfl (-I * c) I
  have hk : ∀ (a : ℂ) (n : ℕ), n ≤ 2 → ∀ r : ℝ, 0 < r →
      Integrable fun z : ℂ => (a * z ^ n).re * gauss r z := fun a n hn r hr =>
    ((integrable_pow_mul_gauss hr hn).const_mul a).re.congr
      (.of_forall fun z => by simp [← mul_assoc, mul_re])
  set B : ℂ → ℝ := fun a => ∫ z : ℂ, |(a * z ^ 1).re * gauss (1 / 2) z| with hB
  refine ⟨1 + 2 * B (2 * c) + 2 * B (-I * (2 * c)) + C₃ + C₄, by simp only [hB]; positivity,
    fun v u t => ?_⟩
  set x := S.act (flow t) v
  set k : ℂ → ℂ → ℝ := fun a z => (a * z ^ 1).re * gauss 1 z
  set l : ℂ → ℂ → ℝ := fun a z => (a * z ^ 2).re * gauss 1 z
  have hkey : ⟪S.flowAvg v t, (S.deriv (c • eMat) u : E)⟫ =
      -⟪S.heat 1 (S.deriv (c • eMat) x : E) + S.horo (k (2 * c)) (S.deriv hMat x : E) +
        S.horo (k (-I * (2 * c))) (S.deriv (I • hMat) x : E) -
        S.horo (l c) (S.deriv fMat x : E) - S.horo (l (-I * c)) (S.deriv (I • fMat) x : E),
        (u : E)⟫ := by
    have i0 := S.integrable_horo (integrable_gauss one_pos) (S.deriv (c • eMat) x : E)
    have i1 := S.integrable_horo (hk (2 * c) 1 (by norm_num) 1 one_pos) (S.deriv hMat x : E)
    have i2 := S.integrable_horo (hk (-I * (2 * c)) 1 (by norm_num) 1 one_pos)
      (S.deriv (I • hMat) x : E)
    have i3 := S.integrable_horo (hk c 2 le_rfl 1 one_pos) (S.deriv fMat x : E)
    have i4 := S.integrable_horo (hk (-I * c) 2 le_rfl 1 one_pos) (S.deriv (I • fMat) x : E)
    have hpt : ∀ z, gauss 1 z • (S.deriv (c • eMat) (S.act (lower z) x) : E) =
        gauss 1 z • S.rep (lower z) (S.deriv (c • eMat) x : E) +
          k (2 * c) z • S.rep (lower z) (S.deriv hMat x : E) +
          k (-I * (2 * c)) z • S.rep (lower z) (S.deriv (I • hMat) x : E) -
          l c z • S.rep (lower z) (S.deriv fMat x : E) -
          l (-I * c) z • S.rep (lower z) (S.deriv (I • fMat) x : E) := fun z => by
      rw [deriv_act, conjMat_lower_inv_eMat]
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, deriv_smul S (2 * c * z),
        deriv_smul S (c * z ^ 2), coe_act, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_smul, map_smul, k, l]
      have e1 : (-I * (2 * c) * z ^ 1).re = (2 * c * z).im := by
        simp [mul_re, mul_im]
      have e2 : (-I * c * z ^ 2).re = (c * z ^ 2).im := by
        simp [mul_re, mul_im]
      rw [e1, e2, pow_one]
      module
    have i01 := i0.fun_add i1
    have i012 := i01.fun_add i2
    have i0123 : Integrable fun z => gauss 1 z • S.rep (lower z) (S.deriv (c • eMat) x : E) +
        k (2 * c) z • S.rep (lower z) (S.deriv hMat x : E) +
        k (-I * (2 * c)) z • S.rep (lower z) (S.deriv (I • hMat) x : E) -
        l c z • S.rep (lower z) (S.deriv fMat x : E) := i012.sub i3
    have hV : ∫ z, gauss 1 z • (S.deriv (c • eMat) (S.act (lower z) x) : E) =
        S.heat 1 (S.deriv (c • eMat) x : E) + S.horo (k (2 * c)) (S.deriv hMat x : E) +
          S.horo (k (-I * (2 * c))) (S.deriv (I • hMat) x : E) -
          S.horo (l c) (S.deriv fMat x : E) - S.horo (l (-I * c)) (S.deriv (I • fMat) x : E) := by
      rw [integral_congr_ae (.of_forall hpt), integral_sub i0123 i4, integral_sub i012 i3,
        integral_add i01 i2, integral_add i0 i1]
      rfl
    have iV : Integrable fun z => gauss 1 z • (S.deriv (c • eMat) (S.act (lower z) x) : E) :=
      (i0123.sub i4).congr (.of_forall fun z => (hpt z).symm)
    rw [← hV, real_inner_comm (u : E), ← integral_inner iV, ← integral_neg, flowAvg, heat, horo,
      real_inner_comm (S.deriv (c • eMat) u : E),
      ← integral_inner (S.integrable_horo (integrable_gauss one_pos) _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [real_inner_smul_right, x, ← coe_act, ← mul_neg]
    rw [deriv_skew_upper]
  have hflow : ∀ d : ℂ, S.deriv (d • hMat) x = S.act (flow t) (S.deriv (d • hMat) v) := fun d => by
    rw [act_deriv, conjMat_flow_hMat]
  have b0 : ‖S.heat 1 (S.deriv (c • eMat) x : E)‖ ≤ Real.exp (-t) * S.sobolev v := by
    refine (S.norm_heat_le one_pos _).trans ?_
    rw [deriv_act, ← flow_neg, conjMat_flow_eMat, map_smul, LinearMap.smul_apply, coe_act,
      norm_rep, Submodule.coe_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← hi]
    exact mul_le_mul_of_nonneg_left (S.norm_deriv_le_sobolev i v) (Real.exp_pos _).le
  have b1 : ∀ (a : ℂ) (y : E), ‖S.horo (k a) (S.rep (flow t) y)‖ ≤
      2 * B a * ‖S.flowAvg y (t - 1)‖ := fun a y => by
    simp only [k]
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num,
      S.horo_re_pow_gauss_eq (by norm_num) (by norm_num) (by norm_num) a, norm_smul]
    norm_num only [Real.norm_ofNat]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((S.norm_horo_le (hk a 1 (by norm_num) _ (by norm_num)) _).trans
      (mul_le_mul_of_nonneg_left (S.norm_heat_half_rep_flow_le y t) ?_)) two_pos.le
    positivity
  have hx1 : (S.deriv hMat x : E) = S.rep (flow t) (S.deriv hMat v : E) := by
    have := congrArg Subtype.val (hflow 1)
    simpa only [one_smul, coe_act] using this
  have n1 := b1 (2 * c) (S.deriv hMat v : E)
  have n2 := b1 (-I * (2 * c)) (S.deriv (I • hMat) v : E)
  rw [← hx1] at n1
  rw [← coe_act, ← hflow I] at n2
  have n3 := (h₃ x).trans (mul_le_mul_of_nonneg_left (S.norm_heat_half_rep_flow_le (v : E) t) hC₃)
  have n4 := (h₄ x).trans (mul_le_mul_of_nonneg_left (S.norm_heat_half_rep_flow_le (v : E) t) hC₄)
  rw [one_smul] at n3
  rw [hkey, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_add₃_le.trans (add_le_add (add_le_add b0 n1) n2)) n3)) n4).trans ?_)
  have p1 : 0 ≤ B (2 * c) := integral_nonneg fun _ => abs_nonneg _
  have p2 : 0 ≤ B (-I * (2 * c)) := integral_nonneg fun _ => abs_nonneg _
  have p3 : 0 ≤ Real.exp (-t) * S.sobolev v := mul_nonneg (Real.exp_pos _).le (S.sobolev_nonneg v)
  set A := ‖S.flowAvg (S.deriv hMat v : E) (t - 1)‖
  set D := ‖S.flowAvg (S.deriv (I • hMat) v : E) (t - 1)‖
  set F := ‖S.flowAvg (v : E) (t - 1)‖
  have : 0 ≤ A := norm_nonneg _
  have : 0 ≤ D := norm_nonneg _
  have : 0 ≤ F := norm_nonneg _
  nlinarith

/-- A weak bound on the upper derivatives bounds the motion under upper translations. -/
lemma norm_rep_upper_sub_le {y : E} {B : ℝ} (hB : 0 ≤ B) {w : ℂ}
    (h : ∀ u : S.dom, |⟪y, (S.deriv (w • eMat) u : E)⟫| ≤ B * ‖(u : E)‖) :
    ‖S.rep (upper w) y - y‖ ≤ B := by
  set z := S.rep (upper w) y - y
  have hdom : ∀ u : S.dom, |⟪z, (u : E)⟫| ≤ B * ‖(u : E)‖ := fun u => by
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ⟪y, S.rep (upper (r * -w)) (u : E)⟫)
        ⟪y, (S.deriv ((-w) • eMat) (S.act (upper (r * -w)) u) : E)⟫ r := fun r => by
      refine ((hasDerivAt_const r y).inner ℝ (S.hasDerivAt_rep_upper (-w) u r)).congr_deriv ?_
      rw [inner_zero_left, add_zero, ← coe_act, act_deriv, conjMat_upper_eMat]
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := B * ‖(u : E)‖)
      (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => by
        rw [neg_smul, map_neg, LinearMap.neg_apply, Submodule.coe_neg, inner_neg_right, norm_neg,
          Real.norm_eq_abs]
        refine (h _).trans_eq ?_
        rw [coe_act, norm_rep])
    rw [inner_sub_left, inner_rep_left, ← upper_neg]
    simpa [Real.norm_eq_abs] using hb
  have hcl : ∀ u : E, |⟪z, u⟫| ≤ B * ‖u‖ := fun u => by
    have hc : IsClosed {a : E | |⟪z, a⟫| ≤ B * ‖a‖} := isClosed_le (by fun_prop) (by fun_prop)
    exact hc.closure_subset_iff.2 (fun a ha => hdom ⟨a, ha⟩) (S.dense_dom u)
  rcases eq_or_ne z 0 with hz | hz
  · rwa [hz, norm_zero]
  · have := hcl z
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at this
    exact le_of_mul_le_mul_right this (norm_pos_iff.2 hz)

/-- The modulus of equicontinuity of averaged flowed vectors: at a suitable time in each unit
interval they move, under a small group element, by a small multiple of their earlier size plus an
exponentially small error. -/
lemma exists_equicontinuous_time :
    ∃ U ∈ 𝓝 (1 : G), ∃ ω : G → ℝ, Tendsto ω (𝓝 1) (𝓝 0) ∧
      ∀ (v : S.dom) (t : ℝ), 3 ≤ t → ∃ t' ∈ Set.Icc t (t + 1), ∀ g ∈ U,
        ‖S.rep g (S.flowAvg v t') - S.flowAvg v t'‖ ≤
          ω g * (‖S.flowAvg v (t - 3)‖ + S.sobolev v * Real.exp (-(t / 8))) := by
  obtain ⟨C₀, hC₀, hctrl⟩ := S.exists_deriv_flow_control
  obtain ⟨C₃, hC₃, hrot⟩ := S.exists_sq_norm_flowAvg_deriv_rot_le
  obtain ⟨D₁, hD₁, hup₁⟩ := S.exists_abs_inner_flowAvg_deriv_eMat_le (c := 1) (i := 2)
    (by simp [lieBasis])
  obtain ⟨D₂, hD₂, hup₂⟩ := S.exists_abs_inner_flowAvg_deriv_eMat_le (c := I) (i := 3)
    (by simp [lieBasis])
  set P : ℝ → ℝ := fun s => |(Real.exp (-(2 * s)) - 1 / 2)⁻¹ - (1 / 2 : ℝ)⁻¹| *
    (Real.exp (-(2 * s)) - 1 / 2 + 4 * (Real.exp (-(2 * s)) - 1 / 2) ^ 2 / (1 / 2) + 4 * (1 / 2))
    with hP
  set R : ℝ := 1 + √C₀ + √C₃ with hR
  set D : ℝ := (D₁ + D₂) * (3 + 2 * R)
  let F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    p.1 / (1 / 2) * (12 * √(1 / 2) + 4 * p.1) + (|P p.2.2.2.2| + √p.2.1 * R) + p.2.2.1 * R +
      p.2.2.2.1 * D
  let co : G → ℝ × ℝ × ℝ × ℝ × ℝ := fun g => (‖g.1 1 0 / g.1 0 0‖,
    |2 * (Complex.log (g.1 0 0)).re|, |2 * (Complex.log (g.1 0 0)).im|, ‖g.1 0 1 / g.1 0 0‖,
    2 * (Complex.log (g.1 0 0)).re)
  have hco : Tendsto co (𝓝 1) (𝓝 (0, 0, 0, 0, 0)) := by
    have h := tendsto_bigCell_coords
    have h1 := (continuous_fst.tendsto _).comp h
    have h2 := ((continuous_fst.comp continuous_snd).tendsto _).comp h
    have h3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h
    have h4 := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h
    exact h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds (h4.prodMk_nhds
      (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h2))))
  have hF : ContinuousAt F (0, 0, 0, 0, 0) := by
    simp only [F, hP]
    have : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
    fun_prop (disch := simpa using this)
  have hω : Tendsto (F ∘ co) (𝓝 1) (𝓝 0) := by
    have h := hF.tendsto.comp hco
    have h0 : F (0, 0, 0, 0, 0) = 0 := by norm_num [F, hP]
    rwa [h0] at h
  refine ⟨{g | g.1 0 0 ≠ 0 ∧ |2 * (Complex.log (g.1 0 0)).re| ≤ 1 / 8}, ?_, F ∘ co, hω,
    fun v t ht => ?_⟩
  · have hc : Continuous fun g : G => g.1 0 0 := by fun_prop
    have h2 := ((continuous_fst.comp continuous_snd).tendsto _).comp tendsto_bigCell_coords
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : G).1 0 0 ≠ 0),
      h2.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with g hg hg'
    exact ⟨hg, hg'⟩
  obtain ⟨⟨c, hc, hc'⟩, -⟩ := hctrl v (t - 1) (by linarith)
  rw [sub_add_cancel] at hc
  have hc1 := hc.1
  have hc2 := hc.2
  refine ⟨c + 1, ⟨by linarith, by linarith⟩, fun g hg => ?_⟩
  obtain ⟨hg0, hgs⟩ := hg
  set K := ‖S.flowAvg (v : E) (t - 3)‖ + S.sobolev v * Real.exp (-(t / 8))
  set N := S.sobolev v
  set e := Real.exp (-(t / 8))
  have hN : 0 ≤ N := S.sobolev_nonneg v
  have he : 0 < e := Real.exp_pos _
  have hK : 0 ≤ K := by positivity
  have hRnn : 1 ≤ R := by
    rw [hR]; linarith [Real.sqrt_nonneg C₀, Real.sqrt_nonneg C₃]
  have hmono : ∀ r, t - 3 ≤ r → ‖S.flowAvg (v : E) r‖ ≤ K := fun r hr =>
    (S.norm_flowAvg_antitone (v : E) hr).trans (le_add_of_nonneg_right (by positivity))
  have hexp : ∀ r, t / 4 ≤ r → Real.exp (-r) ≤ e ^ 2 := fun r hr => by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hsq : ∀ {a b C' : ℝ}, 0 ≤ a → 0 ≤ C' → a ≤ K → b ≤ e ^ 2 → √C' ≤ R - 1 →
      a ^ 2 + C' * N ^ 2 * b ≤ (R * K) ^ 2 := fun {a b C'} ha hC' haK hb hC => by
    have h1 : C' * N ^ 2 * b ≤ C' * (N * e) ^ 2 := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h2 : N * e ≤ K := le_add_of_nonneg_left (norm_nonneg _)
    have h3 : C' * (N * e) ^ 2 ≤ (√C' * K) ^ 2 := by
      rw [mul_pow √C', Real.sq_sqrt hC']; gcongr
    have h4 : √C' * K ≤ (R - 1) * K := mul_le_mul_of_nonneg_right hC hK
    nlinarith [pow_le_pow_left₀ ha haK 2, mul_nonneg (Real.sqrt_nonneg C') hK,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hRnn) hK) hK]
  have hC0R : √C₀ ≤ R - 1 := by rw [hR]; linarith [Real.sqrt_nonneg C₃]
  have hC3R : √C₃ ≤ R - 1 := by rw [hR]; linarith [Real.sqrt_nonneg C₀]
  have hA : ‖S.flowAvg (S.deriv hMat v : E) c‖ ≤ R * K :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hc'.trans (hsq (norm_nonneg _) hC₀
      (hmono _ (by linarith)) (hexp _ (by linarith)) hC0R))
  have hY : ∀ r, t - 1 ≤ r → ‖S.flowAvg (S.deriv (I • hMat) v : E) r‖ ≤ R * K := fun r hr =>
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hrot v r (by linarith)).trans
      ((le_add_of_nonneg_left (sq_nonneg (0 : ℝ))).trans
        (hsq le_rfl hC₃ hK (hexp r (by linarith)) hC3R)))
  set u := g.1 1 0 / g.1 0 0
  set s := 2 * (Complex.log (g.1 0 0)).re
  set θ := 2 * (Complex.log (g.1 0 0)).im
  set w := g.1 0 1 / g.1 0 0
  set y := S.flowAvg (v : E) (c + 1) with hy
  have b1 : ‖S.rep (lower u) y - y‖ ≤ ‖u‖ / (1 / 2) * (12 * √(1 / 2) + 4 * ‖u‖) * K :=
    (S.norm_rep_lower_flowAvg_sub_le (v : E) (c + 1) u).trans
      (mul_le_mul_of_nonneg_left (hmono _ (by linarith [hc.1])) (by positivity))
  have b2 : ‖S.rep (flow s) y - y‖ ≤ (|P s| + √|s| * R) * K := by
    have hs := abs_le.1 hgs
    have h1 := (S.norm_rep_flow_flowAvg_sub_le (v : E) (c + 1) hgs).trans
      ((le_abs_self _).trans_eq (abs_mul (P s) _))
    rw [abs_norm] at h1
    have h2 : ‖S.flowAvg (v : E) (c + 1 + s) - y‖ ≤ √|s| * (R * K) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg s)]
      rcases le_total 0 s with h | h
      · refine ((hctrl v (c + 1) (by linarith)).2 s ⟨h, by linarith⟩).trans ?_
        rw [abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (hsq (norm_nonneg _) hC₀ (hmono _ (by linarith))
          (hexp _ (by linarith)) hC0R) h
      · have h' := (hctrl v (c + 1 + s) (by linarith)).2 (-s) ⟨by linarith, by linarith⟩
        rw [add_neg_cancel_right, norm_sub_rev] at h'
        refine h'.trans ?_
        rw [abs_of_nonpos h]
        exact mul_le_mul_of_nonneg_left (hsq (norm_nonneg _) hC₀ (hmono _ (by linarith))
          (hexp _ (by linarith)) hC0R) (by linarith)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.flowAvg (v : E) (c + 1 + s)) _).trans ?_
    refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left (hmono _ (by linarith)) (abs_nonneg _)))
      h2).trans_eq ?_
    ring
  have b3 : ‖S.rep (rot θ) y - y‖ ≤ |θ| * R * K :=
    (S.norm_rep_rot_flowAvg_sub_le v (c + 1) θ).trans
      ((mul_le_mul_of_nonneg_left (hY _ (by linarith [hc.1])) (abs_nonneg θ)).trans_eq
        (mul_assoc _ _ _).symm)
  have b4 : ‖S.rep (upper w) y - y‖ ≤ ‖w‖ * D * K := by
    refine S.norm_rep_upper_sub_le (by positivity) fun a => ?_
    have hb : ∀ {Dc : ℝ} {d : ℂ}, 0 ≤ Dc → |⟪y, (S.deriv (d • eMat) a : E)⟫| ≤
        Dc * (Real.exp (-(c + 1)) * N + ‖S.flowAvg (S.deriv hMat v : E) (c + 1 - 1)‖ +
          ‖S.flowAvg (S.deriv (I • hMat) v : E) (c + 1 - 1)‖ + ‖S.flowAvg (v : E) (c + 1 - 1)‖) *
          ‖(a : E)‖ → |⟪y, (S.deriv (d • eMat) a : E)⟫| ≤ Dc * ((3 + 2 * R) * K) * ‖(a : E)‖ := by
      intro Dc d hDc h
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hDc) (norm_nonneg _))
      have i1 : Real.exp (-(c + 1)) * N ≤ K := by
        refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
        rw [mul_comm]; gcongr; linarith
      rw [add_sub_cancel_right]
      nlinarith [hY c hc.1, hmono c (by linarith [hc.1])]
    have e1 := hb hD₁ (hup₁ v a (c + 1))
    have e2 := hb hD₂ (hup₂ v a (c + 1))
    rw [one_smul] at e1
    rw [deriv_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (abs_re_le_norm w) e1 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (abs_im_le_norm w) e2 (abs_nonneg _) (norm_nonneg _))).trans_eq ?_
    simp only [D]; ring
  rw [eq_lower_mul_flow_mul_rot_mul_upper g hg0]
  simp only [rep_mul_apply]
  have key : ∀ (a : G) (z : E), ‖S.rep a z - y‖ ≤ ‖z - y‖ + ‖S.rep a y - y‖ := fun a z => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.rep a y) _).trans_eq ?_
    rw [← map_sub, norm_rep]
  rw [← eq_lower_mul_flow_mul_rot_mul_upper g hg0]
  refine ((key _ _).trans (add_le_add ((key _ _).trans (add_le_add ((key _ _).trans
    (add_le_add b4 b3)) b2)) b1)).trans_eq ?_
  simp only [Function.comp_apply, F, co, u, s, θ, w]
  ring

end SmoothRep

end Hyperbolic.FrameFlow
