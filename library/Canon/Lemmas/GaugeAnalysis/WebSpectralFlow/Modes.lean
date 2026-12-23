/-
The equation of one non-zero Fourier mode along a small path of operators.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Modes
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Algebra
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Profile

/-!
# A small perturbation of an operator with a gap

For a linear map `A` of quadruples of triples with `A ^ 2 = l ^ 2`, `1 ≤ l`, and a map `N` of norm
at most six the equation `u' + A u + s t • N u = g`, with `s t = slope * tanh t` and `slope` small,
has one bounded solution; it decays like `g`, with all derivatives at the cost of powers of `l`.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.slope`, `GaugeAnalysis.WebSpectralFlow.Mode`,
  `GaugeAnalysis.WebSpectralFlow.bracketCLM`, `GaugeAnalysis.WebSpectralFlow.symbolCLM`.

## Main results

* `GaugeAnalysis.WebSpectralFlow.exists_modeSolution`, `GaugeAnalysis.WebSpectralFlow.eq_zero_of_mode`,
  `GaugeAnalysis.WebSpectralFlow.norm_le_of_mode`.
* `GaugeAnalysis.WebSpectralFlow.contDiff_modeSolution`,
  `GaugeAnalysis.WebSpectralFlow.exists_derivative_bound`: smoothness and the bounds.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The size of the path of operators. -/
def slope : ℝ := 1 / 256

/-- The size is positive. -/
theorem slope_pos : 0 < slope := by norm_num [slope]

/-- The values of one mode. -/
abbrev Mode : Type := Fin 4 → Fin 3 → ℂ

/-- The norm of the bracket part. -/
theorem norm_bracketMap_le (v : Mode) : ‖bracketMap v‖ ≤ 6 * ‖v‖ := by
  have h : ∀ k l, ‖v k l‖ ≤ ‖v‖ := fun k l => (norm_le_pi_norm (v k) l).trans (norm_le_pi_norm v k)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  fin_cases k <;> fin_cases l <;>
    simp [bracketMap_eq] <;>
    first
    | linarith [norm_sub_le (v 2 2) (v 3 1), norm_nonneg v, h 2 2, h 3 1]
    | (refine (norm_add_le _ _).trans ?_; linarith [norm_nonneg v, h 2 1, h 3 2, h 1 0])
    | (refine (norm_sub_le _ _).trans ?_
       try simp only [norm_neg]
       linarith [norm_nonneg v, h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2,
         h 3 0, h 3 1, h 3 2])

/-- The bracket part on modes, as a map over the reals. -/
def bracketCLM : Mode →L[ℝ] Mode :=
  LinearMap.mkContinuous
    { toFun := bracketMap
      map_add' := bracketMap_add
      map_smul' := fun r v => by
        rw [← algebraMap_smul ℂ r v, bracketMap_smul, algebraMap_smul, RingHom.id_apply] }
    6 norm_bracketMap_le

/-- Its values. -/
@[simp] theorem bracketCLM_apply (v : Mode) : bracketCLM v = bracketMap v := rfl

/-- The symbol on modes, as a map over the reals. -/
def symbolCLM (a : Fin 3 → ℂ) : Mode →L[ℝ] Mode :=
  LinearMap.toContinuousLinearMap
    { toFun := symbolMap a
      map_add' := symbolMap_add a
      map_smul' := fun r v => by
        rw [← algebraMap_smul ℂ r v, symbolMap_smul, algebraMap_smul, RingHom.id_apply] }

/-- Its values. -/
@[simp] theorem symbolCLM_apply (a : Fin 3 → ℂ) (v : Mode) : symbolCLM a v = symbolMap a v := rfl

/-- The norm of the symbol. -/
theorem norm_symbolMap_le {a : Fin 3 → ℂ} {l : ℝ} (ha : ∀ μ, ‖a μ‖ ≤ l) (v : Mode) :
    ‖symbolMap a v‖ ≤ 3 * l * ‖v‖ := by
  have hl : 0 ≤ l := (norm_nonneg _).trans (ha 0)
  have h : ∀ μ k, ‖a μ • v k‖ ≤ l * ‖v‖ := fun μ k => by
    rw [norm_smul]
    exact mul_le_mul (ha μ) (norm_le_pi_norm v k) (norm_nonneg _) hl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [symbolMap_eq]
  fin_cases k <;> simp
  · refine (norm_add₃_le).trans ?_
    linarith [h 0 1, h 1 2, h 2 3]
  all_goals
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
  · linarith [h 0 0, h 1 3, h 2 2, norm_sub_le (a 1 • v 3) (a 2 • v 2)]
  · linarith [h 1 0, h 2 1, h 0 3, norm_sub_le (a 2 • v 1) (a 0 • v 3)]
  · linarith [h 2 0, h 0 2, h 1 1, norm_sub_le (a 0 • v 2) (a 1 • v 1)]

variable {A : Mode →L[ℝ] Mode} {l δ K : ℝ} {g u : ℝ → Mode}

/-- The part of a value on which the map is the scalar `r`, up to the gap. -/
def spectralPart (A : Mode →L[ℝ] Mode) (r : ℝ) : Mode →L[ℝ] Mode :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Mode + r⁻¹ • A)

/-- The map on that part. -/
theorem map_spectralPart (hA : ∀ v, A (A v) = l ^ 2 • v) {r : ℝ} (hr : r ^ 2 = l ^ 2) (hr0 : r ≠ 0)
    (v : Mode) : A (spectralPart A r v) = r • spectralPart A r v := by
  have e : r⁻¹ * l ^ 2 = r := by rw [← hr]; field_simp
  simp only [spectralPart, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul, map_add,
    hA, smul_add, smul_smul]
  rw [mul_assoc, e, mul_left_comm r, mul_inv_cancel₀ hr0]
  module

/-- The two parts add up to the value. -/
theorem spectralPart_add (A : Mode →L[ℝ] Mode) (r : ℝ) (v : Mode) :
    spectralPart A r v + spectralPart A (-r) v = v := by
  simp only [spectralPart, smul_apply, add_apply, ContinuousLinearMap.id_apply, inv_neg, neg_smul]
  module

/-- The norm of a part. -/
theorem norm_spectralPart_le (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖) {r : ℝ} (hr : |r| = l) (hl : 0 < l)
    (v : Mode) : ‖spectralPart A r v‖ ≤ 2 * ‖v‖ := by
  have h : ‖r⁻¹ • A v‖ ≤ 3 * ‖v‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, hr, inv_mul_le_iff₀ hl]
    linarith [hn v]
  have := norm_add_le v (r⁻¹ • A v)
  simp only [spectralPart, smul_apply, add_apply, ContinuousLinearMap.id_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- One part of the equation without the small term. -/
theorem exists_part (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖) {r : ℝ}
    (hr : |r| = l) (hl : 1 ≤ l) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hg : Continuous g)
    (hK : ∀ t, ‖g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ p : ℝ → Mode, (∀ t, HasDerivAt p (spectralPart A r (g t) - A (p t)) t) ∧
      ∀ t, ‖p t‖ ≤ 8 * K * Real.exp (-δ * |t|) := by
  have hl0 : 0 < l := by linarith
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr; linarith
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have hc : ∀ k i t, ‖g t k i‖ ≤ K * Real.exp (-δ * |t|) := fun k i t =>
    ((norm_le_pi_norm (g t k) i).trans (norm_le_pi_norm (g t) k)).trans (hK t)
  choose c hc' hcb using fun k i => WebIndexValue.exists_firstOrder_step (a := r) (hr ▸ hl) hδ hδ'
    (h := fun t => g t k i) ((continuous_apply i).comp ((continuous_apply k).comp hg))
    ⟨K, hc k i⟩
  have hd : ∀ t, HasDerivAt (fun s k i => c k i s) (g t - r • fun k i => c k i t) t := fun t =>
    hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun i =>
      (hc' k i t).congr_deriv (by simp [Complex.real_smul])
  refine ⟨fun t => spectralPart A r fun k i => c k i t, fun t => ?_, fun t => ?_⟩
  · refine ((spectralPart A r).hasFDerivAt.comp_hasDerivAt t (hd t)).congr_deriv ?_
    rw [map_sub, map_smul, map_spectralPart hA (by rw [← hr, sq_abs]) hr0]
  · refine (norm_spectralPart_le hn hr hl0 _).trans ?_
    have : ‖fun k i => c k i t‖ ≤ 4 * K * Real.exp (-δ * |t|) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hcb k i K (hc k i) t
    linarith

/-- The equation without the small term. -/
theorem exists_step (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖) (hl : 1 ≤ l)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hg : Continuous g)
    (hK : ∀ t, ‖g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ p : ℝ → Mode, (∀ t, HasDerivAt p (g t - A (p t)) t) ∧
      ∀ t, ‖p t‖ ≤ 16 * K * Real.exp (-δ * |t|) := by
  obtain ⟨p, hp, hpb⟩ := exists_part hA hn (abs_of_pos (by linarith : 0 < l)) hl hδ hδ' hg hK
  obtain ⟨q, hq, hqb⟩ :=
    exists_part hA hn (by rw [abs_neg, abs_of_pos (by linarith : 0 < l)] : |-l| = l) hl hδ hδ' hg hK
  refine ⟨fun t => p t + q t, fun t => ((hp t).fun_add (hq t)).congr_deriv ?_, fun t => ?_⟩
  · rw [map_add]
    conv_rhs => rw [← spectralPart_add A l (g t)]
    abel
  · exact (norm_add_le _ _).trans (by linarith [hpb t, hqb t])

/-- Without the small term a bounded homogeneous solution is zero. -/
theorem eq_zero_of_step (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖)
    (hl : 1 ≤ l) {C : ℝ} (hu : ∀ t, HasDerivAt u (-A (u t)) t) (hC : ∀ t, ‖u t‖ ≤ C) : u = 0 := by
  have hz : ∀ r, |r| = l → ∀ t, spectralPart A r (u t) = 0 := fun r hr t => by
    have hr0 : r ≠ 0 := fun h => by simp [h] at hr; linarith
    have e : spectralPart A r (A (u t)) = r • spectralPart A r (u t) := by
      rw [← map_spectralPart hA (by rw [← hr, sq_abs]) hr0]
      simp [spectralPart]
    funext k i
    refine congrFun (WebIndexValue.eq_zero_of_firstOrder (a := r) (hr ▸ hl)
      (c := fun s => spectralPart A r (u s) k i) (C := 2 * C) (fun s => ?_) fun s => ?_) t
    · have h := hasDerivAt_pi.1 (hasDerivAt_pi.1
        ((spectralPart A r).hasFDerivAt.comp_hasDerivAt s (hu s)) k) i
      refine h.congr_deriv ?_
      rw [map_neg]
      have e' : spectralPart A r (A (u s)) = r • spectralPart A r (u s) := by
        rw [← map_spectralPart hA (by rw [← hr, sq_abs]) hr0]
        simp [spectralPart]
      rw [e']
      simp [Complex.real_smul]
    · refine (norm_le_pi_norm (spectralPart A r (u s) k) i).trans ((norm_le_pi_norm _ k).trans ?_)
      exact (norm_spectralPart_le hn hr (by linarith) _).trans (by linarith [hC s])
  funext t
  rw [← spectralPart_add A l (u t), hz l (abs_of_pos (by linarith)) t,
    hz (-l) (by rw [abs_neg, abs_of_pos (by linarith)]) t, add_zero]
  rfl

/-- The small term. -/
def smallTerm (u : ℝ → Mode) (t : ℝ) : Mode := (slope * Real.tanh t) • bracketMap (u t)

/-- The bound of the small term. -/
theorem norm_smallTerm_le (u : ℝ → Mode) (t : ℝ) : ‖smallTerm u t‖ ≤ 6 * slope * ‖u t‖ := by
  rw [smallTerm, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos slope_pos]
  calc slope * |Real.tanh t| * ‖bracketMap (u t)‖ ≤ slope * 1 * (6 * ‖u t‖) := by
        gcongr
        · exact mul_nonneg slope_pos.le zero_le_one
        · exact slope_pos.le
        · exact (Real.abs_tanh_lt_one t).le
        · exact norm_bracketMap_le _
    _ = _ := by ring

/-- The small term is continuous. -/
theorem continuous_smallTerm (hu : Continuous u) : Continuous (smallTerm u) :=
  (continuous_const.mul isPath_tanh.smooth.continuous).smul (bracketCLM.continuous.comp hu)

/-- The exponential weight is at most one. -/
theorem exp_le_one (hδ : 0 ≤ δ) (t : ℝ) : Real.exp (-δ * |t|) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])

/-- A bounded homogeneous solution is zero. -/
theorem eq_zero_of_mode (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖)
    (hl : 1 ≤ l) {C : ℝ} (hu : ∀ t, HasDerivAt u (-A (u t) - smallTerm u t) t)
    (hC : ∀ t, ‖u t‖ ≤ C) : u = 0 := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have key : ∀ (j : ℕ) t, ‖u t‖ ≤ C * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => simpa using hC
    | succ j ih =>
      have hC0 : 0 ≤ C * (1 / 2) ^ j := (norm_nonneg _).trans (ih 0)
      obtain ⟨p, hp, hpb⟩ := exists_step hA hn hl le_rfl (by norm_num)
        (g := fun t => -smallTerm u t) (K := 6 * slope * (C * (1 / 2) ^ j))
        (continuous_smallTerm hcont).neg fun t => by
          simp only [norm_neg, neg_zero, zero_mul, Real.exp_zero, mul_one]
          exact (norm_smallTerm_le u t).trans
            (mul_le_mul_of_nonneg_left (ih t) (by linarith [slope_pos]))
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hpb
      have e := eq_zero_of_step hA hn hl (u := fun t => u t - p t)
        (C := C + 16 * (6 * slope * (C * (1 / 2) ^ j)))
        (fun t => ((hu t).fun_sub (hp t)).congr_deriv (by rw [map_sub]; abel))
        fun t => (norm_sub_le _ _).trans (add_le_add (hC t) (hpb t))
      intro t
      rw [sub_eq_zero.1 (congrFun e t)]
      refine (hpb t).trans ?_
      rw [pow_succ, show slope = 1 / 256 from rfl]
      linarith
  funext t
  have hlim : Tendsto (fun j : ℕ => C * (1 / 2 : ℝ) ^ j) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (Eventually.of_forall fun j => key j t))

/-- The decaying solution. -/
theorem exists_modeSolution (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖)
    (hl : 1 ≤ l) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hg : Continuous g)
    (hK : ∀ t, ‖g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ u : ℝ → Mode, (∀ t, HasDerivAt u (g t - A (u t) - smallTerm u t) t) ∧
      ∀ t, ‖u t‖ ≤ 32 * K * Real.exp (-δ * |t|) := by
  classical
  let T : ℕ → Type := fun j =>
    {h : ℝ → Mode // Continuous h ∧ ∀ t, ‖h t‖ ≤ K * (1 / 2) ^ j * Real.exp (-δ * |t|)}
  choose sol hsol hsolb using fun j (h : T j) => exists_step hA hn hl hδ hδ' h.2.1 h.2.2
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  let next : ∀ j, T j → T (j + 1) := fun j h => ⟨fun t => -smallTerm (sol j h) t,
    (continuous_smallTerm (continuous_iff_continuousAt.2 fun t => (hsol j h t).continuousAt)).neg,
    fun t => by
      rw [norm_neg]
      refine (norm_smallTerm_le _ t).trans ((mul_le_mul_of_nonneg_left (hsolb j h t)
        (by linarith [slope_pos])).trans ?_)
      have : 0 ≤ K * (1 / 2) ^ j * Real.exp (-δ * |t|) := by positivity
      rw [pow_succ, show slope = 1 / 256 from rfl]
      linarith⟩
  let src : ∀ j, T j := fun j => Nat.rec ⟨g, hg, fun t => by simpa using hK t⟩ next j
  let w : ℕ → ℝ → Mode := fun j => sol j (src j)
  have hw : ∀ j t, ‖w j t‖ ≤ 16 * (K * (1 / 2) ^ j) * Real.exp (-δ * |t|) := fun j t =>
    hsolb j (src j) t
  have hs : ∀ t, Summable fun j => (src j).1 t := fun t =>
    Summable.of_norm_bounded ((summable_geometric_two.mul_left K).mul_right _)
      fun j => (src j).2.2 t
  have hsw : ∀ t, Summable fun j => w j t := fun t =>
    Summable.of_norm_bounded (((summable_geometric_two.mul_left K).mul_left 16).mul_right _)
      fun j => hw j t
  refine ⟨fun t => ∑' j, w j t, fun t => ?_, fun t => ?_⟩
  · have h := hasDerivAt_tsum (g := w) (g' := fun j s => (src j).1 s - A (w j s))
      (u := fun j => K * (1 / 2) ^ j * (1 + 48 * l))
      ((summable_geometric_two.mul_left K).mul_right _)
      (fun j s => hsol j (src j) s) (fun j s => ?_) (hsw 0) t
    · refine h.congr_deriv ?_
      have e : ∀ j, (src (j + 1)).1 t = -smallTerm (w j) t := fun j => rfl
      rw [(hs t).tsum_sub ((hsw t).mapL A), ← A.map_tsum (hsw t), (hs t).tsum_eq_zero_add]
      simp only [e, smallTerm, tsum_neg, ← bracketCLM_apply]
      rw [((hsw t).mapL bracketCLM).tsum_const_smul, bracketCLM.map_tsum (hsw t)]
      show g t + -((slope * Real.tanh t) • ∑' j, bracketMap (w j t)) - _ = _
      simp only [bracketCLM_apply]
      abel
    · refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(src j).1 s‖ ≤ K * (1 / 2) ^ j := ((src j).2.2 s).trans
        (mul_le_of_le_one_right (by positivity) (exp_le_one hδ s))
      have h2 : ‖A (w j s)‖ ≤ 48 * l * (K * (1 / 2) ^ j) := (hn _).trans <| by
        refine (mul_le_mul_of_nonneg_left ((hw j s).trans (mul_le_of_le_one_right (by positivity)
          (exp_le_one hδ s))) (by linarith)).trans_eq ?_
        ring
      linarith
  · refine (tsum_of_norm_bounded (((summable_geometric_two.mul_left K).mul_left 16).mul_right
      (Real.exp (-δ * |t|))).hasSum fun j => hw j t).trans_eq ?_
    rw [tsum_mul_right, tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    ring

/-- A bounded solution decays like the right-hand side. -/
theorem norm_le_of_mode (hA : ∀ v, A (A v) = l ^ 2 • v) (hn : ∀ v, ‖A v‖ ≤ 3 * l * ‖v‖)
    (hl : 1 ≤ l) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hg : Continuous g)
    (hu : ∀ t, HasDerivAt u (g t - A (u t) - smallTerm u t) t) {C : ℝ} (hC : ∀ t, ‖u t‖ ≤ C)
    (hK : ∀ t, ‖g t‖ ≤ K * Real.exp (-δ * |t|)) (t : ℝ) :
    ‖u t‖ ≤ 32 * K * Real.exp (-δ * |t|) := by
  obtain ⟨p, hp, hpb⟩ := exists_modeSolution hA hn hl hδ hδ' hg hK
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have e := eq_zero_of_mode hA hn hl (u := fun s => u s - p s) (C := C + 32 * K)
    (fun s => ((hu s).fun_sub (hp s)).congr_deriv (by
      simp only [smallTerm, map_sub, ← bracketCLM_apply, smul_sub]
      abel))
    fun s => (norm_sub_le _ _).trans
      (add_le_add (hC s) ((hpb s).trans (mul_le_of_le_one_right (by positivity) (exp_le_one hδ s))))
  rw [sub_eq_zero.1 (congrFun e t)]
  exact hpb t

/-- A solution with a smooth right-hand side is smooth. -/
theorem contDiff_modeSolution (hg : ContDiff ℝ ∞ g)
    (hu : ∀ t, HasDerivAt u (g t - A (u t) - smallTerm u t) t) : ContDiff ℝ ∞ u := by
  refine contDiff_infty.2 fun k => ?_
  induction k with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hu t).continuousAt)
  | succ k ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hu t).differentiableAt, by simp, ?_⟩
    rw [show deriv u = fun t => g t - A (u t) - smallTerm u t from funext fun t => (hu t).deriv]
    exact ((hg.of_le (by exact_mod_cast le_top)).sub (A.contDiff.comp ih)).sub
      (((contDiff_const.mul (isPath_tanh.smooth.of_le (by exact_mod_cast le_top)))).smul
        (bracketCLM.contDiff.comp ih))

/-- The derivatives of a decaying solution decay, at the cost of powers of `l`. -/
theorem exists_derivative_bound (k : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (A : Mode →L[ℝ] Mode) (l δ K : ℝ)
    (g u : ℝ → Mode), (∀ v, ‖A v‖ ≤ 3 * l * ‖v‖) → 1 ≤ l →
      ContDiff ℝ ∞ g → (∀ t, HasDerivAt u (g t - A (u t) - smallTerm u t) t) →
      (∀ t, ‖u t‖ ≤ 32 * K * Real.exp (-δ * |t|)) →
      (∀ i ≤ k, ∀ t, ‖iteratedDeriv i g t‖ ≤ K * Real.exp (-δ * |t|)) →
      ∀ t, ‖iteratedDeriv k u t‖ ≤ B * l ^ k * K * Real.exp (-δ * |t|) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => exact ⟨32, by norm_num, fun A l δ K g u _ _ _ _ hK _ t => by simpa using hK t⟩
  | succ k =>
    choose B hB0 hB using fun i : Fin (k + 1) => ih i i.2
    choose S hS using fun i : ℕ => isPath_tanh.decay i
    refine ⟨1 + 3 * B (Fin.last k) + ∑ i : Fin (k + 1),
      (k.choose i : ℝ) * (slope * |S i|) * (6 * B ⟨k - i, by omega⟩), ?_,
      fun A l δ K g u hn hl hg hu hK hgK t => ?_⟩
    · have := hB0 (Fin.last k)
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg slope_pos.le (abs_nonneg _)))
          (mul_nonneg (by norm_num) (hB0 _)))
    have hus := contDiff_modeSolution hg hu
    have hK0 : 0 ≤ K := by
      simpa using (norm_nonneg _).trans (hgK 0 (Nat.zero_le _) 0)
    have hN : ∀ (i : ℕ) (_ : i ≤ k), ‖iteratedDeriv i u t‖ ≤
        B ⟨i, by omega⟩ * l ^ k * K * Real.exp (-δ * |t|) := fun i hi => by
      refine (hB ⟨i, by omega⟩ A l δ K g u hn hl hg hu hK (fun j hj => hgK j ?_) t).trans ?_
      · simp only at hj
        omega
      · have := hB0 ⟨i, by omega⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hl hi) this) hK0) (Real.exp_pos _).le
    have hL : ∀ (L : Mode →L[ℝ] Mode) (C : ℝ), 0 ≤ C → (∀ v, ‖L v‖ ≤ C * ‖v‖) → ∀ i,
        ‖iteratedDeriv i (fun s => L (u s)) t‖ ≤ C * ‖iteratedDeriv i u t‖ := fun L C hC hL i => by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (L.norm_iteratedFDeriv_comp_left hus.contDiffAt (by exact_mod_cast le_top)).trans
        (mul_le_mul_of_nonneg_right (L.opNorm_le_bound hC hL) (norm_nonneg _))
    have hs : ‖iteratedDeriv k (smallTerm u) t‖ ≤ ∑ i : Fin (k + 1),
        (k.choose i : ℝ) * (slope * |S i|) * (6 * B ⟨k - i, by omega⟩) *
          (l ^ k * K * Real.exp (-δ * |t|)) := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_smul_le (N := ∞) (contDiff_const.mul isPath_tanh.smooth)
        (bracketCLM.contDiff.comp hus) t (by exact_mod_cast le_top)).trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖iteratedFDeriv ℝ (i : ℕ) (fun s => slope * Real.tanh s) t‖ ≤ slope * |S i| := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, norm_mul,
          Real.norm_of_nonneg slope_pos.le]
        refine mul_le_mul_of_nonneg_left ((hS i t).trans ?_) slope_pos.le
        simpa using le_abs_self (S i)
      have h2 := (hL bracketCLM 6 (by norm_num) norm_bracketMap_le (k - i)).trans
        (mul_le_mul_of_nonneg_left (hN (k - i) (Nat.sub_le _ _)) (by norm_num : (0 : ℝ) ≤ 6))
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h2
      calc _ ≤ (k.choose i : ℝ) * (slope * |S i|) *
            (6 * (B ⟨k - i, by omega⟩ * l ^ k * K * Real.exp (-δ * |t|))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg slope_pos.le (abs_nonneg _)))
        _ = _ := by ring
    rw [iteratedDeriv_succ', show deriv u = fun t => g t - A (u t) - smallTerm u t from
      funext fun s => (hu s).deriv]
    have hgt : ContDiffAt ℝ (k : ℕ) g t := hg.contDiffAt.of_le (by exact_mod_cast le_top)
    have hAt : ContDiffAt ℝ (k : ℕ) (fun s => A (u s)) t :=
      (A.contDiff.comp hus).contDiffAt.of_le (by exact_mod_cast le_top)
    have hst : ContDiffAt ℝ (k : ℕ) (smallTerm u) t :=
      ((contDiff_const.mul isPath_tanh.smooth).smul
        (bracketCLM.contDiff.comp hus)).contDiffAt.of_le (by exact_mod_cast le_top)
    rw [iteratedDeriv_fun_sub (hgt.sub hAt) hst, iteratedDeriv_fun_sub hgt hAt]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (hgK k (Nat.le_succ k) t) ((hL A (3 * l) (by positivity) hn k).trans
        (mul_le_mul_of_nonneg_left (hN k le_rfl) (by positivity))))) hs) ?_)
    rw [← Finset.sum_mul]
    set Z := ∑ i : Fin (k + 1), (k.choose i : ℝ) * (slope * |S i|) * (6 * B ⟨k - i, by omega⟩)
    have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg slope_pos.le (abs_nonneg _)))
          (mul_nonneg (by norm_num) (hB0 _))
    have hp : l ^ k ≤ l ^ (k + 1) := pow_le_pow_right₀ hl (Nat.le_succ k)
    have hp1 : 1 ≤ l ^ (k + 1) := one_le_pow₀ hl
    have hE : 0 ≤ K * Real.exp (-δ * |t|) := by positivity
    have e1 := mul_le_mul_of_nonneg_right hp1 hE
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hE) hZ
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl]
    rw [pow_succ] at *
    linarith

end GaugeAnalysis.WebSpectralFlow

end
