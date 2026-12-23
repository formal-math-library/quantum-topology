/-
The continuity method for gauge fixing on the four-ball.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.APriori
import Canon.Lemmas.Gauge.Uhlenbeck.Bootstrap
import Canon.Lemmas.Gauge.Uhlenbeck.DomainBridge
import Canon.Lemmas.Gauge.Uhlenbeck.Flat
import Canon.Lemmas.Gauge.Uhlenbeck.LocalSlice
import Canon.Lemmas.Gauge.Uhlenbeck.UniformBounds

/-!
# The continuity method

A form on `ℝ⁴` with small curvature on the unit ball lies at time one on a path of periodic forms
with small curvature which starts at zero.  If a form of the path has a Coulomb gauge with small
fourth powers, the bootstrap and the local slice give one to every form within a step that is the
same along the whole path, and the a priori estimate restores the bound on the fourth powers.
Finitely many steps reach time one, and rescaling gives the gauge on the ball.

## Main results

* `Gauge.Uhlenbeck.exists_uniform_step`: the step of uniform size.
* `Gauge.Uhlenbeck.hasCoulombGauge`: gauge fixing in coordinates.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹] {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹}

/-- A form has a periodic Coulomb gauge in `G` whose fourth powers are bounded by `C E²` and
whose derivatives by `C E`. -/
def HasTorusGauge (G : Submonoid 𝔹) (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (C E : ℝ) : Prop :=
  ∃ u : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic u ∧ (∀ x, u x ∈ G) ∧ (∀ x, div (gaugeAct u A) x = 0) ∧
    ∑ i, quartic (gaugeAct u A i) ≤ C * E ^ 2 ∧ ∑ i, pdEnergy 1 (gaugeAct u A i) ≤ C * E

/-- The zero form has a trivial gauge. -/
theorem hasTorusGauge_of_eq_zero {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i x, A i x = 0) {C E : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) : HasTorusGauge G A C E := by
  have hz : ∀ i, A i = fun _ => (0 : 𝔹) := fun i => funext (hA i)
  refine ⟨fun _ => 1, smoothPeriodic_const 1, fun _ => G.one_mem, fun x => ?_, ?_, ?_⟩
  · simp [gaugeAct_one, div, pd, hz]
  · simp only [gaugeAct_one, hz, quartic, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, Finset.sum_const_zero]
    positivity
  · simp [gaugeAct_one, hz, pdEnergy, pd, energy]
    positivity

/-- The energy is bounded by the integral of fourth powers. -/
theorem energy_le_one_add_quartic {f : (Fin 4 → ℝ) → 𝔹} (hf : Continuous f) :
    energy f ≤ (1 + quartic f) / 2 := by
  calc energy f ≤ ∫ x in cube, (1 / 2 + ‖f x‖ ^ 4 / 2) :=
        setIntegral_mono_on (integrableOn_cube (hf.norm.pow 2))
          (integrableOn_cube (continuous_const.add ((hf.norm.fun_pow 4).div_const 2)))
          measurableSet_cube fun x _ => by nlinarith [sq_nonneg (‖f x‖ ^ 2 - 1)]
    _ = _ := by
        rw [integral_add (integrableOn_cube continuous_const)
          (integrableOn_cube ((hf.norm.fun_pow 4).div_const 2)), setIntegral_const, volume_real_cube,
          integral_div, quartic, smul_eq_mul]
        ring

/-- Fourth powers of a function which is uniformly near another one. -/
theorem quartic_le_of_norm_sub_le {f g : (Fin 4 → ℝ) → 𝔹} (hf : Continuous f) (hg : Continuous g)
    {τ : ℝ} (h : ∀ x, ‖f x - g x‖ ≤ τ) : quartic f ≤ 8 * quartic g + 8 * τ ^ 4 := by
  calc quartic f ≤ ∫ x in cube, (8 * ‖g x‖ ^ 4 + 8 * τ ^ 4) :=
        setIntegral_mono_on (integrableOn_cube (hf.norm.pow 4))
          (integrableOn_cube ((continuous_const.fun_mul (hg.norm.fun_pow 4)).add continuous_const))
          measurableSet_cube fun x _ => by
            have h1 : ‖f x‖ ≤ ‖g x‖ + τ := by
              have := norm_add_le (f x - g x) (g x)
              rw [sub_add_cancel] at this
              linarith [h x]
            refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
            have h2 := add_pow_le (norm_nonneg (g x)) ((norm_nonneg _).trans (h x)) 4
            norm_num at h2
            linarith
    _ = _ := by
        rw [integral_add (integrableOn_cube (continuous_const.fun_mul (hg.norm.fun_pow 4)))
          (integrableOn_cube continuous_const), integral_const_mul, setIntegral_const,
          volume_real_cube, quartic, one_smul]

/-- Conjugation by a unitary function does not increase the energy. -/
theorem energy_conjTensor_le {u X : (Fin 4 → ℝ) → 𝔹} (hu : SmoothPeriodic u)
    (huu : ∀ x, u x ∈ unitary 𝔹) (hX : SmoothPeriodic X) :
    energy (conjTensor u X) ≤ energy X :=
  setIntegral_mono_on (integrableOn_cube ((hu.conjTensor hX).continuous.norm.pow 2))
    (integrableOn_cube (hX.continuous.norm.pow 2)) measurableSet_cube fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_conjTensor_le huu x) 2

section Step

variable [FiniteDimensional ℂ 𝔹]

variable (𝔹) in
/-- **The step of uniform size.**  Along a smooth path of periodic forms which vanish near the
sides of the cube and have curvature energy at most a small bound, there is one step within which
a Coulomb gauge with the a priori bounds passes from one time to another. -/
theorem exists_uniform_step : ∃ C E₀ : ℝ, 0 < C ∧ 0 < E₀ ∧
    ∀ (G : Submonoid 𝔹) (𝔤 : Submodule ℝ 𝔹), GaugeGroup G 𝔤 →
    ∀ (A : ℝ → Fin 4 → (Fin 4 → ℝ) → 𝔹) (E : ℝ),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × (Fin 4 → ℝ) => A p.1 i p.2) → (∀ t i, Periodic (A t i)) →
      (∀ t i x, A t i x ∈ 𝔤) → (∀ t i, ∀ x ∈ slab, A t i x = 0) → 0 ≤ E → E ≤ E₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∑ i, ∑ j, energy (curv (A t) i j) ≤ E) →
      ∃ h > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ h →
        HasTorusGauge G (A t) C E → HasTorusGauge G (A s) C E := by
  obtain ⟨η₁, C, hη₁, hC, hap⟩ := exists_apriori 𝔹
  obtain ⟨η₂, hη₂, hboot⟩ := exists_sobolev_four_le (𝔹 := 𝔹)
  obtain ⟨η₃, hη₃, hslice⟩ := exists_local_slice 𝔹
  set q := min (η₁ / 16) (min η₂ η₃) with hq
  have hq0 : 0 < q := lt_min (by positivity) (lt_min hη₂ hη₃)
  refine ⟨C, √(q / C), hC, by positivity, fun G 𝔤 hG A E hA hAp hA𝔤 hAslab hE hEle henergy => ?_⟩
  have hEq : C * E ^ 2 ≤ q := by
    have h := pow_le_pow_left₀ hE hEle 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hC] at h
    linarith
  have hAt : ∀ t i, SmoothPeriodic (A t i) := fun t i =>
    ⟨contDiff_slice (f := fun t => A t i) (hA i) t, hAp t i⟩
  -- the constants of the bootstrap and of the slice
  have hF : ∀ i j, ContDiff ℝ ∞ fun z : ℝ × (Fin 4 → ℝ) => curv (A z.1) i j z.2 := fun i j =>
    ((contDiff_pd_uncurry (f := fun t => A t j) (hA j) i).sub
      (contDiff_pd_uncurry (f := fun t => A t i) (hA i) j)).add
      (((hA i).mul (hA j)).sub ((hA j).mul (hA i)))
  choose K hK using fun i j => exists_covBound (A := A) (X := fun t => curv (A t) i j)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hA hAp 3 (hF i j)
    (fun t => (smoothPeriodic_curv (hAt t) i j).2)
  set M := max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 4 => K p.1 p.2)
    (2 + q / 2 + C * E) with hM
  obtain ⟨Φ, hΦ⟩ := hboot M
  set τ := min 1 (η₁ / 64) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  obtain ⟨δ, hδ, hsl⟩ := hslice G 𝔤 hG Φ τ hτ0
  set ε := min 1 (δ / (4 * (|Φ| + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hεδ : 4 * (Φ * ε ^ 2) ≤ δ := by
    have h1 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le (min_le_left _ _) two_ne_zero
    have h2 : 4 * (|Φ| + 1) * ε ≤ δ := by
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith [le_abs_self Φ, sq_nonneg ε, abs_nonneg Φ]
  have hX : ∀ i, ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (Fin 4 → ℝ) => A z.1.2 i z.2 - A z.1.1 i z.2 :=
    fun i => ((hA i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub
      ((hA i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
  choose h hh hsmall using fun i => exists_covBound_lt_of_diagonal (A := A) hA hAp 4
    (X := fun q x => A q.2 i x - A q.1 i x) (hX i)
    (fun q => ((hAt q.2 i).sub (hAt q.1 i)).2) (fun t x => sub_self _) hε0
  refine ⟨Finset.univ.inf' Finset.univ_nonempty h, (Finset.lt_inf'_iff _).2 fun i _ => hh i,
    fun t ht s hs hts ⟨u, hu, huG, hdiv, hquart, hpd⟩ => ?_⟩
  have huU : ∀ x, u x ∈ unitary 𝔹 := fun x => hG.mem_unitary _ (huG x)
  -- the bootstrap at time `t`
  have hsob : ∑ i, sobolev 1 (gaugeAct u (A t) i) ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : ∀ i, sobolev 1 (gaugeAct u (A t) i) ≤
        (1 + quartic (gaugeAct u (A t) i)) / 2 + pdEnergy 1 (gaugeAct u (A t) i) := fun i => by
      rw [sobolev_one]
      exact add_le_add (energy_le_one_add_quartic (smoothPeriodic_gaugeAct hu (hAt t) i).continuous)
        (le_of_eq rfl)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  obtain ⟨hfour, hconj⟩ := hΦ (A t) u (hAt t) hu huU hdiv
    (hquart.trans (hEq.trans ((min_le_right _ _).trans (min_le_left _ _)))) hsob fun i j =>
      (hK i j t ht).mono ((Finset.le_sup' (fun p : Fin 4 × Fin 4 => K p.1 p.2)
        (Finset.mem_univ (i, j))).trans (le_max_left _ _))
  -- the slice
  have hclose : ∑ i, sobolev 4 (fun x => gaugeAct u (A s) i x - gaugeAct u (A t) i x) ≤ δ := by
    simp only [gaugeAct_sub]
    refine (Finset.sum_le_sum fun i _ => hconj _ ε ((hAt s i).sub (hAt t i))
      (hsmall i t ht s hs (hts.trans (Finset.inf'_le _ (Finset.mem_univ i))))).trans ?_
    simpa using hεδ
  obtain ⟨v, hv, hvG, hvdiv, hvτ⟩ := hsl (gaugeAct u (A t)) (gaugeAct u (A s))
    (smoothPeriodic_gaugeAct hu (hAt t)) (smoothPeriodic_gaugeAct hu (hAt s))
    (fun i x => hG.gaugeAct_mem hu.differentiable huG i (hA𝔤 t i x))
    (fun i x => hG.gaugeAct_mem hu.differentiable huG i (hA𝔤 s i x)) hdiv
    (hquart.trans (hEq.trans ((min_le_right _ _).trans (min_le_right _ _)))) hfour hclose
  rw [← gaugeAct_mul hu.differentiable hv.differentiable huU] at hvdiv hvτ
  -- the a priori estimate at time `s`
  have hw : SmoothPeriodic fun x => u x * v x := hu.mul hv
  have hwG : ∀ x, u x * v x ∈ G := fun x => G.mul_mem (huG x) (hvG x)
  have hwU : ∀ x, u x * v x ∈ unitary 𝔹 := fun x => hG.mem_unitary _ (hwG x)
  have hc : ∀ i, SmoothPeriodic (gaugeAct (fun x => u x * v x) (A s) i) :=
    smoothPeriodic_gaugeAct hw (hAt s)
  have hsmallc : ∑ i, quartic (gaugeAct (fun x => u x * v x) (A s) i) ≤ η₁ := by
    refine (Finset.sum_le_sum fun i _ => quartic_le_of_norm_sub_le (hc i).continuous
      (smoothPeriodic_gaugeAct hu (hAt t) i).continuous (hvτ i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : τ ^ 4 ≤ η₁ / 64 :=
      (pow_le_of_le_one hτ0.le (min_le_left _ _) (by norm_num)).trans (min_le_right _ _)
    push_cast
    linarith [hquart.trans (hEq.trans (min_le_left _ _))]
  obtain ⟨hp, hqq⟩ := hap _ hc hvdiv ⟨_, hw, hwU, fun x hx i => by
    simp [gaugeAct, hAslab s i x hx]⟩ hsmallc
  have hF0 : (0 : ℝ) ≤ ∑ i, ∑ j, energy (curv (gaugeAct (fun x => u x * v x) (A s)) i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => energy_nonneg _
  have hFE : ∑ i, ∑ j, energy (curv (gaugeAct (fun x => u x * v x) (A s)) i j) ≤ E := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (henergy s hs)
    rw [curv_gaugeAct (hAt s) hw hwU]
    exact energy_conjTensor_le hw hwU (smoothPeriodic_curv (hAt s) i j)
  exact ⟨_, hw, hwG, hvdiv, hqq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hF0 hFE 2) hC.le), hp.trans (mul_le_mul_of_nonneg_left hFE hC.le)⟩

end Step

/-- A property which passes from every time in `[0, 1]` to all times within a fixed step of it
holds at time one if it holds at time zero. -/
theorem of_uniform_step {P : ℝ → Prop} {h : ℝ} (hh : 0 < h) (h0 : P 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ h → P t → P s) : P 1 := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hh
  have hN0 : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  have key : ∀ n : ℕ, n ≤ N + 1 → P (n / (N + 1)) := by
    intro n
    induction n with
    | zero => intro; simpa using h0
    | succ n ih =>
      intro hn
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast hn
      push_cast at hn'
      refine hstep _ ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩ _ ⟨by positivity, ?_⟩ ?_
        (ih (Nat.le_of_succ_le hn))
      · push_cast
        exact (div_le_one hN0).2 hn'
      · rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hN.le
  have := key (N + 1) le_rfl
  rwa [Nat.cast_succ, div_self hN0.ne'] at this

/-- A periodic Coulomb gauge of a rescaled copy of a form gives a Coulomb gauge of the form on the
ball, with the norm `L²₁` bounded by the bounds on the torus. -/
theorem exists_gauge_of_torusGauge {A A' : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA' : ∀ i, SmoothPeriodic (A' i)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4))
    (heq : ∀ i, ∀ x ∈ unitBall, A' i ((fun _ => 1 / 2) + ρ • x) = ρ⁻¹ • A i x) {C E : ℝ}
    (hE : 0 < E) (hgauge : HasTorusGauge G A' C E) :
    ∃ u : (Fin 4 → ℝ) → 𝔹, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ G) ∧
      (∀ x, sqSum x < 1 → div (gaugeAct u A) x = 0) ∧
      ∫ x in {x | sqSum x < 1}, ((∑ i, ‖gaugeAct u A i x‖ ^ 2) +
        ∑ i, ∑ j, ‖pd i (gaugeAct u A j) x‖ ^ 2) ≤ (32 + 2 * C) * E := by
  obtain ⟨u, hu, huG, hdiv, hquart, hpd⟩ := hgauge
  set c : Fin 4 → ℝ := fun _ => 1 / 2
  set b := gaugeAct u A' with hb
  have hbs : ∀ i, SmoothPeriodic (b i) := smoothPeriodic_gaugeAct hu hA'
  set v : (Fin 4 → ℝ) → 𝔹 := fun x => u (c + ρ • x) with hv
  have haff : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => c + ρ • x :=
    contDiff_const.add (contDiff_id.const_smul ρ)
  have hvs : ContDiff ℝ ∞ v := hu.1.comp haff
  have hga : ∀ i, ContDiff ℝ ∞ (gaugeAct v A i) := contDiff_gaugeAct_of_contDiff hvs hA
  have hbscale : ∀ i, ContDiff ℝ ∞ fun x => ρ • b i (c + ρ • x) := fun i =>
    ((hbs i).1.comp haff).const_smul ρ
  have hval : ∀ i, EqOn (gaugeAct v A i) (fun x => ρ • b i (c + ρ • x)) unitBall := fun i x hx =>
    gaugeAct_comp_affine hu.differentiable c ρ i
      (by rw [heq i x hx, smul_inv_smul₀ hρ.1.ne'])
  have hder : ∀ i j, ∀ x ∈ unitBall,
      pd i (gaugeAct v A j) x = ρ ^ 2 • pd i (b j) (c + ρ • x) := fun i j x hx => by
    rw [pd_eqOn_unitBall ((hga j).of_le (by simp)) ((hbscale j).of_le (by simp)) (hval j) i hx]
    have hd : HasFDerivAt (fun y => b j (c + ρ • y)) (fderiv ℝ (fun y => b j (c + ρ • y)) x) x :=
      (((hbs j).1.comp haff).differentiable (by simp) x).hasFDerivAt
    have h1 : pd i (fun y => ρ • b j (c + ρ • y)) x = ρ • pd i (fun y => b j (c + ρ • y)) x := by
      rw [pd, (hd.fun_const_smul ρ).fderiv]
      rfl
    rw [h1, pd_comp_affine (hbs j).differentiable, smul_smul, ← sq]
  refine ⟨v, hvs, fun x => huG _, fun x hx => ?_, ?_⟩
  · have hx' : x ∈ unitBall := le_of_lt hx
    simp only [div, hder _ _ x hx', ← Finset.smul_sum]
    rw [show ∑ i, pd i (b i) (c + ρ • x) = div b (c + ρ • x) from rfl, hdiv, smul_zero]
  -- the norms on the ball
  set S : (Fin 4 → ℝ) → ℝ := fun x => (∑ i, ‖gaugeAct v A i x‖ ^ 2) +
    ∑ i, ∑ j, ‖pd i (gaugeAct v A j) x‖ ^ 2 with hS
  set H : (Fin 4 → ℝ) → ℝ := fun y => ρ ^ 4 * ((∑ i, ‖b i y‖ ^ 4) / (2 * E) +
    ∑ i, ∑ j, ‖pd i (b j) y‖ ^ 2) with hH
  have hHc : Continuous H :=
    continuous_const.mul (((continuous_finsetSum _ fun i _ =>
      ((hbs i).continuous.norm.pow 4)).div_const _).add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ((hbs j).pd i).continuous.norm.pow 2))
  have hH0 : ∀ y, 0 ≤ H y := fun y => by positivity
  have hSc : Continuous S :=
    (continuous_finsetSum _ fun i _ => (hga i).continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (contDiff_pd (hga j) i).continuous.norm.pow 2)
  have hSle : ∀ x ∈ unitBall, S x ≤ 2 * E + H (c + ρ • x) := fun x hx => by
    have h1 : ∀ i, ‖gaugeAct v A i x‖ ^ 2 ≤ E / 2 + ρ ^ 4 * ‖b i (c + ρ • x)‖ ^ 4 / (2 * E) :=
      fun i => by
        rw [hval i hx, norm_smul, Real.norm_eq_abs, abs_of_pos hρ.1,
          div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (E - (ρ * ‖b i (c + ρ • x)‖) ^ 2)]
    have h2 : ∀ i j, ‖pd i (gaugeAct v A j) x‖ ^ 2 = ρ ^ 4 * ‖pd i (b j) (c + ρ • x)‖ ^ 2 :=
      fun i j => by
        rw [hder i j x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]
    calc S x ≤ (∑ i, (E / 2 + ρ ^ 4 * ‖b i (c + ρ • x)‖ ^ 4 / (2 * E))) +
          ∑ i, ∑ j, ρ ^ 4 * ‖pd i (b j) (c + ρ • x)‖ ^ 2 :=
          add_le_add (Finset.sum_le_sum fun i _ => h1 i)
            (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j))
      _ = 2 * E + H (c + ρ • x) := by
          simp only [hH, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hball : IntegrableOn (fun x => H (c + ρ • x)) unitBall :=
    (hHc.comp haff.continuous).continuousOn.integrableOn_compact isCompact_unitBall
  have hcube : ∫ y in cube, H y = ρ ^ 4 * ((∑ i, quartic (b i)) / (2 * E) +
      ∑ i, pdEnergy 1 (b i)) := by
    have hi4 : ∀ i, IntegrableOn (fun y => ‖b i y‖ ^ 4) cube :=
      fun i => integrableOn_cube ((hbs i).continuous.norm.pow 4)
    have hi2 : ∀ i j, IntegrableOn (fun y => ‖pd i (b j) y‖ ^ 2) cube :=
      fun i j => integrableOn_cube (((hbs j).pd i).continuous.norm.pow 2)
    rw [hH, integral_const_mul, integral_add
      ((integrable_finsetSum _ fun i _ => hi4 i).div_const _)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi2 i j),
      integral_div, integral_finsetSum _ fun i _ => hi4 i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi2 i j,
      Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi2 i j]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp only [pdEnergy, energy]
  calc ∫ x in {x | sqSum x < 1}, S x ≤ ∫ x in unitBall, S x :=
        setIntegral_mono_set (hSc.continuousOn.integrableOn_compact isCompact_unitBall)
          (Filter.Eventually.of_forall fun x => by positivity)
          (Filter.Eventually.of_forall fun x hx => le_of_lt (show sqSum x < 1 from hx))
    _ ≤ ∫ x in unitBall, (2 * E + H (c + ρ • x)) :=
        setIntegral_mono_on (hSc.continuousOn.integrableOn_compact isCompact_unitBall)
          ((continuous_const.add (hHc.comp haff.continuous)).continuousOn.integrableOn_compact
            isCompact_unitBall) isCompact_unitBall.measurableSet hSle
    _ = volume.real unitBall * (2 * E) + ∫ x in unitBall, H (c + ρ • x) := by
        rw [integral_add (continuousOn_const.integrableOn_compact isCompact_unitBall) hball,
          setIntegral_const, smul_eq_mul]
    _ ≤ 16 * (2 * E) + (ρ ^ 4)⁻¹ * ∫ y in cube, H y :=
        add_le_add (mul_le_mul_of_nonneg_right volume_real_unitBall_le (by positivity))
          (setIntegral_unitBall_comp_affine_le hHc hH0 hρ)
    _ ≤ (32 + 2 * C) * E := by
        have hρ4 : ρ ^ 4 ≠ 0 := pow_ne_zero _ hρ.1.ne'
        rw [hcube, inv_mul_cancel_left₀ hρ4]
        have h4 : (∑ i, quartic (b i)) / (2 * E) ≤ C * E := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => quartic_nonneg (b i)]
        linarith

/-- **Gauge fixing in coordinates**, by the continuity method along the path of periodic forms
through the given one. -/
theorem hasCoulombGauge [FiniteDimensional ℂ 𝔹] (hG : GaugeGroup G 𝔤) :
    HasCoulombGauge G 𝔤 := by
  obtain ⟨C, E₀, hC, hE₀, hstep⟩ := exists_uniform_step 𝔹
  obtain ⟨C₀, hC₀, hfam⟩ := exists_torusFamily (𝔹 := 𝔹)
  refine ⟨E₀ / (C₀ + 1), (32 + 2 * C) * (C₀ + 1), by positivity, by positivity,
    fun A hA hA𝔤 hsmall => ?_⟩
  set F := ∫ x in unitBall, density A x with hFdef
  have hF0 : 0 ≤ F := integral_nonneg fun x => density_nonneg A x
  rcases hF0.eq_or_lt' with hF | hF
  · -- vanishing curvature
    have hzero : ∀ i j, ∀ x ∈ unitBall, curv A i j x = 0 := by
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => density_nonneg A x)
        ((continuous_density hA).continuousOn.integrableOn_compact isCompact_unitBall)).1 hF
      have hopen : ∀ x, sqSum x < 1 → density A x = 0 := by
        intro x hx
        refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin 4 → ℝ))) (g := fun _ => 0)
          (ae_restrict_of_ae_restrict_of_subset
            (fun y hy => le_of_lt (show sqSum y < 1 from hy)) hae)
          (isOpen_lt contDiff_sqSum.continuous continuous_const)
          (continuous_density hA).continuousOn continuousOn_const hx
      intro i j x hx
      have hd : density A x = 0 := by
        have hlim : Filter.Tendsto (fun t : ℝ => density A (t • x))
            (nhdsWithin 1 (Iio (1 : ℝ))) (nhds (density A x)) := by
          have h := ((continuous_density hA).comp (continuous_id.smul continuous_const :
            Continuous fun t : ℝ => t • x)).tendsto (1 : ℝ)
          simpa [Function.comp_def] using h.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        refine (hopen _ ?_).symm
        have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
        rw [sqSum_smul]
        nlinarith [show sqSum x ≤ 1 from hx, sqSum_nonneg x]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg ‖curv A k l x‖).1 hd i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg ‖curv A i l x‖).1 h1 j
        (Finset.mem_univ j)
      simpa using h2
    obtain ⟨u, hu, huG, hu0⟩ := exists_gauge_eq_zero_of_curv_eq_zero hG hA hA𝔤 hzero
    have hpd0 : ∀ i j, ∀ x ∈ unitBall, pd i (gaugeAct u A j) x = 0 := fun i j x hx => by
      rw [pd_eqOn_unitBall ((contDiff_gaugeAct_of_contDiff hu hA j).of_le (by simp))
        (contDiff_const (c := (0 : 𝔹))) (hu0 j) i hx]
      simp [pd]
    refine ⟨u, hu, huG, fun x hx => ?_, le_of_eq ?_⟩
    · simp [div, hpd0 _ _ x (le_of_lt (show sqSum x < 1 from hx))]
    · rw [hF, mul_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hx' : x ∈ unitBall := le_of_lt (show sqSum x < 1 from hx)
      simp [hu0 _ x hx', hpd0 _ _ x hx']
  obtain ⟨ρ, hρ, A', hA's, hA'p, hA'g, hslab, hA'0, henergy, hA'1⟩ := hfam A 𝔤 hA hA𝔤 F hF
  set E := (C₀ + 1) * F with hEdef
  have hEle : E ≤ E₀ := by
    rw [hEdef, mul_comm, ← le_div_iff₀ (by positivity)]
    exact hsmall.le
  obtain ⟨h, hh, hnext⟩ := hstep G 𝔤 hG A' E hA's hA'p hA'g hslab (by positivity) hEle
    fun t ht => (henergy t ht).trans (le_of_eq (by rw [hEdef, hFdef]; simp only [density]; ring))
  have hone : HasTorusGauge G (A' 1) C E := of_uniform_step
    (P := fun t => HasTorusGauge G (A' t) C E) hh
    (hasTorusGauge_of_eq_zero hA'0 hC.le (by positivity)) hnext
  obtain ⟨u, hu, huG, hdiv, hbound⟩ := exists_gauge_of_torusGauge hA
    (fun i => ⟨contDiff_slice (f := fun t => A' t i) (hA's i) 1, hA'p 1 i⟩) hρ hA'1
    (by positivity) hone
  exact ⟨u, hu, huG, hdiv, hbound.trans (le_of_eq (by rw [hEdef]; ring))⟩

end Gauge.Uhlenbeck
