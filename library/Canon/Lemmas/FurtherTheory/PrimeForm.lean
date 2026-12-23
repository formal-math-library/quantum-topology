/-
The prime form of a path.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.RamifiedRoot.DoublePole

/-!
# The prime form of a path

The definition of the kernels takes the prime form from integrals of the Bergman kernel along a
path.  Where a coordinate `σ` along the path has `dσ dσ' / (σ - σ')²` for the polar part of the
Bergman kernel, the integrals are computed here, and their limits at the ends of the path exist also
where the function `u` is the same at both ends.

## Main results

* `FurtherTheory.inversePrimeForm_eq`: the value in terms of the coordinate.
* `FurtherTheory.tendsto_inversePrimeForm`: its limit at the ends of an interval.
* `FurtherTheory.tendsto_inversePrimeForm_of_pos`: the case of a monotone function `u`.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {γ : ℝ → X} {φ σ ρ : ℝ → ℂ} {M : ℝ → ℝ → ℂ} {a b : ℝ}

/-- The number `1 / (E √(du du'))` in terms of a coordinate `σ` along the path in which the Bergman
kernel is `dσ dσ' / (σ - σ')²` up to a continuous function: it is `√(σ' σ') / (σ - σ')`, with the
derivatives of `σ` with respect to `u`, times an exponential. -/
theorem inversePrimeForm_eq (hab : a < b) (hφ : IsCoordinate φ (Icc a b))
    (hσ : IsCoordinate σ (Icc a b)) (hM : Continuous (Function.uncurry M))
    (h1 : ∀ t ∈ Icc a b, formAlong S.du γ t = deriv φ t)
    (h2 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      formAlong (fun p => formAlong (S.bergman p) γ t) γ s =
        deriv σ s * deriv σ t / (σ s - σ t) ^ 2 + M s t)
    (hρ : ContinuousOn ρ (Icc a b))
    (hρ' : ∀ t ∈ Icc a b, Complex.exp (ρ t) * deriv φ t = deriv σ t) :
    inversePrimeForm S γ a b =
      Complex.exp (((∫ s in a..b, ∫ t in a..b, M s t) + ρ a + ρ b) / 2) / (σ b - σ a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have h3 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ r in t..s, formAlong S.du γ r = φ s - φ t :=
    fun s hs t ht => by
      have h4 : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hs
      rw [intervalIntegral.integral_congr fun r hr => h1 r (h4 hr),
        intervalIntegral.integral_deriv_eq_sub
          (fun r hr => (hφ.analytic r (h4 hr)).differentiableAt)
          ((hφ.analytic.deriv.continuousOn.mono h4).intervalIntegrable)]
  obtain ⟨L, hL, hexp, -⟩ := hφ.exists_log hab.le
  obtain ⟨i1, e1⟩ := hφ.integral_integral_doublePole_sub hab (l := fun t => L (t, t))
    (by fun_prop) fun t ht => (hexp t ht t ht).trans (dslope_same _ _)
  obtain ⟨i2, e2⟩ := hσ.integral_integral_doublePole_sub hab (l := fun t => L (t, t) + ρ t)
    (by fun_prop) fun t ht => by
      rw [Complex.exp_add, hexp t ht t ht, dslope_same, mul_comm, hρ' t ht]
  have i3 : IntervalIntegrable (fun s => ∫ t in a..b, M s t) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hM a b) _ _
  have h4 : (∫ s in a..b, ∫ t in a..b, (formAlong (fun p => formAlong (S.bergman p) γ t) γ s -
      formAlong S.du γ s * formAlong S.du γ t / (∫ r in t..s, formAlong S.du γ r) ^ 2)) =
      (∫ s in a..b, ∫ t in a..b, M s t) +
        (∫ s in a..b, ∫ t in a..b, (1 / ((s : ℂ) - t) ^ 2 -
          deriv φ s * deriv φ t / (φ s - φ t) ^ 2)) -
        ∫ s in a..b, ∫ t in a..b, (1 / ((s : ℂ) - t) ^ 2 -
          deriv σ s * deriv σ t / (σ s - σ t) ^ 2) := by
    rw [← intervalIntegral.integral_add i3 i1, ← intervalIntegral.integral_sub (i3.add i1) i2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab.le] at hs
    have j1 := (hφ.integral_doublePole_sub hab.le hs).1
    have j2 := (hσ.integral_doublePole_sub hab.le hs).1
    have j3 : IntervalIntegrable (M s) MeasureTheory.volume a b :=
      (hM.comp (f := fun t => (s, t)) (by fun_prop)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add j3 j1, ← intervalIntegral.integral_sub (j3.add j1) j2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton s)]
      with t hts ht
    rw [uIoc_of_le hab.le] at ht
    have ht' := Ioc_subset_Icc_self ht
    rw [h2 s hs t ht' (Ne.symm hts), h1 s hs, h1 t ht', h3 s hs t ht']
    ring
  have h5 : φ b - φ a ≠ 0 := sub_ne_zero.2 (hφ.injOn.ne hb ha hab.ne')
  have h6 : σ b - σ a ≠ 0 := sub_ne_zero.2 (hσ.injOn.ne hb ha hab.ne')
  have h7 : (b - a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hab.ne'
  rw [inversePrimeForm, h4, h3 b hb a ha, sub_div, add_div, Complex.exp_sub, Complex.exp_add, e1,
    e2, div_eq_div_iff h5 h6]
  have h8 : Complex.exp (-(L (a, a) + L (b, b)) / 2) =
      Complex.exp ((ρ a + ρ b) / 2) * Complex.exp (-(L (a, a) + ρ a + (L (b, b) + ρ b)) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h8, add_assoc (∫ s in a..b, ∫ t in a..b, M s t), add_div (∫ s in a..b, ∫ t in a..b, M s t),
    Complex.exp_add]
  have h9 := Complex.exp_ne_zero (-(L (a, a) + ρ a + (L (b, b) + ρ b)) / 2)
  field_simp

/-- The integrals of a continuous function over the squares `[a, b]²` are continuous in `a`, `b`. -/
theorem continuous_integral_square (hM : Continuous (Function.uncurry M)) :
    Continuous fun p : ℝ × ℝ => ∫ s in p.1..p.2, ∫ t in p.1..p.2, M s t := by
  have key : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → ℝ → ℂ} {u v : Y → ℝ},
      Continuous (Function.uncurry f) → Continuous u → Continuous v →
        (∀ y, Continuous (f y)) → Continuous fun y => ∫ t in u y..v y, f y t :=
    fun {Y} _ {f u v} hf hu hv hy => by
      have h0 : ∀ {w : Y → ℝ}, Continuous w → Continuous fun y => ∫ t in (0 : ℝ)..w y, f y t :=
        fun hw => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hw
      refine ((h0 hv).sub (h0 hu)).congr fun y => ?_
      exact intervalIntegral.integral_interval_sub_left ((hy y).intervalIntegrable _ _)
        ((hy y).intervalIntegrable _ _)
  have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) s => ∫ t in p.1..p.2, M s t) :=
    key (Y := (ℝ × ℝ) × ℝ) (f := fun y t => M y.2 t) (u := fun y => y.1.1) (v := fun y => y.1.2)
      (hM.comp (f := fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.2, z.2)) (by fun_prop)) (by fun_prop)
      (by fun_prop) fun y => hM.comp (f := fun t => (y.2, t)) (by fun_prop)
  exact key h1 continuous_fst continuous_snd fun p => h1.comp (f := fun s => (p, s)) (by fun_prop)

/-- The limit of these numbers at the ends of an interval. -/
theorem tendsto_inversePrimeForm {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {K : Set ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (huv : ∀ᶠ i in l, u i < v i ∧ Icc (u i) (v i) ⊆ K) (hK : K ⊆ Icc a b)
    (hφ : IsCoordinate φ K) (hσ : IsCoordinate σ K) (hσ' : ContinuousOn σ (Icc a b))
    (hab : σ a ≠ σ b) (hM : Continuous (Function.uncurry M))
    (h1 : ∀ t ∈ K, formAlong S.du γ t = deriv φ t)
    (h2 : ∀ s ∈ K, ∀ t ∈ K, s ≠ t → formAlong (fun p => formAlong (S.bergman p) γ t) γ s =
      deriv σ s * deriv σ t / (σ s - σ t) ^ 2 + M s t)
    (hρ : ContinuousOn ρ (Icc a b)) (hρ' : ∀ t ∈ K, Complex.exp (ρ t) * deriv φ t = deriv σ t) :
    Tendsto (fun i => inversePrimeForm S γ (u i) (v i)) l
      (𝓝 (Complex.exp (((∫ s in a..b, ∫ t in a..b, M s t) + ρ a + ρ b) / 2) / (σ b - σ a))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hu' : Tendsto u l (𝓝[Icc a b] a) := tendsto_nhdsWithin_iff.2 ⟨hu, by
    filter_upwards [huv] with i hi using hK (hi.2 (left_mem_Icc.2 hi.1.le))⟩
  have hv' : Tendsto v l (𝓝[Icc a b] b) := tendsto_nhdsWithin_iff.2 ⟨hv, by
    filter_upwards [huv] with i hi using hK (hi.2 (right_mem_Icc.2 hi.1.le))⟩
  have hle : a ≤ b := by
    obtain ⟨i, hi⟩ := huv.exists
    exact ((hK (hi.2 (left_mem_Icc.2 hi.1.le))).1).trans (hK (hi.2 (left_mem_Icc.2 hi.1.le))).2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hle
  have hb : b ∈ Icc a b := right_mem_Icc.2 hle
  have e1 := ((continuous_integral_square hM).tendsto (a, b)).comp (hu.prodMk_nhds hv)
  refine Tendsto.congr' ?_ (((((e1.add ((hρ a ha).tendsto.comp hu')).add
    ((hρ b hb).tendsto.comp hv')).div_const 2).cexp).div
      (((hσ' b hb).tendsto.comp hv').sub ((hσ' a ha).tendsto.comp hu')) (sub_ne_zero.2 hab.symm))
  filter_upwards [huv] with i hi
  exact (inversePrimeForm_eq hi.1 (hφ.mono hi.2) (hσ.mono hi.2) hM (fun t ht => h1 t (hi.2 ht))
    (fun s hs t ht => h2 s (hi.2 hs) t (hi.2 ht)) (hρ.mono (hi.2.trans hK))
      fun t ht => hρ' t (hi.2 ht)).symm

/-- The limit where `u` is a constant multiple of a monotone function along the path, and the
parameter is the other coordinate. -/
theorem tendsto_inversePrimeForm_of_pos {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (huv : ∀ᶠ i in l, u i < v i ∧ Icc (u i) (v i) ⊆ Icc a b) (hφ : AnalyticOnNhd ℝ φ (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < deriv φ t) {k : ℂ} (hk : k ≠ 0)
    (hM : Continuous (Function.uncurry M)) (h1 : ∀ t ∈ Icc a b, formAlong S.du γ t = k * deriv φ t)
    (h2 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      formAlong (fun q => formAlong (S.bergman q) γ t) γ s = (1 / (s - t) ^ 2 : ℝ) + M s t) :
    Tendsto (fun i => inversePrimeForm S γ (u i) (v i)) l
      (𝓝 (Complex.exp (((∫ s in a..b, ∫ t in a..b, M s t) -
        (Real.log (deriv φ a * deriv φ b) : ℝ)) / 2) / (k * (b - a)))) := by
  have hd : ∀ {t}, t ∈ Icc a b → deriv (fun t => k * (φ t : ℂ)) t = k * (deriv φ t : ℝ) :=
    fun ht => ((hφ _ ht).differentiableAt.hasDerivAt.ofReal_comp.const_mul k).deriv
  have hd' : ∀ t : ℝ, deriv (fun t : ℝ => (t : ℂ)) t = 1 := fun t =>
    (hasDerivAt_id t).ofReal_comp.deriv
  have hne : ∀ {t}, t ∈ Icc a b → ((deriv φ t : ℝ) : ℂ) ≠ 0 := fun ht => by
    exact_mod_cast (hpos _ ht).ne'
  have hmono : StrictMonoOn φ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
    hφ.continuousOn fun t ht => hpos t (interior_subset ht)
  have h3 : ContinuousOn (fun t => -(Complex.log k + (Real.log (deriv φ t) : ℝ))) (Icc a b) :=
    (continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn
      (hφ.deriv.continuousOn.log fun t ht => (hpos t ht).ne'))).neg
  have h4 := tendsto_inversePrimeForm (S := S) (γ := γ) (φ := fun t => k * φ t) (σ := fun t => t)
    hu hv huv subset_rfl
    ⟨fun t ht => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hφ t ht)),
      fun t ht => (hd ht).trans_ne (mul_ne_zero hk (hne ht)),
      fun s hs t ht h => hmono.injOn hs ht (by exact_mod_cast mul_left_cancel₀ hk h)⟩
    ⟨fun t _ => Complex.ofRealCLM.analyticAt t, fun t _ => (hd' t).trans_ne one_ne_zero,
      fun s _ t _ h => by exact_mod_cast h⟩
    Complex.continuous_ofReal.continuousOn (by exact_mod_cast hab.ne) hM
    (fun t ht => (h1 t ht).trans (hd ht).symm)
    (fun s hs t ht hst => (h2 s hs t ht hst).trans (by rw [hd', hd']; push_cast; ring))
    h3 fun t ht => by
      rw [hd ht, hd', Complex.exp_neg, Complex.exp_add, Complex.exp_log hk, ← Complex.ofReal_exp,
        Real.exp_log (hpos t ht), inv_mul_cancel₀ (mul_ne_zero hk (hne ht))]
  refine h4.trans_eq (congrArg 𝓝 ?_)
  rw [Real.log_mul (hpos a ⟨le_rfl, hab.le⟩).ne' (hpos b ⟨hab.le, le_rfl⟩).ne', ← div_div,
    ← Complex.exp_log hk, ← Complex.exp_sub, Complex.exp_log hk]
  push_cast
  congr 2
  ring

/-- The factor made of prime forms is not zero if those of the single paths are not. -/
theorem primeFactor_ne_zero {N : ℕ} {γ : Fin N → ℝ → X} (h : ∀ k, ∃ C ≠ 0,
    Tendsto (fun ε => inversePrimeForm S (γ k) ε (1 - ε)) (𝓝[>] 0) (𝓝 C)) :
    primeFactor S γ ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
  obtain ⟨C, hC, hk⟩ := h k
  rwa [hk.limUnder_eq]

/-- The middle parts of the interval `[0, 1]`. -/
theorem eventually_Icc_subset :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 - ε ∧ Icc ε (1 - ε) ⊆ Ioo 0 1 := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos one_pos)] with ε hε
  exact ⟨by linarith [hε.2], fun t ht => ⟨hε.1.trans_le ht.1, by linarith [ht.2, hε.1]⟩⟩

/-- Their ends. -/
theorem tendsto_one_sub : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) :=
  ((continuous_const.sub continuous_id).tendsto' _ _ (sub_zero _)).mono_left nhdsWithin_le_nhds

end FurtherTheory

end
