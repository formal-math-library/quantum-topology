/-
The divisible parts of the potentials of the mirror curve of a torus-knot brane.
-/
import Canon.Lemmas.Homfly.FangZong.CurveSide
import Canon.Lemmas.Homfly.FangZong.QPolynomial
import Canon.Lemmas.Homfly.TorusKnot.RecursionPotential
import Canon.Lemmas.Homfly.TorusKnot.RecursionUnstable
import Canon.Lemmas.TopologicalRecursion.PotentialSeries

/-!
# The divisible parts of the potentials of the mirror curve

At `η^(Q μ)` the potential `W_(g,n)` has the coefficient `(-1)^n Q^(-n)` times the value at `q` of
the glued polynomial of the torus knot `T(Q, P)` with the sign `(-1)^((P+Q)|μ|)`, over `∏ μ`.
This holds also for the disc and the annulus.

## Main definitions

* `GromovWitten.TorusKnotBrane.mirrorValue`: that value.

## Main results

* `GromovWitten.TorusKnotBrane.exists_hasDivisiblePart_potential`,
  `GromovWitten.TorusKnotBrane.exists_hasDivisiblePart_disk`,
  `GromovWitten.TorusKnotBrane.exists_hasDivisiblePart_annulus`: the coefficients.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Filter TopologicalRecursion Homfly.TorusKnot MeasureTheory
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ} {l : ℂˣ} {q : ℂ}

/-- The signed value at `q` of the glued polynomial of windings `w`, over their product. -/
def mirrorValue (P : ℕ) {Q : ℕ} (hQ : 0 < Q) (g : ℕ) {h : ℕ} (w : Fin (h + 1) → ℕ+) (q : ℂ) : ℂ :=
  (-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) *
    (gluedPoly ((P : ℂ) / Q) g (Q.toPNat hQ * w 0)
      (List.ofFn fun i => Q.toPNat hQ * w i.succ)).eval q / ∏ i, (w i : ℂ)

/-- The correlators of the torus knot in the coordinate of the mirror curve. -/
theorem correlator_mul_inv_pow_eq_mirrorValue (hP : 0 < P) (hQ : 0 < Q)
    (hq : (l : ℂ) ^ 2 * q = 1) {κ : ℂ}
    (hκ : κ ^ Q = (-1 : ℂ) ^ (P + Q) * (l : ℂ) ^ (P + Q)) (g : ℕ) {h : ℕ}
    (w : Fin (h + 1) → ℕ+) :
    (connectedCorrelator (colouredTorusKnot Q P l) w).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) /
        (∏ i, (w i : ℂ)) * κ⁻¹ ^ (Q * ∑ i, (w i : ℕ)) =
      mirrorValue P hQ g w q := by
  have hl : (l : ℂ) ^ ((P + Q) * ∑ i, (w i : ℕ)) ≠ 0 := pow_ne_zero _ l.ne_zero
  have hsq : (-1 : ℂ) ^ ((P + Q) * ∑ i, (w i : ℕ)) * (-1) ^ ((P + Q) * ∑ i, (w i : ℕ)) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [coeff_connectedCorrelator_eq_eval_gluedPoly hQ hP l hq, mirrorValue, pow_mul κ⁻¹, inv_pow,
    hκ, mul_inv, mul_pow, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, add_comm Q P, inv_neg,
    inv_one, inv_pow]
  field_simp

/-- A potential in a rescaled coordinate. -/
theorem potential_comp_const_mul {n : ℕ} (f : (Fin n → ℂ) → ℂ) (k : ℂ) (s : Fin n → ℂ) :
    potential (fun p => k ^ n * f fun i => k * p i) s = potential f fun i => k * s i := by
  simp only [potential, integral_const_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_left_comm k]
  ring

/-- An analytic germ that sums a power series off the origin has that Taylor series. -/
theorem taylorSeries_eq_of_hasSum_punctured {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, HasSum (fun n => c n * z ^ n) (f z)) :
    taylorSeries f = PowerSeries.mk c := by
  classical
  set g : ℂ → ℂ := fun z => if z = 0 then c 0 else f z with hg
  have hG : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (g z) := by
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa [hg] using hasSum_single (f := fun n => c n * (0 : ℂ) ^ n) 0 fun n hn => by simp [hn]
    · simpa [hg, hz0] using hz hz0
  have hga : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hG] with z hz
    simpa [mul_comm] using hz
  have hgf : g =ᶠ[𝓝 0] f :=
    (hga.analyticAt.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hf.continuousAt).1 <| by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      simp [hg, hz]
  rw [← taylorSeries_congr hgf, taylorSeries_eq_of_hasSum hG]

/-- **The stable potentials.** -/
theorem exists_hasDivisiblePart_potential (hP : 0 < P) (hQ : 0 < Q)
    (hq : (l : ℂ) ^ 2 * q = 1) (hq1 : q ≠ 1) (hdet : (Q : ℤ) * δ - P * γ = 1) {R : Finset ℂ}
    {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω) {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) {g h : ℕ} (hs : 2 ≤ 2 * g + h) :
    ∃ a, HasDivisiblePart Q (fun η => potential (ω g (h + 1)) fun i => ρ (η i)) a ∧
      (∀ μ : Fin (h + 1) → ℕ, (∃ i, μ i = 0) → a μ = 0) ∧
      ∀ w : Fin (h + 1) → ℕ+, (Q : ℂ) ^ (h + 1) * a (fun i => w i) =
        (-1) ^ (h + 1) * mirrorValue P hQ g w q := by
  obtain ⟨κ, hκ0, hκ, hS⟩ := hρ.exists_isLocalCoordinate hq
  obtain ⟨R', σ', hD, hω'⟩ := exists_recursionSetting hP hQ hq hq1 hdet hω
  set A : (Fin (h + 1) → ℕ+) → ℂ := fun w =>
    (connectedCorrelator (colouredTorusKnot Q P l) w).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) /
      ∏ i, (w i : ℂ) with hA
  obtain ⟨⟨cf, hcf, hval⟩, -⟩ := hD.exists_hasSum_potential hω' hS (g := g) (n := h) hs (A := A)
    fun w₀ w => by
      simp only [hA, coeff_connectedCorrelator_eq_mul]
      rw [mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
          Nat.cast_ne_zero.2 (PNat.ne_zero _))]
      exact coeff_orderedCorrelator hQ hP l g w₀ w
  set c : (Fin (h + 1) → ℕ) → ℂ := fun e => cf e * κ⁻¹ ^ ∑ i, e i with hc
  have hlim : Tendsto (fun (η : Fin (h + 1) → ℂ) i => κ⁻¹ * η i) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).tendsto' _ _
      (funext fun i => mul_zero _)
  have hk : -q ≠ 0 := neg_ne_zero.2 (right_ne_zero_of_mul_eq_one hq)
  have hsum : ∀ᶠ η in 𝓝 (0 : Fin (h + 1) → ℂ), HasSum (fun e => c e * ∏ i, η i ^ e i)
      (potential (ω g (h + 1)) fun i => ρ (η i)) := by
    filter_upwards [hlim.eventually hcf] with η hη
    have he : potential (ω g (h + 1)) (fun i => ρ (η i)) =
        potential (fun p => (-q)⁻¹ ^ (h + 1) * ω g (h + 1) fun i => (-q)⁻¹ * p i)
          (fun i => -q * ρ (κ * (κ⁻¹ * η i))) := by
      rw [potential_comp_const_mul]
      simp [right_ne_zero_of_mul_eq_one hq, hκ0]
    rw [he]
    refine hη.congr_fun fun e => ?_
    simp only [hc, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine ⟨fun μ => c fun i => Q * μ i, ⟨c, hsum, fun μ => rfl⟩, fun μ ⟨i, hi⟩ => ?_, fun w => ?_⟩
  · refine coeff_eq_zero_of_eq_zero_on_face hsum (i := i) (fun η hη => ?_) (by simp [hi])
    rw [potential, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hη]; exact hρ.2.2.1), zero_mul]
  · rw [← correlator_mul_inv_pow_eq_mirrorValue hP hQ hq hκ g w]
    simp only [hc, ← Finset.mul_sum, ← mul_assoc, hval w, hA]

/-- Along a coordinate the differential of `-log Y` less its pole is `-1/Q` times that of
`log V`. -/
theorem eventually_mirrorDy_comp (hdet : (Q : ℤ) * δ - P * γ = 1) {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝[≠] 0, (Q : ℂ) * (mirrorDy γ δ q (ρ η) * deriv ρ η + γ / η) =
      -(logDeriv (mirrorV q) (ρ η) * deriv ρ η) := by
  obtain ⟨hQ, hρa, hρ0, -, hρX⟩ := hρ
  have hlim : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρa.continuousAt.tendsto
  have hgood : ∀ᶠ U in 𝓝 (0 : ℂ), 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun U : ℂ => 1 + U) 0).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun U : ℂ => 1 + q * U) 0).eventually_ne (by simp))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hρX.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hgood),
    mem_nhdsWithin_of_mem_nhds hρa.eventually_analyticAt,
    self_mem_nhdsWithin] with η hX ⟨h1, h2⟩ ha (hη : η ≠ 0)
  have hX0 : mirrorX P Q q (ρ η) ≠ 0 := by rw [hX.self_of_nhds]; exact pow_ne_zero _ hη
  have h0 : ρ η ≠ 0 := fun e => hX0 (by rw [mirrorX, e, zpow_natCast, zero_pow hQ.ne', zero_mul])
  have hV : mirrorV q (ρ η) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) (ρ η) := by
    unfold mirrorV
    fun_prop (disch := assumption)
  have hx : logDeriv (mirrorX P Q q) (ρ η) * deriv ρ η = (Q : ℂ) / η := by
    have hXd : DifferentiableAt ℂ (mirrorX P Q q) (ρ η) := by
      unfold mirrorX
      simp only [zpow_natCast]
      exact (differentiableAt_id.fun_pow Q).fun_mul (hd.fun_pow P)
    rw [← logDeriv_comp hXd ha.differentiableAt, logDeriv_apply, Function.comp_def,
      Filter.EventuallyEq.deriv_eq (f := fun z => z ^ Q) hX]
    simp only
    rw [hX.self_of_nhds,
      ← logDeriv_apply (fun z : ℂ => z ^ Q), logDeriv_pow]
  have hX' : mirrorX P Q q = fun U => U ^ Q * mirrorV q U ^ P := by
    funext U
    simp [mirrorX]
  rw [hX', logDeriv_mul (f := fun U => U ^ Q) (g := fun U => mirrorV q U ^ P) (ρ η)
    (pow_ne_zero _ h0) (pow_ne_zero _ hV) (differentiableAt_id.fun_pow Q) (hd.fun_pow P),
    logDeriv_pow, logDeriv_fun_pow hd] at hx
  rw [mirrorDy, logDeriv_mul (f := fun U => U ^ γ) (g := fun U => mirrorV q U ^ δ) (ρ η)
    (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
    (hd.zpow (Or.inl hV)), logDeriv_zpow, logDeriv_fun_zpow hd]
  have hdet' : (Q : ℂ) * δ - (P : ℂ) * γ = 1 := by exact_mod_cast hdet
  linear_combination (-(γ : ℂ)) * hx - (logDeriv (mirrorV q) (ρ η) * deriv ρ η) * hdet'

/-- **The disc.** -/
theorem exists_hasDivisiblePart_disk (hP : 0 < P) (hQ : 0 < Q) (hq : (l : ℂ) ^ 2 * q = 1)
    (hq1 : q ≠ 1) (hdet : (Q : ℤ) * δ - P * γ = 1) {R : Finset ℂ}
    {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω) {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧
      (∀ μ : Fin 1 → ℕ, (∃ i, μ i = 0) → a μ = 0) ∧
      ∀ w : Fin 1 → ℕ+, (Q : ℂ) * a (fun i => w i) = -mirrorValue P hQ 0 w q := by
  obtain ⟨κ, hκ0, hκ, hS⟩ := hρ.exists_isLocalCoordinate hq
  obtain ⟨R', σ', hD, -⟩ := exists_recursionSetting hP hQ hq hq1 hdet hω
  obtain ⟨b, hb, hbw⟩ := hD.exists_discSeries_correlator hS
  obtain ⟨-, hρa, hρ0, -, -⟩ := id hρ
  set u : ℂ → ℂ := fun z => logDeriv (mirrorV q) (ρ z) * deriv ρ z with hu
  have hVa : AnalyticAt ℂ (mirrorV q) 0 := by
    unfold mirrorV
    fun_prop (disch := simp)
  have hua : AnalyticAt ℂ u 0 := by
    have hL : AnalyticAt ℂ (logDeriv (mirrorV q)) (ρ 0) := by
      rw [hρ0]
      exact hVa.deriv.div hVa (by simp [mirrorV])
    exact (hL.fun_comp hρa).fun_mul hρa.deriv
  have hut : taylorSeries u = PowerSeries.mk fun k => -(Q : ℂ) * b k * κ⁻¹ ^ (k + 1) := by
    refine taylorSeries_eq_of_hasSum_punctured hua ?_
    have hlim : Tendsto (fun η => κ⁻¹ * η) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)),
        eventually_nhdsWithin_of_forall fun η (hη : η ≠ 0) => mul_ne_zero (inv_ne_zero hκ0) hη⟩
    filter_upwards [hlim.eventually hb, eventually_mirrorDy_comp hdet hρ, self_mem_nhdsWithin]
      with η hη hdy (hη0 : η ≠ 0)
    have hS' : deriv (fun ξ => -q * ρ (κ * ξ)) (κ⁻¹ * η) = -q * κ * deriv ρ η := by
      rw [deriv_const_mul_field, deriv_comp_mul_left κ ρ, smul_eq_mul, mul_inv_cancel_left₀ hκ0]
      ring
    rw [show u η = -(Q : ℂ) * κ⁻¹ * (spectralDy (-γ) δ l (-q * ρ (κ * (κ⁻¹ * η))) *
        deriv (fun ξ => -q * ρ (κ * ξ)) (κ⁻¹ * η) - ((-γ : ℤ) : ℂ) / (κ⁻¹ * η)) by
      rw [hS', mul_inv_cancel_left₀ hκ0]
      rw [show mirrorDy γ δ q (ρ η) = -q * spectralDy (-γ) δ l (-q * ρ η) from
        congrFun (mirrorDy_eq hq) _] at hdy
      simp only [hu]
      push_cast
      simp only [neg_mul] at hdy ⊢
      field_simp at hdy ⊢
      linear_combination hdy]
    refine (hη.mul_left (-(Q : ℂ) * κ⁻¹)).congr_fun fun k => ?_
    rw [mul_pow, pow_succ]
    ring
  have hF : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      HasSum (fun n => -(PowerSeries.coeff n (taylorSeries u) / ((n + 1 : ℕ) : ℂ)) * z ^ n)
        (-(segmentIntegral u z / z)) := by
    filter_upwards [hasSum_taylorSeries (analyticAt_segmentIntegral hua)] with z hz hz0
    have h1 := (hasSum_nat_add_iff' 1).2 hz
    rw [Finset.sum_range_one, show PowerSeries.coeff 0 (taylorSeries (segmentIntegral u)) =
      segmentIntegral u 0 by simp [taylorSeries], segmentIntegral_zero, zero_mul, sub_zero] at h1
    refine (h1.div_const z).neg.congr_fun fun n => ?_
    have h2 := coeff_taylorSeries_segmentIntegral_comp (S := fun z => z) hua analyticAt_id rfl n
    simp only [deriv_id'', mul_one] at h2
    rw [← h2, pow_succ]
    field_simp
  set F : (Fin 1 → ℂ) → ℂ := fun s =>
    -potential (fun t : Fin 1 → ℂ => u (t 0)) s / s 0 with hFdef
  set bF : (Fin 1 → ℕ) → ℂ := fun e =>
    -(PowerSeries.coeff (e 0) (taylorSeries u) / ((e 0 + 1 : ℕ) : ℂ)) with hbF
  have hseries : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℂ), x 0 ≠ 0 →
      HasSum (fun e => bF e * ∏ i, x i ^ e i) (F x) := by
    filter_upwards [((continuous_apply (0 : Fin 1)).tendsto (0 : Fin 1 → ℂ)).eventually hF,
      eventually_potential_eq (F := fun t : Fin 1 → ℂ => u (t 0)) (u := fun _ _ => u)
        ({()} : Finset Unit) (fun _ _ _ => hua) (by simp)] with x hx hp hx0
    have h1 := hx hx0
    rw [hFdef]
    simp only [hp, Finset.sum_singleton, Fin.prod_univ_one, neg_div]
    exact ((Equiv.funUnique (Fin 1) ℕ).hasSum_iff.2 h1).congr_fun fun e => by simp [hbF]
  have hbsum : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℂ), Summable fun e => bF e * ∏ i, x i ^ e i := by
    filter_upwards [hseries] with x hx
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · refine summable_of_ne_finset_zero (s := {0}) fun e he => ?_
      have : e 0 ≠ 0 := fun h => he (by simp [funext_iff, Fin.forall_fin_one, h])
      simp [h0, this]
    · exact (hx h0).summable
  have hW := hasSum_potential_of_hasSum hbsum (f := F) (by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hseries
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℂ) hε] with x hx hx0
    have hne : ∀ᵐ t : Fin 1 → ℝ, t ≠ 0 := MeasureTheory.Measure.ae_ne volume 0
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t ht htI
    refine hball ?_ (mul_ne_zero (Complex.ofReal_ne_zero.2 fun e => ht ?_) (hx0 0))
    · refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hx)
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (htI.1 i)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (htI.2 i)).trans (norm_le_pi_norm x i)
    · funext i
      rw [Subsingleton.elim i 0]
      exact e)
  set cf : (Fin 1 → ℕ) → ℂ := fun e =>
    -(if ∀ i, e i ≠ 0 then bF (fun i => e i - 1) / ∏ i, (e i : ℂ) else 0) with hcf
  have hsum : ∀ᶠ η in 𝓝 (0 : Fin 1 → ℂ), HasSum (fun e => cf e * ∏ i, η i ^ e i)
      (diskPotential q ρ η) := hW.mono fun η hη => hη.neg.congr_fun fun e => by rw [hcf]; ring
  refine ⟨fun μ => cf fun i => Q * μ i, ⟨cf, hsum, fun μ => rfl⟩, fun μ ⟨i, hi⟩ => ?_, fun w => ?_⟩
  · simp only [hcf]
    rw [if_neg fun h => h i (by simp [hi]), neg_zero]
  · have hpos : ∀ i, Q * (w i : ℕ) ≠ 0 := fun i => (Nat.mul_pos hQ (w i).pos).ne'
    have hv := correlator_mul_inv_pow_eq_mirrorValue hP hQ hq hκ 0 w
    have hw : w = ![w 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hw] at hv
    norm_num at hv
    rw [hw, ← hv, hbw (w 0)]
    obtain ⟨n, hn⟩ : ∃ n, Q * (w 0 : ℕ) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero (hpos 0)).symm⟩
    have hn' : (Q : ℂ) * ((w 0 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by exact_mod_cast hn
    simp only [hcf, Matrix.cons_val_fin_one]
    rw [if_pos fun i => Nat.mul_ne_zero hQ.ne' (w 0).ne_zero]
    simp only [hbF, Fin.prod_univ_one, hut, PowerSeries.coeff_mk, hn, Nat.add_sub_cancel]
    have : ((w 0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w 0).ne_zero
    have : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    rw [← hn']
    simp only [inv_pow]
    field_simp

/-- Off a null set of `t` the two points `t 0 x 0`, `t 1 x 1` differ. -/
theorem ae_mul_ne {x : Fin 2 → ℂ} (h : x 0 ≠ 0) :
    ∀ᵐ t : Fin 2 → ℝ, (t 0 : ℂ) * x 0 ≠ (t 1 : ℂ) * x 1 := by
  set L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ := (LinearMap.proj 0).smulRight (x 0) -
    (LinearMap.proj 1).smulRight (x 1)
  have hne : LinearMap.ker L ≠ ⊤ := fun e => h <| by
    have : (Pi.single 0 1 : Fin 2 → ℝ) ∈ LinearMap.ker L := e ▸ Submodule.mem_top
    simpa [L, Complex.real_smul] using this
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (Measure.addHaar_submodule volume _ hne)
  simp only [Set.mem_ofPred_eq, not_not] at ht
  simp [L, Complex.real_smul, ht]

/-- **The annulus.** -/
theorem exists_hasDivisiblePart_annulus (hP : 0 < P) (hQ : 0 < Q) (hq : (l : ℂ) ^ 2 * q = 1)
    (hq1 : q ≠ 1) (hdet : (Q : ℤ) * δ - P * γ = 1) {R : Finset ℂ}
    {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω) {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∃ a, HasDivisiblePart Q (bidifferentialPotential ρ) a ∧
      (∀ μ : Fin 2 → ℕ, (∃ i, μ i = 0) → a μ = 0) ∧
      ∀ w : Fin 2 → ℕ+, (Q : ℂ) ^ 2 * a (fun i => w i) = mirrorValue P hQ 0 w q := by
  obtain ⟨κ, hκ0, hκ, hS⟩ := hρ.exists_isLocalCoordinate hq
  obtain ⟨R', σ', hD, hω'⟩ := exists_recursionSetting hP hQ hq hq1 hdet hω
  obtain ⟨b, hb, hbw⟩ := hD.exists_annulusSeries_correlator hω' hS
  obtain ⟨-, hρa, hρ0, hρ1, -⟩ := id hρ
  have hk : -q ≠ 0 := neg_ne_zero.2 (right_ne_zero_of_mul_eq_one hq)
  obtain ⟨φ, -, -, -, hφ, -⟩ := exists_localInverse hρa hρ1
  set f : (Fin 2 → ℂ) → ℂ := fun t =>
    deriv ρ (t 0) * deriv ρ (t 1) / (ρ (t 0) - ρ (t 1)) ^ 2 - 1 / (t 0 - t 1) ^ 2
  set b' : (Fin 2 → ℕ) → ℂ := fun e => b e * κ⁻¹ ^ (e 0 + e 1 + 2) with hb'
  have hlim : Tendsto (fun (x : Fin 2 → ℂ) i => κ⁻¹ * x i) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).tendsto' _ _
      (funext fun i => mul_zero _)
  have hseries : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℂ), x 0 ≠ x 1 →
      HasSum (fun e => b' e * ∏ i, x i ^ e i) (f x) := by
    filter_upwards [hlim.eventually hb,
      ((continuous_apply (0 : Fin 2)).tendsto (0 : Fin 2 → ℂ)).eventually hφ,
      ((continuous_apply (1 : Fin 2)).tendsto (0 : Fin 2 → ℂ)).eventually hφ] with x hx h0 h1 hne
    have hρne : ρ (x 0) ≠ ρ (x 1) := fun e => hne (by rw [← h0, e, h1])
    have hd : ∀ z, deriv (fun ξ => -q * ρ (κ * ξ)) (κ⁻¹ * z) = -q * κ * deriv ρ z := fun z => by
      rw [deriv_const_mul_field, deriv_comp_mul_left κ ρ, smul_eq_mul, mul_inv_cancel_left₀ hκ0]
      ring
    have hξ := hx fun e => hne (mul_left_cancel₀ (inv_ne_zero hκ0) e)
    have h2 := hω'.2.2.1 (fun i => -q * ρ (κ * (κ⁻¹ * x i))) (by
      simp only [mul_inv_cancel_left₀ hκ0]
      exact fun e => hρne (mul_left_cancel₀ hk e))
    simp only at h2
    rw [h2] at hξ
    simp only [Fin.prod_univ_two, hd, mul_inv_cancel_left₀ hκ0] at hξ
    have hval : f x = κ⁻¹ ^ 2 * (1 / (-q * ρ (x 0) - -q * ρ (x 1)) ^ 2 *
        (-q * κ * deriv ρ (x 0) * (-q * κ * deriv ρ (x 1))) -
          1 / (κ⁻¹ * x 0 - κ⁻¹ * x 1) ^ 2) := by
      have e1 := sub_ne_zero.2 hρne
      have e2 := sub_ne_zero.2 hne
      have e3 := right_ne_zero_of_mul_eq_one hq
      simp only [f, ← mul_sub, mul_pow]
      field_simp
    rw [hval]
    refine (hξ.mul_left (κ⁻¹ ^ 2)).congr_fun fun e => ?_
    simp only [hb', Fin.prod_univ_two, mul_pow, pow_add]
    ring
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hseries
  have hbsum : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℂ), Summable fun e => b' e * ∏ i, x i ^ e i := by
    set y : Fin 2 → ℂ := ![((ε / 2 : ℝ) : ℂ), -((ε / 2 : ℝ) : ℂ)] with hy
    have hn : ∀ i, ‖y i‖ = ε / 2 := fun i => by
      fin_cases i <;> simp [hy, abs_of_pos hε]
    have hne : y 0 ≠ y 1 := by
      intro e
      have : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa [hy, self_eq_neg] using e
      exact (half_pos hε).ne' (Complex.ofReal_eq_zero.1 this)
    have hs := (hball (y := y) (by
      rw [dist_zero_right, pi_norm_lt_iff hε]
      intro i
      rw [hn]
      linarith) hne).summable
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) (half_pos hε)] with x hx
    refine Summable.of_norm_bounded hs.norm fun e => ?_
    simp only [norm_mul, norm_prod, norm_pow, hn]
    gcongr with i
    exact (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le
  have hW := hasSum_potential_of_hasSum hbsum (f := f) (by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hε] with x hx hx0
    filter_upwards [ae_restrict_of_ae (ae_mul_ne (hx0 0)), ae_restrict_mem measurableSet_Icc]
      with t ht htI
    refine hball ?_ ht
    refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hx)
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (htI.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htI.2 i)).trans (norm_le_pi_norm x i))
  set cf : (Fin 2 → ℕ) → ℂ := fun e =>
    if ∀ i, e i ≠ 0 then b' (fun i => e i - 1) / ∏ i, (e i : ℂ) else 0 with hcf
  refine ⟨fun μ => cf fun i => Q * μ i, ⟨cf, hW, fun μ => rfl⟩, fun μ ⟨i, hi⟩ => ?_, fun w => ?_⟩
  · simp only [hcf]
    rw [if_neg fun h => h i (by simp [hi])]
  · have hpos : ∀ i, Q * (w i : ℕ) ≠ 0 := fun i => (Nat.mul_pos hQ (w i).pos).ne'
    have hv := correlator_mul_inv_pow_eq_mirrorValue hP hQ hq hκ 0 w
    norm_num at hv
    rw [← hv, hbw w]
    have e : Q * (w 0 : ℕ) - 1 + (Q * (w 1 : ℕ) - 1) + 2 = Q * ∑ i, (w i : ℕ) := by
      rw [Fin.sum_univ_two, mul_add]
      have := hpos 0
      have := hpos 1
      omega
    simp only [hcf, if_pos hpos, hb', e, Fin.prod_univ_two]
    have : ((w 0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w 0).ne_zero
    have : ((w 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w 1).ne_zero
    have : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    push_cast
    simp only [inv_pow, Fin.prod_univ_two]
    field_simp

end GromovWitten.TorusKnotBrane
