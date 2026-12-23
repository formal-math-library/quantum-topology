/-
Sequences with an oscillating expansion in half-integral powers grow like one of these powers.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.PhaseUniqueness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Growth of sequences with an oscillating expansion

The expansions of quantum invariants have finitely many phases, half-integral powers of the level
and polynomials in its logarithm.  Along the multiples of a number, a sequence with such an
expansion has the size of one half-integral power times a power of the logarithm, unless it is
smaller than every power.  So the growth of two such sequences can only differ by half-integral
powers and logarithms.

## Main definitions

* `FurtherProofs.ExpansionGrowth.HasExpansion`: the expansion.

## Main results

* `FurtherProofs.ExpansionGrowth.HasExpansion.exists_growth`: the size of the sequence.
* `FurtherProofs.ExpansionGrowth.HasExpansion.exists_eq_half`: the comparison of two sequences.
-/

noncomputable section

open Filter Asymptotics Topology Finset

namespace FurtherProofs.ExpansionGrowth

/-- The half-integral powers of the level times the powers of its logarithm. -/
def logScale (s : ℤ ×ₗ ℕ) (t : ℝ) : ℝ :=
  t ^ (((ofLex s).1 : ℝ) / 2) * Real.log t ^ (ofLex s).2

/-- The scale is positive beyond one. -/
theorem logScale_pos (s : ℤ ×ₗ ℕ) {t : ℝ} (ht : 1 < t) : 0 < logScale s t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos ht) _)

/-- A larger exponent beats all powers of the logarithm. -/
theorem isLittleO_rpow_mul_log {a b : ℝ} (hab : a < b) (m m' : ℕ) :
    (fun t : ℝ => t ^ a * Real.log t ^ m) =o[atTop] fun t => t ^ b * Real.log t ^ m' := by
  have h1 : (fun t : ℝ => Real.log t ^ m) =o[atTop] fun t => t ^ (b - a) := by
    simpa using isLittleO_log_rpow_rpow_atTop (m : ℝ) (sub_pos.2 hab)
  have h2 : (fun t : ℝ => t ^ b) =O[atTop] fun t => t ^ b * Real.log t ^ m' := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with t hl
    rw [one_mul, norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (hl.trans (Real.le_norm_self _)))
  refine (((isBigO_refl (fun t : ℝ => t ^ a) atTop).mul_isLittleO h1).congr' EventuallyEq.rfl
    ?_).trans_isBigO h2
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Real.rpow_add ht, add_sub_cancel]

/-- The scale is ordered lexicographically. -/
theorem logScale_isLittleO {s s' : ℤ ×ₗ ℕ} (h : s < s') :
    logScale s =o[atTop] logScale s' := by
  rcases Prod.Lex.lt_iff.1 h with h | ⟨h1, h2⟩
  · exact isLittleO_rpow_mul_log (by gcongr) _ _
  · refine ((isBigO_refl _ _).mul_isLittleO (f₁ := fun t : ℝ => t ^ (((ofLex s').1 : ℝ) / 2))
      (((isLittleO_pow_pow_atTop_of_lt h2).comp_tendsto Real.tendsto_log_atTop))).congr_left
      fun t => ?_
    simp only [logScale, h1, Function.comp_apply]

/-- A sum of phases that tends to zero vanishes. -/
theorem sum_mul_pow_eq_zero {ι : Type*} {X : Finset ι} {a w : ι → ℂ} (hw : ∀ i ∈ X, ‖w i‖ = 1)
    (h : Tendsto (fun n : ℕ => ∑ i ∈ X, a i * w i ^ n) atTop (𝓝 0)) (n : ℕ) :
    ∑ i ∈ X, a i * w i ^ n = 0 := by
  classical
  have key : ∀ n : ℕ, ∑ i ∈ X, a i * w i ^ n =
      ∑ v ∈ X.image w, (∑ i ∈ X with w i = v, a i) * v ^ n := fun n => by
    rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem w hi)]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp only [key] at h ⊢
  refine sum_eq_zero fun v hv => ?_
  rw [ConjectureProofs.AsymptoticExpansion.coeff_eq_zero_of_tendsto_zero (X.image w)
    (fun v hv => ?_) _ h v hv, zero_mul]
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  exact hw i hi

variable {ρ : ℕ → ℝ}

/-- **The dominant term** of a finite sum of phases times members of the scale: the sum vanishes,
or it has the size of a member of the scale and not a smaller one. -/
theorem exists_dominant {ι : Type*} {X : Finset ι} {a w : ι → ℂ} (κ : ι → ℤ ×ₗ ℕ)
    (hw : ∀ i ∈ X, ‖w i‖ = 1) (hρ : Tendsto ρ atTop atTop) :
    (∀ n, ∑ i ∈ X, a i * w i ^ n * logScale (κ i) (ρ n) = 0) ∨
      ∃ s, (fun n => ∑ i ∈ X, a i * w i ^ n * logScale (κ i) (ρ n)) =O[atTop]
          (fun n => logScale s (ρ n)) ∧
        ¬ (fun n => ∑ i ∈ X, a i * w i ^ n * logScale (κ i) (ρ n)) =o[atTop]
          (fun n => logScale s (ρ n)) := by
  classical
  set P : ℤ ×ₗ ℕ → ℕ → ℂ := fun s n => ∑ i ∈ X with κ i = s, a i * w i ^ n with hP
  have hbd : ∀ s, P s =O[atTop] fun _ => (1 : ℝ) := fun s => by
    refine IsBigO.of_bound (∑ i ∈ X with κ i = s, ‖a i‖) (Eventually.of_forall fun n => ?_)
    rw [norm_one, mul_one]
    refine norm_sum_le_of_le _ fun i hi => ?_
    simp [hw i (mem_filter.1 hi).1]
  have key : ∀ n, ∑ i ∈ X, a i * w i ^ n * logScale (κ i) (ρ n) =
      ∑ s ∈ X.image κ with P s ≠ 0, P s n * logScale s (ρ n) := fun n => by
    rw [sum_filter_of_ne (p := fun s => P s ≠ 0) fun s _ h h0 => h (by simp [h0]),
      ← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem κ hi)]
    refine sum_congr rfl fun s _ => ?_
    rw [hP, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp only [key]
  rcases ((X.image κ).filter fun s => P s ≠ 0).eq_empty_or_nonempty with h0 | hne
  · exact Or.inl fun n => by rw [h0, sum_empty]
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ id hne
  refine Or.inr ⟨s, ?_⟩
  have hle : ∀ s', (fun n => P s' n * logScale s' (ρ n)) =O[atTop] fun n => logScale s' (ρ n) :=
    fun s' => by
      simpa using (hbd s').mul (isBigO_refl (fun n => (logScale s' (ρ n) : ℂ)) atTop).norm_right
  have hrest : (fun n => ∑ s' ∈ ((X.image κ).filter fun s => P s ≠ 0).erase s,
      P s' n * logScale s' (ρ n)) =o[atTop] fun n => logScale s (ρ n) := by
    refine IsLittleO.fun_sum fun s' hs' => ?_
    obtain ⟨hne', hs'⟩ := mem_erase.1 hs'
    exact (hle s').trans_isLittleO
      ((logScale_isLittleO (lt_of_le_of_ne (hmax s' hs') hne')).comp_tendsto hρ)
  have hadd : ∀ n, ∑ s' ∈ X.image κ with P s' ≠ 0, P s' n * logScale s' (ρ n) =
      P s n * logScale s (ρ n) + ∑ s' ∈ ((X.image κ).filter fun s => P s ≠ 0).erase s,
        P s' n * logScale s' (ρ n) := fun n => (add_sum_erase _ _ hs).symm
  simp only [hadd]
  refine ⟨(hle s).add hrest.isBigO, fun h => (mem_filter.1 hs).2 (funext fun n => ?_)⟩
  refine sum_mul_pow_eq_zero (fun i hi => hw i (mem_filter.1 hi).1) ?_ n
  have h1 := ((h.sub hrest).congr_left fun n =>
    add_sub_cancel_right _ _).norm_left.tendsto_div_nhds_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h1.congr' ?_
  filter_upwards [hρ.eventually (eventually_gt_atTop 1)] with n hn
  have := logScale_pos s hn
  simp [P, abs_of_pos this, this.ne']

/-- The sequence `g` has, from the level `h` on, an expansion in finitely many phases, half-integral
powers of the level and polynomials in its logarithm, to every order. -/
def HasExpansion (h : ℕ) (g : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin (m + 1) → ℝ) (d : Fin (m + 1) → ℤ) (b : Fin (m + 1) → ℕ → Polynomial ℂ),
    ∀ E : ℕ, ∃ cE pE : ℝ, ∀ r : ℕ, h ≤ r →
      ‖g r - ∑ j, Complex.exp (2 * Real.pi * Complex.I * r * c j) *
          (((r : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * ∑ e ∈ range (E + 1),
            (b j e).eval (Real.log r : ℂ) * (((r : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ)‖ ≤
        cE * (1 + Real.log r) ^ pE * (r : ℝ) ^ ((⨆ j, (d j : ℝ) / 2) - (E + 1) / 2)

/-- A partial sum of the expansion as a sum of phases times members of the scale. -/
theorem partialSum_eq {m : ℕ} (c : Fin (m + 1) → ℝ) (d : Fin (m + 1) → ℤ)
    (b : Fin (m + 1) → ℕ → Polynomial ℂ) (E : ℕ) {D : ℕ}
    (hD : ∀ j, ∀ e ∈ range (E + 1), (b j e).natDegree < D) {q n : ℕ} (hn : 0 < q * n) :
    ∑ j, Complex.exp (2 * Real.pi * Complex.I * (q * n : ℕ) * c j) *
        ((((q * n : ℕ) : ℝ) ^ ((d j : ℝ) / 2) : ℝ) : ℂ) * ∑ e ∈ range (E + 1),
          (b j e).eval (Real.log (q * n : ℕ) : ℂ) *
            ((((q * n : ℕ) : ℝ) ^ (-(e : ℝ) / 2) : ℝ) : ℂ) =
      ∑ x ∈ (univ ×ˢ range (E + 1)) ×ˢ range D, (b x.1.1 x.1.2).coeff x.2 *
        Complex.exp (2 * Real.pi * Complex.I * q * c x.1.1) ^ n *
          logScale (toLex (d x.1.1 - x.1.2, x.2)) (q * n : ℕ) := by
  have hn' : (0 : ℝ) < (q * n : ℕ) := Nat.cast_pos.2 hn
  rw [sum_product, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [Polynomial.eval_eq_sum_range' (hD j e he), sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ((q * n : ℕ) : ℝ) ^ (((d j - e : ℤ) : ℝ) / 2) =
      ((q * n : ℕ) : ℝ) ^ ((d j : ℝ) / 2) * ((q * n : ℕ) : ℝ) ^ (-(e : ℝ) / 2) := by
    rw [← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  simp only [logScale, ofLex_toLex, h1, ← Complex.exp_nat_mul]
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I * q * c j) =
    2 * Real.pi * Complex.I * (q * n : ℕ) * c j by push_cast; ring]
  push_cast
  ring

/-- The remainders of the expansion are smaller than a given power. -/
theorem isLittleO_remainder (p : ℝ) {a b : ℝ} (hab : a < b) :
    (fun t : ℝ => (1 + Real.log t) ^ p * t ^ a) =o[atTop] fun t => t ^ b := by
  have h1 : (fun t : ℝ => (1 + Real.log t) ^ p) =o[atTop] fun t => t ^ (b - a) := by
    have h2 := (isLittleO_log_rpow_rpow_atTop p (sub_pos.2 hab)).comp_tendsto
      (tendsto_id.const_mul_atTop (Real.exp_pos 1))
    refine (h2.congr' ?_ EventuallyEq.rfl).trans_isBigO
      (IsBigO.of_bound (Real.exp 1 ^ (b - a)) ?_)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp [Real.log_mul (Real.exp_pos 1).ne' ht.ne']
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp [Real.mul_rpow (Real.exp_pos 1).le ht.le]
  refine (h1.mul_isBigO (isBigO_refl (fun t : ℝ => t ^ a) atTop)).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Real.rpow_add ht, sub_add_cancel]

/-- **Growth of a sequence with an expansion.** If it is not smaller than every power along the
multiples of `q`, it has there the size of a member of the scale and not a smaller one. -/
theorem HasExpansion.exists_growth {h : ℕ} {g : ℕ → ℂ} (hg : HasExpansion h g) {q : ℕ} (hq : 0 < q)
    {K : ℝ} (hK : (fun n : ℕ => ((q * n : ℕ) : ℝ) ^ K) =O[atTop] fun n => g (q * n)) :
    ∃ s, (fun n => g (q * n)) =O[atTop] (fun n => logScale s (q * n : ℕ)) ∧
      ¬ (fun n => g (q * n)) =o[atTop] fun n => logScale s (q * n : ℕ) := by
  obtain ⟨m, c, d, b, hE⟩ := hg
  have hρ : Tendsto (fun n : ℕ => ((q * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hq)
  obtain ⟨E, hEK⟩ := exists_nat_gt (2 * ((⨆ j, (d j : ℝ) / 2) - K))
  obtain ⟨cE, pE, hb⟩ := hE E
  obtain ⟨D, hD⟩ : ∃ D, ∀ j, ∀ e ∈ range (E + 1), (b j e).natDegree < D :=
    ⟨(univ ×ˢ range (E + 1)).sup (fun x => (b x.1 x.2).natDegree) + 1, fun j e he =>
      Nat.lt_succ_of_le (le_sup (f := fun x : Fin (m + 1) × ℕ => (b x.1 x.2).natDegree)
        (mem_product.2 ⟨mem_univ j, he⟩ : (j, e) ∈ _))⟩
  set T : ℕ → ℂ := fun n => ∑ x ∈ ((univ : Finset (Fin (m + 1))) ×ˢ range (E + 1)) ×ˢ range D,
    (b x.1.1 x.1.2).coeff x.2 * Complex.exp (2 * Real.pi * Complex.I * q * c x.1.1) ^ n *
      logScale (toLex (d x.1.1 - x.1.2, x.2)) (q * n : ℕ)
  have hR : (fun n => g (q * n) - T n) =o[atTop] fun n => g (q * n) := by
    refine (IsBigO.of_bound cE ?_).trans_isLittleO (((isLittleO_remainder pE
      (a := (⨆ j, (d j : ℝ) / 2) - (E + 1) / 2) (b := K) (by linarith)).comp_tendsto
        hρ).trans_isBigO hK)
    filter_upwards [eventually_ge_atTop h, eventually_gt_atTop 0] with n hn hn0
    have hqn : 0 < q * n := Nat.mul_pos hq hn0
    have h1 := hb (q * n) (hn.trans (Nat.le_mul_of_pos_left n hq))
    rw [partialSum_eq c d b E hD hqn, mul_assoc cE] at h1
    have h2 : 0 ≤ Real.log (q * n : ℕ) := Real.log_natCast_nonneg _
    refine h1.trans (le_of_eq ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg]
    positivity
  have hTg : (fun n => g (q * n)) =O[atTop] T := hR.right_isBigO_sub.congr_right fun n => by ring
  have hgT : T =O[atTop] fun n => g (q * n) :=
    ((isBigO_refl _ _).sub hR.isBigO).congr_left fun n => sub_sub_cancel _ _
  have hw : ∀ j, ‖Complex.exp (2 * Real.pi * Complex.I * q * c j)‖ = 1 := fun j => by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * q * c j =
      ((2 * Real.pi * q * c j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rcases exists_dominant (fun x : (Fin (m + 1) × ℕ) × ℕ => toLex (d x.1.1 - x.1.2, x.2))
      (X := (univ ×ˢ range (E + 1)) ×ˢ range D) (a := fun x => (b x.1.1 x.1.2).coeff x.2)
      (w := fun x => Complex.exp (2 * Real.pi * Complex.I * q * c x.1.1)) (fun x _ => hw _) hρ with
    h0 | ⟨s, hs1, hs2⟩
  · obtain ⟨n, hn, hn'⟩ := ((isBigO_zero_right_iff.1 ((hK.trans hTg).congr_right h0)).and
      (hρ.eventually_gt_atTop 0)).exists
    exact absurd hn (Real.rpow_pos_of_pos hn' K).ne'
  · exact ⟨s, hTg.trans hs1, fun h => hs2 (hgT.trans_isLittleO h)⟩

/-- **Comparison of two expansions.** If the square of one sequence is comparable with another one
times the power `x` of the level, then `x` is a half-integer. -/
theorem HasExpansion.exists_eq_half {h h' : ℕ} {f g : ℕ → ℂ} (hf : HasExpansion h f)
    (hg : HasExpansion h' g) {q : ℕ} (hq : 0 < q) {K K' x : ℝ}
    (hK : (fun n : ℕ => ((q * n : ℕ) : ℝ) ^ K) =O[atTop] fun n => f (q * n))
    (hK' : (fun n : ℕ => ((q * n : ℕ) : ℝ) ^ K') =O[atTop] fun n => g (q * n))
    (hfg : (fun n => ‖f (q * n)‖ ^ 2) =Θ[atTop] fun n => ((q * n : ℕ) : ℝ) ^ x * ‖g (q * n)‖) :
    ∃ k : ℤ, x = k / 2 := by
  obtain ⟨s, hs1, hs2⟩ := hf.exists_growth hq hK
  obtain ⟨s', hs'1, hs'2⟩ := hg.exists_growth hq hK'
  have hρ : Tendsto (fun n : ℕ => ((q * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hq)
  refine ⟨2 * (ofLex s).1 - (ofLex s').1, ?_⟩
  have hpos := hρ.eventually_gt_atTop 0
  have hsq : ∀ᶠ n : ℕ in atTop, ((q * n : ℕ) : ℝ) ^ ((ofLex s).1 : ℝ) *
      Real.log (q * n : ℕ) ^ (2 * (ofLex s).2) = logScale s (q * n : ℕ) ^ 2 := by
    filter_upwards [hpos] with n hn
    rw [logScale, mul_pow, ← pow_mul', ← Real.rpow_mul_natCast hn.le]
    norm_num
  rcases lt_trichotomy ((ofLex s).1 - x) ((ofLex s').1 / 2) with hlt | heq | hgt
  · refine absurd (IsLittleO.of_norm_left ?_) hs'2
    refine (((isBigO_refl (fun n : ℕ => ((q * n : ℕ) : ℝ) ^ (-x)) atTop).mul
      (hfg.symm.isBigO.trans (hs1.norm_left.pow 2))).congr' ?_ ?_).trans_isLittleO
        ((isLittleO_rpow_mul_log hlt (2 * (ofLex s).2) (ofLex s').2).comp_tendsto hρ)
    · filter_upwards [hpos] with n hn
      rw [← mul_assoc, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, one_mul]
    · filter_upwards [hpos, hsq] with n hn hn'
      rw [← hn', ← mul_assoc, ← Real.rpow_add hn, Function.comp_apply, neg_add_eq_sub]
  · push_cast
    linarith
  · refine absurd (IsLittleO.of_norm_left (IsLittleO.of_pow ?_ two_ne_zero)) hs2
    refine (hfg.isBigO.trans ((isBigO_refl _ _).mul hs'1.norm_left)).trans_isLittleO
      (((isLittleO_rpow_mul_log (show x + (ofLex s').1 / 2 < (ofLex s).1 by linarith)
        (ofLex s').2 (2 * (ofLex s).2)).comp_tendsto hρ).congr' ?_ hsq)
    filter_upwards [hpos] with n hn
    rw [Function.comp_apply, Real.rpow_add hn, mul_assoc, logScale]

end FurtherProofs.ExpansionGrowth
