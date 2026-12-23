/-
Transverse sections that are large and almost real along a Legendrian graph.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Ridge
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.SeededChoice

/-!
# Transverse sections with a ridge

A high ridge along a Legendrian graph is made transverse by a sum of terms with small coefficients.
The sum has a large positive real part along the graph and is large only near it.

## Main results

* `FurtherProofs.ContactClass.exists_ridge_section`: the section.
-/

open scoped ContDiff Topology
open Set Metric Filter ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ}

/-- **A transverse section with a ridge.**  Let `G` be a compact set of points of the manifold whose
phases agree to third order, but for pairs that are as far from each other as from a vertex `w`.
For large `k` there is a smooth function with bounds at the scale independent of `k`, whose
differential along the contact planes has positive area of size `k` where the function is small,
whose real part is at least `2 m` on `G`, and whose norm is less than `m` off a neighbourhood of `G`
of size `1 / √k`. -/
theorem exists_ridge_section (A : Ambient N) {G : Set (Space N)} (hG : IsCompact G)
    (hGA : G ⊆ A.carrier) {w : Space N} (hw : w ∈ G) {D : ℝ} (hD : 1 ≤ D)
    (hphase : ∀ p ∈ G, ∀ y ∈ G, |A.phase p y| ≤ D * ‖y - p‖ ^ 3 ∨
      ‖p - w‖ + ‖y - w‖ ≤ D * ‖y - p‖)
    (hphase' : ∀ y ∈ G, |A.phase w y| ≤ D * ‖y - w‖ ^ 3) :
    ∃ B η m R : ℝ, 0 < η ∧ 0 < m ∧ ∀ᶠ k in atTop, ∃ S : Space N → ℂ, ContDiff ℝ ∞ S ∧
      (∀ q ∈ A.carrier, IsScaledBound k B (ball q (2 / √k)) (A.gauge k q S)) ∧
      (∀ y ∈ A.carrier, η ≤ ‖S y‖ ∨ η ^ 2 * k ≤ 2 * A.pairing y (fderiv ℝ S y)) ∧
      (∀ y ∈ G, 2 * m ≤ (S y).re) ∧
      ∀ y ∈ A.carrier, m ≤ ‖S y‖ → ∃ p ∈ G, ‖y - p‖ ≤ R / √k := by
  obtain ⟨C, δ, hB⟩ := A.exists_bounds
  have hδ := hB.pos
  obtain ⟨K₀, hK₀, hadd⟩ := exists_isScaledBound_add hB
  obtain ⟨K₁, hK₁, hsum⟩ := hB.exists_isScaledBound_sumTerms
  obtain ⟨K₂, hK₂, hchoice⟩ := exists_seeded_choice hB
  obtain ⟨K₄, c₀, hK₄, hc₀, hanti⟩ := hB.exists_antiholo_sumTerms
  obtain ⟨E, hE, hridge⟩ := exists_ridge hB hG hGA hw hD hphase hphase'
  -- the radius
  set K := 4 * (K₄ * 3 * (9 * K₁)) * (K₂ * (K₁ * (9 * K₁)) ^ 3) with hK
  have hlim : Tendsto (fun ℓ : ℝ => K * (ℓ ^ (66 : ℝ) * Real.exp (-1 * ℓ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 66 1 one_pos).const_mul K
  obtain ⟨ℓ, hrk, hℓ, hℓc, hℓe⟩ := (hridge.and ((eventually_ge_atTop (2 : ℝ)).and
    ((eventually_ge_atTop ((4 * E + 1) / c₀)).and
      (hlim.eventually (ge_mem_nhds zero_lt_one))))).exists
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ8 : (1 : ℝ) ≤ ℓ ^ 8 := one_le_pow₀ (by linarith)
  set m := 2 * K₁ * ℓ ^ 8 + 1 with hm
  have hm1 : 1 ≤ m := by
    have : 0 ≤ 2 * K₁ * ℓ ^ 8 := by positivity
    linarith
  set e := Real.exp (E * ℓ) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  set V := 3 * m * e with hV
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le (by linarith) he1
  set X := K₁ * ℓ ^ 8 * V with hX
  have hX8 : ℓ ^ 8 ≤ X := by
    rw [hX, mul_comm K₁, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hK₁ hV1)
  have hX0 : 0 < X := by positivity
  set η := (K₂ * X ^ 3 * ℓ ^ 3)⁻¹ with hη
  have hη0 : 0 < η := by positivity
  set W := K₄ * ℓ ^ 7 * (2 + V) with hW
  have hW0 : 0 < W := by positivity
  have hs4 : W * Real.exp (-(c₀ * ℓ ^ 2)) * 4 ≤ η := by
    rw [hη, ← one_div, le_div_iff₀ (by positivity)]
    have e1 : V ≤ 9 * K₁ * ℓ ^ 8 * e := by
      rw [hV, hm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [one_le_mul_of_one_le_of_one_le hK₁ hℓ8]
    have e2 : Real.exp (-(c₀ * ℓ ^ 2)) * e ^ 4 ≤ Real.exp (-1 * ℓ) := by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ hc₀] at hℓc
      push_cast
      nlinarith
    calc W * Real.exp (-(c₀ * ℓ ^ 2)) * 4 * (K₂ * X ^ 3 * ℓ ^ 3)
        ≤ K₄ * ℓ ^ 7 * (3 * V) * Real.exp (-(c₀ * ℓ ^ 2)) * 4 * (K₂ * X ^ 3 * ℓ ^ 3) := by
          rw [hW]
          gcongr
          linarith
      _ ≤ K₄ * ℓ ^ 7 * (3 * (9 * K₁ * ℓ ^ 8 * e)) * Real.exp (-(c₀ * ℓ ^ 2)) * 4 *
            (K₂ * (K₁ * ℓ ^ 8 * (9 * K₁ * ℓ ^ 8 * e)) ^ 3 * ℓ ^ 3) := by
          rw [hX]
          gcongr
      _ = K * (ℓ ^ 66 * (Real.exp (-(c₀ * ℓ ^ 2)) * e ^ 4)) := by
          rw [hK]
          ring
      _ ≤ K * (ℓ ^ (66 : ℝ) * Real.exp (-1 * ℓ)) := by
          rw [show (66 : ℝ) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          gcongr
      _ ≤ 1 := hℓe
  refine ⟨K₀ * X, η, m, 2 * ℓ, hη0, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrk,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (12 * ℓ / δ + (4 * W / η) ^ 2),
    hchoice ℓ X η hℓ hX8 hη0 (by rw [hη]; field_simp; exact le_rfl)] with k hk hr hk' hch
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hss : 0 < √(√k) := Real.sqrt_pos.2 hs
  have p1 : 0 ≤ 12 * ℓ / δ := div_nonneg (by linarith) hδ.le
  have hsmall : 12 * ℓ / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hδ]
    linarith [sq_nonneg (4 * W / η)]
  have hquarter : W * (1 / √(√k)) * 4 ≤ η := by
    have h : 4 * W / η ≤ √(√k) := (Real.le_sqrt (by positivity) hs.le).2 (by linarith)
    rw [div_le_iff₀ hη0] at h
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hss]
    linarith
  -- the ridge
  obtain ⟨Q, d, hQG, hQsep, hd, hdG⟩ := hr
  set T := A.sumTerms k ℓ Q fun p => ((3 * m : ℝ) : ℂ) • d p with hT
  have hTs : ∀ y, T y = ((3 * m : ℝ) : ℂ) * A.sumTerms k ℓ Q d y := fun y => by
    simp only [hT, sumTerms, term, Finset.mul_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hTc : ∀ p ∈ Q, ‖((3 * m : ℝ) : ℂ) • d p‖ ≤ V := fun p hp => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hV]
    exact mul_le_mul_of_nonneg_left (hd p hp) (by linarith)
  have hTd : ContDiff ℝ ∞ T := A.contDiff_sumTerms k ℓ Q _
  have hTX : ∀ q ∈ A.carrier, IsScaledBound k X (ball q (2 / √k)) (A.gauge k q T) := fun q hq =>
    hsum k ℓ hk hℓ hsmall Q (hQG.trans hGA) hQsep _ V hTc (by linarith) q hq
  obtain ⟨P, hP, hsep, hcov⟩ := exists_net A.isCompact (one_div_pos.2 hs)
  obtain ⟨c, hc, htrans⟩ := hch P hP hsep hcov T hTd hTX
  have hgauge : ∀ (U : Space N → ℂ) (y : Space N), ‖A.gauge k y U y‖ = ‖U y‖ := fun U y => by
    simp [gauge, phase]
  have hc2 : ∀ y ∈ A.carrier, ‖A.sumTerms k ℓ P c y‖ ≤ m - 1 := fun y hy => by
    rw [← hgauge]
    refine ((hsum k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two y hy).norm_le
      (mem_ball_self (by positivity))).trans (le_of_eq ?_)
    rw [hm]
    ring
  refine ⟨fun x => A.sumTerms k ℓ P c x + T x, (A.contDiff_sumTerms k ℓ P c).add hTd, fun q hq =>
    hadd k ℓ X hk hℓ hsmall hX8 P hP hsep c hc T q hq (hTX q hq), fun y hy => ?_, fun y hy => ?_,
    fun y hy h => ?_⟩
  · -- transversality
    refine (htrans y hy).imp_right fun h => ?_
    have ha : ‖A.antiholo y (fderiv ℝ (fun x => A.sumTerms k ℓ P c x + T x) y)‖ ≤ η / 2 * √k := by
      have h1 := hanti k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two y hy
      have h2 := hanti k ℓ hk hℓ hsmall Q (hQG.trans hGA) hQsep _ V hTc (by linarith) y hy
      have hl : ∀ l l' : Space N →L[ℝ] ℂ,
          A.antiholo y (l + l') = A.antiholo y l + A.antiholo y l' := fun l l' => by
        simp only [antiholo, add_apply]
        ring
      rw [fderiv_fun_add ((A.contDiff_sumTerms k ℓ P c).differentiable (by simp) y)
        (hTd.differentiable (by simp) y), hl]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc _ = √k * (W * (1 / √(√k)) + W * Real.exp (-(c₀ * ℓ ^ 2))) := by rw [hW]; ring
        _ ≤ √k * (η / 2) := mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = η / 2 * √k := by ring
    rw [A.pairing_eq_holo hy]
    have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [mul_pow, Real.sq_sqrt hk0.le, div_pow] at ha2
    linarith [mul_nonneg (sq_nonneg η) hk0.le]
  · -- the real part on the graph
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hc2 y (hGA hy)))
    have h2 := mul_le_mul_of_nonneg_left (hdG y hy) (show 0 ≤ 3 * m by linarith)
    rw [Complex.add_re, hTs, Complex.re_ofReal_mul]
    linarith [h1.1]
  · -- the norm off the graph
    by_contra! hfar
    have hT0 : T y = 0 := Finset.sum_eq_zero fun p hp => A.term_eq_zero hℓ0 (by
      have h1 := hfar p (hQG hp)
      rw [div_lt_iff₀ hs] at h1
      calc 4 * ℓ ^ 2 = (2 * ℓ) ^ 2 := by ring
        _ ≤ (‖y - p‖ * √k) ^ 2 := pow_le_pow_left₀ (by linarith) h1.le 2
        _ = k * ‖y - p‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hk0.le]; ring) _
    beta_reduce at h
    rw [hT0, add_zero] at h
    linarith [hc2 y hy]

end FurtherProofs.ContactClass
