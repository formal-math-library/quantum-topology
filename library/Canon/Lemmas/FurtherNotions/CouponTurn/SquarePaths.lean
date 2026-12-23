import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity
import Canon.Lemmas.FurtherNotions.CouponTurn.SquareMaps

/-!
# Families of changes of parameters of the unit square

Every change of parameters of the unit square that keeps the sides and the orientation is joined to
the identity by a smooth family of such changes.  The map is first made the identity near the sides,
one coordinate after the other, and what is left is undone by Smale's theorem.

## Main definitions

* `FurtherNotions.CouponTurn.IsJoined`: two changes of parameters are joined by a smooth family.

## Main results

* `FurtherNotions.CouponTurn.IsSquareMap.isJoined_id`: every change of parameters is joined to the
  identity.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.CouponTurn

variable {a b a' b' w f : ℝ × ℝ → ℝ} {ρ ρ' ρ'' g : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}

/-- A smooth map that agrees on the unit square with a change of parameters is one. -/
theorem IsSquareMap.congr (H : IsSquareMap ρ) (hρ' : ContDiff ℝ ∞ ρ') (h : EqOn ρ ρ' unitSquare) :
    IsSquareMap ρ' := by
  refine ⟨hρ', H.bijOn.congr h, fun q hq => ?_, fun q hq => h hq ▸ H.fst_iff q hq,
    fun q hq => h hq ▸ H.snd_iff q hq⟩
  have hd := H.smooth.differentiable (by simp) q
  have hd' := hρ'.differentiable (by simp) q
  rw [← jac_congr hd.fst hd'.fst hd.snd hd'.snd (fun p hp => congrArg Prod.fst (h hp))
    (fun p hp => congrArg Prod.snd (h hp)) hq]
  exact H.jac_pos q hq

/-- Two changes of parameters of the unit square are joined by a smooth family of changes of
parameters; only their values on the square matter. -/
def IsJoined (ρ ρ' : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ σ : ℝ × ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ σ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsSquareMap fun q => σ (t, q)) ∧
      EqOn (fun q => σ (0, q)) ρ unitSquare ∧ EqOn (fun q => σ (1, q)) ρ' unitSquare

namespace IsJoined

/-- The family runs backwards. -/
theorem symm (h : IsJoined ρ ρ') : IsJoined ρ' ρ := by
  obtain ⟨σ, hσ, h, h0, h1⟩ := h
  refine ⟨fun p => σ (1 - p.1, p.2),
    hσ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    fun t ht => h (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩, fun q hq => ?_, fun q hq => ?_⟩
  · simpa using h1 hq
  · simpa using h0 hq

/-- Two families one after the other. -/
theorem trans (h : IsJoined ρ ρ') (h' : IsJoined ρ' ρ'') : IsJoined ρ ρ'' := by
  obtain ⟨σ, hσ, h, h0, h1⟩ := h
  obtain ⟨τ, hτ, h', h0', h1'⟩ := h'
  have hl : ∀ t : ℝ, t ≤ 1 / 2 → smoothStep (1 / 2) 1 t = 0 := fun t ht =>
    smoothStep_of_le (by norm_num) ht
  have hr : ∀ t : ℝ, 1 / 2 ≤ t → smoothStep 0 (1 / 2) t = 1 := fun t ht =>
    smoothStep_of_ge (by norm_num) ht
  let κ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
    σ (smoothStep 0 (1 / 2) p.1, p.2) + τ (smoothStep (1 / 2) 1 p.1, p.2) - σ (1, p.2)
  have hκ : ContDiff ℝ ∞ κ :=
    ((hσ.comp (((contDiff_smoothStep _ _).comp contDiff_fst).prodMk contDiff_snd)).add
      (hτ.comp (((contDiff_smoothStep _ _).comp contDiff_fst).prodMk contDiff_snd))).sub
        (hσ.comp (contDiff_const.prodMk contDiff_snd))
  have hκl : ∀ t ≤ (1 / 2 : ℝ), EqOn (fun q => σ (smoothStep 0 (1 / 2) t, q)) (fun q => κ (t, q))
      unitSquare := fun t ht q hq => by
    have e : τ (0, q) = σ (1, q) := (h0' hq).trans (h1 hq).symm
    simp only [κ, hl t ht, e, add_sub_cancel_right]
  have hκr : ∀ t : ℝ, 1 / 2 ≤ t → ∀ q, κ (t, q) = τ (smoothStep (1 / 2) 1 t, q) := fun t ht q => by
    simp only [κ, hr t ht, add_sub_cancel_left]
  refine ⟨κ, hκ, fun t _ => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases le_total t (1 / 2) with ht | ht
    · exact (h _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩).congr
        (hκ.comp (contDiff_prodMk_right t)) (hκl t ht)
    · simp only [hκr t ht]
      exact h' _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  · refine (hκl 0 (by norm_num) hq).symm.trans ?_
    simp only [smoothStep_of_le (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl]
    exact h0 hq
  · simp only [hκr 1 (by norm_num), smoothStep_of_ge (show (1 / 2 : ℝ) < 1 by norm_num) le_rfl]
    exact h1' hq

/-- The two coordinates are exchanged. -/
theorem swap (h : IsJoined ρ ρ') :
    IsJoined (fun q => (ρ q.swap).swap) fun q => (ρ' q.swap).swap := by
  obtain ⟨σ, hσ, h, h0, h1⟩ := h
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  exact ⟨fun p => (σ (p.1, p.2.swap)).swap,
    hsw.comp (hσ.comp (contDiff_fst.prodMk (hsw.comp contDiff_snd))), fun t ht => (h t ht).swap,
    fun q hq => congrArg Prod.swap (h0 ⟨hq.2, hq.1⟩),
    fun q hq => congrArg Prod.swap (h1 ⟨hq.2, hq.1⟩)⟩

end IsJoined

/-! ### Near the bases -/

/-- What is positive on the bases of the square is bounded below near them. -/
theorem exists_near_bases (hf : Continuous f)
    (h : ∀ q ∈ unitSquare, q.2 * (1 - q.2) = 0 → 0 < f q) :
    ∃ δ > 0, ∃ m > 0, ∀ q ∈ unitSquare, q.2 * (1 - q.2) ≤ δ → m ≤ f q := by
  have hc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hψ : Continuous fun q : ℝ × ℝ => q.2 * (1 - q.2) := by fun_prop
  have h0 : ∀ q ∈ unitSquare, 0 ≤ q.2 * (1 - q.2) := fun q hq =>
    mul_nonneg hq.2.1 (sub_nonneg.2 hq.2.2)
  obtain ⟨δ, hδ, hδ'⟩ := (hc.inter_right (isClosed_le hf continuous_const)).exists_forall_le'
    (a := 0) hψ.continuousOn fun q hq => (h0 q hq.1).lt_of_ne fun e => (h q hq.1 e.symm).not_ge hq.2
  obtain ⟨m, hm, hm'⟩ := (hc.inter_right (isClosed_le hψ continuous_const)).exists_forall_le'
    (a := 0) (s := unitSquare ∩ {q | q.2 * (1 - q.2) ≤ δ / 2}) hf.continuousOn fun q hq => by
      by_contra hlt
      have h1 := hδ' q ⟨hq.1, not_lt.1 hlt⟩
      have h2 : q.2 * (1 - q.2) ≤ δ / 2 := hq.2
      linarith
  exact ⟨δ / 2, half_pos hδ, m, hm, fun q hq h => hm' q ⟨hq, h⟩⟩

/-- A smooth function that vanishes on the bases of the square is at most a multiple of the product
of the distances from them. -/
theorem exists_abs_le (hf : ContDiff ℝ ∞ f) (h : ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → f q = 0) :
    ∃ L > 0, ∀ q ∈ unitSquare, |f q| ≤ L * (q.2 * (1 - q.2)) := by
  have hc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hf' : Continuous fun q => fderiv ℝ f q (0, 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf'.continuousOn
  refine ⟨2 * max M 1, by positivity, fun q hq => ?_⟩
  have key : ∀ e ∈ Icc (0 : ℝ) 1, e = 0 ∨ e = 1 → |f q| ≤ max M 1 * |q.2 - e| := fun e he he' => by
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => f (q.1, s)) (C := max M 1) (fun s _ =>
        (hasDerivAt_snd (q := (q.1, s)) (hf.differentiable (by simp) _)).hasDerivWithinAt)
      (fun s hs => (hM (q.1, s) ⟨hq.1, hs⟩).trans (le_max_left _ _)) he hq.2
    simpa [h (q.1, e) ⟨hq.1, he⟩ he'] using h1
  have h0 := key 0 (by simp) (.inl rfl)
  have h1 := key 1 (by simp) (.inr rfl)
  rw [sub_zero, abs_of_nonneg hq.2.1] at h0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq.2.2)] at h1
  nlinarith [hq.2.1, hq.2.2]

/-- The Jacobian determinant with a function that passes from one to another. -/
theorem jac_mix (hb : DifferentiableAt ℝ b q) (hb' : DifferentiableAt ℝ b' q)
    (hw : DifferentiableAt ℝ w q) : jac a (fun p => w p * b' p + (1 - w p) * b p) q =
      w q * jac a b' q + (1 - w q) * jac a b q + (b' q - b q) * jac a w q := by
  have e : fderiv ℝ (fun p => w p * b' p + (1 - w p) * b p) q = w q • fderiv ℝ b' q +
      b' q • fderiv ℝ w q + ((1 - w q) • fderiv ℝ b q + b q • -fderiv ℝ w q) :=
    ((hw.hasFDerivAt.mul hb'.hasFDerivAt).add
      ((hw.hasFDerivAt.const_sub 1).mul hb.hasFDerivAt)).fderiv
  simp only [jac, e, add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

/-- The Jacobian determinant with a function of the product of the distances from the bases. -/
theorem jac_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (a : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    jac a (fun p => χ (p.2 * (1 - p.2))) q =
      fderiv ℝ a q (1, 0) * (deriv χ (q.2 * (1 - q.2)) * (1 - 2 * q.2)) := by
  have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - q.2) + q.2 * -1) q.2 :=
    (hasDerivAt_id q.2).mul ((hasDerivAt_id q.2).const_sub 1)
  have h2 := (((hχ.differentiable (by simp) _).hasDerivAt.comp q.2 h1).comp_hasFDerivAt q
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q)).fderiv
  have h3 : fderiv ℝ (fun p : ℝ × ℝ => χ (p.2 * (1 - p.2))) q = _ := h2
  simp only [jac, h3, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

namespace IsSquareMap

/-- The second coordinate of a change of parameters is moved in a straight line. -/
theorem isJoined_snd (H : IsSquareMap fun q => (a q, b q)) (H' : IsSquareMap fun q => (a q, b' q)) :
    IsJoined (fun q => (a q, b q)) fun q => (a q, b' q) := by
  have hb : ContDiff ℝ ∞ b := H.smooth.snd
  have hb' : ContDiff ℝ ∞ b' := H'.smooth.snd
  refine ⟨fun p => (a p.2, (1 - p.1) * b p.2 + p.1 * b' p.2),
    (H.smooth.fst.comp contDiff_snd).prodMk (((contDiff_const.sub contDiff_fst).mul
      (hb.comp contDiff_snd)).add (contDiff_fst.mul (hb'.comp contDiff_snd))), fun t ht => ?_,
    fun q _ => by simp, fun q _ => by simp⟩
  refine H.of_snd (b' := fun q => (1 - t) * b q + t * b' q)
    ((contDiff_const.mul hb).add (contDiff_const.mul hb')) (fun q hq => ?_)
    (fun q hq e => ?_) fun q hq e => ?_
  · rw [jac_combination (hb.differentiable (by simp) q) (hb'.differentiable (by simp) q)]
    exact convex_Ioi (0 : ℝ) (H.jac_pos q hq) (H'.jac_pos q hq) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
  · simp [show b q = 0 from (H.snd_iff q hq).1.2 e, show b' q = 0 from (H'.snd_iff q hq).1.2 e]
  · simp [show b q = 1 from (H.snd_iff q hq).2.2 e, show b' q = 1 from (H'.snd_iff q hq).2.2 e]

/-- The first coordinate of a change of parameters is moved in a straight line. -/
theorem isJoined_fst (H : IsSquareMap fun q => (a q, b q)) (H' : IsSquareMap fun q => (a' q, b q)) :
    IsJoined (fun q => (a q, b q)) fun q => (a' q, b q) :=
  (isJoined_snd (a := fun q => b q.swap) H.swap H'.swap).swap

/-- The second coordinate of a change of parameters is made the height near the bases. -/
theorem exists_snd_near_bases (H : IsSquareMap fun q => (a q, b q)) :
    ∃ b' : ℝ × ℝ → ℝ, IsSquareMap (fun q => (a q, b' q)) ∧
      (∃ ε > 0, (∀ q, q.2 * (1 - q.2) ≤ ε → b' q = q.2) ∧
        ∀ q ∈ unitSquare, q.2 * (1 - q.2) ≤ ε → 0 < fderiv ℝ a q (1, 0)) ∧
      ∀ q, b q = q.2 → b' q = q.2 := by
  have ha : ContDiff ℝ ∞ a := H.smooth.fst
  have hb : ContDiff ℝ ∞ b := H.smooth.snd
  have hax : Continuous fun q => fderiv ℝ a q (1, 0) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨δ, hδ, m, hm, h1⟩ := exists_near_bases (hax.min (continuous_jac ha hb)) fun q hq e => by
    have h2 := (H.base hq ((mul_eq_zero.1 e).imp id fun h => (sub_eq_zero.1 h).symm)).2.1
    rw [(ha.differentiable (by simp) q).fderiv_prodMk (hb.differentiable (by simp) q)] at h2
    exact lt_min h2 (H.jac_pos q hq)
  obtain ⟨L, hL, h2⟩ := exists_abs_le (f := fun q => q.2 - b q) (contDiff_snd.sub hb) fun q hq e =>
    sub_eq_zero.2 (e.elim (fun e => e.trans ((H.snd_iff q hq).1.2 e).symm)
      fun e => e.trans ((H.snd_iff q hq).2.2 e).symm)
  have hc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hax.continuousOn
  have hM0 : 0 < max M 1 := by positivity
  obtain ⟨ε, χ, hε, hεδ, hχ, h01, hχ1, hχ0, hχd⟩ :=
    exists_logCutoff (η := m / (2 * L * max M 1)) (by positivity) hδ
  have hχψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ (q.2 * (1 - q.2)) :=
    hχ.comp (contDiff_snd.mul (contDiff_const.sub contDiff_snd))
  refine ⟨fun q => χ (q.2 * (1 - q.2)) * q.2 + (1 - χ (q.2 * (1 - q.2))) * b q,
    H.of_snd ((hχψ.mul contDiff_snd).add ((contDiff_const.sub hχψ).mul hb)) (fun q hq => ?_)
      (fun q hq e => ?_) fun q hq e => ?_,
    ⟨ε, hε, fun q hq => by simp [hχ1 _ hq], fun q hq h => hm.trans_le
      ((h1 q hq (h.trans hεδ.le)).trans (min_le_left _ _))⟩, fun q e => by simp only [e]; ring⟩
  · rw [jac_mix (hb.differentiable (by simp) q) differentiableAt_snd
      (hχψ.differentiable (by simp) q), jac_cutoff hχ,
      show jac a Prod.snd q = fderiv ℝ a q (1, 0) by simp [jac, fderiv_snd]]
    have hs : 0 ≤ q.2 * (1 - q.2) := mul_nonneg hq.2.1 (sub_nonneg.2 hq.2.2)
    rcases le_or_gt (q.2 * (1 - q.2)) δ with hle | hlt
    · have h3 := le_min_iff.1 (h1 q hq hle)
      have h4 : |(q.2 - b q) * (fderiv ℝ a q (1, 0) *
          (deriv χ (q.2 * (1 - q.2)) * (1 - 2 * q.2)))| ≤ m / 2 := by
        have h5 : |q.2 * (1 - q.2) * deriv χ (q.2 * (1 - q.2))| ≤ m / (2 * L * max M 1) :=
          abs_le.2 ⟨(hχd _ hs).1, (hχd _ hs).2.trans (by positivity)⟩
        have h6 : |1 - 2 * q.2| ≤ 1 := abs_le.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
        rw [abs_mul, abs_of_nonneg hs] at h5
        rw [abs_mul, abs_mul, abs_mul]
        calc _ ≤ L * (q.2 * (1 - q.2)) * (max M 1 * (|deriv χ (q.2 * (1 - q.2))| * 1)) := by
              gcongr
              exacts [h2 q hq, (hM q hq).trans (le_max_left _ _)]
          _ = L * max M 1 * (q.2 * (1 - q.2) * |deriv χ (q.2 * (1 - q.2))|) := by ring
          _ ≤ L * max M 1 * (m / (2 * L * max M 1)) := by gcongr
          _ = m / 2 := by field_simp
      have h7 := convex_Ici m h3.1 h3.2 (h01 (q.2 * (1 - q.2))).1
        (sub_nonneg.2 (h01 (q.2 * (1 - q.2))).2) (add_sub_cancel _ _)
      have h8 : m ≤ χ (q.2 * (1 - q.2)) * fderiv ℝ a q (1, 0) +
        (1 - χ (q.2 * (1 - q.2))) * jac a b q := h7
      linarith [(abs_le.1 h4).1]
    · have h3 : deriv χ (q.2 * (1 - q.2)) = 0 := IsLocalMin.deriv_eq_zero
        (Eventually.of_forall fun t => (hχ0 _ hlt.le).trans_le (h01 t).1)
      rw [h3, hχ0 _ hlt.le]
      simpa using H.jac_pos q hq
  · simp [e, show b q = 0 from (H.snd_iff q hq).1.2 e]
  · simp [e, show b q = 1 from (H.snd_iff q hq).2.2 e]

/-- **A change of parameters is made the identity near the bases**, and what it fixes stays
fixed. -/
theorem exists_eq_near_bases (H : IsSquareMap ρ) : ∃ ρ', IsSquareMap ρ' ∧ IsJoined ρ ρ' ∧
    (∃ ε > 0, ∀ q, q.2 * (1 - q.2) ≤ ε → ρ' q = q) ∧ ∀ q, ρ q = q → ρ' q = q := by
  obtain ⟨b', H', ⟨ε, hε, h1, h2⟩, h3⟩ := exists_snd_near_bases (a := fun q => (ρ q).1)
    (b := fun q => (ρ q).2) H
  have ha : ContDiff ℝ ∞ fun q => (ρ q).1 := H.smooth.fst
  have hb : ContDiff ℝ ∞ b' := H'.smooth.snd
  let χ : ℝ → ℝ := fun s => 1 - smoothStep (ε / 4) (ε / 2) s
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (contDiff_smoothStep _ _)
  have h01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩
  have hχ1 : ∀ s ≤ ε / 4, χ s = 1 := fun s hs => by
    simp [χ, smoothStep_of_le (show ε / 4 < ε / 2 by linarith) hs]
  have hχ0 : ∀ s, ε / 2 ≤ s → χ s = 0 := fun s hs => by
    simp [χ, smoothStep_of_ge (show ε / 4 < ε / 2 by linarith) hs]
  have hχψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ (q.2 * (1 - q.2)) :=
    hχ.comp (contDiff_snd.mul (contDiff_const.sub contDiff_snd))
  let a' : ℝ × ℝ → ℝ := fun q => χ (q.2 * (1 - q.2)) * q.1 + (1 - χ (q.2 * (1 - q.2))) * (ρ q).1
  have ha' : ContDiff ℝ ∞ a' := (hχψ.mul contDiff_fst).add ((contDiff_const.sub hχψ).mul ha)
  have H'' : IsSquareMap fun q => (a' q, b' q) := by
    refine H'.of_fst ha' (fun q hq => ?_) (fun q hq e => ?_) fun q hq e => ?_
    · rw [jac_swap, jac_mix (ha.differentiable (by simp) q) differentiableAt_fst
        (hχψ.differentiable (by simp) q), jac_cutoff hχ]
      rcases lt_or_ge (q.2 * (1 - q.2)) ε with hlt | hle
      · have h4 : b' =ᶠ[𝓝 q] Prod.snd := by
          filter_upwards [(by fun_prop : Continuous fun q : ℝ × ℝ => q.2 * (1 - q.2)).continuousAt
            (Iio_mem_nhds hlt)] with p hp
          exact h1 p hp.le
        have h5 := convex_Ioi (0 : ℝ) one_pos (h2 q hq hlt.le) (h01 (q.2 * (1 - q.2))).1
          (sub_nonneg.2 (h01 (q.2 * (1 - q.2))).2) (add_sub_cancel _ _)
        simpa [jac, h4.fderiv_eq, fderiv_fst, fderiv_snd, add_comm] using h5
      · have h4 : deriv χ (q.2 * (1 - q.2)) = 0 := IsLocalMin.deriv_eq_zero
          (Eventually.of_forall fun t => (hχ0 _ (by linarith)).trans_le (h01 t).1)
        rw [h4, hχ0 _ (by linarith)]
        simpa [← jac_swap] using H'.jac_pos q hq
    · simp [a', e, (H.fst_iff q hq).1.2 e]
    · simp [a', e, (H.fst_iff q hq).2.2 e]
  refine ⟨_, H'', (isJoined_snd (a := fun q => (ρ q).1) (b := fun q => (ρ q).2) H H').trans
    (isJoined_fst H' H''), ⟨ε / 4, by positivity, fun q hq => Prod.ext ?_ (h1 q (by linarith))⟩,
    fun q hq => Prod.ext ?_ (h3 q (congrArg Prod.snd hq))⟩
  · simp [a', hχ1 _ hq]
  · simp only [a', hq]
    ring

end IsSquareMap

/-! ### Inside the square -/

variable {C : Set (ℝ × ℝ)}

/-- A diffeomorphism of the plane that moves only points of a closed set inside the square is a
change of parameters. -/
theorem isSquareMap_of_inverse (hρ : ContDiff ℝ ∞ ρ) (hg : ContDiff ℝ ∞ g) (h : LeftInverse g ρ)
    (h' : RightInverse g ρ) (hC : IsClosed C) (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo 0 1)
    (hfix : ∀ q ∉ C, ρ q = q) : IsSquareMap ρ := by
  have hout : ∀ q, ρ q ∉ C → ρ q = q := fun q hq => h.injective (hfix _ hq)
  have hmem : ∀ q ∈ unitSquare, ρ q ∈ unitSquare := fun q hq => by
    by_cases h1 : ρ q ∈ C
    · exact ⟨Ioo_subset_Icc_self (hC' h1).1, Ioo_subset_Icc_self (hC' h1).2⟩
    · rwa [hout q h1]
  have hiff : ∀ q, ∀ e : ℝ, e = 0 ∨ e = 1 → ((ρ q).1 = e ↔ q.1 = e) ∧ ((ρ q).2 = e ↔ q.2 = e) := by
    intro q e he
    by_cases h1 : ρ q ∈ C
    · have h2 : q ∈ C := by
        by_contra h2
        exact h2 (hfix q h2 ▸ h1)
      have h3 : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ e := fun x hx => by
        rcases he with rfl | rfl
        exacts [hx.1.ne', hx.2.ne]
      exact ⟨iff_of_false (h3 _ (hC' h1).1) (h3 _ (hC' h2).1),
        iff_of_false (h3 _ (hC' h1).2) (h3 _ (hC' h2).2)⟩
    · rw [hout q h1]
      exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨hρ, ⟨hmem, h.injective.injOn, fun q hq => ⟨g q, ?_, h' q⟩⟩, fun q hq => ?_,
    fun q _ => ⟨(hiff q 0 (.inl rfl)).1, (hiff q 1 (.inr rfl)).1⟩,
    fun q _ => ⟨(hiff q 0 (.inl rfl)).2, (hiff q 1 (.inr rfl)).2⟩⟩
  · by_cases h1 : g q ∈ C
    · exact ⟨Ioo_subset_Icc_self (hC' h1).1, Ioo_subset_Icc_self (hC' h1).2⟩
    · rwa [← hfix _ h1, h' q]
  · have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
    have hpos : jac (fun q => (ρ q).1) (fun q => (ρ q).2) (0, 0) = 1 := by
      have h1 : ((0 : ℝ), (0 : ℝ)) ∈ Cᶜ := fun h => (hC' h).1.1.ne rfl
      have h2 : ρ =ᶠ[𝓝 (0, 0)] id := by
        filter_upwards [hC.isOpen_compl.mem_nhds h1] with q hq
        exact hfix q hq
      have h3 : (fun q => (ρ q).1) =ᶠ[𝓝 (0, 0)] Prod.fst := h2.fun_comp Prod.fst
      have h4 : (fun q => (ρ q).2) =ᶠ[𝓝 (0, 0)] Prod.snd := h2.fun_comp Prod.snd
      simp [jac, h3.fderiv_eq, h4.fderiv_eq, fderiv_fst, fderiv_snd]
    by_contra hlt
    obtain ⟨p, hp, hp0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value hq h00
      (continuous_jac hρ.fst hρ.snd).continuousOn ⟨not_lt.1 hlt, hpos ▸ zero_le_one⟩
    exact right_ne_zero_of_mul_eq_one (jac_mul_jac hg hρ (fun p _ => h p) hp) hp0

/-- A change of parameters that moves only points of a compact set inside the square is joined to
the identity, by Smale's theorem. -/
theorem IsSquareMap.isJoined_id_of_support (H : IsSquareMap ρ) (hC : IsCompact C)
    (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo 0 1) (hfix : ∀ q ∉ C, ρ q = q) : IsJoined id ρ := by
  classical
  obtain ⟨G, HG, hG⟩ := H.exists_inverse
  have hCQ : ∀ q ∈ C, unitSquare ∈ 𝓝 q := fun q hq =>
    mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hC' hq))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  -- the inverse on the whole plane
  let g : ℝ × ℝ → ℝ × ℝ := unitSquare.piecewise G id
  have hgC : ∀ q ∉ C, g q = q := fun q hq => by
    by_cases hq' : q ∈ unitSquare
    · have h1 := (hG q hq').1
      rw [hfix q hq] at h1
      exact (piecewise_eq_of_mem _ _ _ hq').trans h1
    · exact piecewise_eq_of_notMem _ _ _ hq'
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ C
    · exact HG.smooth.contDiffAt.congr_of_eventuallyEq (mem_of_superset (hCQ q hq) fun p hp =>
        piecewise_eq_of_mem _ _ _ hp)
    · exact contDiffAt_id.congr_of_eventuallyEq (mem_of_superset
        (hC.isClosed.isOpen_compl.mem_nhds hq) hgC)
  have hl : LeftInverse g ρ := fun q => by
    by_cases hq : q ∈ unitSquare
    · exact (piecewise_eq_of_mem _ _ _ (H.bijOn.mapsTo hq)).trans (hG q hq).1
    · have h1 : q ∉ C := fun h => hq (mem_of_mem_nhds (hCQ q h))
      rw [hfix q h1, hgC q h1]
  have hr : RightInverse g ρ := fun q => by
    by_cases hq : q ∈ unitSquare
    · rw [show g q = G q from piecewise_eq_of_mem _ _ _ hq, (hG q hq).2]
    · have h1 : q ∉ C := fun h => hq (mem_of_mem_nhds (hCQ q h))
      rw [hgC q h1, hfix q h1]
  -- the complex plane
  let e : ℝ × ℝ → ℂ := fun q => Complex.equivRealProdCLM.symm (q.1 - 1 / 2, q.2)
  let e' : ℂ → ℝ × ℝ := fun z => (z.re + 1 / 2, z.im)
  have he : ContDiff ℝ ∞ e := Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have he' : ContDiff ℝ ∞ e' :=
    (Complex.reCLM.contDiff.add contDiff_const).prodMk Complex.imCLM.contDiff
  have hee : ∀ q, e' (e q) = q := fun q => by simp [e, e']
  have hee' : ∀ z, e (e' z) = z := fun z => by
    apply Complex.ext <;> simp [e, e']
  have heΩ : ∀ q, e q ∈ {z : ℂ | z.re ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧ (0 : ℝ) < z.im ∧ z.im < 1} ↔
      q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q => by
    have h1 : (e q).re = q.1 - 1 / 2 := rfl
    have h2 : (e q).im = q.2 := rfl
    simp only [mem_ofPred_eq, h1, h2, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h3, h4⟩, h5, h6⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h5, h6⟩
  obtain ⟨K, K', hK, hK', hinv, h0, h1, D, hD, hDΩ, hKD⟩ :=
    BordismPresentation.isotopicToIdIn_between (a := 1 / 2) (by norm_num) (g := fun _ => 0)
      (T := fun _ => 1) contDiffOn_const contDiffOn_const (fun _ _ => one_pos)
      (hC.image he.continuous) (image_subset_iff.2 fun q hq => (heΩ q).2 (hC' hq))
      (F := fun z => e (ρ (e' z))) (F' := fun z => e (g (e' z)))
      (he.comp (H.smooth.comp he')) (he.comp (hg.comp he'))
      (fun z => by simp only [hee, hl _, hee']) (fun z => by simp only [hee, hr _, hee'])
      fun z hz => by rw [hfix _ fun h => hz ⟨_, h, hee' z⟩, hee']
  exact ⟨fun p => e' (K (p.1, e p.2)),
    he'.comp (hK.comp (contDiff_fst.prodMk (he.comp contDiff_snd))),
    fun t _ => isSquareMap_of_inverse (g := fun q => e' (K' (t, e q))) (C := e ⁻¹' D)
      (he'.comp (hK.comp (contDiff_const.prodMk he)))
      (he'.comp (hK'.comp (contDiff_const.prodMk he)))
      (fun q => by simp only [hee', (hinv t _).1, hee])
      (fun q => by simp only [hee', (hinv t _).2, hee])
      (hD.isClosed.preimage he.continuous) (fun q hq => (heΩ q).1 (hDΩ hq))
      fun q hq => by simp only [hKD t _ hq, hee],
    fun q _ => by simp only [h0, hee, id], fun q _ => by simp only [h1, hee]⟩

/-- **Every change of parameters of the unit square is joined to the identity.** -/
theorem IsSquareMap.isJoined_id (H : IsSquareMap ρ) : IsJoined id ρ := by
  obtain ⟨ρ₁, H₁, J₁, ⟨ε, hε, h₁⟩, -⟩ := H.exists_eq_near_bases
  obtain ⟨ρ₂, H₂, J₂, ⟨δ, hδ, h₂⟩, h⟩ := H₁.swap.exists_eq_near_bases
  have hpos : ∀ {γ s : ℝ}, 0 < γ → γ ≤ s * (1 - s) → s ∈ Ioo (0 : ℝ) 1 := fun {γ s} hγ hs =>
    ⟨by nlinarith, by nlinarith⟩
  have hC : {q : ℝ × ℝ | δ ≤ q.1 * (1 - q.1)} ∩ {q | ε ≤ q.2 * (1 - q.2)} ⊆ Ioo 0 1 ×ˢ Ioo 0 1 :=
    fun q hq => ⟨hpos hδ hq.1, hpos hε hq.2⟩
  refine (H₂.swap.isJoined_id_of_support ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))
    (hC.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))) hC fun q hq => ?_).trans
      (J₁.trans J₂.swap).symm
  suffices h3 : ρ₂ q.swap = q.swap by rw [h3, Prod.swap_swap]
  rcases le_total (q.1 * (1 - q.1)) δ with h3 | h3
  · exact h₂ q.swap h3
  · exact h _ (congrArg Prod.swap (h₁ q (le_of_not_ge fun h4 => hq ⟨h3, h4⟩)))

end FurtherNotions.CouponTurn

end
