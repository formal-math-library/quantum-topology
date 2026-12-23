/-
The symmetries of a disc turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.InnerFields
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Symmetries of discs turned about

The automorphisms of the half plane that fix the first puncture of a disc are the symmetries of the
disc turned about.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.linearIndependent_symmetries_turn`: their velocities are
  independent if those of the disc are.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint)

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin (k + 1) → ℝ} {u U U' : ℂ → Phase}
  {ends ends' : Fin (k + 1) → ℂ → Phase} {r r' : Vec} {κ κ' : Option (Fin (k + 1)) → ℝ}

/-- The velocity of the scaling of covectors does not change when a map is turned about. -/
theorem FramedTarget.radialField_turn (T : FramedTarget) (u : ℂ → Phase) {z : ℂ}
    (hz : z ∈ puncturedHalf x) :
    T.radialField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (x 0 - z)⁻¹ = T.radialField x u z := by
  simp only [radialField, field, if_pos hz, if_pos ((isHalfPlaneMap_turnInv x).mapsTo hz), inv_inv,
    sub_sub_cancel]

/-- The velocity of translation of the disc turned about. -/
private theorem translationField_turn (hT : T.IsComplex)
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends') {z : ℂ}
    (hz : z ∈ puncturedHalf x) :
    T.translationField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (x 0 - z)⁻¹ =
      (x 0 - z) ^ 2 • T.translationField x u z := by
  have h0 : (x 0 : ℂ) - z ≠ 0 := sub_ne_zero.2 (hz.2 0).symm
  rw [hu'.translationField_comp hT (isHalfPlaneMap_turnInv x) (u := u) (fun z hz => by simp) hz,
    deriv_turnInv (hz.2 0), smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h0), one_smul]

/-- The velocity of the scaling of covectors is bounded at infinity. -/
private theorem exists_norm_radialField_le
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' κ') :
    ∃ C, ∀ᶠ t : ℝ in atTop, ‖T.radialField x u (Real.exp t)‖ ≤ C := by
  obtain ⟨R, -, hC⟩ := h'.isEndBounded (Fin.last k)
  obtain ⟨C, hC⟩ := hC 0 le_top
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint x none
  refine ⟨C, ?_⟩
  have h1 : Tendsto (fun t => Real.exp t - x 0) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop
  filter_upwards [h1.eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp h1).eventually_gt_atTop R,
    eventually_gt_atTop R'] with t ht htR htR'
  have hz : (Real.exp t : ℂ) ∈ puncturedHalf x := by
    have h2 := hR' (x := t) ⟨by simp [endStrip, Real.pi_pos.le], by simpa [endSign] using htR'⟩
    simpa [endPoint] using h2
  have h2 : (turnedPoint x (Fin.last k) : ℂ) + Complex.exp (-Real.log (Real.exp t - x 0) +
      Real.pi * Complex.I) = (x 0 - (Real.exp t : ℂ))⁻¹ := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Real.exp_neg, Real.exp_log ht, turnedPoint, Fin.snoc_last, ← neg_sub (Real.exp t : ℂ),
      inv_neg]
    push_cast
    ring
  have h3 := hC () (-Real.log (Real.exp t - x 0) + Real.pi * Complex.I)
    ⟨by simp [endStrip, Real.pi_pos.le], by simpa using htR⟩
  rw [norm_iteratedFDerivWithin_zero] at h3
  beta_reduce at h3
  rwa [h2, T.radialField_turn u hz] at h3

/-- The symmetries of the disc turned about fix the first puncture.  Those that fix infinity too are
symmetries of the disc. -/
private theorem eq_zero_of_add_eq_zero (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (hr : r ≠ 0)
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' κ')
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends') {a b c : ℝ}
    (h0 : a • T.translationField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) +
      b • T.scalingField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) +
        c • T.radialField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) = 0) :
    a = 0 ∧ (b * x 0) • T.translationField x u + (-b) • T.scalingField x u +
      c • T.radialField x u = 0 := by
  have hS (z : ℂ) : T.scalingField x u z = z • T.translationField x u z :=
    congrFun (hu.field_fderivWithin hT fun z => z) z
  have key (z : ℂ) (hz : z ∈ puncturedHalf x) :
      (a * (x 0 - z) ^ 2 + b * (x 0 - z)) • T.translationField x u z +
        c • T.radialField x u z = 0 := by
    have h1 := congrFun h0 (x 0 - z)⁻¹
    have h2 : (x 0 : ℂ) - z ≠ 0 := sub_ne_zero.2 (hz.2 0).symm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, T.radialField_turn u hz,
      FramedTarget.scalingField,
      hu'.field_fderivWithin hT, translationField_turn hT hu' hz] at h1
    rw [← h1, smul_smul _ (_ ^ 2), sq, inv_mul_cancel_left₀ h2]
    match_scalars <;> simp
  have h1 : Tendsto (fun t : ℝ => T.scalingField x u (Real.exp t)) atTop (𝓝 (κ none • r)) := by
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (Compactness.stripEnd 1) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp),
        tendsto_principal.2 (.of_forall fun t => by simp [endStrip, Real.pi_pos.le])⟩
    simpa using (h.decay_top.tendsto.1.comp h2).add_const (κ none • r)
  have h2 : a = 0 := by
    obtain ⟨C, hC⟩ := exists_norm_radialField_le h'
    obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x none
    have h3 : Tendsto (fun t => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h4 : Tendsto (fun t => (a * (x 0 * Real.exp (-t) - 1) ^ 2 +
        b * (x 0 * Real.exp (-t) - 1) * Real.exp (-t)) • T.scalingField x u (Real.exp t)) atTop
          (𝓝 ((a * (x 0 * 0 - 1) ^ 2 + b * (x 0 * 0 - 1) * 0) • κ none • r)) :=
      .smul (((((h3.const_mul _).sub_const 1).pow 2).const_mul a).add
        ((((h3.const_mul _).sub_const 1).const_mul b).mul h3)) h1
    have h5 : Tendsto (fun t => (c * Real.exp (-t)) • T.radialField x u (Real.exp t)) atTop
        (𝓝 0) := by
      refine Tendsto.zero_smul_isBoundedUnder_le ?_ ⟨C, eventually_map.2 hC⟩
      simpa using h3.const_mul c
    have h6 := tendsto_nhds_unique (h4.add h5) <|
        (tendsto_const_nhds (x := (0 : Vec))).congr' <| by
      filter_upwards [eventually_gt_atTop R] with t ht
      have hz : (Real.exp t : ℂ) ∈ puncturedHalf x := by
        have h2 := hR (x := t) ⟨by simp [endStrip, Real.pi_pos.le], by simpa [endSign] using ht⟩
        simpa [endPoint] using h2
      have h7 := congrArg (fun v => (Real.exp (-t)) • v) (key _ hz)
      rw [smul_zero, smul_add] at h7
      have h8 : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
      rw [← h7, hS, Real.exp_neg]
      match_scalars
      · simp only [Complex.coe_algebraMap]
        push_cast
        field_simp
      · ring
    simpa [hr, h.ne_zero] using h6
  subst h2
  refine ⟨rfl, funext fun z => ?_⟩
  by_cases hz : z ∈ puncturedHalf x
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hS]
    rw [← key z hz]
    match_scalars
    · simp
      ring
    · simp
  · simp [FramedTarget.translationField, FramedTarget.scalingField, FramedTarget.radialField,
      FramedTarget.field, hz]

/-- **The velocities of the symmetries of a disc turned about** are independent. -/
theorem FramedTarget.HasEndSpeeds.linearIndependent_symmetries_turn (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (hr : r ≠ 0)
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' κ')
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends') {n : ℕ}
    (hn : n = 2 ∨ n = 3) (hli : LinearIndependent ℝ (T.symmetries x u n)) :
    LinearIndependent ℝ (T.symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) n) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  rcases hn with rfl | rfl
  · obtain ⟨h1, h2⟩ := eq_zero_of_add_eq_zero h hu hT hr h' hu' (a := g 1) (b := g 0) (c := 0) (by
      rw [← hg]
      simp [FramedTarget.symmetries, add_comm])
    have h3 := hli ![-g 0, g 0 * x 0] (by
      rw [← h2]
      simp [FramedTarget.symmetries, add_comm]) 0
    rw [Fin.forall_fin_two]
    exact ⟨by simpa using h3, h1⟩
  · obtain ⟨h1, h2⟩ := eq_zero_of_add_eq_zero h hu hT hr h' hu' (a := g 0) (b := g 1) (c := g 2) (by
      rw [← hg]
      simp [FramedTarget.symmetries, Fin.sum_univ_three])
    have h3 := hli ![g 1 * x 0, -g 1, g 2] (by
      rw [← h2]
      simp [FramedTarget.symmetries, Fin.sum_univ_three])
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨h1, by simpa using h3 1, h3 2⟩

end KnotContact

end
