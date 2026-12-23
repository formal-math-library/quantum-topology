/-
The velocities of a disc along the motions near all punctures but the first.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.InnerMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutUnknowns

/-!
# Fields near the punctures but the first

The velocities of a disc along the motions near all punctures but the first serve as variations at
these punctures.  Together with those of the symmetries they give the velocity of a dilation about
the first puncture that vanishes near the others.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.innerMotion_mem`: the variations.
* `KnotContact.FramedTarget.HasEndSpeeds.outerMotion_mem`: the dilation about the first puncture.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (bump)
open LinkCoordinates (turnedPoint)

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin (k + 1) → ℝ} {u U : ℂ → Phase}
  {ends : Fin (k + 1) → ℂ → Phase} {r r' : Vec} {κ : Option (Fin (k + 1)) → ℝ} {ρ : ℝ}

private theorem divNat_modNat {m : ℕ} (q : Fin m × Fin 2) :
    (finProdFinEquiv q).divNat = q.1 ∧ (finProdFinEquiv q).modNat = q.2 :=
  ⟨congrArg Prod.fst (finProdFinEquiv.symm_apply_apply q),
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply q)⟩

theorem contDiff_innerMotion (hρ : 0 < ρ) (j : Fin (k * 2)) :
    ContDiff ℝ ∞ (innerMotion x κ ρ j) := by
  refine (Gluing.contDiff_bump hρ).smul ?_
  split_ifs <;> fun_prop

/-- The velocities along these motions are variations at the punctures. -/
theorem FramedTarget.motionField_innerMotion (j : Fin (k * 2)) :
    T.motionField x u (innerMotion x κ ρ j) =
      T.cutVariation κ x ρ x u (finProdFinEquiv (j.divNat.succ, j.modNat)) := by
  simp only [cutVariation, divNat_modNat]
  rfl

/-- **Variations at all punctures but the first.** -/
theorem FramedTarget.HasEndSpeeds.innerMotion_mem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) :
    let e j := T.motionField x u (innerMotion x κ ρ j)
    (∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) →
      dbarOperator x (T.potential u) (e j) z = 0) ∧
    (∀ j, dbarOperator x (T.potential u) (e j) ∈ discTargets x ∧
      ContDiffOn ℝ ∞ (e j) (puncturedHalf x)) ∧
    ∀ j : Fin (k * 2), T.endVariation x u (finProdFinEquiv ((0 : Fin (k + 1)).succAbove j.divNat,
      j.modNat)) - e j ∈ (T.problem x u r).sections := by
  intro e
  have he (j) : e j = T.cutVariation κ x ρ x u (finProdFinEquiv (j.divNat.succ, j.modNat)) :=
    motionField_innerMotion j
  have hx0 (i) : |x i - x i| < ρ := by simpa using hρ
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨M, hM⟩ := (finite_range fun i => |x i|).bddAbove
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, rfl⟩)
    refine ⟨min (ρ / 2) (M + 3 * ρ)⁻¹, by positivity, fun j z hz => ?_⟩
    rw [he]
    refine image_cutProblem_eq_zero (r := r) hu hT hρ ?_
    generalize (finProdFinEquiv (j.divNat.succ, j.modNat)).divNat = i
    rcases hz with hz | ⟨i', hz⟩
    · have h1 := hz.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z))
      rw [← div_eq_inv_mul, one_le_div (by positivity)] at h1
      have h2 := norm_sub_norm_le z (x i : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : |x i| ≤ M := hM ⟨i, rfl⟩
      exact .inr (by linarith)
    · have h1 := hz.trans (min_le_left _ _)
      by_cases hi : i = i'
      · exact .inl (by rw [hi]; linarith)
      · have h2 := norm_sub_le_norm_sub_add_norm_sub (x i : ℂ) z (x i')
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h2
        exact .inr (by linarith [hx i i' hi])
  · rw [he]
    refine ⟨image_cutProblem_mem (r := r) hu hT hρ hx hx0 _, ?_⟩
    rw [← he]
    exact hu.contDiffOn_field_fderivWithin hT (contDiff_innerMotion hρ j)
  · rw [he, Fin.zero_succAbove, ← neg_sub]
    exact (discSectionSpace x (T.boundaryFrame u) r).neg_mem
      (h.cutVariation_sub_mem hu hT hρ hx hx0 _)

/-- The dilation about the first puncture and the motions near the others. -/
theorem exists_outerMotion_eq (hκ : ∀ e, κ e ≠ 0) : ∃ c : Fin (k * 2) → ℝ, ∀ z,
    outerMotion x ρ z = z - x 0 • (1 : ℂ) + ∑ j, c j • innerMotion x κ ρ j z := by
  refine ⟨fun j => if (j.modNat : ℕ) = 0 then -κ (some j.divNat.succ) else x 0 - x j.divNat.succ,
    fun z => ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, outerMotion, sub_smul, one_smul,
    Finset.sum_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => ?_)
  have hi : (κ (some i.succ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hκ _)
  simp [Fin.sum_univ_two, innerMotion, divNat_modNat]
  field_simp
  ring

/-- The velocity of translation decays at infinity. -/
theorem FramedTarget.HasEndSpeeds.isExpDecaying_translationField (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) :
    IsExpDecaying 1 fun w => T.translationField x u (Complex.exp w) := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x none
  rw [endPoint_none] at hR
  have hs : ContDiffOn ℝ ∞ (fun w => T.scalingField x u (Complex.exp w)) (stripTail 1 R) :=
    (hu.contDiffOn_field_fderivWithin hT contDiff_id).comp Complex.contDiff_exp.contDiffOn hR
  have h1 : IsEndBounded 1 fun w => T.scalingField x u (Complex.exp w) := by
    simpa using (h.decay_top.isEndBounded (.inl rfl) (hs.sub contDiffOn_const)).add
      (isEndBounded_const 1 (κ none • r))
  refine ((h1.clm_comp (ContinuousLinearMap.lsmul ℝ ℂ).flip).clm_apply (.inl rfl)
    isExpDecaying_exp_neg (R := 0) contDiff_neg.cexp.contDiffOn).congr (R := R) fun w hw hwR => ?_
  have hz := hR ⟨hw, hwR⟩
  have h2 (a : ℂ) := hT.inverse_frame_mul (hu.fibre_ne_zero _ hz) (hu.holomorphic _ hz) a
  change _ = Complex.exp (-w) • T.scalingField x u (Complex.exp w)
  rw [translationField, scalingField, field, field, if_pos hz, if_pos hz, h2 (Complex.exp w),
    smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-- In the coordinate of the disc turned about, dilation about the first puncture is scaling. -/
theorem IsDisc.scalingField_turn (hu : IsDisc L T.acs x u U ends) {z : ℂ}
    (hz : z ∈ puncturedHalf x) :
    T.scalingField (turnedPoint x) (fun z => u (x 0 - z⁻¹)) (x 0 - z)⁻¹ =
      -T.motionField x u (fun z => z - x 0) z := by
  have hz' := (isHalfPlaneMap_turnInv x).mapsTo hz
  have h0 : (x 0 : ℂ) - z ≠ 0 := sub_ne_zero.2 (hz.2 0).symm
  rw [FramedTarget.scalingField, FramedTarget.motionField, FramedTarget.field, FramedTarget.field,
    if_pos hz, if_pos hz', (isHalfPlaneMap_turn x).fderivWithin_comp hu.contDiffOn hz', deriv_turn,
    inv_inv, sub_sub_cancel, ← map_neg, ← map_neg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  congr 2
  field_simp
  ring

/-- **The speed at the first puncture** is that of the disc turned about at infinity. -/
theorem FramedTarget.HasEndSpeeds.isExpDecaying_dilation
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) : IsExpDecaying (-1) fun w =>
      T.motionField x u (fun z => z - x 0) (x 0 + Complex.exp w) + κ none • r' := by
  obtain ⟨hσ, φ, hφ, R₁, hR₁⟩ := isEndMap_turnInv_zero (x := x)
  obtain ⟨R₂, hR₂⟩ := exists_mapsTo_endPoint (turnedPoint x) none
  obtain ⟨R₃, hR₃⟩ := exists_mapsTo_endPoint x (some 0)
  rw [endPoint_none] at hR₁ hR₂
  have H := isHalfPlaneMap_turn x
  have hv := H.contDiffOn_comp hu.contDiffOn
  have hS : ContDiffOn ℝ ∞ (T.scalingField (turnedPoint x) fun z => u (x 0 - z⁻¹))
      (puncturedHalf (turnedPoint x)) := hT.contDiffOn_field hv (fun z hz =>
    hu.fibre_ne_zero _ (H.mapsTo hz)) ((contDiffOn_fderivWithin hv).clm_apply contDiffOn_id)
  let G (w : ℂ) : Vec := (-1 : ℝ) • (T.scalingField (turnedPoint x) (fun z => u (x 0 - z⁻¹))
    (Complex.exp w) - κ none • r')
  have hG := (hS.comp Complex.contDiff_exp.contDiffOn hR₂).sub
    (contDiffOn_const (c := κ none • r'))
  have hd : IsExpDecaying 1 G := h'.decay_top.const_smul (R := R₂ + 1)
    (hG.mono fun w hw => ⟨hw.1, (lt_add_one R₂).trans_le hw.2⟩) (-1)
  refine (hφ.isExpDecaying_comp (f := G) (R := R₂) (.inr rfl) (by rwa [hσ])
    (by rw [hσ]; exact hG.const_smul (-1))).congr (R := max R₁ R₃) fun w hw hwR => ?_
  have h1 := hu.scalingField_turn (T := T) (hR₃ ⟨hw, (le_max_right _ _).trans_lt hwR⟩)
  have h2 : (x 0 - endPoint x (some 0) w)⁻¹ = Complex.exp (φ w) :=
    hR₁ w ⟨hw, (le_max_left _ _).trans_lt hwR⟩
  rw [h2] at h1
  simp only [G, h1]
  rw [neg_one_smul, neg_sub, sub_neg_eq_add, add_comm]
  rfl

/-- **The dilation about the first puncture**, cut off at the others. -/
theorem FramedTarget.HasEndSpeeds.outerMotion_mem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex)
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' (turnedSpeeds κ)) (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) :
    let f := T.motionField x u (outerMotion x ρ)
    ContDiffOn ℝ ∞ f (puncturedHalf x) ∧ (∀ z ∉ puncturedHalf x, f z = 0) ∧
    (∀ s : ℝ, (∀ i, s ≠ x i) → f s ∈ (T.boundaryFrame u s).range) ∧
    (∃ c : Fin (k * 2) → ℝ,
      f = T.scalingField x u - x 0 • T.translationField x u +
        ∑ j, c j • T.motionField x u (innerMotion x κ ρ j) ∧
      dbarOperator x (T.potential u) f =
        ∑ j, c j • dbarOperator x (T.potential u) (T.motionField x u (innerMotion x κ ρ j))) ∧
    (∀ i : Fin k, f =ᶠ[𝓝 (x i.succ : ℂ)] 0) ∧
    (IsExpDecaying (-1) fun w => f (x 0 + Complex.exp w) - κ (some 0) • r') ∧
    IsExpDecaying 1 fun w => f (Complex.exp w) - κ none • r := by
  intro f
  have hX : ContDiff ℝ ∞ (outerMotion x ρ) :=
    (contDiff_const.sub (ContDiff.sum fun i _ => Gluing.contDiff_bump hρ)).smul (by fun_prop)
  have hs {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) :
      ContDiffOn ℝ ∞ (T.motionField x u X) (puncturedHalf x) :=
    hu.contDiffOn_field_fderivWithin hT hX
  have hA {X : ℂ → ℂ} {z : ℂ} (hz : z ∈ puncturedHalf x) : T.motionField x u X z =
      (T.frame (u z)).inverse (fderivWithin ℝ u upperHalf z (X z)) := if_pos hz
  obtain ⟨c, hc⟩ := exists_outerMotion_eq (x := x) (ρ := ρ) h.ne_zero
  have h0 : T.scalingField x u - x 0 • T.translationField x u =
      T.motionField x u fun z => z - x 0 • (1 : ℂ) := by
    rw [scalingField, translationField, field_sub_smul, motionField]
    simp only [map_sub, map_smul]
  have hfc : f = (T.motionField x u fun z => z - x 0 • (1 : ℂ)) +
      ∑ j, c j • T.motionField x u (innerMotion x κ ρ j) := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    by_cases hz : z ∈ puncturedHalf x
    · simp only [f, hA hz, hc, map_add, map_smul, map_sum]
    · have h0 (X : ℂ → ℂ) : T.motionField x u X z = 0 := if_neg hz
      simp [f, h0]
  have hb {z : ℂ} (hz : ∀ i : Fin k, bump (x i.succ) ρ z = 0) : outerMotion x ρ z = z - x 0 := by
    simp [outerMotion, hz]
  refine ⟨hs hX, fun z hz => if_neg hz, fun s hs => ?_, ⟨c, h0 ▸ hfc, ?_⟩, fun i => ?_, ?_, ?_⟩
  · have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    obtain ⟨e, he⟩ := h.fderivWithin_mem hs (c := outerMotion x ρ s) (by simp [outerMotion])
    exact ⟨e, (congrArg (T.frame (u s)).inverse he).trans (hA hs').symm⟩
  · have h1 := dbarOperator_sum (B := T.potential u) (s := Finset.univ)
      (fun j => hs (contDiff_innerMotion (x := x) (κ := κ) hρ j)) c
    rw [hfc, dbarOperator_add (hs (by fun_prop)) h1.1, h1.2, add_eq_right]
    funext z
    by_cases hz : z ∈ puncturedHalf x
    exacts [hu.dbarOperator_velocity hT hz ((hasDerivAt_id z).sub_const _), if_neg hz]
  · filter_upwards [eventually_all.2 fun j : Fin k =>
      Gluing.eventually_bump_eq hρ hx j.succ i.succ] with z hz
    have h2 : outerMotion x ρ z = 0 := by simp [outerMotion, hz]
    simp [f, motionField, field, h2]
  · obtain ⟨R, hR⟩ := exists_forall_exp (eventually_all.2 fun j : Fin k =>
      Gluing.eventually_bump_eq hρ hx j.succ 0)
    refine (h'.isExpDecaying_dilation hu hT).congr (R := R) fun w hw hwR => ?_
    have h1 := hb fun i => (hR w hwR i).trans (if_neg i.succ_ne_zero)
    simp only [f, motionField, field, h1, turnedSpeeds, Option.elim_none, neg_smul, sub_eq_add_neg]
  · obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x none
    obtain ⟨R', hR'⟩ := exists_forall_exp_top (eventually_all.2 fun i : Fin k =>
      Gluing.eventually_bump_eq_zero hρ (x i.succ))
    rw [endPoint_none] at hR
    have hE {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) : ContDiffOn ℝ ∞
        (fun w => T.motionField x u X (Complex.exp w)) {w ∈ endStrip | R + 1 ≤ 1 * w.re} :=
      (hs hX).comp Complex.contDiff_exp.contDiffOn fun w hw =>
        hR ⟨hw.1, (lt_add_one R).trans_le hw.2⟩
    have h1 : ContDiffOn ℝ ∞ (fun w => T.translationField x u (Complex.exp w)) _ :=
      hE contDiff_const
    refine (h.decay_top.add ((h.isExpDecaying_translationField hu hT).const_smul h1 (-x 0))
      ((hE contDiff_id).sub contDiffOn_const) (h1.const_smul (-x 0))).congr
        (R := R') fun w hw hwR => ?_
    have h2 : f (Complex.exp w) = (T.scalingField x u - x 0 • T.translationField x u)
        (Complex.exp w) := by
      simp only [h0, f, motionField, field, hb (hR' w hwR), Complex.real_smul, mul_one]
    rw [h2]
    change T.scalingField x u (Complex.exp w) - x 0 • T.translationField x u (Complex.exp w) - _ =
      T.scalingField x u (Complex.exp w) - _ + -x 0 • T.translationField x u (Complex.exp w)
    module

end KnotContact

end
