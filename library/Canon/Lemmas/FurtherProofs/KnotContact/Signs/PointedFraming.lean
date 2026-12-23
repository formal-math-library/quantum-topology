/-
Problems on the closed disc are framed when they are so in the frame of a boundary point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedClosed
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedKernel

/-!
# Framings on the closed disc

A problem on the closed disc is framed, in every trivialisation, when its operator is invertible in
the weighted spaces in the frame of a boundary point.

## Main results

* `KnotContact.EndProblem.eq_zero_of_isPiece`: there are no solutions but zero.
* `KnotContact.EndProblem.closedFrames_of_isPiece`: the framings.
-/

open Set Filter Topology MeasureTheory SingularInstanton Asymptotics Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Vectors are not longer in the frame of a boundary point. -/
theorem norm_inverse_pointFrame_le {R : ℝ} (hR : 1 ≤ R) (z : ℂ) (v : Vec) :
    ‖(pointFrame R z).inverse v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  have h1 : 0 ≤ pointExponent R (‖z‖ ^ 2) := by
    rcases le_or_gt (‖z‖ ^ 2) (R ^ 2) with h | h
    · exact (pointExponent_of_le (by positivity) h).ge
    · exact div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.log_nonneg (by nlinarith))) (by norm_num)
  rw [inverse_pointFrame_apply, norm_mul, Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_le_pi_norm v i)
  split_ifs
  · simp
  · rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp h1)

namespace EndProblem

open Gluing (endWeight)
open ScaledHalfPlane (area)

variable {E : EndProblem} {ρ : ℝ} {b : ℂ → Vec →L[ℝ] Vec} {n : ℕ} {C M δ : ℝ}

/-- **Problems on the closed disc have no solutions but zero** when they are pieces in the frame of
a boundary point. -/
theorem eq_zero_of_isPiece (hδ : 0 < δ)
    (h : ({ E with potential := gaugePotential (pointFrame (2 * ρ)) b } : EndProblem).IsPiece n C
      M δ) (hρ : 1 ≤ 2 * ρ)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ))
    (hi : ∀ j z, 2 * ρ < ‖z‖ → E.image j z = 0)
    (hq : ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, ‖z‖ ≤ 2 * ρ) ∧
      ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z)) {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf)
    {c : ℝ} (hc : ∀ z ∈ upperHalf, ‖u z‖ ≤ c) (hur : ∀ s : ℝ, u s ∈ (E.frame s).range)
    {p : Fin E.unknowns → ℝ} (hp : ∀ z ∈ upperHalf,
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) b u z + ∑ j, p j • E.image j z = 0)
    (h0 : ∀ i, E.form i u = 0) : p = 0 ∧ ∀ z ∈ upperHalf, u z = 0 := by
  set P := pointFrame (2 * ρ) with hPdef
  obtain ⟨-, -, X, f, a, b', hX, -, ha, -, -, -, hf, hA, hM⟩ := h
  have hX0 (z : ℂ) (hz : z ∈ upperHalf) : z ∉ X := fun h => (hX z h).1.not_ge hz
  have hd : upperHalf \ X = upperHalf := sdiff_eq_left.2 (disjoint_left.2 hX0)
  have hP : ContDiffOn ℝ ∞ P upperHalf := (contDiff_pointFrame (by positivity)).contDiffOn
  have hPb (z : ℂ) : Function.Bijective (P z) := bijective_pointFrame z
  have hPi (z : ℂ) := isInvertible_of_bijective (hPb z)
  have hid {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) (v : Vec) : (P z).inverse v = v := by
    rw [hPdef, pointFrame_eq_id (by linarith) hz, ContinuousLinearMap.inverse_id]
    rfl
  set v : ℂ → Vec := fun z => (P z).inverse (u z)
  have hv : ContDiffOn ℝ ∞ v upperHalf :=
    contDiffOn_frame_apply (contDiffOn_frame_inverse hP fun z _ => hPb z) hu
  have hPv : (fun z => P z (v z)) = u := funext fun z => (hPi z).self_apply_inverse (u z)
  have key := hM.eq_zero hA (v := v) (q := fun j => p j / a j) (by rwa [hd]) (fun s _ => ?_) ?_
    (fun z hz => ?_) fun i => ?_
  · refine ⟨funext fun j => (div_eq_zero_iff.1 (congrFun key.1 j)).resolve_right (ha j).ne',
      fun z hz => ?_⟩
    rw [← hPv]
    exact (congrArg (P z) (key.2 z (hd.ge hz))).trans (map_zero _)
  · obtain ⟨w, hw⟩ := hur s
    rcases le_total |s| (2 * ρ) with h | h
    · exact ⟨w, hw.trans (hid (by simpa using h) _).symm⟩
    · refine ⟨fun i => (if i = 0 then 1 else
        Real.exp (pointExponent (2 * ρ) (‖(s : ℂ)‖ ^ 2)))⁻¹ * w i, ?_⟩
      refine (hF s h _).trans (funext fun i => ?_)
      change _ = (P s).inverse (u s) i
      rw [inverse_pointFrame_apply, ← hw, Complex.ofReal_mul]
      exact congrArg _ (congrFun (hF s h w) i).symm
  · refine Gluing.memLp_endWeight hA.isMarking (by rw [hd]; exact hv.continuousOn)
      (fun a ha' => (hX0 a (le_of_eq (Complex.ofReal_im a).symm) ha').elim)
      ⟨0, by linarith, .of_bound c ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    simpa using (norm_inverse_pointFrame_le hρ z (u z)).trans (hc z hz)
  · rw [hd] at hz
    have h1 := dbarOperator_gaugePotential_apply (B := b) hP hz (hPb z)
      (hv.differentiableOn (by simp) z hz)
    have h2 : (P z).inverse (-∑ j, p j • E.image j z) = -∑ j, p j • E.image j z := by
      rcases le_or_gt ‖z‖ (2 * ρ) with h | h
      · exact hid h _
      · simp [hi _ z h]
    rw [hPv, eq_neg_of_add_eq_zero_left (hp z hz), h2, dbarOperator_apply _ _ hz] at h1
    refine (congrArg₂ (· + ·) h1 (Finset.sum_congr rfl fun j _ => ?_)).trans (neg_add_cancel _)
    exact (smul_smul _ _ _).trans (congrArg (· • E.image j z) (div_mul_cancel₀ _ (ha j).ne'))
  · obtain ⟨g, hg, hgE⟩ := hq i
    have h1 : E.form i v = 0 := by
      rw [hgE, ← h0 i, hgE]
      exact Finsupp.sum_congr fun z hz => congrArg (g z) (hid (hg z hz) _)
    rw [hf i v] at h1
    exact (Finsupp.sum_smul_index' fun _ => rfl).trans ((Finset.mul_sum _ _ _).symm.trans
      (mul_eq_zero_of_right _ h1))

/-- **Framings on the closed disc** in every trivialisation. -/
theorem closedFrames_of_isPiece (hδ : 0 < δ)
    (h : ({ E with potential := gaugePotential (pointFrame (2 * ρ)) b } : EndProblem).IsPiece n C
      M δ) (hρ : 1 ≤ 2 * ρ)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ))
    (hi : ∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
      ∀ z, E.image j z ≠ 0 → z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ)
    (hq : ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ) ∧
      ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z)) (hE : E.equations = E.unknowns + 3)
    {Ψ : ℂ → Vec →L[ℂ] Vec} (hΨ : E.IsClosedGauge Ψ)
    (hb : gaugePotential Ψ b ∈ closedPotentials) :
    ClosedFrames (E.gaugedBorder Ψ) (gaugePotential Ψ b) := by
  obtain ⟨hΨs, hΨb, ⟨Ψ', hΨ', -, hΨΨ'⟩, hΨF⟩ := hΨ
  have hi0 (j) (z : ℂ) (hz : 2 * ρ < ‖z‖) : E.image j z = 0 :=
    not_imp_comm.1 ((hi j).2 z) fun h => hz.not_ge h.2
  refine closedRealisation.isFraming_of_injective (realises_closed hb)
    (isFredholm_closedOperator hb).1 (fun j => ?_) (fun i => ?_) ?_ fun ξ hξ p hp => ?_
  · refine mem_closedTargets_of_far (R := 2 * ρ + 1) (contDiffOn_frame_apply
      (contDiffOn_frame_inverse hΨs hΨb) (puncturedHalf_elim0 ▸ (hi j).1.2.1)) (fun z hz => ?_)
      fun z hz h => ?_
    · exact (congrArg (Ψ z).inverse ((hi j).1.1 z (puncturedHalf_elim0 ▸ hz))).trans (map_zero _)
    · exact (congrArg (Ψ z).inverse (hi0 j z (by linarith))).trans (map_zero _)
  · refine gauge_mem_discForms Ψ (q := E.form i) ?_
    obtain ⟨f, hf, hq⟩ := hq i
    rw [show E.form i = ∑ z ∈ f.support, fun ξ : ℂ → Vec => f z (ξ z) from funext fun ξ => by
      rw [hq, Finsupp.sum, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun z hz => Submodule.subset_span
      ⟨z, puncturedHalf_elim0 ▸ (hf z hz).1, f z, rfl⟩
  · rw [(isFredholm_closedOperator hb).2]
    change (3 + E.unknowns : ℤ) = E.equations
    omega
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hp
    obtain ⟨h0, hs, hr, g, hg, -, hgξ⟩ := hξ
    obtain ⟨c, hc⟩ := exists_norm_le_of_closed (f := fun z => Ψ z (ξ z))
      (contDiffOn_frame_apply hΨs hs).continuousOn (contDiffOn_frame_apply hΨ' hg).continuousOn
      fun z hz h0 => by rw [hgξ z hz h0, hΨΨ' z hz h0]
    have key := eq_zero_of_isPiece hδ h hρ hF hi0 (fun j => (hq j).imp fun f hf =>
      ⟨fun z hz => (hf.1 z hz).2, hf.2⟩) (contDiffOn_frame_apply hΨs hs) hc (fun s => ?_) (p := p)
      (fun z hz => ?_) fun i => ?_
    · refine ⟨funext fun z => ?_, key.1⟩
      by_cases hz : z ∈ upperHalf
      · exact (hΨb z hz).1 ((key.2 z hz).trans (map_zero _).symm)
      · exact h0 z hz
    · exact ⟨fun i => (ξ s i).re, (hΨF s _).trans (congrArg (Ψ s) (funext fun i =>
        Complex.ext rfl (hr s i).symm))⟩
    · have h3 := (congrArg (· + _) (dbarOperator_gaugePotential_apply hΨs hz (hΨb z hz)
        (hs.differentiableOn (by simp) z hz))).symm.trans (congrFun h1 z)
      refine (isInvertible_of_bijective (hΨb z hz)).inverse.bijective.1 (Eq.trans ?_
        (h3.trans (map_zero _).symm))
      rw [map_add, map_sum, Finset.sum_apply]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
        ((Ψ z).inverse.restrictScalars ℝ).map_smul (p j) _)
    · exact (add_zero _).symm.trans ((congrArg (_ + ·) (congrFun (Matrix.zero_mulVec
        (m := Fin E.equations) p) i).symm).trans (congrFun h2 i))

end EndProblem

end KnotContact

end
