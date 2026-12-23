/-
The fields of the motions of a marked disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.InverseFamilies
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.MovedNorms
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields

/-!
# The fields of the motions of a disc

The motions of a disc go along fields that are affine near the punctures and linear near infinity.
After a small motion that carries the punctures to those of another disc they are, there, the fields
of the motions of that disc.

## Main results

* `KnotContact.Gluing.MarkedDisc.sum_vector`: the added right-hand sides of the linearised equation.
* `KnotContact.Gluing.MarkedDisc.exists_field_eq`: matched fields.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing.MarkedDisc

variable {k n : ℕ} {D E E' : MarkedDisc k n} {z : ℂ}

/-- The motions are affine in their parameters. -/
theorem closedPiece_map_add (q s : Fin k × Fin 2 ⊕ Unit → ℝ) (r : ℝ) (z : ℂ) :
    D.closedPiece.motion.map (q + r • s) z =
      D.closedPiece.motion.map q z + r • (D.closedPiece.motion.map s z - z) := by
  change z + ∑ j, (q + r • s) j • _ = z + ∑ j, q j • _ + r • (z + ∑ j, s j • _ - z)
  rw [add_sub_cancel_left, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]

/-- The fields of the motions are smooth. -/
theorem contDiff_closedPiece_field (hD : D.IsSpread) (j : Fin k × Fin 2 ⊕ Unit) :
    ContDiff ℝ ∞ (Sum.elim (endField D.point D.radius)
      (fun _ z => (1 - bump 0 D.radius⁻¹ z) • z) j : ℂ → ℂ) := by
  rcases j with j | j
  · exact contDiff_endField hD.radius_pos j
  · exact (contDiff_const.sub (contDiff_bump (inv_pos.2 hD.radius_pos))).smul contDiff_id

theorem contDiff_closedPiece_map (hD : D.IsSpread) (s : Fin k × Fin 2 ⊕ Unit → ℝ) :
    ContDiff ℝ ∞ (D.closedPiece.motion.map s) :=
  (contDiff_discMotion hD.radius_pos (inv_pos.2 hD.radius_pos)).comp
    (contDiff_const.prodMk contDiff_id)

theorem im_closedPiece_map (s : Fin k × Fin 2 ⊕ Unit → ℝ) (x : ℝ) :
    (D.closedPiece.motion.map s x).im = 0 := by
  change ((x : ℂ) + ∑ j, s j • _).im = 0
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_sum, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with j | j
  · rw [Complex.smul_im, Sum.elim_inl, im_endField, smul_zero]
  · simp

/-- The added right-hand sides measure how far the fields of the motions are from being
holomorphic. -/
theorem sum_vector (hD : D.IsSpread) (N : Phase → Phase) (w : ℂ → ℝ)
    (s : Fin k × Fin 2 ⊕ Unit → ℝ) (hz : z ∈ upperHalf) :
    ∑ j, s j • (D.closedPiece.operator N w).vector j z =
      (Complex.I * (fderiv ℝ (fun w => D.closedPiece.motion.map s w - w) z 1 +
        Complex.I * fderiv ℝ (fun w => D.closedPiece.motion.map s w - w) z Complex.I)) •
          (complexFrame D.target.acs (D.map z)).inverse
            (fderivWithin ℝ D.map upperHalf z Complex.I) := by
  have hX := contDiff_closedPiece_field hD
  set X : Fin k × Fin 2 ⊕ Unit → ℂ → ℂ := Sum.elim (endField D.point D.radius)
    fun _ z => (1 - bump 0 D.radius⁻¹ z) • z with hXdef
  have h1 (j : Fin k × Fin 2 ⊕ Unit) := hD.isMotion.part_ofFields (X := X)
    (fun j => (hX j).differentiable (by simp)) j hz
  have h2 : (fun w => D.closedPiece.motion.map s w - w) = fun w => ∑ j, s j • X j w :=
    funext fun w => add_sub_cancel_left _ _
  have h3 : HasFDerivAt (fun w => ∑ j, s j • X j w) (∑ j, s j • fderiv ℝ (X j) z) z :=
    .fun_sum fun j _ => ((hX j).differentiable (by simp) z).hasFDerivAt.const_smul (s j)
  have h4 (j : Fin k × Fin 2 ⊕ Unit) : s j • (D.closedPiece.operator N w).vector j z =
      ((s j : ℂ) * (Complex.I * fderiv ℝ (X j) z 1 - fderiv ℝ (X j) z Complex.I)) •
        (complexFrame D.target.acs (D.map z)).inverse
          (fderivWithin ℝ D.map upperHalf z Complex.I) := by
    rw [← h1, mul_smul, Complex.coe_smul]
    rfl
  rw [h2, h3.fderiv]
  simp only [h4, ← Finset.sum_smul, sum_apply, smul_apply, Complex.real_smul]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination -(s j : ℂ) * fderiv ℝ (X j) z Complex.I * Complex.I_sq
/-- **Matched fields.**  After a small motion that carries punctures to punctures, the fields of the
motions of a disc are those of another disc near the punctures and near infinity. -/
theorem exists_field_eq (hE : E.IsSpread) (hE' : E'.IsSpread) {q : Fin k × Fin 2 ⊕ Unit → ℝ}
    (hq : ‖q‖ < 1) {ψ : ℂ → ℂ} (hψ : ∀ z ∈ upperHalf, ψ (E.closedPiece.motion.map q z) = z)
    (hp : ∀ i, E.closedPiece.motion.map q (E.point i) = E'.point i)
    (s : Fin k × Fin 2 ⊕ Unit → ℝ) : ∃ (y : Fin k × Fin 2 ⊕ Unit → ℝ) (K : Set ℂ), IsCompact K ∧
      K ⊆ upperHalf \ E'.marks ∧ ∀ w ∈ upperHalf, w ∉ K →
        E.closedPiece.motion.map s (ψ w) - ψ w = E'.closedPiece.motion.map y w - w := by
  have hc (j : Fin k × Fin 2 ⊕ Unit) : 0 < 1 + q j := by
    have h1 := (norm_le_pi_norm q j).trans_lt hq
    rw [Real.norm_eq_abs] at h1
    linarith [neg_lt_of_abs_lt h1]
  have hρ := hE.radius_pos
  have hρ' := hE'.radius_pos
  set ρ := E.radius
  set ρ' := E'.radius
  let y : Fin k × Fin 2 ⊕ Unit → ℝ := Sum.elim (fun j => if j.2 = 0 then s (.inl (j.1, 0)) * ρ / ρ'
    else s (.inl (j.1, 1)) / (1 + q (.inl (j.1, 1)))) fun _ => s (.inr ()) / (1 + q (.inr ()))
  let r (i : Fin k) : ℝ := min ρ' ((1 + q (.inl (i, 1))) * ρ)
  have hr (i : Fin k) : 0 < r i := lt_min hρ' (mul_pos (hc _) hρ)
  let R : ℝ := max (2 * ρ'⁻¹) ((1 + q (.inr ())) * (2 * ρ⁻¹))
  have hp' (i : Fin k) : (E'.point i : ℂ) = E.point i + ρ * q (.inl (i, 0)) := by
    rw [← hp, closedPiece_map_eq hE q (j := i) (by simpa using hρ.le), sub_self, mul_zero, add_zero]
  -- the two fields near the punctures and far out
  have hnear (i : Fin k) {w : ℂ} (hw : w ∈ upperHalf) (h : ‖w - E'.point i‖ ≤ r i) :
      E.closedPiece.motion.map s (ψ w) - ψ w = E'.closedPiece.motion.map y w - w := by
    have hci := hc (.inl (i, 1))
    have hci0 : (1 : ℂ) + q (.inl (i, 1)) ≠ 0 := by exact_mod_cast hci.ne'
    have hρ0 : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ'.ne'
    set z : ℂ := E.point i + ((1 + q (.inl (i, 1)))⁻¹ : ℝ) * (w - E'.point i) with hzdef
    have hz : z ∈ upperHalf := by
      have h1 : 0 ≤ (1 + q (.inl (i, 1)))⁻¹ * w.im := mul_nonneg (inv_pos.2 hci).le hw
      simpa [hzdef, upperHalf, -Complex.ofReal_inv] using h1
    have hzρ : ‖z - E.point i‖ ≤ ρ := by
      rw [hzdef, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 hci).le, inv_mul_le_iff₀ hci]
      exact h.trans (min_le_right _ _)
    have h1 : E.closedPiece.motion.map q z = w := by
      rw [closedPiece_map_eq hE q hzρ, ← hp', hzdef, add_sub_cancel_left]
      push_cast
      rw [mul_inv_cancel_left₀ hci0, add_sub_cancel]
    have h2 : ψ w = z := by rw [← hψ z hz, h1]
    rw [h2, closedPiece_map_eq hE s hzρ, closedPiece_map_eq hE' y (h.trans (min_le_left _ _)),
      hzdef]
    simp only [y, Sum.elim_inl, if_true, one_ne_zero, if_false]
    push_cast
    field_simp
    ring
  have hfar {w : ℂ} (hw : w ∈ upperHalf) (h : R ≤ ‖w‖) :
      E.closedPiece.motion.map s (ψ w) - ψ w = E'.closedPiece.motion.map y w - w := by
    have hci := hc (.inr ())
    have hci0 : (1 : ℂ) + q (.inr ()) ≠ 0 := by exact_mod_cast hci.ne'
    set z : ℂ := ((1 + q (.inr ()))⁻¹ : ℝ) * w with hzdef
    have hz : z ∈ upperHalf := by
      have h1 : 0 ≤ (1 + q (.inr ()))⁻¹ * w.im := mul_nonneg (inv_pos.2 hci).le hw
      simpa [hzdef, upperHalf, -Complex.ofReal_inv] using h1
    have hzρ : 2 * ρ⁻¹ ≤ ‖z‖ := by
      rw [hzdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hci).le,
        le_inv_mul_iff₀ hci]
      exact (le_max_right _ _).trans h
    have h1 : E.closedPiece.motion.map q z = w := by
      rw [closedPiece_map_of_le hE q hzρ, hzdef]
      push_cast
      rw [mul_inv_cancel_left₀ hci0]
    have h2 : ψ w = z := by rw [← hψ z hz, h1]
    rw [h2, closedPiece_map_of_le hE s hzρ, closedPiece_map_of_le hE' y ((le_max_left _ _).trans h),
      hzdef]
    simp only [y, Sum.elim_inr]
    push_cast
    field_simp
    ring
  refine ⟨y, {w | 0 ≤ w.im ∧ ‖w‖ ≤ R ∧ ∀ i, r i ≤ ‖w - E'.point i‖},
    Metric.isCompact_of_isClosed_isBounded ?_ ?_, fun w hw => ⟨hw.1, ?_⟩, fun w hw h => ?_⟩
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)))
  · exact (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw =>
      mem_closedBall_zero_iff.2 hw.2.1
  · refine notMem_marks hw.1 fun i hi => ?_
    have h1 := hw.2.2 i
    rw [hi, sub_self, norm_zero] at h1
    exact (hr i).not_ge h1
  · by_cases h1 : R ≤ ‖w‖
    · exact hfar hw h1
    · by_contra h2
      exact h ⟨hw, (not_le.1 h1).le, fun i => (not_le.1 fun h3 => h2 (hnear i hw h3)).le⟩

end KnotContact.Gluing.MarkedDisc

end
