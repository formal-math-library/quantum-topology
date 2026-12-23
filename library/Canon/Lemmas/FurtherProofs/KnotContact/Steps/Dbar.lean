/-
The scalar Cauchy-Riemann equation on the strip with real edges.
-/
import Canon.Lemmas.KnotContact.LongAxisRegular

/-!
# The scalar equation on the strip

For a right-hand side that decays exponentially at both ends of the strip `0 ≤ im w ≤ π` the
equation `G_x + i G_y = f` has a solution that is real on the edges and tends to real constants at
the ends.

## Main results

* `KnotContact.exists_dbar_eq`: this statement.
-/

open Set Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace KnotContact

/-- **The equation on the strip with real edges.** -/
theorem exists_dbar_eq {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f endStrip) (h1 : IsExpDecaying 1 f)
    (h2 : IsExpDecaying (-1) f) :
    ∃ G : ℂ → ℂ, ContDiffOn ℝ ∞ G endStrip ∧
      (∀ w ∈ endStrip, fderivWithin ℝ G endStrip w 1 +
        Complex.I * fderivWithin ℝ G endStrip w Complex.I = f w) ∧
      (∀ x : ℝ, (G x).im = 0 ∧ (G (x + Real.pi * Complex.I)).im = 0) ∧
      ∃ c c' : ℝ, IsExpDecaying 1 (fun w => G w - c) ∧ IsExpDecaying (-1) fun w => G w - c' := by
  have hexp : ∀ {w : ℂ}, w ∈ endStrip → conj (Complex.exp w) *
      (f (halfLog (Complex.exp w)) * (conj (Complex.exp w))⁻¹) = f w := fun hw => by
    rw [halfLog_exp hw.1 hw.2, mul_comm, inv_mul_cancel_right₀]
    simp
  have hlog : MapsTo halfLog (upperHalf \ {0}) endStrip := fun z hz => by
    have h : 0 ≤ (Complex.log z).im ∧ (Complex.log z).im ≤ Real.pi := by
      rw [Complex.log_im]
      exact ⟨Complex.arg_nonneg_iff.2 hz.1, Complex.arg_le_pi z⟩
    rw [← Complex.exp_log hz.2, halfLog_exp h.1 h.2]
    exact h
  obtain ⟨u, ρ, hu, -, hre, heq, h0, hρ⟩ := LongAxisCapping.exists_coordinate_solution le_rfl
    zero_lt_one one_ne_zero (φ := fun z => f (halfLog z) * (conj z)⁻¹)
    ((hf.comp (fun z hz => (LongAxisCapping.contDiffAt_halfLog hz.1 hz.2).contDiffWithinAt)
      hlog).mul fun z hz => ((Complex.conjCLE.contDiff.contDiffAt).inv
        (by simpa using hz.2)).contDiffWithinAt)
    ((isExpBelow_zero_iff.2 ⟨hf, h1⟩).congr fun w hw => hexp hw)
    ((h2.comp_endFlip hf).congr fun w hw => hexp (endFlip_mem hw))
  have hmem : MapsTo Complex.exp endStrip (upperHalf \ {0}) := fun w hw =>
    ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩
  have him : ∀ s : ℝ, s ≠ 0 → (u s).im = 0 := fun s hs => by
    obtain ⟨r, hr⟩ := hre s hs
    simp [hr]
  refine ⟨fun w => u (Complex.exp w), hu.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn hmem,
    fun w hw => ?_, fun x => ⟨?_, ?_⟩, ρ, 0, ?_, ?_⟩
  · have hz := hmem hw
    have hd : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf (Complex.exp w)) upperHalf
        (Complex.exp w) := (((hu _ hz).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
      (isOpen_compl_singleton.mem_nhds hz.2))).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [(hasFDerivWithinAt_comp_exp hd).fderivWithin (uniqueDiffOn_endStrip w hw), ← hexp hw,
      ← heq _ hz.1 hz.2, ← derivMap_self (fderivWithin ℝ u upperHalf (Complex.exp w))]
    have hc : conj (Complex.exp w) = (Complex.exp w).re - (Complex.exp w).im * Complex.I := by
      apply Complex.ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', derivMap_apply, hc,
      mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
      add_zero, Complex.one_re, Complex.one_im, Complex.real_smul]
    push_cast
    linear_combination (Complex.exp w).im *
      fderivWithin ℝ u upperHalf (Complex.exp w) Complex.I * Complex.I_sq
  · simpa using him (Real.exp x) (Real.exp_pos x).ne'
  · simpa [Complex.exp_add] using him (-Real.exp x) (neg_ne_zero.2 (Real.exp_pos x).ne')
  · simpa using (isExpBelow_zero_iff.1 hρ).2
  · simpa using isExpDecaying_neg_one_of_flip h0

end KnotContact

end
