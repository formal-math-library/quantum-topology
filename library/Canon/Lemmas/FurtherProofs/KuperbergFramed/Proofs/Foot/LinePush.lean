/-
A line of the plane which is pushed over a disc.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FieldFlow

/-!
# Pushing a line over a disc

## Main results

* `FurtherProofs.KuperbergFramed.exists_linePush`: an isotopy of the plane along the horizontal
  lines pushes a vertical line over a disc.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- **The line is pushed over the disc** by an isotopy of the plane, along the horizontal lines. -/
theorem exists_linePush {V : Set ℂ} (hV : IsOpen V) (hVs : ∀ z : ℂ, slideProfile z.im ≤ z.re →
      z.re ≤ 2 → |z.im| ≤ 3 → z ∈ V) :
    ∃ (A : ℝ × ℂ → ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ V ∧ ContDiff ℝ ∞ A ∧
      (∀ t, ∀ z ∉ K, A (t, z) = z) ∧ (∀ z, A (0, z) = z) ∧
      (∀ s t z, A (s, A (t, z)) = A (s + t, z)) ∧
      (∀ y : ℝ, A (1, ⟨2, y⟩) = ⟨slideProfile y, y⟩) ∧ ∀ t z, (A (t, z)).im = z.im := by
  let C : Set ℂ := {z | slideProfile z.im ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 3}
  have hC : IsCompact C := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset (s := Icc (-2) 2 ×ℂ Icc (-3) 3)
      ?_ fun z hz => ⟨⟨(slideProfile_mem _).1.trans hz.1, hz.2.1⟩, abs_le.1 hz.2.2⟩
    exact (isClosed_le (contDiff_slideProfile.continuous.comp Complex.continuous_im)
      Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  obtain ⟨ψ, hψ, hψc, hψV, hψ1, -⟩ := MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet hC hV
    fun z hz => hVs z hz.1 hz.2.1 hz.2.2
  let X (z : ℂ) : ℂ := (ψ z * (slideProfile z.im - 2) : ℝ)
  have hX : ContDiff ℝ ∞ X := Complex.ofRealCLM.contDiff.comp (hψ.mul
    ((contDiff_slideProfile.comp Complex.imCLM.contDiff).sub contDiff_const))
  have hXψ : tsupport X ⊆ tsupport ψ := closure_mono fun z (hz : X z ≠ 0) (h : ψ z = 0) =>
    hz (by simp only [X, h, zero_mul, Complex.ofReal_zero])
  obtain ⟨g, hg, hg0, hadd, hd, hfix, hcurve⟩ := SmallFacts.exists_fieldFlow hX
    (hψc.of_isClosed_subset (isClosed_tsupport _) hXψ)
  refine ⟨fun q => g q.1 q.2, tsupport ψ, hψc, hψV, hg, fun t z hz => hfix t z fun h => hz (hXψ h),
    hg0, fun s t z => (hadd s t z).symm, fun y => ?_, fun t z => ?_⟩
  · let a : ℝ := slideProfile y - 2
    let c (s : ℝ) : ℂ := ⟨2, y⟩ + s • (a : ℂ)
    have hre (s : ℝ) : (c s).re = 2 + s * a := by simp [c]
    have him (s : ℝ) : (c s).im = y := by simp [c]
    have h := hcurve c 1 zero_le_one fun s hs =>
      (((hasDerivAt_id s).smul_const (a : ℂ)).const_add (⟨2, y⟩ : ℂ)).congr_deriv ?_
    · rw [show c 0 = ⟨2, y⟩ by simp [c]] at h
      exact h.trans (Complex.ext (by simp [hre, a]) (him 1))
    · rw [one_smul]
      refine congrArg Complex.ofReal ?_
      rw [him]
      rcases le_total |y| 3 with h | h
      · have ha := slideProfile_mem y
        have h1 : c s ∈ C := by
          refine ⟨?_, ?_, (him s).symm ▸ h⟩
          · rw [him, hre]
            nlinarith [hs.1, hs.2, ha.2]
          · rw [hre]
            nlinarith [hs.1, ha.2]
        rw [hψ1.self_of_nhdsSet _ h1, one_mul]
      · rw [show a = 0 from sub_eq_zero.2 (slideProfile_of_ge h), slideProfile_of_ge h, sub_self,
          mul_zero]
  · have h (s : ℝ) : HasDerivAt (fun s => (g s z).im) 0 s :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hd z s)).congr_deriv (by simp [X])
    exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv)
      t 0).trans (congrArg Complex.im (hg0 z))

end FurtherProofs.KuperbergFramed
