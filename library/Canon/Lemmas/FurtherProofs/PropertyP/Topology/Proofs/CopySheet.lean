/-
Sheets of pieces give sheets in the sides that hold copies of them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CopyRates
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Rim
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideSheet

/-!
# Sheets of copies

A map to the circle next to a side that agrees on the copies of pieces with sheets of these pieces
is a sheet in the side.

## Main results

* `FurtherProofs.PropertyP.HasSheetCopies.isSideSheet`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E ψ : N → ℂ} {A : Set (Σ P : PlacedPiece, P.space → ℂ)}

/-- **Sheets of copies.** -/
theorem HasSheetCopies.isSideSheet (hc : HasSheetCopies A h E ψ)
    (hA : ∀ p ∈ A, p.1.piece.IsSheet p.2) (H : TurnsOutside h E)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hn : ∀ y, 0 ≤ h y → ∀ᶠ z in 𝓝 y, ‖ψ z‖ = 1) :
    IsSideSheet h E ψ := by
  have hmd : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      {g : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    fun hg x => (hg x).mdifferentiableAt (by simp)
  have him : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      {g : M → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (g x).im :=
    fun hg => Complex.imCLM.contDiff.contMDiff.comp hg
  have hh := H.isCompactSide
  have key : ∀ y, 0 ≤ h y → ψ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) y ≠ 0 ∧
      (h y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, (ψ y).im)) y) ∧
        (E y = -1 → Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, (E y).im, (ψ y).im)) y))) := by
    intro y hy hy1
    obtain ⟨⟨P, φ⟩, hφ, W, j, a, Hj, ⟨p, rfl⟩⟩ := hc y hy
    have hφ := hA _ hφ
    have hp := (Hj.nonneg_iff p).1 hy
    have ha : ∀ b : ℝ, a * (a * b) = b := fun b => by
      rw [← mul_assoc, ← sq, Hj.sq_eq_one, one_mul]
    have hp1 : φ p = 1 := by
      have h1 := Hj.re_eq p hp
      have h2 := Hj.im_eq p hp
      rw [hy1] at h1 h2
      have h3 := ha (φ p).im
      rw [← h2, Complex.one_im, mul_zero] at h3
      exact Complex.ext h1.symm h3.symm
    obtain ⟨T, h1, h2, h3⟩ := Hj.exists_rates H hp
    have h1 : ∀ w, rateAlong (fun _ => T w) (fun y => (ψ y).im) (j p) =
        a * rateAlong (fun _ => w) (fun x => (φ x).im) p := fun w =>
      (h1 (him hψ) (contMDiff_const.mul (him hφ.contMDiff)) Hj.im_eq w).trans
        (DFunLike.congr_fun (const_smul_mfderiv (hmd (him hφ.contMDiff) _) a) w)
    refine ⟨fun h0 => hφ.regular p hp hp1 (ContinuousLinearMap.ext fun w => ?_), fun h0 => ?_⟩
    · have h4 := h1 w
      rw [show rateAlong (fun _ => T w) (fun y => (ψ y).im) (j p) = 0 from
        DFunLike.congr_fun h0 (T w)] at h4
      exact (ha _).symm.trans ((congrArg (a * ·) h4.symm).trans (mul_zero a))
    have hp0 := Hj.mem_edge hh h0
    obtain ⟨q, hq, h2⟩ := h2 h0
    refine ⟨(surjective_mfderiv_pair_iff (hmd hh.contMDiff _) (hmd (him hψ) _)).2 fun b c => ?_,
      fun hE => (surjective_mfderiv_three_iff (hmd hh.contMDiff _) (hmd (him H.contMDiff) _)
        (hmd (him hψ) _)).2 fun b c d => ?_⟩
    · obtain ⟨w, hwb, hwc⟩ := (surjective_mfderiv_pair_iff (hmd P.piece.isCompactSide.contMDiff _)
        (hmd (him hφ.contMDiff) _)).1 (hφ.transverse p hp0 hp1) (b / q) (a * c)
      refine ⟨T w, (h2 w).trans ?_, (h1 w).trans ?_⟩
      · rw [show rateAlong (fun _ => w) P.piece.height p = b / q from hwb, mul_div_cancel₀ _ hq.ne']
      · rw [show rateAlong (fun _ => w) (fun x => (φ x).im) p = a * c from hwc, ha]
    · obtain ⟨r, hr, h3⟩ := h3 h0 hE
      have h5 := (surjective_mfderiv_three_iff (hmd P.piece.isCompactSide.contMDiff _)
        (hmd P.piece.contMDiff_sign _) (hmd (him hφ.contMDiff) _)).1
        (hφ.transverse_sutures p hp0 ((Hj.sign_iff p hp0).2.2 (by simp [hE])) hp1)
      have hadd : ∀ (g : N → ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
          rateAlong (fun _ => v + w) g (j p) =
            rateAlong (fun _ => v) g (j p) + rateAlong (fun _ => w) g (j p) := fun g v w => by
        simpa using rateAlong_add_smul_const g (j p) 1 1 v w
      obtain ⟨w₀, h50, -, h52⟩ := h5 (b / q) 0 0
      obtain ⟨w₁, h60, h61, h62⟩ :=
        h5 0 ((c - rateAlong (fun _ => T w₀) (fun y => (E y).im) (j p)) / r) (a * d)
      refine ⟨T w₀ + T w₁, ?_, ?_, ?_⟩
      · rw [hadd, h2, h2, h50, h60]
        field_simp
        ring
      · rw [hadd, h3 w₁ h60, h61]
        field_simp
        ring
      · rw [hadd, h1, h1, h52, h62, ha, mul_zero, zero_add]
  exact ⟨hψ, hn, fun y hy hy1 => (key y hy hy1).1, fun y hy hy1 => ((key y hy.ge hy1).2 hy).1,
    fun y hy hE hy1 => ((key y hy.ge hy1).2 hy).2 hE⟩

end FurtherProofs.PropertyP

end
