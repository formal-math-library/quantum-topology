/-
The differentials of an isotopy of the page.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TrivialBook

/-!
# The differentials of an isotopy of the page

An isotopy of the page moves points only in a compact part of the page, away from the holes, and it
preserves the orientation.

## Main results

* `FurtherProofs.KuperbergHennings.PageIsotopy.toFun_one_of_notMem`: where the monodromy is the
  identity.
* `FurtherProofs.KuperbergHennings.PageIsotopy.fderiv_of_notMem`: where the differentials are the
  identity.
-/

open scoped ContDiff Topology
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FurtherProofs.KuperbergHennings

theorem isCompact_movedPart (n : ℕ) : IsCompact (movedPart n) := by
  have h1 : IsCompact (Icc (-1 : ℝ) (n - 1 / 2) ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have h2 : IsClosed {p : ℂ | ∀ k : Fin n, 1 / 15 ≤ ‖p - k.val‖} := by
    rw [show {p : ℂ | ∀ k : Fin n, 1 / 15 ≤ ‖p - k.val‖} =
      ⋂ k : Fin n, {p : ℂ | 1 / 15 ≤ ‖p - k.val‖} from Set.ext fun p => by simp]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  exact h1.of_isClosed_subset ((isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le Complex.continuous_im.abs continuous_const).inter h2)))
    fun p hp => ⟨⟨hp.1, hp.2.1⟩, abs_le.1 hp.2.2.1⟩

/-- A point outside the moved part is outside the box or near a slot. -/
theorem notMem_movedPart {n : ℕ} {p : ℂ} (hp : p ∉ movedPart n) :
    p ∉ closure (box n) ∨ ∃ k : Fin n, ‖p - k.val‖ < 1 / 15 := by
  by_contra hc
  push Not at hc
  have h1 : closure (box n) ⊆ {p | -1 ≤ p.re ∧ p.re ≤ n - 1 / 2 ∧ |p.im| ≤ 1} := by
    refine closure_minimal (fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  exact hp ⟨(h1 hc.1).1, (h1 hc.1).2.1, (h1 hc.1).2.2, hc.2⟩

namespace PageIsotopy

variable {n : ℕ} (Ψ : PageIsotopy n)

/-- The monodromy moves no other points. -/
theorem toFun_one_of_notMem {p : ℂ} (hp : p ∉ movedPart n) : Ψ.toFun 1 p = p := by
  rcases notMem_movedPart hp with h | ⟨k, hk⟩
  · exact Ψ.toFun_of_notMem_box 1 p fun hb => h (subset_closure hb)
  · have h := Ψ.toFun_slot_add k 1 (p - k.val) hk.le
    rwa [add_sub_cancel, Ψ.slot_one, add_sub_cancel] at h

/-- The isotopy is everywhere else locally a translation. -/
theorem fderiv_of_notMem (t : ℝ) {p : ℂ} (hp : p ∉ movedPart n) :
    fderiv ℝ (Ψ.toFun t) p = .id ℝ ℂ := by
  rcases notMem_movedPart hp with h | ⟨k, hk⟩
  · have h1 : Ψ.toFun t =ᶠ[𝓝 p] id := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with q hq
      exact Ψ.toFun_of_notMem_box t q fun hb => hq (subset_closure hb)
    rw [h1.fderiv_eq, fderiv_id]
  · have h1 : Ψ.toFun t =ᶠ[𝓝 p] fun q => q + (Ψ.slot k t - k.val) := by
      have hc : ContinuousAt (fun q : ℂ => ‖q - k.val‖) p := by fun_prop
      filter_upwards [hc.eventually_lt_const hk] with q hq
      have h := Ψ.toFun_slot_add k t (q - k.val) hq.le
      rw [add_sub_cancel] at h
      rw [h]
      ring
    rw [h1.fderiv_eq, fderiv_add_const, fderiv_fun_id]

theorem contDiff_toFun_apply (t : ℝ) : ContDiff ℝ ∞ (Ψ.toFun t) :=
  Ψ.contDiff_toFun.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_inv_apply (t : ℝ) : ContDiff ℝ ∞ (Ψ.inv t) :=
  Ψ.contDiff_inv.comp (contDiff_const.prodMk contDiff_id)

/-- The isotopy preserves the orientation. -/
theorem det_fderiv_pos (t : ℝ) (p : ℂ) : 0 < (fderiv ℝ (Ψ.toFun t) p).det := by
  refine det_pos_of_inverse Ψ.contDiff_toFun Ψ.contDiff_inv_apply Ψ.inv_toFun (u₀ := 0)
    (fun q => ?_) t p
  rw [show Ψ.toFun 0 = id from funext Ψ.toFun_zero, fderiv_id]
  simp [ContinuousLinearMap.det]

/-- The differentials of the isotopy and of the inverse maps are inverse to each other. -/
theorem fderiv_inv_comp (t : ℝ) (p : ℂ) :
    (fderiv ℝ (Ψ.inv t) (Ψ.toFun t p)).comp (fderiv ℝ (Ψ.toFun t) p) = .id ℝ ℂ := by
  rw [← fderiv_comp p ((Ψ.contDiff_inv_apply t).differentiable (by simp) _)
    ((Ψ.contDiff_toFun_apply t).differentiable (by simp) _),
    show Ψ.inv t ∘ Ψ.toFun t = id from funext (Ψ.inv_toFun t), fderiv_id]

theorem fderiv_comp_inv (t : ℝ) (p : ℂ) :
    (fderiv ℝ (Ψ.toFun t) p).comp (fderiv ℝ (Ψ.inv t) (Ψ.toFun t p)) = .id ℝ ℂ := by
  have h := fderiv_comp (Ψ.toFun t p) ((Ψ.contDiff_toFun_apply t).differentiable (by simp) _)
    ((Ψ.contDiff_inv_apply t).differentiable (by simp) (Ψ.toFun t p))
  rw [show Ψ.toFun t ∘ Ψ.inv t = id from funext (Ψ.toFun_inv t), fderiv_id, Ψ.inv_toFun] at h
  exact h.symm

/-- The inverse of the monodromy preserves the orientation. -/
theorem det_fderiv_inv_pos (t : ℝ) (p : ℂ) : 0 < (fderiv ℝ (Ψ.inv t) p).det := by
  have h := congrArg ContinuousLinearMap.det (Ψ.fderiv_inv_comp t (Ψ.inv t p))
  rw [Ψ.toFun_inv] at h
  have h1 : (fderiv ℝ (Ψ.inv t) p).det * (fderiv ℝ (Ψ.toFun t) (Ψ.inv t p)).det = 1 := by
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h
  exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).2 (Ψ.det_fderiv_pos t _)

end PageIsotopy

end FurtherProofs.KuperbergHennings
