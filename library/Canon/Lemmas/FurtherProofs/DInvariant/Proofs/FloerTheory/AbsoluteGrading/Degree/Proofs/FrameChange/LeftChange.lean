import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.RightChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.Stabiliser

/-!
# Both systems moved by a symmetry

A symmetry `h` carries a generator of the standard system and the one moved by `s` to one of the
standard system and the one moved by `h` after `s`.  Between the inverses this is a change of
parameter of the moved system, so by the value for inverses the value is the same.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsCentredAt.symm`: the centre
  for an inverse.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.symmetry_trans`: **the
  value.** -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {p : Fin n → M.Surface}

/-- **The centre for an inverse.** -/
theorem IsCentredAt.symm (hs : M.IsGeneral s) (hc : M.IsCentredAt s (SymmetricProductSpace.mk p)) :
    M.IsCentredAt s.symm (SymmetricProductSpace.mk (s.symm ∘ p)) := by
  intro θ' θ hθ' hθ
  have hp : (s : M.Surface → M.Surface) ∘ s.symm ∘ p = p := funext fun _ => s.apply_symm_apply _
  have hx := mk_symm_left (s := s.symm) (θ' := θ) hθ
  have hx' := mk_symm_right (s := s.symm) (θ := θ') hθ'
  rw [show s.symm.symm = s from Diffeomorph.ext fun _ => rfl, hp] at hx hx'
  obtain ⟨I, hI⟩ := exists_isPairData hs hx hx' (fun _ => true) fun _ => true
  rw [positionClass_symm hI hx hx']
  exact isCentred_symm hs.mem (hc θ θ' hx hx')

/-- **The value is the same** for both systems moved by a symmetry, and the classes still reach the
centre. -/
theorem HasValue.symmetry_trans
    (hA : IsTetherAction (Symmetry.readingHom M) Symmetry.tetherVector Symmetry.symmetryNumber)
    (hs : M.IsGeneral s) (h : Symmetry M) (hh : M.IsGeneral (s.trans h.map)) {q : ℚ}
    (hv : M.HasValue s (SymmetricProductSpace.mk p) q)
    (hc : M.IsCentredAt s (SymmetricProductSpace.mk p)) :
    M.HasValue (s.trans h.map) (SymmetricProductSpace.mk (h.map ∘ p)) q ∧
      M.IsCentredAt (s.trans h.map) (SymmetricProductSpace.mk (h.map ∘ p)) := by
  obtain ⟨k, hk⟩ := exists_symmetry (symm_mem_fixedGroup h.mem) fun j => by
    obtain ⟨i, rfl⟩ := h.perm.surjective j
    exact ⟨i, by rw [← Symmetry.image_range_circle h i, ← image_comp]; simp⟩
  have hkt : k.map.trans s.symm = (s.trans h.map).symm := by
    rw [hk]
    exact Diffeomorph.ext fun _ => rfl
  have hgen : M.IsGeneral (k.map.trans s.symm) := hkt ▸ hh.symm
  have hv₁ := (hv.symm hs hc).trans_symmetry (k := k) hA hs.symm hgen (hc.symm hs)
  have hc₁ := (hc.symm hs).trans_symmetry (k := k) hs.symm hgen
  rw [hkt] at hv₁ hc₁
  have hp : (⇑(s.trans h.map).symm.symm) ∘ (⇑s.symm ∘ p) = h.map ∘ p :=
    funext fun i => congrArg h.map (s.apply_symm_apply (p i))
  have hv₂ := hv₁.symm hh.symm hc₁
  have hc₂ := hc₁.symm hh.symm
  have hss : (s.trans h.map).symm.symm = s.trans h.map := Diffeomorph.ext fun _ => rfl
  rw [hp, hss, neg_neg] at hv₂
  rw [hp, hss] at hc₂
  exact ⟨hv₂, hc₂⟩

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
