/-
The inequality of Sobolev on framed four-manifolds with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Shift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Time
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Jets

/-!
# The inequality of Sobolev on manifolds with torus ends

The translations in time on the ends show that the whole manifold is a piece on which the inequality
of Sobolev holds.  So twisted forms of class `L²_1` lie in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_isSobolevPiece_univ`: the inequality of Sobolev.
* `FurtherProofs.PropertyP.IsExhaustion.isEmbedded`: twisted forms in `L⁴`.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {τ : M → ℝ}

/-- **The inequality of Sobolev on a manifold with torus ends.** -/
theorem IsEndSystem.exists_isSobolevPiece_univ {κ : Type*} {Φ : κ → TorusEnd e G}
    (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, IsSobolevPiece I e univ C := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun w _ _ _ => by simp⟩
  have hE : finrank ℝ E = 4 := by
    have h1 := finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))
    rwa [Fintype.card_fin] at h1
  obtain ⟨σ, hσ, hs, hΦ⟩ := h.exists_translation he (-1)
  refine (h.isExhaustion he).exists_isSobolevPiece_univ hE he hσ fun x hx =>
    ⟨(hs x).2 ⟨by linarith, by linarith⟩, ?_⟩
  obtain ⟨k, v, hv⟩ := h.exists_eq x (by linarith)
  have h1 : σ x = (Φ k).toFun (τ x + -1, v) := by
    rw [← hΦ k _ v (by linarith) (by linarith), hv]
  rw [h1, h.height k _ v (by linarith)]
  rfl

/-- **Twisted forms of class `L²_1` lie in `L⁴`** if the inequality of Sobolev holds. -/
theorem IsExhaustion.isEmbedded (hτ : IsExhaustion e τ) (he : IsLocalFrameOn I E ∞ e univ)
    {C : ℝ≥0} (h : IsSobolevPiece I e univ C) (q : G → ℍ[ℝ]) :
    IsEmbedded he q (C * 25 + 1) := fun J => by
  have h1 := hτ.eLpNorm_four_le h J.1
  norm_num at h1
  exact h1

end FurtherProofs.PropertyP
