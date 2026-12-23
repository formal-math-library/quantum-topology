/-
Tubes on the left are cleared of the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Slides
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Windowed

/-!
# Clearing the left walls

Tubes on the left of the column level are moved there to normal form and then, beside the ovals of
the rows, slid off the left walls.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_cleared`.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- **Tubes on the left are cleared of the left walls** by an isotopy there and, with the ovals
beside them, by isotopies and slides. -/
theorem IsColumnLevel.exists_cleared (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    {T : Fin d → ℝ × ℂ → Y.carrier} (hT : Cerf.IsTubes T)
    (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) :
    ∃ (b : Fin k → ℝ × ℂ → Y.carrier) (c : Fin d → ℂ → ℂ)
      (H : ℝ → Fin d → ℝ × ℂ → Y.carrier) (T' : Fin d → ℝ × ℂ → Y.carrier),
      (∀ i, c i = id ∨ c i = starRingEnd ℂ) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, Cerf.IsTubes (H u)) ∧ (∀ u i p, H u i p ∈ leftRegion j (1 / 32)) ∧
      (H 0 = fun i p => T i (p.1, c i p.2)) ∧
      IsOvalSystem k A ψ b ∧ Cerf.IsTubes (Fin.append (H 1) b) ∧
      Cerf.IsTubes (Fin.append T' b) ∧
      AreStepRelated (tubeNode k (pairCentre k) j (Fin.append (H 1) b))
        (tubeNode k (pairCentre k) j (Fin.append T' b)) ∧
      ∀ i s l, T' i (s, 0) ∉ leftWall k j l ∧
        T' i (s, 0) ∈ ψ '' (roundFramedLink h.circles).toLink.sphereImageᶜ := by
  obtain ⟨c, n, W, ε, θ, H, hc, hHs, hHt, hHl, hH0, hW⟩ := h.exists_windowed hT hleft
  obtain ⟨hb, hTb, T', hT'b, hstep, hT'⟩ := hW.exists_cleared h
  exact ⟨_, c, H, T', hc, hHs, hHt, hHl, hH0, hb, hTb, hT'b, hstep,
    fun i s l => ⟨(hT' i s).1 l, (hT' i s).2⟩⟩

end HandleCalculus.Calculus

end
