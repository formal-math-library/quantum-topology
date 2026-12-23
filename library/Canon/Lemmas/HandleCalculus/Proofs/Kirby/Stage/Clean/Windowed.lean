/-
Tubes on the left brought to normal form at the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Shape
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Straighten

/-!
# Normal form at the left walls

Tubes on the left are isotopic there, after conjugating some normal coordinates, to tubes in
normal form: put in general position to the rows, straightened at the crossings, moved along the
walls and bent into the charts of the ovals.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_windowed`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {T : Fin d → ℝ × ℂ → Y.carrier}

/-- **Normal form.**  Tubes on the left, some normal coordinates conjugated, are joined by tubes on
the left to tubes in normal form at the left walls. -/
theorem IsColumnLevel.exists_windowed (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hT : Cerf.IsTubes T) (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) :
    ∃ (c : Fin d → ℂ → ℂ) (n : ℕ) (W : WindowData k d n) (ε θ : ℝ)
      (H : ℝ → Fin d → ℝ × ℂ → Y.carrier),
      (∀ i, c i = id ∨ c i = starRingEnd ℂ) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, Cerf.IsTubes (H u)) ∧ (∀ u i p, H u i p ∈ leftRegion j (1 / 32)) ∧
      (H 0 = fun i p => T i (p.1, c i p.2)) ∧ IsWindowed k A j ψ ε θ W (H 1) := by
  obtain ⟨cj, n, D, η, T₁, hcj, hiso, hT₁, hleft₁, hD, hdet⟩ := h.exists_crossings hT hleft
  obtain ⟨η₂, -, e, κ, K₂, he, hκ, hK₂, hg₂⟩ := hD.exists_normal h hdet
  obtain ⟨η₃, -, θ, hθ, phase, K₃, hinj, hphase, hK₃, hmargin, hg₃⟩ :=
    hK₂.exists_positioned (e := e) (κ := κ) (p := fun c => D.point c 0) h hκ he fun c => rfl
  obtain ⟨ρ, ⟨⟨⟨W, ε, θ', T₀, hW, hiso₄⟩, hg⟩, hg'⟩, hρ⟩ :=
    ((((hK₃.exists_shaped (e := e) (κ := κ) (phase := phase) h hκ he (fun c => rfl) hθ hinj hphase
      hmargin).and hg₂).and hg₃).and self_mem_nhdsWithin).exists
  have hall : IsLeftIsotopic k (pairCentre k) j (fun i p => T i (p.1, cj i p.2)) T₀ :=
    (((hiso.trans (h.isLeftIsotopic_shrink hT₁ hleft₁ hρ)).trans hg).trans hg').trans hiso₄
  obtain ⟨H, hs, ht, hl, h0, h1⟩ := h.exists_leftFamily hall
  exact ⟨cj, n, W, ε, θ', H, hcj, hs, ht, hl, h0, h1 ▸ hW⟩

end HandleCalculus.Calculus

end
