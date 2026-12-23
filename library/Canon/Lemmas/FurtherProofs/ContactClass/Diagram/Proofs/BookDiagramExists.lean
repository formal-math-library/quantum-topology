/-
Every open book with an arc basis has a diagram of its own.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.GraphDiagram

/-!
# Diagrams of open books exist

The climbing arcs with their half turns and, at almost every height, the level arcs with theirs are
the circles of a diagram of an open book.

## Main results

* `FurtherProofs.ContactClass.ae_exists_isBookDiagram`: the diagrams of an open book.
* `FurtherProofs.ContactClass.exists_isBookDiagram`: a diagram of an open book.
-/

open Set Function FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- **The diagrams of an open book.**  An open book with a page turn and a basis of arcs with
strips has at almost every height an analytic diagram for the opposite orientation, with a given
basepoint on the page off the middle halves of the strips. -/
theorem ae_exists_isBookDiagram (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {d g : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem ρ T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hd : d + 1 = 2 * g + n)
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0) {w : M}
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∃ (D : AnalyticDiagram (-o)) (e : Fin (D.genus + 1 - 1) ≃ Fin d),
      D.genus = d ∧ D.inclusion D.basepoint = w ∧
      IsBookDiagram ρ T δ (H π) c (F ∘ e) D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (D.inclusion D.basepoint) := by
  have hf : ∀ x ∈ Icc (-1 : ℝ) 1, |-x / 2| < 1 := fun x hx => by
    rw [abs_div, abs_neg, abs_two]
    linarith [abs_le.2 hx]
  filter_upwards [ae_exists_graphDiagram o hn hsm hρ hadd hH hT hF hQ hd hg hw
    (fun _ => contDiff_neg.div_const 2) (fun _ => hf) fun _ => 0] with c h hc
  simp only [zero_add] at h
  obtain ⟨hball, D, e, hD, hDw, h₁, h₂, hlow, hup⟩ := h fun _ => hc.trans (by norm_num)
  refine ⟨D, e, hD, hDw, ⟨hF.pos, hF.le_quarter, fun _ => hF.continuousOn _, fun _ => hF.injOn _,
    fun _ _ h => hF.disjoint (e.injective.ne h), fun _ => hF.mem_page _, fun _ => hF.contMDiffOn _,
    fun _ => hF.mfderiv_injective _, fun _ => hF.exists_end_one _, fun _ => hF.exists_end_zero _⟩,
    ?_, hc, h₁, h₂, hlow, hup, ?_⟩
  · rwa [iUnion_congr fun i => congrArg (levelArc (F i)) (zero_add c),
      ← e.surjective.iUnion_comp] at hball
  · rw [hDw]
    simp only [comp_apply]
    rwa [e.surjective.iUnion_comp fun i => F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))]

/-- **A diagram of an open book.**  An open book with a page turn and a basis of arcs with
strips has an analytic diagram for the opposite orientation, with a given basepoint on the page off
the middle halves of the strips. -/
theorem exists_isBookDiagram (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {d g : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem ρ T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hd : d + 1 = 2 * g + n)
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0) {w : M}
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∃ (c : ℝ) (D : AnalyticDiagram (-o)) (F' : Fin (D.genus + 1 - 1) → ℝ × ℝ → M),
      D.genus = d ∧ D.inclusion D.basepoint = w ∧
      IsBookDiagram ρ T δ (H π) c F' D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) := by
  obtain ⟨c, hc, h⟩ := (MeasureTheory.Measure.dense_of_ae
    (ae_exists_isBookDiagram o hn hsm hρ hadd hH hT hF hQ hd hg hw)).inter_open_nonempty
      {c | |c| < 1 / 4} (isOpen_lt continuous_abs continuous_const) ⟨0, by simp⟩
  obtain ⟨D, e, hD, hw, h⟩ := h hc
  exact ⟨c, D, F ∘ e, hD, hw, h⟩

end FurtherProofs.ContactClass
