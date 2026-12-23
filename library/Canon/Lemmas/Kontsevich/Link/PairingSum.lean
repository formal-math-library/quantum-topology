/-
The sum over the pairings of a link at regular levels as a sum over the words of a link picture.
-/
import Canon.Lemmas.Kontsevich.Link.EdgeDiagram
import Canon.Lemmas.Kontsevich.Link.EdgeForms
import Canon.Lemmas.Kontsevich.Integrand

/-!
# The pairings of a link and the words of a link picture

At a sequence of decreasing regular levels, a pairing of a Morse link chooses a horizontal chord
at each level.  If a link picture presents the link, each such chord joins the points of two
edges of the picture, so the pairings are the words of pairs of edges that live at these levels.
The sum over the pairings with a given chord diagram, which is the integrand of the coefficient
of that diagram in the Kontsevich integral, is therefore the sum over the words with that
diagram of the signed integrands of the picture.

## Main results

* `LinkPicture.PresentsBy.integrand_eq_sum`: the sum over the pairings is the sum over the
  words.
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- At decreasing regular levels, the sum over the pairings with a given diagram is the sum over
the words with that diagram of the signed integrands of the picture. -/
theorem integrand_eq_sum (hP : M.PresentsBy L P φ s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) (hreg : ∀ j, integral.IsRegularLevel L (τ j)) (D : OnCircles k) :
    integral.integrand L m D τ =
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D then
          wordSign M.up w * M.wordIntegrand w τ
        else 0 := by
  classical
  set W : Finset (Fin m → Fin M.c × Fin M.c) := Finset.univ.filter fun w =>
    (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D ∧
      ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) with hW
  set Φ : (Fin m → Fin M.c × Fin M.c) → Fin m → (Fin k × ℝ) × (Fin k × ℝ) :=
    fun w j => edgeChord L P φ s (w j) (τ j) with hΦ
  have himg : {Q : Fin m → (Fin k × ℝ) × (Fin k × ℝ) |
      (∀ j, integral.IsChord L (τ j) (Q j)) ∧
        ofEndpoints (fun j b => bif b then (Q j).2 else (Q j).1) = D} = Φ '' (W : Set _) := by
    ext Q
    constructor
    · rintro ⟨hc, hD⟩
      choose e f hef he hf hq using fun j => exists_edgeChord_of_isChord hP (hreg j) (hc j)
      have hQΦ : Q = Φ fun j => (e j, f j) := funext hq
      refine ⟨fun j => (e j, f j), ?_, hQΦ.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hef, ?_, fun j => ⟨he j, hf j⟩⟩
      rw [← hD, hQΦ]
      exact (ofEndpoints_edgeChord hP hτ _ hef fun j => ⟨he j, hf j⟩).symm
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, hlt, hD, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      refine ⟨fun j => isChord_edgeChord hP (hlt j).ne (ha j).1 (ha j).2, ?_⟩
      rw [← hD]
      exact ofEndpoints_edgeChord hP hτ w hlt ha
  have hinj : Set.InjOn Φ (W : Set _) := by
    intro w hw w' hw' h
    obtain ⟨-, hlt, -, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨-, hlt', -, ha'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    funext j
    have := edgeChord_injective hP (hlt j) (hlt' j) (ha j).1 (ha j).2 (ha' j).1 (ha' j).2
      (congrFun h j)
    exact Prod.ext this.1 this.2
  have hint : integral.integrand L m D τ =
      ∑ᶠ Q ∈ {Q : Fin m → (Fin k × ℝ) × (Fin k × ℝ) |
          (∀ j, integral.IsChord L (τ j) (Q j)) ∧
            ofEndpoints (fun j b => bif b then (Q j).2 else (Q j).1) = D},
        ∏ j, (integral.sign L (Q j).1 * integral.sign L (Q j).2 * integral.chordForm L (Q j)) :=
    rfl
  rw [hint, himg, finsum_mem_image hinj, finsum_mem_coe_finset,
    Finset.sum_congr rfl fun w hw => prod_sign_mul_sign_mul_chordForm_edgeChord hP w
      (Finset.mem_filter.1 hw).2.2.2,
    hW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D
  · by_cases h2 : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1]
    · obtain ⟨j, hj⟩ := not_forall.1 h2
      rw [if_neg fun h => h2 h.2.2, if_pos h1, Picture.wordIntegrand,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · rw [if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg h1]

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
