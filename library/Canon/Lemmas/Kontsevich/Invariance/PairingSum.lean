/-
The sum over the pairings of a knot at regular levels as a sum over the words of a picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Canon.Lemmas.Kontsevich.Integrand

/-!
# The pairings of a knot and the words of a picture

At a sequence of decreasing regular levels, a pairing of a Morse knot chooses a horizontal chord
at each level.  If a picture presents the knot, each such chord joins the points of two edges of
the picture, so the pairings are the words of pairs of edges that live at these levels.  The sum
over the pairings with a given chord diagram, which is the integrand of the coefficient of that
diagram in the Kontsevich integral, is therefore the sum over the words with that diagram of the
signed integrands of the picture.

## Main results

* `Picture.PresentsBy.prod_sign_mul_sign_mul_chordForm_edgeChord`: the signed product of the
  chord forms of the pairing of a word is the sign of the word times its integrand.
* `Picture.PresentsBy.integrand_eq_sum`: the sum over the pairings is the sum over the words.
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The signed product of the chord forms of the pairing of a word, at heights at which all the
edges of the word live, is the sign of the word times the integrand of the word. -/
theorem prod_sign_mul_sign_mul_chordForm_edgeChord (hP : M.PresentsBy K s)
    {m : ℕ} {τ : Fin m → ℝ} (w : Fin m → Fin M.c × Fin M.c)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    ∏ j, (integral.sign K (edgeChord K s (w j) (τ j)).1 *
        integral.sign K (edgeChord K s (w j) (τ j)).2 *
          integral.chordForm K (edgeChord K s (w j) (τ j))) =
      wordSign M.up w * M.wordIntegrand w τ := by
  have h1 : ∀ j, integral.sign K (edgeChord K s (w j) (τ j)).1 *
      integral.sign K (edgeChord K s (w j) (τ j)).2 *
        integral.chordForm K (edgeChord K s (w j) (τ j)) =
      (((bif M.up (w j).1 then 1 else -1) * (bif M.up (w j).2 then 1 else -1) : ℤ) : ℂ) *
        M.form (w j) (τ j) := by
    intro j
    rw [sign_mul_sign_mul_chordForm_edgeChord hP (ha j).1 (ha j).2]
    cases M.up (w j).1 <;> cases M.up (w j).2 <;> simp
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, wordSign, wordIntegrand,
    Int.cast_prod, Finset.prod_congr rfl fun j _ => if_pos (ha j)]

/-- At decreasing regular levels, the sum over the pairings with a given diagram is the sum over
the words with that diagram of the signed integrands of the picture. -/
theorem integrand_eq_sum (hP : M.PresentsBy K s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) (hreg : ∀ j, integral.IsRegularLevel K (τ j)) (D : OnCircles 1) :
    integral.integrand K m D τ =
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up w = D then
          wordSign M.up w * M.wordIntegrand w τ
        else 0 := by
  classical
  set W : Finset (Fin m → Fin M.c × Fin M.c) := Finset.univ.filter fun w =>
    (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up w = D ∧
      ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) with hW
  set Φ : (Fin m → Fin M.c × Fin M.c) → Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
    fun w j => edgeChord K s (w j) (τ j) with hΦ
  have himg : {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
      (∀ j, integral.IsChord K (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = Φ '' (W : Set _) := by
    ext P
    constructor
    · rintro ⟨hc, hD⟩
      choose e f hef he hf hq using fun j => exists_edgeChord_of_isChord hP (hreg j) (hc j)
      have hPΦ : P = Φ fun j => (e j, f j) := funext hq
      refine ⟨fun j => (e j, f j), ?_, hPΦ.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hef, ?_, fun j => ⟨he j, hf j⟩⟩
      rw [← hD, hPΦ]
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
  have hint : integral.integrand K m D τ =
      ∑ᶠ P ∈ {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
          (∀ j, integral.IsChord K (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
        ∏ j, (integral.sign K (P j).1 * integral.sign K (P j).2 * integral.chordForm K (P j)) :=
    rfl
  rw [hint, himg, finsum_mem_image hinj, finsum_mem_coe_finset,
    Finset.sum_congr rfl fun w hw => prod_sign_mul_sign_mul_chordForm_edgeChord hP w
      (Finset.mem_filter.1 hw).2.2.2,
    hW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up w = D
  · by_cases h2 : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1]
    · obtain ⟨j, hj⟩ := not_forall.1 h2
      rw [if_neg fun h => h2 h.2.2, if_pos h1, wordIntegrand,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · rw [if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg h1]

end Picture.PresentsBy

end Invariance

end Kontsevich

end
