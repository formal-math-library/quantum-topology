/-
The classes of cyclic words and the passages of their lines.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordCount
import Canon.Lemmas.FurtherProofs.GraphManifold.WordRays

/-!
# Lines of cyclic words

The signs of the passages of two lines of reduced cyclic words add up to the intersection number of
their classes.  So the sign of this number occurs, and if it is zero both signs occur or none.

## Main results

* `Words.isLine_line`: the line of a reduced word.
* `Words.IsLine.passes_of_pos`, `Words.IsLine.passes_iff_of_eq_zero`: passages and classes.
-/

noncomputable section

namespace FurtherProofs.GraphManifold.Words

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveUniqueness

variable {a b : ℤ → ZMod 4} {σ : ℤ}

section words

variable {k : ℕ} {w : Fin (k + 1) → ZMod 4}

/-- The sums over a word. -/
theorem primitive_line (f : ZMod 4 → ℤ) :
    primitive (fun n => f (line w n)) (k + 1 : ℕ) = ∑ i, f (w i) := by
  refine (Finset.sum_range fun i : ℕ => f (line w i)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [line, stepIdx_val]

/-- The line of a reduced word. -/
theorem isLine_line (hw : IsReducedWord w) :
    IsLine ![∑ i, stepY (w i), ∑ i, stepX (w i)] (line w) := by
  refine ⟨fun n => ?_, (k + 1 : ℕ), by positivity, fun n => ?_, primitive_line _, primitive_line _⟩
  · rw [line, line, stepIdx_add_one]
    exact hw _
  · rw [line, line]
    push_cast
    rw [stepIdx_add_period]

end words

/-- Lines come from words. -/
theorem IsLine.exists_word {d : Fin 2 → ℤ} (h : IsLine d a) :
    ∃ (k : ℕ) (w : Fin (k + 1) → ZMod 4), IsReducedWord w ∧ line w = a ∧
      ∑ i, stepY (w i) = d 0 ∧ ∑ i, stepX (w i) = d 1 := by
  obtain ⟨hr, N, hN, ha, h0, h1⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = (k + 1 : ℕ) := ⟨(N - 1).toNat, by omega⟩
  have hline : line (fun i : Fin (k + 1) => a (i : ℕ)) = a := by
    ext n
    have h2 := ha.int_mul (-(n / (k + 1 : ℕ))) n
    have h3 := Int.emod_nonneg n hN.ne'
    have h4 := Int.mul_ediv_add_emod n (k + 1 : ℕ)
    rw [line, stepIdx, ← h2]
    congr 1
    push_cast at h3 h4 ⊢
    rw [Int.toNat_of_nonneg h3]
    linarith
  refine ⟨k, fun i => a (i : ℕ), fun i => ?_, hline, ?_, ?_⟩
  · have h2 := hr (i : ℕ)
    rw [← hline, line, line, stepIdx_add_one, stepIdx_val] at h2
    exact h2
  · rw [← h0, ← primitive_line stepY, hline, lineY]
  · rw [← h1, ← primitive_line stepX, hline, lineX]

section classes

variable {d e : Fin 2 → ℤ}

/-- The signs of the passages and the classes. -/
theorem IsLine.exists_count (ha : IsLine d a) (hb : IsLine e b) : ∃ p q : ℕ,
    d 0 * e 1 - d 1 * e 0 = p - q ∧ (0 < p ↔ Passes 1 a b) ∧ (0 < q ↔ Passes (-1) a b) := by
  obtain ⟨k, w, hw, rfl, h0, h1⟩ := ha.exists_word
  obtain ⟨k', w', hw', rfl, h0', h1'⟩ := hb.exists_word
  obtain ⟨p, q, -, h2, h3⟩ := Words.exists_count hw hw' (1 : GL (Fin 0) (ZMod 2))
    (1 : GL (Fin 0) (ZMod 2))
  exact ⟨p, q, by rw [← h2, crossNumber, h0, h1, h0', h1'], h3⟩

/-- **Lines of classes with a positive or negative intersection number** pass over each other with
this sign. -/
theorem IsLine.passes_of_pos (ha : IsLine d a) (hb : IsLine e b) (hσ : σ = 1 ∨ σ = -1)
    (h : 0 < σ * (d 0 * e 1 - d 1 * e 0)) : Passes σ a b := by
  obtain ⟨p, q, h1, h2, h3⟩ := ha.exists_count hb
  rcases hσ with rfl | rfl
  · exact h2.1 (by omega)
  · exact h3.1 (by omega)

/-- **Lines of parallel classes** pass over each other both ways or not at all. -/
theorem IsLine.passes_iff_of_eq_zero (ha : IsLine d a) (hb : IsLine e b)
    (h : d 0 * e 1 - d 1 * e 0 = 0) : Passes 1 a b ↔ Passes (-1) a b := by
  obtain ⟨p, q, h1, h2, h3⟩ := ha.exists_count hb
  rw [← h2, ← h3]
  omega

end classes

end FurtherProofs.GraphManifold.Words
