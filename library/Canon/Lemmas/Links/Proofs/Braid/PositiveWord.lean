import Canon.Lemmas.Braid.WordProblem
import Canon.Published.Braid.PositiveWord
import Mathlib.Data.Fin.VecNotation

/-!
# The positive word of a braid word

Garside's solution of the word problem replaces the inverse generators of a braid word by positive
words. `Braid.positivePart` and `Published.Braid.positiveWord` are this replacement. The first one
leaves the other generators of the word as they are. It is used for positive words `e i` with
`σ i * e i = Δ ^ 2`, and this braid is central. The second one also allows other powers of `Δ`, the
odd ones of which flip the generators that they pass, and it gives the exponent of `Δ` as well.

## Main results

* `Published.Links.Braid.positivePart_eq`: for an even power of `Δ`, in particular for `Δ ^ 2`, the
  positive words are equal.
* `Published.Links.Braid.positivePart_ne`: for `Δ` itself they can differ.
-/

namespace Published.Links.Braid

open _root_.Braid

/-- `Braid.positivePart` is the positive word in `Published.Braid.positiveWord` for all positive
words `e i` such that `σ i * e i` is the same even power `Δ ^ k` for every `i`; the exponent of `Δ`
that belongs to it is `-k` for each inverse generator, and `Braid.negCount` is their number. -/
theorem positivePart_eq {n k : ℕ} (hk : Even k) (e : Fin (n - 1) → List (Fin (n - 1)))
    (he : ∀ i, BraidGroup.σ i * ((e i).map BraidGroup.σ).prod = garside n ^ k)
    (W : List (Fin (n - 1) × Bool)) :
    Published.Braid.positiveWord e he W =
      (-((k : ℤ) * negCount W), _root_.Braid.positivePart e W) := by
  have h : ∀ l : List (Fin (n - 1)), l.map Fin.rev^[k] = l := fun l => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun i _ => congrFun (Fin.rev_involutive.iterate_even hk) i
  unfold Published.Braid.positiveWord
  induction W using List.reverseRecOn with
  | nil => simp [negCount, positivePart]
  | append_singleton W p ih =>
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, h]
    obtain ⟨i, _ | _⟩ := p
    · simp [negCount, positivePart]
      ring
    · simp [negCount, positivePart]

/-- For positive words `e i` with `σ i * e i = Δ` the word `Braid.positivePart` can differ from the
positive word in `Published.Braid.positiveWord`: `Δ` is not central, and the first function does
not move it to the front. -/
theorem positivePart_ne : ∃ (e : Fin (3 - 1) → List (Fin (3 - 1)))
    (he : ∀ i, BraidGroup.σ i * ((e i).map BraidGroup.σ).prod = garside 3 ^ 1)
    (W : List (Fin (3 - 1) × Bool)),
    _root_.Braid.positivePart e W ≠ (Published.Braid.positiveWord e he W).2 := by
  have h : garside 3 = (BraidGroup.σ 1 : BraidGroup 3) * BraidGroup.σ 0 * BraidGroup.σ 1 := rfl
  have h' := BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  refine ⟨![[1, 0], [0, 1]], Fin.forall_fin_two.2 ⟨?_, ?_⟩, [(0, true), (1, false)], fun he => ?_⟩
  · simpa [h, mul_assoc] using h'
  · simp [h, mul_assoc]
  · have hne : ([0, 0, 1] : List (Fin (3 - 1))) ≠ [1, 1, 0] := by decide
    exact hne he

end Published.Links.Braid
