import Canon.GaussDiagram.Formula.Pairing
import Canon.Lemmas.GaussDiagram.Goussarov.DescendingValue
import Canon.Lemmas.GaussDiagram.Goussarov.Formula
import Canon.Lemmas.GaussDiagram.Goussarov.Singular

/-!
# The theory of the drawings of singular long knots

A finite type invariant of long knots gives values to drawings which satisfy the skein relation,
agree on descending drawings with one chord diagram and vanish above the order.  Once prohibited
pairs can be removed, this is a theory, and its formula is the one of Goussarov's theorem.

## Main results

* `GaussWord.Drawing.exists_pairing_eq`: the Gauss diagram formula, from the finger moves.
-/

open Knot

namespace GaussWord

namespace Drawing

variable {n : ℕ} {v : LongKnot → ℤ}

/-- The value of a finite type invariant is given by a Gauss diagram formula, provided that in
every drawing without leftward arrows the first prohibited pair can be removed by a finger move
without changing the value. -/
theorem exists_pairing_eq (hv : LongKnot.IsVassilievOfOrderLE n v)
    (hfinger : ∀ (d : Drawing) pre x y post b₁ b₂, IsValid d.word → AllRight d.word →
      FirstPair d.word (pre, x, y, post) → b₁ ∉ names d.word → b₂ ∉ names d.word → b₁ ≠ b₂ →
      ∃ d' : Drawing, d'.word = finger b₁ b₂ (pre, x, y, post) ∧ d'.value v = d.value v) :
    ∃ A : BasedGaussDiagram.ZGD, (∀ B ∈ A.support, B.arrows ≤ n) ∧
      ∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        v K = BasedGaussDiagram.pairing A G := by
  let θ : Theory ℤ :=
    { n := n
      Realization := Drawing
      word := Drawing.word
      value := fun d => d.value v
      exists_skein := fun d pre x post e _ hk hn => d.exists_skein hv.1 e hk hn
      exists_finger := hfinger
      value_descending := fun d d' _ _ h h' hr => value_descending hv.1 d d' h h' hr
      value_eq_zero := fun d _ hn => d.value_eq_zero hv hn }
  obtain ⟨A, hA, hf⟩ := θ.exists_formula
  refine ⟨A, hA, fun K K' G hK hG => ?_⟩
  obtain ⟨d, hw, hd⟩ := exists_ofKnot hv.1 hG
  rw [hv.1 K K' hK, ← hd]
  exact hf d G hw

end Drawing

end GaussWord
