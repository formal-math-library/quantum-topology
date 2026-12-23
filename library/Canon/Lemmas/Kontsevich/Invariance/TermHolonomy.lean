/-
The terms of the Kontsevich integral of a picture through the holonomy and the closing map.
-/
import Canon.Lemmas.Kontsevich.Invariance.PictureHolonomy
import Canon.Lemmas.Kontsevich.Invariance.Kappa
import Canon.Lemmas.Kontsevich.Invariance.Variation

/-!
# The term of degree `m` is the closing map of the holonomy

The part of degree `m` of the Kontsevich integral of a picture is, up to the factor
`(2πi) ^ (-m)`, the image under the closing map `κ` of the part of degree `m` of the holonomy
of the picture, and the boundary terms of the variation formula are the image of the sum of the
boundary terms of the words times the products of their chords.

## Main results

* `Picture.term_eq_kappa_hol`: the term of degree `m` through the holonomy.
* `PictureFamily.termVariation_eq_kappa`: the boundary terms through the closing map.
-/

open ChordDiagram KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The product of the letters of a list of pairs of edges: the product of the chords of the
pairs when every pair is of the form `e < f`, and zero as soon as one pair is not. -/
theorem wordProd_chordLetter_list (c : ℕ) (l : List (Fin c × Fin c)) :
    wordProd (chordLetter c) l = if ∀ q ∈ l, q.1 < q.2 then chordProd ℂ l else 0 := by
  induction l with
  | nil => simp [wordProd, chordProd]
  | cons q l ih =>
    have h1 : wordProd (chordLetter c) (q :: l) =
        (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) * wordProd (chordLetter c) l := by
      simp [wordProd]
    have h2 : chordProd ℂ (q :: l) =
        StrandChord.ChordAlgebra.of ℂ (Fin c) (StrandChord.Diagram.chord q.1 q.2) *
          chordProd ℂ l := by
      simp [chordProd]
    have hcons : (∀ q' ∈ q :: l, q'.1 < q'.2) ↔ q.1 < q.2 ∧ ∀ q' ∈ l, q'.1 < q'.2 :=
      List.forall_mem_cons
    rw [h1, ih]
    by_cases hq : q.1 < q.2
    · have h3 : (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) =
          StrandChord.ChordAlgebra.of ℂ (Fin c) (StrandChord.Diagram.chord q.1 q.2) := by
        rw [chordLetter, if_pos hq, StrandChord.ChordAlgebra.coe_chordPart, one_smul]
      by_cases hl : ∀ q' ∈ l, q'.1 < q'.2
      · rw [if_pos hl, if_pos (hcons.2 ⟨hq, hl⟩), h3, h2]
      · rw [if_neg hl, if_neg fun h => hl (hcons.1 h).2, mul_zero]
    · have h3 : (chordLetter c q : StrandChord.ChordAlgebra ℂ (Fin c)) = 0 := by
        rw [chordLetter, if_neg hq]
        rfl
      rw [h3, zero_mul, if_neg fun h => hq (hcons.1 h).1]

/-- The sign of a word depends only on the sequence of its letters, not on the type that
numbers them. -/
theorem wordSign_congr {c n m : ℕ} (up : Fin c → Bool) (h : n = m) {w' : Fin n → Fin c × Fin c}
    {w : Fin m → Fin c × Fin c} (hw : ∀ j, w' j = w (Fin.cast h j)) :
    wordSign up w' = wordSign up w := by
  subst h
  rw [funext hw]
  rfl

/-- The chord diagram of a word depends only on the sequence of its letters, not on the type
that numbers them. -/
theorem wordDiagram_congr {c n m : ℕ} (up : Fin c → Bool) (h : n = m)
    {w' : Fin n → Fin c × Fin c} {w : Fin m → Fin c × Fin c}
    (hw : ∀ j, w' j = w (Fin.cast h j)) : wordDiagram up w' = wordDiagram up w := by
  subst h
  rw [funext hw]
  rfl

/-- The closing map on a combination of the products of the letters of all words of length
`m`: the words with a pair not of the form `e < f` drop out, and every other word gives the
class of its chord diagram with its sign. -/
theorem kappa_sum_wordProd {c m : ℕ} (up : Fin c → Bool)
    (a : (Fin m → Fin c × Fin c) → ℂ) :
    kappa ℂ up (∑ w : Fin m → Fin c × Fin c, a w • wordProd (chordLetter c) (List.ofFn w)) =
      ∑ w : Fin m → Fin c × Fin c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign up w : ℤ) : ℂ) * a w) • ReducedSpace.of ℂ (wordDiagram up w)
        else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, wordProd_chordLetter_list]
  have hiff : (∀ q ∈ List.ofFn w, q.1 < q.2) ↔ ∀ j, (w j).1 < (w j).2 :=
    List.forall_mem_ofFn_iff
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, if_pos (hiff.2 hw), kappa_chordProd up _ fun q hq => (hiff.2 hw q hq).ne,
      wordSign_congr up List.length_ofFn fun j => List.get_ofFn w j,
      wordDiagram_congr up List.length_ofFn fun j => List.get_ofFn w j,
      ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_comm]
  · rw [if_neg hw, if_neg fun h => hw (hiff.1 h), map_zero, smul_zero]

namespace Picture

variable (M : Picture)

/-- The part of degree `m` of the Kontsevich integral of a picture is the image of the part of
degree `m` of its holonomy under the closing map. -/
theorem term_eq_kappa_hol (m : ℕ) :
    M.term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      kappa ℂ M.up (GradedCompletion.component _ m M.hol) := by
  have h : GradedCompletion.component _ m M.hol =
      ∑ w : Fin m → Fin M.c × Fin M.c,
        M.wordIntegral w • wordProd (chordLetter M.c) (List.ofFn w) := by
    rw [hol, component_wordSeries]
    exact Finset.sum_congr rfl fun w _ => by rw [wordIntegral_eq_listIntegral]
  rw [h, kappa_sum_wordProd]
  rfl

end Picture

namespace PictureFamily

variable (Q : PictureFamily)

/-- The boundary terms of the variation, through the closing map. -/
theorem termVariation_eq_kappa (m : ℕ) (ξ : ℝ) :
    Q.termVariation m ξ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      kappa ℂ Q.up (∑ w : Fin m → Fin Q.c × Fin Q.c,
        Q.wordVariation w ξ • wordProd (chordLetter Q.c) (List.ofFn w)) := by
  rw [kappa_sum_wordProd]
  rfl

end PictureFamily

end Invariance

end Kontsevich

end
