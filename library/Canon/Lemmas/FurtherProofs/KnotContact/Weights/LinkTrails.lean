/-
Places of the letters in the words of buildings on a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails

/-!
# Trails of words on a link

The discs on the link of a knot and a point have words without an exponent of the class of the fibre
sphere.  What holds for the letters of discs at their places can be proved for their buildings, too.

## Main definition

* `KnotContact.linkWordClass`: the classes of the torus as words.

## Main result

* `KnotContact.IsBuildingWord.link_induction`: induction on buildings.
-/

open Finset
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

/-- The exponents of `λ` and `μ` as a word. -/
def linkWordClass (X : Type) : Multiplicative (Fin 3 → ℤ) →* ChordWord X :=
  (MonoidHom.fst _ _).comp (wordClass X)

theorem linkWordClass_fibre (X : Type) (n : ℤ) : linkWordClass X (ofAdd ![0, 0, n]) = 1 :=
  map_one Monoid.Coprod.inl

variable {X : Type}

theorem arcWord_linkWordClass {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ) (v : Fin k → ChordWord X) :
    arcWord (linkWordClass X) A v = substWord (fun j => ofAdd (A j 0, A j 1)) v := rfl

variable {G : Type*} [AddCommGroup G]
  {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}

/-- The words of buildings have exponents. -/
private theorem IsBuildingWord.exists_exponent {c : X} {w : ChordWord X}
    (h : IsBuildingWord (linkWordClass X) chordLetter discs c w) : ∃ m : ℤ,
      IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c (w, ofAdd m) := by
  induction h with
  | letter c => exact ⟨0, .letter c⟩
  | @disc c k e A v mem _ ih =>
    choose m hm using ih
    refine ⟨∑ j, A j 2 + ∑ i, m i, ?_⟩
    rw [arcWord_linkWordClass, ← arcWord_wordClass]
    exact .disc mem hm

/-- **Induction on buildings on a link.**  Let `P c l g` say something of a word over the chord `c`
with the letters `l`, at their places, and the whole change `g` of `f`.  If it holds for the letter
`c`, and for a disc with buildings at its punctures if it holds for these, then it holds for all. -/
theorem IsBuildingWord.link_induction {f : (Fin 3 → ℝ) → G} {φ : ℤ × ℤ →+ G}
    (hf : ∀ v n, f (v + turns n) = f v + φ (n 0, n 1)) {left right : X → Fin 3 → ℝ}
    {P : X → List (G × X) → G → Prop} (letter : ∀ c, P c [(0, c)] 0)
    (disc : ∀ (c : X) (k : ℕ) (e : Fin k → X) (A : Fin (k + 1) → Fin 3 → ℤ), discs c k e A →
      ∀ (l : Fin k → List (G × X)) (g : Fin k → G), (∀ i, P (e i) (l i) (g i)) →
      P c (List.ofFn fun i => (l i).map (Prod.map
        (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j + ∑ j ∈ Iio i, g j + ·) id)).flatten
        (∑ j, arcChange f left right c e A j + ∑ i, g i))
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : IsBuildingWord (linkWordClass X) chordLetter discs c
      (arcWord (linkWordClass X) A fun i => chordLetter (e i))) :
    P c (List.ofFn fun i => (∑ j ∈ Iic i.castSucc, arcChange f left right c e A j, e i))
      (∑ j, arcChange f left right c e A j) := by
  obtain ⟨m, hm⟩ := h.exists_exponent
  set A' : Fin (k + 1) → Fin 3 → ℤ := fun j => ![A j 0, A j 1, if j = 0 then m else 0] with hA'
  have h1 (j) : arcChange f left right c e A j = arcChange f left right c e A' j := by
    simp only [arcChange, hf]
    rfl
  simp only [h1]
  refine IsBuildingWord.changes_induction hf letter disc (A := A') ?_
  convert hm using 1
  have h2 := arcWord_wordClass A' (fun i => chordLetter (e i)) fun _ => 0
  rw [ofAdd_zero] at h2
  rw [h2, arcWord_linkWordClass]
  simp [hA']

end KnotContact

end
