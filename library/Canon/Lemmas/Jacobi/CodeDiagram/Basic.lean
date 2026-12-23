import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Kirchhoff

/-!
# Chord diagrams on several circles as Jacobi diagrams

A chord diagram on `n` numbered oriented circles is a Jacobi diagram without trivalent vertices
whose skeleton is the `n` circles: the univalent vertices are the feet of the chords, in their
order along each circle, and the edges of the dashed graph are the chords.

For a Gauss code `w`, a family of `n` words in which every letter occurs twice, the univalent
vertices are the places `(c, i)` of the family, the place `i` of the word `w c` lying on the
circle `c`, and two places are joined when they carry the same letter.

## Main definitions

* `Jacobi.codePartner w`: the other place with the same letter.
* `Jacobi.ListedDiagram.ofCode w hw`: the diagram of the Gauss code `w`.
* `Jacobi.SupportSpace.chordClass k D`: the class of the chord diagram `D` in the space of Jacobi
  diagrams on `n` circles.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {n : ℕ}

/-- The letter at the place `(c, i)` of a family of words: the `i`-th letter of the word `w c`. -/
def placeLetter (w : Fin n → List ℕ) (p : Σ c : Fin n, Fin (w c).length) : ℕ :=
  (w p.1).get p.2

open Classical in
/-- The other place of a family of words that carries the same letter as the place `p`: a place
different from `p` with that letter, and `p` itself when there is none. In a Gauss code there is
exactly one such place. -/
def codePartner (w : Fin n → List ℕ) (p : Σ c : Fin n, Fin (w c).length) :
    Σ c : Fin n, Fin (w c).length :=
  if h : ∃ q, q ≠ p ∧ placeLetter w q = placeLetter w p then h.choose else p

/-- The number of places of a family of words that carry a given letter is the number of
occurrences of the letter in the family. -/
theorem card_filter_placeLetter (w : Fin n → List ℕ) (a : ℕ) :
    (Finset.univ.filter fun q : Σ c : Fin n, Fin (w c).length => placeLetter w q = a).card
      = ∑ c, (w c).count a := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← card_filter_getElem_eq_count, Finset.card_filter]
  rfl

theorem codePartner_spec {w : Fin n → List ℕ} (hw : IsCode w)
    (p q : Σ c : Fin n, Fin (w c).length) :
    codePartner w p = q ↔ q ≠ p ∧ placeLetter w q = placeLetter w p := by
  have hcard : (Finset.univ.filter fun q : Σ c : Fin n, Fin (w c).length =>
      placeLetter w q = placeLetter w p).card = 2 :=
    (card_filter_placeLetter w _).trans (hw p.1 _ (List.get_mem (w p.1) p.2))
  obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ z, placeLetter w z = placeLetter w p ↔ z = x ∨ z = y := by
    intro z
    have := congrArg (fun s => z ∈ s) hfib
    simpa using this
  have hp := (hmem p).mp rfl
  have hex : ∃ q, q ≠ p ∧ placeLetter w q = placeLetter w p := by
    rcases hp with rfl | rfl
    · exact ⟨y, Ne.symm hxy, (hmem y).mpr (Or.inr rfl)⟩
    · exact ⟨x, hxy, (hmem x).mpr (Or.inl rfl)⟩
  have hc : codePartner w p ≠ p ∧ placeLetter w (codePartner w p) = placeLetter w p := by
    unfold codePartner
    rw [dif_pos hex]
    exact hex.choose_spec
  constructor
  · rintro rfl
    exact hc
  · rintro ⟨hq, hq'⟩
    have h1 := (hmem q).mp hq'
    have h2 := (hmem _).mp hc.2
    rcases hp with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
      first
        | exact h2
        | exact absurd rfl hq
        | exact absurd h2 hc.1

theorem codePartner_ne {w : Fin n → List ℕ} (hw : IsCode w) (p : Σ c : Fin n, Fin (w c).length) :
    codePartner w p ≠ p :=
  ((codePartner_spec hw p _).mp rfl).1

theorem codePartner_involutive {w : Fin n → List ℕ} (hw : IsCode w) :
    Function.Involutive (codePartner w) := by
  intro p
  have h1 := (codePartner_spec hw p _).mp rfl
  exact (codePartner_spec hw _ p).mpr ⟨h1.1.symm, h1.2.symm⟩

/-- The places of a family of words that lie on the circle `c`, in the order of the word. -/
def codePlaces (w : Fin n → List ℕ) (c : Fin n) : List (Σ c : Fin n, Fin (w c).length) :=
  (List.finRange (w c).length).map (Sigma.mk c)

theorem codePlaces_nodup (w : Fin n → List ℕ) (c : Fin n) : (codePlaces w c).Nodup :=
  (List.nodup_finRange _).map sigma_mk_injective

theorem mem_codePlaces {w : Fin n → List ℕ} {c : Fin n} {p : Σ c : Fin n, Fin (w c).length} :
    p ∈ codePlaces w c ↔ p.1 = c := by
  unfold codePlaces
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩

theorem codePlaces_disjoint (w : Fin n → List ℕ) (c c' : Fin n) (h : c ≠ c') :
    (codePlaces w c).Disjoint (codePlaces w c') := by
  intro p hp hp'
  exact h ((mem_codePlaces.mp hp).symm.trans (mem_codePlaces.mp hp'))

theorem length_codePlaces (w : Fin n → List ℕ) (c : Fin n) :
    (codePlaces w c).length = (w c).length := by
  unfold codePlaces
  rw [List.length_map, List.length_finRange]

/-- The `i`-th place of the circle `c` is the place `(c, i)`. -/
theorem getElem_codePlaces (w : Fin n → List ℕ) (c : Fin n) (i : ℕ)
    (h : i < (codePlaces w c).length) :
    (codePlaces w c)[i] = ⟨c, ⟨i, lt_of_lt_of_eq h (length_codePlaces w c)⟩⟩ := by
  simp only [codePlaces, List.getElem_map, List.getElem_finRange]
  rfl

/-- The places of a circle whose word has at least two letters begin with the places `(c, 0)` and
`(c, 1)`. -/
theorem codePlaces_eq_cons_cons (w : Fin n → List ℕ) (c : Fin n) (h0 : 0 < (w c).length)
    (h1 : 1 < (w c).length) :
    codePlaces w c = ⟨c, ⟨0, h0⟩⟩ :: ⟨c, ⟨1, h1⟩⟩ :: (codePlaces w c).drop 2 := by
  have h2 : 1 < (codePlaces w c).length := lt_of_lt_of_eq h1 (length_codePlaces w c).symm
  have key : ∀ (l : List (Σ c : Fin n, Fin (w c).length)) (h : 1 < l.length),
      l = l[0] :: l[1] :: l.drop 2 := by
    intro l h
    match l, h with
    | x :: y :: t, _ => rfl
  have e := key (codePlaces w c) h2
  rw [getElem_codePlaces, getElem_codePlaces] at e
  exact e

/-- The letters at the places of a circle, in order, spell the word of the circle. -/
theorem map_placeLetter_codePlaces (w : Fin n → List ℕ) (c : Fin n) :
    (codePlaces w c).map (placeLetter w) = w c := by
  unfold codePlaces
  rw [List.map_map]
  exact List.map_get_finRange (w c)

namespace ListedDiagram

/-- The chord diagram with Gauss code `w` as a diagram on `n` circles: no trivalent vertices, one
univalent vertex for each place of the family of words, those of the word `w c` lying on the
circle `c` in the order of the word, and two univalent vertices joined by an edge when they carry
the same letter. -/
def ofCode (w : Fin n → List ℕ) (hw : IsCode w) : ListedDiagram (Fin n) :=
  .mk (V := Fin 0) (L := Σ c : Fin n, Fin (w c).length)
    (graph :=
      { pair := (pairingFun_involutive (codePartner_involutive hw)).toPerm
        pair_pair := pairingFun_involutive (codePartner_involutive hw)
        pair_ne := by
          rintro (⟨v, _⟩ | i)
          · exact v.elim0
          · exact fun hx => codePartner_ne hw i (Sum.inr_injective hx) })
    (legs := codePlaces w) (legs_nodup := codePlaces_nodup w)
    (legs_disjoint := codePlaces_disjoint w) (legs_cover := fun p => ⟨p.1, mem_codePlaces.mpr rfl⟩)

end ListedDiagram

namespace SupportSpace

/-- The class, in the space of Jacobi diagrams on `n` circles, of a chord diagram on `n` circles:
the class of the diagram of a Gauss code of the chord diagram. All Gauss codes of a chord diagram
give the same class. -/
def chordClass (k : Type*) [CommRing k] (D : OnCircles n) :
    SupportSpace k (fun _ : Fin n => true) :=
  D.lift fun w => if hw : IsCode w then of k _ (ListedDiagram.ofCode w hw) else 0

end SupportSpace

end Jacobi

end
