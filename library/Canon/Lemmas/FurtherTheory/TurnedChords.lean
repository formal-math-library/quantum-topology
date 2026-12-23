/-
The closure of a product of chords some of whose strands are turned upside down.
-/
import Canon.Lemmas.StrandChord.ClosuresChords

/-!
# Closing chords on turned strands

A product of chords between different strands is closed to chords on circles, after some of the
strands have been turned upside down.  The word of a circle lists, strand by strand, the numbers of
the chords that end on the strand, in reversed order on a turned strand; every end point on a turned
strand gives a sign.

## Main results

* `FurtherTheory.TurnedChords.closures_turn_prod`: the closure of a product of chords.
* `FurtherTheory.TurnedChords.closures_turn_pair`: the closure of a product of two chords.
-/

namespace FurtherTheory.TurnedChords

open ChordDiagram StrandChord StrandChord.Diagram

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {k : ℕ} {comp : ι → Fin k}
  {o : Fin k → List ι}

/-- **The closure of a product of numbered chords**, the strands marked by `r` turned. -/
theorem closures_turn_prod (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (r : ι → Bool) (cs : List (ℕ × ι × ι)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2)
    (hT : (cs.map Prod.fst).Nodup) {w : Fin k → List ℕ} (hw : IsCode w)
    (hcode : ∀ i, ((o i).flatMap fun s =>
      if r s then ((cs.filter fun c => c.2.1 = s ∨ c.2.2 = s).map Prod.fst).reverse
      else (cs.filter fun c => c.2.1 = s ∨ c.2.2 = s).map Prod.fst) = w i) :
    ChordAlgebra.closures R comp o (ChordAlgebra.glue R (fun s => (s, 0)) r
        ((cs.map fun c => ChordAlgebra.of R ι (chord c.2.1 c.2.2)).prod)) =
      glueSign r ((cs.map fun c => chord c.2.1 c.2.2).prod) • Space.of R (OnCircles.mk w hw) := by
  classical
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun _ _ e => (Prod.mk.inj e).1
  have hprod : (cs.map fun c => ChordAlgebra.of R ι (chord c.2.1 c.2.2)).prod =
      ChordAlgebra.of R ι ((cs.map fun c => chord c.2.1 c.2.2).prod) := by
    rw [map_list_prod, List.map_map]
    rfl
  obtain ⟨g, -, hg2, hg3⟩ := exists_strandLetters_prod_chord cs hcs hT
  set P := (cs.map fun c => chord c.2.1 c.2.2).prod
  -- the number of a chord
  let a : Finset (Sym2 (ι × ℕ)) → ℕ := fun L =>
    if h : ∃ t ∈ cs.map Prod.fst, g t = L then h.choose else 0
  have ha : ∀ t ∈ cs.map Prod.fst, a (g t) = t := by
    intro t ht
    have h : ∃ t' ∈ cs.map Prod.fst, g t' = g t := ⟨t, ht, rfl⟩
    simp only [a, dif_pos h]
    exact hg2 _ h.choose_spec.1 t ht h.choose_spec.2
  have hletter : ∀ z ∈ chordPoints P.chords,
      ∃ t ∈ cs.map Prod.fst, chordsAt P.chords z = g t := by
    intro z hz
    have hlt : z.2 < P.count z.1 := (P.mem_points_iff z.1 z.2).mp hz
    have hmem : chordsAt P.chords z ∈ P.strandLetters z.1 :=
      List.mem_map.mpr ⟨z.2, List.mem_reverse.mpr (List.mem_range.mpr hlt), rfl⟩
    rw [hg3 z.1] at hmem
    obtain ⟨t, ht, e⟩ := List.mem_map.mp hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact ⟨c.1, List.mem_map.mpr ⟨c, List.mem_of_mem_filter hc, rfl⟩, e.symm⟩
  rw [hprod, ChordAlgebra.glue_of R hp, map_zsmul, ChordAlgebra.closures_of R fun s =>
      (ho s _).mpr rfl, closuresClass_glue_turn R ho hnd r P a ?_, ← Space.ofWords_of_isCode R hw]
  · congr 2
    funext i
    rw [← hcode i, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    have hmap : (P.strandLetters s).map a =
        (cs.filter fun c => c.2.1 = s ∨ c.2.2 = s).map Prod.fst := by
      rw [hg3 s, List.map_map, List.map_map]
      exact List.map_congr_left fun c hc =>
        ha c.1 (List.mem_map.mpr ⟨c, List.mem_of_mem_filter hc, rfl⟩)
    split_ifs
    · rw [List.map_reverse, hmap]
    · exact hmap
  · intro z hz z' hz' e
    obtain ⟨t, ht, ez⟩ := hletter z hz
    obtain ⟨t', ht', ez'⟩ := hletter z' hz'
    rw [ez, ez', ha t ht, ha t' ht'] at e
    rw [ez, ez', e]

/-- The sign of turning strands, on a chord between two different strands. -/
theorem glueSign_chord (r : ι → Bool) {a b : ι} (h : a ≠ b) :
    glueSign r (chord a b) = (if r a then -1 else 1) * if r b then -1 else 1 := by
  have hne : ((a, 0) : ι × ℕ) ≠ (b, 0) := fun e => h (Prod.mk.inj e).1
  unfold glueSign
  rw [chords_chord h, Raw.points_singleton]
  cases ha : r a <;> cases hb : r b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hne]

/-- **The closure of a product of two chords**, the strands marked by `r` turned. -/
theorem closures_turn_pair (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (r : ι → Bool) {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) {w : Fin k → List ℕ} (hw : IsCode w)
    (hcode : ∀ i, ((o i).flatMap fun s =>
      if r s then (([(0, a, b), (1, c, d)].filter fun p : ℕ × ι × ι =>
          p.2.1 = s ∨ p.2.2 = s).map Prod.fst).reverse
      else ([(0, a, b), (1, c, d)].filter fun p : ℕ × ι × ι =>
          p.2.1 = s ∨ p.2.2 = s).map Prod.fst) = w i) :
    ChordAlgebra.closures R comp o (ChordAlgebra.glue R (fun s => (s, 0)) r
        (ChordAlgebra.of R ι (chord a b) * ChordAlgebra.of R ι (chord c d))) =
      (((if r a then -1 else 1) * if r b then -1 else 1) *
        ((if r c then -1 else 1) * if r d then -1 else 1) : ℤ) •
        Space.of R (OnCircles.mk w hw) := by
  have key := closures_turn_prod (R := R) ho hnd r [(0, a, b), (1, c, d)] (by simp [hab, hcd])
    (by simp) hw hcode
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at key
  rw [key, glueSign_mul, glueSign_chord r hab, glueSign_chord r hcd]

end FurtherTheory.TurnedChords
