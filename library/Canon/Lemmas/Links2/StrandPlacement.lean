/-
Chord diagrams placed on chosen strands: values on diagrams and laws.
-/
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Published2.StrandPlacement

/-!
# Chord diagrams placed on chosen strands

Placing a chord diagram on the strands chosen by an injection `e` is its only lifting along every
partial inverse of `e`.  Hence `place R e` sends the class of a diagram to the class of the placed
diagram, and it is the cabling map along any partial inverse of `e`.
-/

namespace Published2.StrandPlacement

open StrandChord StrandChord.Diagram

variable {ι κ : Type*}

/-- An injection has only one partial inverse. -/
theorem partialInv_eq {e : ι ↪ κ} {f : κ → Option ι} (hf : Function.IsPartialInv e f) :
    Function.partialInv e = f :=
  funext fun a => Option.ext fun i => (e.injective.isPartialInv i a).trans (hf i a).symm

/-- The move of the points of the strands along an injection is injective. -/
theorem move_injective (e : ι ↪ κ) :
    Function.Injective fun x : ι × ℕ => (e x.1, x.2) :=
  e.injective.prodMap Function.injective_id

/-- For a partial inverse `f` of the injection `e`, a pair of points lies over a chord only if it is
the chord moved by `e`. -/
theorem map_eq_map_some_iff {e : ι ↪ κ} {f : κ → Option ι} (hf : Function.IsPartialInv e f)
    {c : Sym2 (κ × ℕ)} {d : Sym2 (ι × ℕ)} :
    Sym2.map (Prod.map f id) c = Sym2.map (Prod.map some id) d ↔
      Sym2.map (fun x => (e x.1, x.2)) d = c := by
  induction c with | _ x y
  induction d with | _ z w
  have h : ∀ (a : κ × ℕ) (b : ι × ℕ), (f a.1, a.2) = (some b.1, b.2) ↔ (e b.1, b.2) = a := by
    intro a b
    rw [Prod.mk.injEq, Prod.ext_iff, hf b.1 a.1]
    exact and_congr_right fun _ => eq_comm
  rw [eq_comm (b := s(x, y))]
  simp only [Sym2.map_mk, Sym2.eq_iff, Prod.map_apply', id, eq_comm (a := x), eq_comm (a := y)]
  exact or_congr (and_congr (h x z) (h y w)) (and_congr (h x w) (h y z))

variable [DecidableEq ι] [DecidableEq κ]

/-- The chords of a placed diagram: no default value is reached. -/
theorem chords_placeDiagram (e : ι ↪ κ) (D : Diagram ι) :
    (placeDiagram e D).chords = D.chords.image (Sym2.map fun x => (e x.1, x.2)) := by
  refine chords_ofRaw (D.isValid_chords.image (move_injective e).injOn) ?_
  rw [Raw.points_image]
  intro x hx h hh
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_image.2 ⟨_, D.isLower_points y hy h hh, rfl⟩

/-- The number of chord ends of a placed diagram on a strand. -/
theorem count_placeDiagram_eq_card (e : ι ↪ κ) (D : Diagram ι) (a : κ) :
    (placeDiagram e D).count a = ((Raw.points D.chords).filter fun x => e x.1 = a).card := by
  rw [count, chords_placeDiagram, Raw.points_image, Finset.filter_image,
    Finset.card_image_of_injective _ (move_injective e)]

/-- A placed diagram has on the strand `e i` as many chord ends as the diagram on the strand `i`. -/
theorem count_placeDiagram (e : ι ↪ κ) (D : Diagram ι) (i : ι) :
    (placeDiagram e D).count (e i) = D.count i := by
  rw [count_placeDiagram_eq_card]
  exact congrArg _ (Finset.filter_congr fun _ _ => e.injective.eq_iff)

/-- A placed diagram has no chord ends on the strands that are not chosen. -/
theorem count_placeDiagram_of_notMem_range (e : ι ↪ κ) (D : Diagram ι) {a : κ}
    (ha : a ∉ Set.range e) : (placeDiagram e D).count a = 0 := by
  rw [count_placeDiagram_eq_card, Finset.card_eq_zero]
  exact Finset.filter_false_of_mem fun x _ h => ha ⟨x.1, h⟩

/-- The diagram with one chord joining the strands `i` and `j` is placed as the one with one chord
joining the strands `e i` and `e j`. -/
theorem placeDiagram_chord (e : ι ↪ κ) (i j : ι) :
    placeDiagram e (chord i j) = chord (e i) (e j) := by
  apply ext_chords
  rw [chords_placeDiagram]
  by_cases h : i = j
  · subst h
    rw [chords_chord_same, chords_chord_same]
    rfl
  · rw [chords_chord h, chords_chord (e.injective.ne h)]
    rfl

variable [Fintype κ]

/-- The only lifting of a diagram along a partial inverse of the injection `e` is the diagram placed
on the strands chosen by `e`. -/
theorem lifts_of_isPartialInv {e : ι ↪ κ} {f : κ → Option ι} (hf : Function.IsPartialInv e f)
    (D : Diagram ι) : lifts f D = {placeDiagram e D} := by
  have hinj : Function.Injective (Sym2.map fun x : ι × ℕ => (e x.1, x.2)) :=
    Sym2.map.injective (move_injective e)
  have h : rawLifts f D.chords = {(placeDiagram e D).chords} := by
    ext S
    rw [mem_rawLifts, Finset.mem_singleton, chords_placeDiagram]
    constructor
    · rintro ⟨h1, h2⟩
      refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
      · obtain ⟨d, hd, h⟩ := Finset.mem_image.1 (h2 ▸ Finset.mem_image_of_mem _ hc)
        exact Finset.mem_image.2 ⟨d, hd, (map_eq_map_some_iff hf).1 h.symm⟩
      · exact (Finset.card_image_of_injective _ hinj).trans h1.symm |>.le
    · rintro rfl
      refine ⟨Finset.card_image_of_injective _ hinj, ?_⟩
      rw [Finset.image_image]
      exact Finset.image_congr fun d _ => (map_eq_map_some_iff hf).2 rfl
  rw [lifts, h, Finset.singleton_val, Multiset.map_singleton,
    ext_chords (chords_ofRaw (isValid_chords _) (isLower_points _))]

variable (R : Type*) [CommRing R]

/-- Placing elements on the strands chosen by `e` is cabling along any partial inverse of `e`. -/
theorem place_eq_pull {e : ι ↪ κ} {f : κ → Option ι} (hf : Function.IsPartialInv e f) :
    place R e = ChordAlgebra.pull R f := by
  rw [place, partialInv_eq hf]

/-- Placing the class of a diagram gives the class of the placed diagram. -/
theorem place_of (e : ι ↪ κ) (D : Diagram ι) :
    place R e (ChordAlgebra.of R ι D) = ChordAlgebra.of R κ (placeDiagram e D) := by
  rw [place, ChordAlgebra.pull_of, lifts_of_isPartialInv e.injective.isPartialInv]
  exact Multiset.sum_singleton _

/-- On formal sums, placing on the strands chosen by `e` is cabling along any partial inverse
of `e`. -/
theorem placeSeries_eq_pull {e : ι ↪ κ} {f : κ → Option ι} (hf : Function.IsPartialInv e f) :
    placeSeries R e = CompletedChordAlgebra.pull R f := by
  rw [placeSeries, partialInv_eq hf]

end Published2.StrandPlacement
