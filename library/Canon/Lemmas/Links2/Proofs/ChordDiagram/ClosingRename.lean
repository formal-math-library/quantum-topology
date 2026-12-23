/-
Strands that are renamed before they are joined into circles.
-/
import Canon.Lemmas.Links2.StrandPlacement
import Canon.Published2.ChordClosure

/-!
# Joining renamed strands into circles

When the strands of a chord diagram are renamed and then joined into circles in the same way, the
closed chord diagram stays the same.  So the official closing maps commute with the renaming of the
strands, on diagrams, on combinations and on series.

## Main results

* `Published2.Links.ChordClosure.closure_place`: combinations of diagrams.
* `Published2.Links.ChordClosure.closureSeries_placeSeries`: series of diagrams.
-/

namespace Published2.Links.ChordClosure

open StrandChord ChordDiagram StrandPlacement Published2.ChordClosure

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ} (e : ι ↪ κ)

/-- The end points of the chords along a walk through renamed strands. -/
theorem ends_placeDiagram (D : Diagram ι) (l : List (ι × Bool)) :
    ends (placeDiagram e D) (l.map (Prod.map e id)) = (ends D l).map (Prod.map e id) := by
  rw [ends, ends, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  simp only [Prod.map_fst, Prod.map_snd, id, count_placeDiagram, List.map_map]
  rfl

/-- The words of the circles do not depend on the names of the strands. -/
theorem word_placeDiagram (D : Diagram ι) (w : Fin k → List (ι × Bool)) :
    word (placeDiagram e D) (fun c => (w c).map (Prod.map e id)) = word D w := by
  funext c
  simp only [word, ends_placeDiagram, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have h : (List.ofFn fun c => (ends D (w c)).map (Prod.map e id)).flatten =
      (List.ofFn fun c => ends D (w c)).flatten.map (Prod.map e id) := by
    rw [List.map_flatten, List.map_ofFn]
    rfl
  rw [Function.comp_apply, h, List.findIdx_map]
  congr 1
  funext y
  refine decide_eq_decide.2 (or_congr (move_injective e).eq_iff ?_)
  rw [chords_placeDiagram]
  exact (Sym2.map.injective (move_injective e)).mem_finset_image (a := s(x, y))

variable {P : ClosingPattern ι k} {Q : ClosingPattern κ k}
  (h : ∀ c, Q.walk c = (P.walk c).map (Prod.map e id))

include h

/-- **Joining renamed strands** of a chord diagram into circles in the same way gives the same
diagram on circles. -/
theorem close_placeDiagram (D : Diagram ι) : Q.close (placeDiagram e D) = P.close D := by
  have hw : word (placeDiagram e D) Q.walk = word D P.walk :=
    (congrArg (word (placeDiagram e D)) (funext h)).trans (word_placeDiagram e D P.walk)
  unfold ClosingPattern.close
  congr 1

variable [Fintype κ] (R : Type*) [CommRing R]

/-- The closing map commutes with the renaming of the strands. -/
theorem closure_place (x : ChordAlgebra R ι) : Q.closure R (place R e x) = P.closure R x := by
  refine LinearMap.congr_fun (f := Q.closure R ∘ₗ (place R e).toLinearMap) (g := P.closure R)
    (LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_) x
  rintro _ ⟨D, rfl⟩
  refine (congrArg (Q.closure R) (place_of R e D)).trans ?_
  rw [ClosingPattern.closure_of, ClosingPattern.closure_of, close_placeDiagram e h,
    chords_placeDiagram, Raw.points_image, Finset.filter_image,
    Finset.card_image_of_injective _ (move_injective e)]
  refine congrArg (fun s : Finset (ι × ℕ) => (-1 : ℤ) ^ s.card • _)
    (Finset.filter_congr fun x _ => exists_congr fun c => ?_)
  rw [h]
  exact List.mem_map_of_injective (f := Prod.map e id) (e.injective.prodMap Function.injective_id)
    (a := (x.1, false))

/-- **The closing map of series** commutes with the renaming of the strands. -/
theorem closureSeries_placeSeries (x : CompletedChordAlgebra R ι) :
    Q.closureSeries R (placeSeries R e x) = P.closureSeries R x := by
  funext d
  refine Subtype.ext ?_
  change Q.closure R (GradedCompletion.component _ d (CompletedChordAlgebra.pull R _ x)) = _
  rw [CompletedChordAlgebra.component_pull]
  exact closure_place e h R _

end Published2.Links.ChordClosure
