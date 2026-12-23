import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Lemmas.FurtherTheory.TurnedChords
import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueMap
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal

/-!
# Closing strands along a loop

The proofs close a combination of horizontal chord diagrams on `m` strands along a loop through the
strands (`Canon.FiniteType.StrandLoop.glue`). This is the official closure of the same diagrams
along the list of strands that the loop meets, the strands that it runs up turned upside down, after
forgetting the framing.

## Main results

* `Published2.Links.StrandLoop.circleSum_glue`: for combinations of diagrams.
* `Published2.Links.StrandLoop.ofCircleSeries_glueSeries`: for series.
-/

noncomputable section

namespace Published2.Links.StrandLoop

open StrandChord StrandChord.Diagram ChordDiagram StrandWords
open FurtherTheory (TurnedChords.closures_turn_prod TurnedChords.glueSign_chord)
open Canon (HorizontalChordAlgebra)
open Canon.FiniteType (StrandLoop Skeleton UnframedCircleSum UnframedCircleSeries toChordAlgebra
  toChordSeries horizontalChord ChordSeries ChordSpace ChordWord)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- One horizontal chord between two strands is the official chord. -/
theorem chordSumEquiv_horizontalChord {i j : Fin m} (h : i ≠ j) :
    chordSumEquiv R m (horizontalChord i j) = ChordAlgebra.of R (Fin m) (Diagram.chord i j) := by
  refine (Completion.component_equiv (hφ := chordSumEquiv_mem_degreePart R) 1 _).symm.trans ?_
  rw [ChordSeries.chordFamily, if_neg h]
  refine (congrArg _ (chordSeriesEquiv_singleChord i j)).trans ?_
  rw [CompletedChordAlgebra.component_ofDiagram, degree_chord, if_pos rfl]

/-- A product of horizontal chords is the official product of chords. -/
theorem chordSumEquiv_prod (u : List (Fin m × Fin m)) (hu : ∀ p ∈ u, p.1 ≠ p.2) :
    chordSumEquiv R m (toChordAlgebra (u.map fun p => Canon.chord p.1 p.2).prod) =
      (u.map fun p => ChordAlgebra.of R (Fin m) (Diagram.chord p.1 p.2)).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  rw [Function.comp_apply, Function.comp_apply, toChordAlgebra, HorizontalChordAlgebra.lift_chord,
    chordSumEquiv_horizontalChord (hu p hp)]

/-- A combination of unframed chord diagrams on the circle of the proofs, read in the official space
of unframed chord diagrams. -/
def circleSum : UnframedCircleSum R →ₗ[R] ReducedSpace R 1 :=
  DirectSum.toModule R ℕ _ fun n => Space.ofUnframed 1 n R

/-- The diagrams with `n` chords go to their official classes. -/
theorem circleSum_lof (n : ℕ) (x : ChordSpace R Skeleton.circle n) :
    circleSum (DirectSum.lof R ℕ (fun n => ChordSpace R Skeleton.circle n) n x) =
      Space.ofUnframed 1 n R x :=
  DirectSum.toModule_lof R n x

variable (L : StrandLoop m)

/-- The official closure, without framing, of a combination of chord diagrams along a loop: the
strands are met in the order of the loop, those that it runs up turned upside down. -/
def closeAlong : ChordAlgebra R (Fin m) →ₗ[R] ReducedSpace R 1 :=
  Space.toReduced R 1 ∘ₗ ChordAlgebra.closure R L.strands ∘ₗ
    ChordAlgebra.glue R (fun s => (s, 0)) L.isUp

/-- The sign of a word of chords is the official sign of turning the strands that the loop runs
up. -/
theorem glueSign_prod (u : List (Fin m × Fin m)) (hu : ∀ p ∈ u, p.1 ≠ p.2) :
    glueSign L.isUp (u.map fun p => Diagram.chord p.1 p.2).prod = L.wordSign u := by
  induction u with
  | nil => exact glueSign_one _
  | cons p u ih =>
    rw [List.map_cons, List.prod_cons, glueSign_mul,
      ih fun q hq => hu q (List.mem_cons_of_mem _ hq),
      TurnedChords.glueSign_chord _ (hu p List.mem_cons_self)]
    rfl

omit L in
/-- The letters of a word are those of the word with names. -/
theorem ne_of_mem_label {u : List (Fin m × Fin m)} (hu : ∀ p ∈ u, p.1 ≠ p.2)
    {x : Fin u.length × (Fin m × Fin m)} (hx : x ∈ StrandLoop.label u) : x.2.1 ≠ x.2.2 := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  exact hu _ (List.get_mem u q)

omit L in
/-- Forgetting the names of the letters of a word gives the word. -/
theorem map_label {α : Type*} (f : Fin m × Fin m → α) (u : List (Fin m × Fin m)) :
    (((StrandLoop.label u).map fun x => (x.1.val, x.2)).map fun c => f c.2) = u.map f := by
  conv_rhs => rw [← StrandLoop.map_snd_label u]
  rw [List.map_map, List.map_map]
  rfl

/-- Along a loop every chord of a word is met twice. -/
theorem count_reading (u : List (Fin m × Fin m)) (hu : ∀ p ∈ u, p.1 ≠ p.2) (a : Fin u.length) :
    (L.reading (StrandLoop.label u)).count a = 2 := by
  refine (L.count_flatMap_orient _ a).trans
    ((StrandLoop.sum_count_ends (fun _ hx => ne_of_mem_label hu hx) a).trans ?_)
  rw [StrandLoop.map_fst_label,
    List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange a)]

/-- The value of a loop on a word of chords is the official closure of the product of the
chords. -/
theorem circleSum_wordValue (u : List (Fin m × Fin m)) (hu : ∀ p ∈ u, p.1 ≠ p.2) :
    circleSum (L.wordValue u) =
      closeAlong L (u.map fun p => ChordAlgebra.of R (Fin m) (Diagram.chord p.1 p.2)).prod := by
  set w : Fin 1 → List ℕ := fun _ => (L.reading (StrandLoop.label u)).map Fin.val with hw
  have hcode : IsCode w := fun c x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [Fin.sum_univ_one, hw, List.count_map_of_injective _ _ Fin.val_injective,
      count_reading L u hu a]
  have hleft : circleSum (L.wordValue u) =
      L.wordSign u • Space.toReduced R 1 (Space.of R (OnCircles.mk w hcode)) := by
    rw [StrandLoop.wordValue, StrandLoop.labelledValue, if_pos fun _ hx => ne_of_mem_label hu hx,
      StrandLoop.map_snd_label, map_zsmul]
    refine congrArg _ ((circleSum_lof _ _).trans ((Space.ofUnframed_ofFramed 1 _ R _).trans
      (congrArg _ ?_)))
    rw [← Space.ofWords_of_isCode R hcode]
    refine Space.ofFramed_classOf 1 _ R (Fintype.card_fin _) (fun a => ?_) Fin.val_injective
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      count_reading L u hu a]
  have hright := TurnedChords.closures_turn_prod (R := R) (comp := fun _ : Fin m => (0 : Fin 1))
    (o := fun _ => L.strands) (fun s i => ⟨fun _ => Subsingleton.elim _ _, fun _ => L.mem s⟩)
    (fun _ => L.nodup) L.isUp ((StrandLoop.label u).map fun x => (x.1.val, x.2))
    (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      exact ne_of_mem_label hu hx)
    (by
      rw [List.map_map]
      have := (List.nodup_finRange u.length).map Fin.val_injective
      rw [← StrandLoop.map_fst_label, List.map_map] at this
      exact this) hcode (fun i => by
      rw [hw, StrandLoop.reading, List.map_flatMap]
      refine List.flatMap_congr fun s _ => ?_
      rw [← L.orient_map, StrandLoop.ends, StrandLoop.orient, List.filter_map, List.map_map,
        List.map_map]
      rfl)
  rw [map_label fun p => ChordAlgebra.of R (Fin m) (Diagram.chord p.1 p.2),
    map_label fun p => Diagram.chord p.1 p.2, glueSign_prod L u hu] at hright
  rw [hleft, closeAlong, LinearMap.comp_apply, LinearMap.comp_apply, ← map_zsmul, ← hright,
    ChordAlgebra.closures_eq_closure R L.mem]

omit L in
/-- Products of horizontal chords span the algebra of horizontal chord diagrams. -/
theorem span_range_prod_chord :
    Submodule.span R (Set.range fun u : List (Fin m × Fin m) =>
      (u.map fun p => (Canon.chord p.1 p.2 : HorizontalChordAlgebra R m)).prod) = ⊤ := by
  have h := congrArg (Submodule.map
    (RingQuot.mkAlgHom R (Canon.InfinitesimalBraidRel R m)).toLinearMap)
    (StrandLoop.span_range_prod_ι (R := R) (m := m))
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.2 (RingQuot.mkAlgHom_surjective R _)] at h
  refine Eq.trans (congrArg _ (congrArg Set.range (funext fun u => ?_))) h
  refine Eq.trans ?_ (map_list_prod (RingQuot.mkAlgHom R (Canon.InfinitesimalBraidRel R m)) _).symm
  rw [List.map_map]
  rfl

/-- **Closing strands along a loop agrees**: for every combination of horizontal chord diagrams the
closure along a loop of the proofs is the official one. -/
theorem circleSum_glue (x : HorizontalChordAlgebra R m) :
    circleSum (L.glue x) = closeAlong L (chordSumEquiv R m (toChordAlgebra x)) := by
  refine LinearMap.congr_fun (f := circleSum ∘ₗ L.glue)
    (g := closeAlong L ∘ₗ (chordSumEquiv R m).toLinearMap ∘ₗ toChordAlgebra.toLinearMap)
    (LinearMap.ext_on span_range_prod_chord ?_) x
  rintro _ ⟨u, rfl⟩
  by_cases hu : ∀ p ∈ u, p.1 ≠ p.2
  · exact ((congrArg circleSum (L.glue_prod u)).trans (circleSum_wordValue L u hu)).trans
      (congrArg _ (chordSumEquiv_prod u hu).symm)
  · obtain ⟨p, hp, h⟩ : ∃ p ∈ u, p.1 = p.2 := by simpa using hu
    have h0 : (u.map fun p => (Canon.chord p.1 p.2 : HorizontalChordAlgebra R m)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨p, hp, by rw [h, Canon.chord_self]⟩)
    exact (congrArg _ h0).trans ((map_zero _).trans ((congrArg _ h0).trans (map_zero _)).symm)

omit L in
/-- The terms of a series of unframed chord diagrams on the circle, read in the official space. -/
theorem coe_ofCircleSeries (z : UnframedCircleSeries R) (d : ℕ) :
    (Completed.ofCircleSeries z d : ReducedSpace R 1) =
      circleSum (Canon.GradedCompletion.component d z) := by
  obtain ⟨a, ha⟩ := Canon.GradedCompletion.component_mem d z
  have h : UnframedCircleSeries.component R d z = a := by
    show DirectSum.component R ℕ _ d (Canon.GradedCompletion.component d z) = a
    rw [← ha]
    exact DirectSum.component.lof_self R d a
  rw [← ha]
  exact (congrArg (Space.ofUnframed 1 d R) h).trans (circleSum_lof d a).symm

/-- **Closing series along a loop agrees**: for every series of horizontal chord diagrams the
closure along a loop of the proofs is, without framing, the official closure of the series in which
the strands are joined to one in the order of the loop, those that it runs up turned upside down. -/
theorem ofCircleSeries_glueSeries
    (x : Canon.gradedCompletion (HorizontalChordAlgebra.degree R m)) :
    Completed.ofCircleSeries (L.glueSeries x) =
      Space.Completed.toReduced R 1 (circleClosure R
        (CompletedChordAlgebra.glue R
          (fun s => ((0 : Fin 1), L.strands.length - L.strands.idxOf s)) L.isUp
          (chordSeriesEquiv R m (toChordSeries x)))) := by
  funext d
  apply Subtype.ext
  have hx : GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) d
      (chordSeriesEquiv R m (toChordSeries x)) =
        chordSumEquiv R m (toChordAlgebra (Canon.GradedCompletion.component d x)) :=
    (Completion.component_equiv d _).trans (congrArg _ (Canon.GradedCompletion.component_map ..))
  have h := ChordAlgebra.closures_glue_circlePiece R (comp := fun _ : Fin m => (0 : Fin 1))
    (o := fun _ => L.strands) L.mem L.isUp
      (chordSumEquiv R m (toChordAlgebra (Canon.GradedCompletion.component d x)))
  rw [ChordAlgebra.closures_eq_closure R fun s => List.mem_singleton.2 (Subsingleton.elim s 0),
    ChordAlgebra.closures_eq_closure R L.mem] at h
  rw [coe_ofCircleSeries, StrandLoop.component_glueSeries, circleSum_glue,
    Space.Completed.toReduced_apply, circleClosure_apply, CompletedChordAlgebra.component_glue, hx]
  exact congrArg (Space.toReduced R 1) h.symm

end Published2.Links.StrandLoop
