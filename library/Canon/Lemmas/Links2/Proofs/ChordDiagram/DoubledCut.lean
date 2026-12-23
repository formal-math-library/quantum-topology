/-
The doubled strand of a circle cut open.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Equation
import Canon.Published2.ChordClosure
import Canon.StrandChord.StrandDoubling

/-!
# The doubled strand of a circle cut open

The proofs cut the circle of a chord diagram open and double the strand that they get
(`Canon.FiniteType.CircleChordSum.doubledCut`).  Closing a strand to a circle is a bijection, modulo
the four-term relations, from the chord diagrams on one strand to those on a circle.  The doubled
cut of a combination of chord diagrams on a circle is the official double
(`StrandChord.ChordAlgebra.double`) of the combination on one strand that closes to it, over every
commutative ring.

## Main statements

* `Published2.Links.CircleDoubling.closure_upward`: both ways to close a strand to a circle agree.
* `Published2.Links.CircleDoubling.bijective_closure`: closing a strand is a bijection.
* `Published2.Links.CircleDoubling.chordSumEquiv_doubledCut`: the doubled cut is the double.
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSum CircleChordSum)
open StrandChord StrandChord.Diagram ChordDiagram
open Published2.Links.StrandWords Published2.Links.CircleAlgebra

namespace Published2.Links.CircleDoubling

/-- One strand, closed to a circle that runs through it upwards. -/
def upward : ClosingPattern (Fin 1) 1 := ⟨fun _ => [(0, true)], by decide⟩

/-- The circle meets the letters of the word of the strand in their order. -/
theorem word_ofWords {n : ℕ} {w : Fin 1 → List (Fin n)} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (c : Fin 1) :
    ChordClosure.word (ofWords w) upward.walk c = (w 0).map fun a => (w 0).idxOf a := by
  have hends : ChordClosure.ends (ofWords w) [(0, true)] =
      (List.range (w 0).length).map (Prod.mk 0) := by
    rw [ChordClosure.ends, List.flatMap_singleton, if_pos rfl, count_ofWords hw]
  have hflat : (List.ofFn fun c => ChordClosure.ends (ofWords w) (upward.walk c)).flatten =
      (List.range (w 0).length).map (Prod.mk 0) := by
    rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hends
  rw [ChordClosure.word, hflat]
  show (ChordClosure.ends (ofWords w) [(0, true)]).map _ = _
  rw [hends]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < (w 0).length := by simpa using h2
  have key : ∀ j (hj : j < (w 0).length), (((0 : Fin 1), i) = (0, j) ∨
      s(((0 : Fin 1), i), (0, j)) ∈ (ofWords w).chords) ↔ (w 0)[j] = (w 0)[i] := fun j hj => by
    rw [mk_mem_chords_ofWords hw]
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq,
      Prod.mk.injEq, true_and, ne_eq]
    constructor
    · rintro (rfl | ⟨-, a, h, h'⟩)
      · rfl
      · exact h'.trans h.symm
    · intro h
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr ⟨hij, _, rfl, h⟩
  have hm : (w 0).idxOf (w 0)[i] < (w 0).length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  simp only [List.getElem_map, List.getElem_range, List.findIdx_map]
  refine (List.findIdx_eq (by simpa using hm)).2 ⟨?_, fun j hj => ?_⟩
  · simp only [List.getElem_range, Function.comp_apply, decide_eq_true_eq]
    exact (key _ hm).2 (List.getElem_idxOf hm)
  · simp only [List.getElem_range, Function.comp_apply, decide_eq_false_iff_not]
    intro h
    have h' := List.not_of_lt_findIdx hj
    simp [(key j (hj.trans hm)).1 h] at h'

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Closing a strand of the proofs to a circle is closing it officially along its orientation. -/
theorem closure_upward (x : FramedChordSpace R (Skeleton.strands 1) n) :
    upward.closure R (ofFramed R 1 n x) =
      Space.ofFramed 1 n R (FramedChordSpace.closeUpEquiv x) := by
  refine LinearMap.congr_fun (f := upward.closure R ∘ₗ ofFramed R 1 n)
    (g := Space.ofFramed 1 n R ∘ₗ FramedChordSpace.closeUpEquiv.toLinearMap)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hw := count_strandWord w
  have hsign : ((Raw.points (ofOther (.mk w)).chords).filter fun x =>
      ∃ c, (x.1, false) ∈ upward.walk c) = ∅ :=
    Finset.filter_false_of_mem fun x _ ⟨c, hc⟩ => by simp [upward] at hc
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ofFramed_ofDiagram, ClosingPattern.closure_of,
    hsign, Finset.card_empty, pow_zero, one_smul, LinearEquiv.coe_coe,
    FramedChordSpace.closeUpEquiv_ofDiagram, Canon.FiniteType.ChordDiagram.closeUp_mk,
    ← ChordWord.classOf_word_fin]
  refine Eq.trans ?_ (Space.ofFramed_classOf 1 n R (Fintype.card_fin n)
    (fun a => w.closeUp.count_eq_two a) (f := fun a => (w.word (.inr 0)).idxOf a) ?_).symm
  · exact (Space.ofWords_of_isCode R (ChordClosure.isCode_word upward.sum_count _)).symm.trans
      (congrArg (Space.ofWords R) (funext fun c => word_ofWords hw c))
  · refine fun a b h => (List.idxOf_inj (List.count_pos_iff.1 ?_)).1 h
    have ha := hw a
    rw [Fin.sum_univ_one] at ha
    exact ha ▸ two_pos

variable (R) in
/-- Closing the strand, for finite sums of chord diagrams of the proofs. -/
def closeSum : ChordSum R 1 ≃ₗ[R] CircleChordSum R :=
  DFinsupp.mapRange.linearEquiv fun _ => FramedChordSpace.closeUpEquiv

theorem closeSum_lof (x : FramedChordSpace R (Skeleton.strands 1) n) :
    closeSum R (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 1)) n x) =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n (FramedChordSpace.closeUpEquiv x) :=
  DirectSum.lmap_lof (fun i => (FramedChordSpace.closeUpEquiv (n := i)).toLinearMap) n x

/-- Closing a strand agrees for finite sums. -/
theorem closure_chordSumEquiv (z : ChordSum R 1) :
    upward.closure R (chordSumEquiv R 1 z) = sumEquiv R (closeSum R z) := by
  refine LinearMap.congr_fun (f := upward.closure R ∘ₗ (chordSumEquiv R 1).toLinearMap)
    (g := (sumEquiv R).toLinearMap ∘ₗ (closeSum R).toLinearMap)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => ?_) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply, closeSum_lof]
  refine (congrArg _ (chordSumHom_lof R x)).trans ((closure_upward x).trans ?_)
  exact (DirectSum.toModule_lof (M := FramedChordSpace R Skeleton.circle) R n
    (φ := fun n => Space.ofFramed 1 n R) _).symm

/-- Every combination of chord diagrams on a circle is the closure of exactly one combination of
chord diagrams on one strand. -/
theorem bijective_closure : Function.Bijective (upward.closure R) := by
  have h : (upward.closure R : ChordAlgebra R (Fin 1) → Space R 1) =
      sumEquiv R ∘ closeSum R ∘ (chordSumEquiv R 1).symm := funext fun y => by
    rw [Function.comp_apply, Function.comp_apply, ← closure_chordSumEquiv,
      AlgEquiv.apply_symm_apply]
  rw [h]
  exact (sumEquiv R).bijective.comp ((closeSum R).bijective.comp (chordSumEquiv R 1).symm.bijective)

/-- **The doubled cut of a combination of chord diagrams on a circle is the official double of the
combination on one strand that closes to it.** -/
theorem chordSumEquiv_doubledCut {x : CircleChordSum R} {y : ChordAlgebra R (Fin 1)}
    (h : upward.closure R y = sumEquiv R x) :
    chordSumEquiv R 2 (CircleChordSum.doubledCut R x) = ChordAlgebra.double R 0 y := by
  obtain ⟨z, rfl⟩ := (chordSumEquiv R 1).surjective y
  obtain rfl := (sumEquiv R).injective ((closure_chordSumEquiv z).symm.trans h)
  refine LinearMap.congr_fun (f := (chordSumEquiv R 2).toLinearMap ∘ₗ
      (CircleChordSum.doubledCut R).toLinearMap ∘ₗ (closeSum R).toLinearMap)
    (g := (ChordAlgebra.double R 0).toLinearMap ∘ₗ (chordSumEquiv R 1).toLinearMap)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => ?_) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, closeSum_lof, CircleChordSum.doubledCut_lof,
    LinearEquiv.symm_apply_apply]
  refine (chordSumHom_lof R _).trans ((ofFramed_pullStrands R _ x).trans ?_)
  have hf : (fun _ : Fin 2 => some (0 : Fin 1)) = fun a => some ((0 : Fin 1).predAbove a) :=
    funext fun a => congrArg some (Subsingleton.elim _ _)
  rw [ChordAlgebra.double, hf]
  exact congrArg _ (chordSumHom_lof R x).symm

end Published2.Links.CircleDoubling

end
