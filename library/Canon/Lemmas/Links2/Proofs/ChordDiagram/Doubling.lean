/-
Doubling the circle of a chord diagram, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Strand
import Canon.Published2.ChordCabling

/-!
# Doubling the circle

The proofs cut the circle of a chord diagram, replace its strand by two, and join these one after
the other into one circle.  This is the official connected cabling operation `ψ²`, for the connected
covering with two sheets.

## Main statements

* `Published2.Links.CircleAlgebra.connectedCabling_ofFramed`: for diagrams with `n` chords.
* `Published2.Links.CircleAlgebra.connectedCabling_sumEquiv`: for the algebra of all diagrams.
-/

noncomputable section

open ChordDiagram (Space OnCircles IsCode otherWords)
open Canon.FiniteType (Skeleton FramedChordSpace ChordWord CircleChordSum twoSplits)

namespace Published2.Links.CircleAlgebra

open ChordCabling

/-- The lifts of a word to two sheets are its splittings into two words. -/
theorem liftSum_two {α M : Type*} [AddCommMonoid M] (l : List α) (G : List α → List α → M) :
    liftSum l (fun L => G (onSheet (p := 2) L 0) (onSheet L 1)) =
      ((twoSplits l).map fun q => G q.1 q.2).sum := by
  induction l generalizing G with
  | nil => simp [twoSplits, onSheet]
  | cons a l ih =>
    rw [liftSum_cons, Fin.sum_univ_two, twoSplits, Multiset.map_bind, Multiset.sum_bind]
    have h := congrArg₂ (· + ·) (ih fun u v => G (a :: u) v) (ih fun u v => G u (a :: v))
    simpa [onSheet, ← Multiset.sum_map_add] using h

variable (R : Type*) [CommRing R]

/-- The connected cabling of the class of a diagram given by words. -/
theorem connectedCabling_ofWords {k : ℕ} (i : Fin k) (p : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    connectedCabling R i p (Space.ofWords R w) = coverSum R i p w := by
  rw [Space.ofWords_of_isCode R hw]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact lift_coverSum_mk R i p hw

/-- **Doubling the circle of a diagram with `n` chords is the operation `ψ²`.** -/
theorem connectedCabling_ofFramed (n : ℕ) (x : FramedChordSpace R Skeleton.circle n) :
    connectedCabling R 0 2 (Space.ofFramed 1 n R x) =
      Space.ofFramed 1 n R (FramedChordSpace.doubling R n x) := by
  refine LinearMap.congr_fun (f := connectedCabling R 0 2 ∘ₗ Space.ofFramed 1 n R)
    (g := Space.ofFramed 1 n R ∘ₗ FramedChordSpace.doubling R n)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  set l := w.word (.inl 0) with hl
  have hw : ∀ a, l.count a = 2 := fun a => by simpa using w.count_eq_two a
  have hword : w.word = fun _ => l := funext fun c => by
    rcases c with c | c
    · rw [Subsingleton.elim c 0]
    · exact c.elim0
  have hof : ∀ u : List (Fin n), (∀ a, u.count a = 2) →
      Space.ofFramed 1 n R (ChordWord.classOf R n fun _ => u) =
        Space.ofWords R fun _ => u.map Fin.val := fun u hu =>
    Space.ofFramed_classOf 1 n R (Fintype.card_fin n) (fun a => by
      rw [ChordDiagram.sum_circles, Fin.sum_univ_one, hu a]) Fin.val_injective
  have hcode : IsCode fun _ : Fin 1 => l.map Fin.val := fun c a ha => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    rw [Fin.sum_univ_one, List.count_map_of_injective _ _ Fin.val_injective, hw]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ChordWord.classOf_word_fin, hword,
    FramedChordSpace.doubling_classOf (Fintype.card_fin n) hw, map_multiset_sum, Multiset.map_map,
    hof l hw, connectedCabling_ofWords R 0 2 hcode, coverSum_eq]
  refine (liftSum_congr fun L _ => ?_).trans ((liftSum_two (l.map Fin.val) fun u v =>
    Space.ofWords R (Function.update (fun _ : Fin 1 => l.map Fin.val) 0 (u ++ v))).trans ?_)
  · exact congrArg (fun u => Space.ofWords R (Function.update _ _ u))
      (by simp [sheetWord, onSheet, List.range_succ])
  rw [Canon.FiniteType.twoSplits_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
  refine Eq.trans ?_ (hof (q.1 ++ q.2) fun a =>
    (Canon.FiniteType.count_of_mem_twoSplits hq a).trans (hw a)).symm
  refine congrArg (Space.ofWords R) (funext fun c => ?_)
  rw [Subsingleton.elim c 0, Function.update_self, List.map_append]
  rfl

/-- **Doubling the circle is the operation `ψ²`** on the algebra of all chord diagrams on a
circle. -/
theorem connectedCabling_sumEquiv (x : CircleChordSum R) :
    connectedCabling R 0 2 (sumEquiv R x) = sumEquiv R (CircleChordSum.doubling R x) := by
  refine LinearMap.congr_fun (f := connectedCabling R 0 2 ∘ₗ (sumEquiv R).toLinearMap)
    (g := (sumEquiv R).toLinearMap ∘ₗ CircleChordSum.doubling R)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => ?_) x
  have h : ∀ y : FramedChordSpace R Skeleton.circle n, sumEquiv R
      (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n y) = Space.ofFramed 1 n R y :=
    fun y => DirectSum.toModule_lof R n y
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [CircleChordSum.doubling_lof, h, h, connectedCabling_ofFramed]

end Published2.Links.CircleAlgebra
