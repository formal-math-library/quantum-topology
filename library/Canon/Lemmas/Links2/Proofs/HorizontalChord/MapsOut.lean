import Canon.Lemmas.Links2.Proofs.ChordDiagram.InfinitesimalBraid
import Canon.Lemmas.Links2.Proofs.HorizontalChord.Antipode
import Canon.Published2.HorizontalStrandMap

/-!
# Maps out of the algebra of horizontal chord diagrams

The proofs on associators give homomorphisms out of their algebra of horizontal chord diagrams by
the images of the chords, and among them those that replace every strand by parallel copies.  Along
the isomorphism with the official algebra these are the official homomorphisms.

## Main results

* `Published2.Links.HorizontalChord.lift_horizontalEquiv`: the universal property.
* `Published2.Links.HorizontalChord.horizontalEquiv_strandMap`: the maps given by maps of strands.
* `Published2.Links.HorizontalChord.seriesEquiv_strandMapSeries`: the same for series.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram
open Canon.HorizontalChordAlgebra (algHom_ext lift lift_chord strandMap strandMap_chord
  strandMapSeries)

variable (R : Type*) [CommRing R] {m n : ℕ}

/-- **The universal property**: a family of elements with the infinitesimal pure braid relations
gives the same homomorphism. -/
theorem lift_horizontalEquiv {A : Type*} [Semiring A] [Algebra R A] {t : Fin m → Fin m → A}
    (ht : Canon.IsInfinitesimalBraidFamily t) (x : Canon.HorizontalChordAlgebra R m) :
    HorizontalStrandMap.lift R m ⟨t, isInfinitesimalBraidFamily_iff.1 ht⟩ (horizontalEquiv R m x) =
      lift t ht x := by
  let φ := HorizontalStrandMap.lift R m ⟨t, isInfinitesimalBraidFamily_iff.1 ht⟩
  refine DFunLike.congr_fun (f := φ.comp (horizontalEquiv R m).toAlgHom)
    (algHom_ext fun i j => ?_) x
  change φ (horizontalEquiv R m (Canon.chord i j)) = _
  rw [lift_chord]
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero, ht.diag]
  · rw [horizontalEquiv_chord R h]
    exact (dif_neg h).symm.trans (congrFun₂ (congrArg Subtype.val
      ((HorizontalStrandMap.lift R m).symm_apply_apply ⟨t, isInfinitesimalBraidFamily_iff.1 ht⟩))
        i j)

/-- **Maps of strands**: replacing every strand by parallel copies is the official homomorphism. -/
theorem horizontalEquiv_strandMap (f : Fin n → Option (Fin m))
    (x : Canon.HorizontalChordAlgebra R m) :
    horizontalEquiv R n (strandMap f x) =
      HorizontalStrandMap.strandMap R f (horizontalEquiv R m x) := by
  refine DFunLike.congr_fun (f := (horizontalEquiv R n).toAlgHom.comp (strandMap f))
    (g := (HorizontalStrandMap.strandMap R f).comp (horizontalEquiv R m).toAlgHom)
    (algHom_ext fun i j => ?_) x
  change horizontalEquiv R n (strandMap f (Canon.chord i j)) =
    HorizontalStrandMap.strandMap R f (horizontalEquiv R m (Canon.chord i j))
  by_cases h : i = j
  · simp [h]
  · rw [strandMap_chord, Canon.HorizontalChordAlgebra.blockChord, if_neg h,
      horizontalEquiv_chord R h, HorizontalStrandMap.strandMap_chord, map_sum]
    refine Finset.sum_congr rfl fun a _ =>
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
    split_ifs with hab
    · rw [hab, Canon.chord_self, map_zero]
    · exact horizontalEquiv_chord R hab

/-- The same for series of horizontal chord diagrams. -/
theorem seriesEquiv_strandMapSeries (f : Fin n → Option (Fin m))
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    seriesEquiv R n (strandMapSeries f x) =
      HorizontalStrandMap.strandMapSeries R f (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [HorizontalStrandMap.strandMapSeries, GradedCompletion.component_map, seriesEquiv, seriesEquiv,
    Completion.component_equiv, Completion.component_equiv, ← horizontalEquiv_strandMap]
  exact congrArg _ (Canon.GradedCompletion.component_map ..)

end Published2.Links.HorizontalChord

end
