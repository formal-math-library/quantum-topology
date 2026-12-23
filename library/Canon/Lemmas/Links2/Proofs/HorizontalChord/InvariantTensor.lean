import Canon.Lemmas.Links2.Proofs.HorizontalChord.Antipode
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Published2.InvariantTensor.ChordValue

/-!
# Values of horizontal chord diagrams at an invariant tensor

The proofs evaluate horizontal chord diagrams on `n` strands, and series of them, in the tensor
power `U(g)^{⊗ n}` of an enveloping algebra, by putting a symmetric invariant tensor in the place of
every chord. Along the isomorphism with the official algebra of horizontal chord diagrams these are
the official values.

## Main statements

* `Published2.Links.HorizontalChord.chordValue_eq`: the value of a diagram.
* `Published2.Links.HorizontalChord.chordSeriesValue_eq`: the value of a series.
-/

noncomputable section

open Canon.FiniteType Published2.Links.ChordDiagram
open scoped TensorProduct

namespace Published2.Links.HorizontalChord

universe u

variable {k g : Type u} [CommRing k] [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g} {n : ℕ}

/-- **The value of a horizontal chord diagram** at a symmetric invariant tensor is the official one,
for every Lie algebra over a commutative ring. -/
theorem chordValue_eq (ht : IsQuasitriangularTensor t) (x : Canon.HorizontalChordAlgebra k n) :
    EnvelopingPower.chordValue ht x =
      InvariantTensor.chordValue ⟨ht.symm, ht.invariant⟩ n (horizontalEquiv k n x) := by
  refine DFunLike.congr_fun (f := EnvelopingPower.chordValue ht) (g := (InvariantTensor.chordValue
    ⟨ht.symm, ht.invariant⟩ n).comp (horizontalEquiv k n).toAlgHom)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) x
  rw [EnvelopingPower.chordValue_chord]
  split_ifs with h
  · rw [h, Canon.chord_self, map_zero]
  · refine Eq.trans ?_ (congrArg (InvariantTensor.chordValue _ n)
      (horizontalEquiv_chord k h)).symm
    refine Eq.trans ?_ (ChordDiagram.HorizontalAlgebra.liftFamily_chord ..).symm
    exact LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl) t

/-- **The value of a series of horizontal chord diagrams** at a symmetric invariant tensor is the
official one. -/
theorem chordSeriesValue_eq (ht : IsQuasitriangularTensor t)
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree k n)) :
    EnvelopingPower.chordSeriesValue ht x =
      InvariantTensor.chordSeriesValue ⟨ht.symm, ht.invariant⟩ n (seriesEquiv k n x) := by
  refine PowerSeries.ext fun d => ?_
  rw [EnvelopingPower.coeff_chordSeriesValue, chordValue_eq]
  exact congrArg (InvariantTensor.chordValue _ n)
    (Completion.component_equiv (hφ := horizontalEquiv_mem_gradedPart k n) d x).symm

end Published2.Links.HorizontalChord
