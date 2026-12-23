import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Instances
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd
import Canon.Lemmas.LanglandsSpectral.SL.KoszulTowerMaps

/-!
# The stages of the Koszul tower are odd cells

The algebra `R[e]` with `d e = g` is an odd cell over `R`; in particular the Koszul algebra of each
power of a cycle of degree zero is one.

## Main results

* `LanglandsSpectral.isOddCell_toAdjoinOdd`: the algebra `R[e]` is an odd cell.
* `LanglandsSpectral.isOddCell_koszulBase`: so is every stage of the Koszul tower.
-/

universe u

open CategoryTheory Opposite CommDGAlgCat DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- `R[e]` is an odd cell over `R`. -/
theorem isOddCell_toAdjoinOdd {B : CommDGAlgCat.{u} k} (F : zeroCycles B) :
    IsOddCell (toAdjoinOdd F).hom F.1 (oddGenerator F) := by
  refine IsOddCell.of_comm F.2.1 (oddGenerator_mem F) (d_oddGenerator F)
    (CommDGAlgCat.OddExtension.ext (B := B) ?_ ?_) ?_
  · change (0 : B.obj.carrier) * 0 = 0
    rw [zero_mul]
  · change (0 : B.obj.carrier) * 1 + 1 * degreeSign B 0 = 0
    rw [map_zero, zero_mul, mul_zero, add_zero]
  · have key : ∀ p : B.obj.carrier × B.obj.carrier,
        (toAdjoinOdd F).hom.toAlgHom p.1 + oddGenerator F * (toAdjoinOdd F).hom.toAlgHom p.2 =
          (⟨p.1, degreeSign B p.2⟩ : CommDGAlgCat.OddExtension B) := fun p => by
      refine CommDGAlgCat.OddExtension.ext (B := B) ?_ ?_
      · change p.1 + 0 * p.2 = p.1
        rw [zero_mul, add_zero]
      · change (0 : B.obj.carrier) + (0 * 0 + 1 * degreeSign B p.2) = degreeSign B p.2
        rw [zero_mul, zero_add, zero_add, one_mul]
    refine Function.bijective_iff_has_inverse.2
      ⟨fun z => ((show CommDGAlgCat.OddExtension B from z).fst,
        degreeSign B (show CommDGAlgCat.OddExtension B from z).snd),
        fun p => ?_, fun z => ?_⟩
    · simp only [key]
      exact Prod.ext rfl (degreeSign_degreeSign p.2)
    · exact (key _).trans
        (CommDGAlgCat.OddExtension.ext (B := B) rfl (degreeSign_degreeSign _))

variable [Algebra ℚ k] (R : (semifreeAlgebras k).Obj) (f : zeroCycles R.1)

/-- Every stage of the Koszul tower of a cycle is an odd cell over the algebra. -/
theorem isOddCell_koszulBase (n : ℕᵒᵖ) :
    ∃ (g : zeroCycles R.1) (e : (koszulObj R f n).1.obj.carrier),
      IsOddCell (koszulBase R f n).hom g.1 e :=
  ⟨_, _, (congrArg (fun t : R.1 ⟶ (koszulObj R f n).1 => IsOddCell t.hom _ _)
    (show koszulBase R f n = toAdjoinOdd (zeroCyclesMap
      ((koszulStage ([] : List (zeroCycles R.1))).base.app (op n.unop)) f ^ n.unop) from
      Category.id_comp _)).mpr (isOddCell_toAdjoinOdd _)⟩

end LanglandsSpectral
