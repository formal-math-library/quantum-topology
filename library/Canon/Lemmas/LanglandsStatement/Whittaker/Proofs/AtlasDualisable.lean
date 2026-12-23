import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.Operators.Proofs.DualisableMaps
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasUntwisted

/-!
# Pullback on the maps out of dualisable sheaves

Pullback of quasi-coherent sheaves is monoidal and exact, so where it is a homotopy equivalence on
the mapping spaces out of the structure sheaf it is one on those out of every dualisable sheaf.
The sheaves that untwist a twisted cohomology are dualisable, being products of shifted structure
sheaves with invertible ones.

## Main results

* `DerivedGeometry.Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable`: the reduction.
* `LanglandsStatement.isDualisable_untwist`: the untwisting sheaves are dualisable.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullback on maps out of a dualisable sheaf**: if pullback is a homotopy equivalence on the
mapping spaces out of the structure sheaf, it is one on those out of every dualisable sheaf. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_isDualisable {Z Y : Prestack k} (f : Z ⟶ Y)
    (h : ∀ G : (QCoh Y : SSet.{u + 1}) _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (underlyingPullback f) (structureSheaf Y) G))
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hy : IsDualisable (qcohProj Y) y)
    (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback f) y G) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := (isStableCategory_qcoh Y).quasicategory
  have := (isStableCategory_qcoh Z).quasicategory
  refine InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_bijective_map
    (isStableCategory_qcoh Y) (isStableCategory_qcoh Z)
    (preservesSmallColimits_underlyingPullback_field f) (small_horn_two 0) (fun W => ?_) G
  have hO := (isUnitVertex_structureSheaf (k := k) Y).isUnitObject
    (isSymmetricMonoidal_qcohProj hq Y)
  exact bijective_hoFunctor_map_of_isDualisable (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Z)
    (isSymMonFunctor_pullback hq f) hO
    (fun V => by
      obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective V
      exact MappingClass.bijective_map_of_isHomotopyEquivalence _ (h v))
    hy _

end DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- **The untwisting sheaf is dualisable**: a product of the pullback of a shifted unit of the
point with an invertible sheaf. -/
theorem isDualisable_untwist {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    {n : ℤ} {w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
      (Prestack.structureSheaf (Prestack.point k)) w)
    {y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hy : IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
        Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y)) :
    IsDualisable (Prestack.qcohProj Z) y := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact hy.isDualisable hq (isDualisable_map (C := Prestack.qcohMonoidal hq (Prestack.point k))
    (D := Prestack.qcohMonoidal hq Z) (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Z))
    (isDualisable_shift_point hw)) (hx.isDualisable_inverse hq)

end LanglandsStatement

end
