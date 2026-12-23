import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic
import Canon.Lemmas.InfinityCat.LeftAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The box in the cube of subsets

The box open opposite to the end `0` of the last coordinate is the pushout-product of the boundary
of the smaller cube and the end `0` of the interval, so its inclusion is left anodyne.

## Main results

* `InfinityCat.subsetCube.boxZeroIso`: the box as a union of products.
* `InfinityCat.subsetCube.leftAnodyne_boxZero`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A subcomplex pulled back along an isomorphism is isomorphic to it. -/
noncomputable def preimageIso {X Y : SSet.{u}} (e : X ≅ Y) (A : Y.Subcomplex) :
    (A.preimage e.hom : SSet.{u}) ≅ A where
  hom := A.fromPreimage e.hom
  inv := Subcomplex.lift (A.ι ≫ e.inv) (by
    rintro n y hy
    obtain ⟨a, rfl⟩ := hy
    change e.hom.app n (e.inv.app n a.1) ∈ A.obj n
    rw [← NatTrans.comp_app_apply, e.inv_hom_id]
    exact a.2)
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact congrFun (congrArg (fun f : X ⟶ X ↦ (f.app n : _ → _)) e.hom_inv_id) x.1
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact congrFun (congrArg (fun f : Y ⟶ Y ↦ (f.app n : _ → _)) e.inv_hom_id) x.1

namespace subsetCube

/-- The box open opposite to the end `0` as a union of products. -/
noncomputable def boxZeroIso (k : ℕ) :
    (boxZero.{u} k : SSet.{u}) ≅ (boundary.{u} k).unionProd Λ[1, 0] :=
  Subcomplex.eqToIso (boxZero_eq_preimage k) ≪≫ preimageIso (succIso k) _

lemma boxZeroIso_hom_ι (k : ℕ) :
    (boxZeroIso.{u} k).hom ≫ ((boundary k).unionProd Λ[1, 0]).ι =
      (boxZero k).ι ≫ (succIso k).hom :=
  rfl

/-- The inclusion of the box open opposite to the end `0` is left anodyne. -/
theorem leftAnodyne_boxZero (k : ℕ) : leftAnodyne (boxZero.{u} k).ι :=
  (leftAnodyne.arrow_mk_iso_iff (Arrow.isoMk (boxZeroIso k) (succIso k)
    (boxZeroIso_hom_ι k))).2
    (leftAnodyne_pushoutObjObjι (Subcomplex.unionProd.pushoutObjObj (boundary k) Λ[1, 0])
      (leftHornInclusions_le_leftAnodyne _ (.intro (n := 0) 0 (by decide))))

end subsetCube

end InfinityCat
