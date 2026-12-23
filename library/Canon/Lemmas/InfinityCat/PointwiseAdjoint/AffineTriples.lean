import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal

/-!
# Initial triples of affine maps

A map is affine when the strict fibre products with the slices under the points of its target
have strongly initial vertices; equivalently, the triples at every point have one.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pointFibreProduct_iff`: fibre products with slices.
* `InfinityCat.exists_isStronglyInitial_slice`: the slice under a vertex starts at it.
* `InfinityCat.LocalComma.exists_initial_arrowTriples`: the initial triples.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open SSet.ArrowRetraction DerivedGeometry

namespace DerivedGeometry

open InfinityCat

/-- The fibre product with the affine of a point has a strongly initial vertex exactly when the
strict fibre product with the slice under that point has one. -/
theorem exists_isStronglyInitial_pointFibreProduct_iff {X Y : SSet.{u}} (f : X ⟶ Y)
    (y : Y _⦋0⦌) :
    (∃ c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌, IsStronglyInitial c) ↔
      ∃ c : (pullback f (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))) _⦋0⦌,
        IsStronglyInitial c := by
  let e := (isPullback_fibreProduct f
    (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))).isoPullback
  exact ⟨fun ⟨_, hc⟩ => ⟨_, (isStronglyInitial_app_iff_of_isIso e.hom _).2 hc⟩,
    fun ⟨_, hc⟩ => ⟨_, (isStronglyInitial_app_iff_of_isIso e.inv _).2 hc⟩⟩

end DerivedGeometry

namespace InfinityCat

/-- A vertex is the end of a strongly initial vertex of the slice under it. -/
theorem exists_isStronglyInitial_slice {X : SSet.{u}} [SSet.Quasicategory X] (x : X _⦋0⦌) :
    ∃ v : (altSlice (SSet.const x : Δ[0] ⟶ X)) _⦋0⦌,
      IsStronglyInitial v ∧ (altSlice.forget _).app _ v = x :=
  ⟨_, HomInitial.isStronglyInitial_identity x, SSet.yonedaEquiv_const x⟩

end InfinityCat

namespace InfinityCat.LocalComma

variable {K Z : SSet.{u}} {z : Z ⟶ K}

/-- **Affine maps have initial triples** under every point. -/
theorem exists_initial_arrowTriples (hz : IsAffineMorphism z) (y : (Δ[0] : SSet.{u}) ⟶ K) :
    ∃ c : (arrowTriples y z) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨x, rfl⟩ : ∃ x, y = SSet.const x :=
    ⟨SSet.yonedaEquiv y, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨v, hv⟩ := hz x
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (pointFibreProduct.pairsIso z x).hom v).2 hv⟩

end InfinityCat.LocalComma
