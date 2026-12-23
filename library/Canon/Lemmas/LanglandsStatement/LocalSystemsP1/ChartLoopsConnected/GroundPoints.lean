import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingFibration
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates

/-!
# Points over the ground ring

A vertex of the maps out of the resolution of an algebra `H` into the ground ring is the map of a
rational point of `H`: such a map kills the elements of non-zero degree and the boundaries.

## Main results

* `DerivedGeometry.exists_eq_homVertex_resolutionPointMap`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]

/-- A map from the resolution to the ground ring kills the kernel of the projection. -/
theorem apply_eq_zero_of_resolutionProj
    (g : semifreeResolution (CommDGAlgCat.ofAlgebra k H) ⟶ groundAlgebra k)
    (x : (semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.carrier)
    (hx : (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom x = 0) :
    g.hom.toAlgHom x = 0 := by
  classical
  let P := resolutionProj (CommDGAlgCat.ofAlgebra k H)
  let x₀ := (decompose (semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.deg x 0 :
    (semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.carrier)
  have h₀ : g.hom.toAlgHom x₀ = g.hom.toAlgHom x := by
    refine (CommDGAlgCat.map_decompose g x 0).trans ?_
    exact decompose_of_mem_same _ (show g.hom.toAlgHom x ∈ groundDeg k 0 by simp [groundDeg])
  have hP : P.hom.toAlgHom x₀ = 0 := by
    refine (CommDGAlgCat.map_decompose P x 0).trans ?_
    rw [hx, decompose_zero]
    rfl
  have hd : (semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.d x₀ = 0 :=
    eq_zero_of_neg_resolution H (by omega)
      ((semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.d_mem (Subtype.prop _))
  obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive _ x₀ hP hd
  rw [← h₀, ← hc, g.hom.map_d]
  rfl

/-- A map from the resolution to the ground ring is that of a rational point. -/
theorem exists_eq_resolutionPointMap
    (g : semifreeResolution (CommDGAlgCat.ofAlgebra k H) ⟶ groundAlgebra k) :
    ∃ εH : H →ₐ[k] k, g = resolutionPointMap εH (groundAlgebra k) := by
  let R := semifreeResolution (CommDGAlgCat.ofAlgebra k H)
  let P : R.obj.carrier →ₐ[k] H := (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom
  let G : R.obj.carrier →ₐ[k] k := g.hom.toAlgHom
  have hP : Function.Surjective P := surjective_resolutionProj _ fun m hm a ha =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha
  choose s hs using hP
  have key : ∀ x, G (s (P x)) = G x := fun x =>
    sub_eq_zero.1 ((map_sub G _ _).symm.trans
      (apply_eq_zero_of_resolutionProj g _ ((map_sub P _ _).trans (sub_eq_zero.2 (hs _)))))
  let εH : H →ₐ[k] k :=
    { toFun := fun h => G (s h)
      map_one' := by rw [← map_one P, key, map_one]
      map_mul' := fun a b => by
        conv_lhs => rw [← hs a, ← hs b, ← map_mul P, key, map_mul]
      map_zero' := by rw [← map_zero P, key, map_zero]
      map_add' := fun a b => by
        conv_lhs => rw [← hs a, ← hs b, ← map_add P, key, map_add]
      commutes' := fun c => by rw [← P.commutes, key, G.commutes] }
  refine ⟨εH, ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))⟩
  exact (key x).symm.trans (resolutionPointMap_apply εH (groundAlgebra k) x).symm

/-- **A point over the ground ring is a rational point.** -/
theorem exists_eq_homVertex_resolutionPointMap
    (u : (mapsUnderForms (semifreeResolution (CommDGAlgCat.ofAlgebra k H)) (groundAlgebra k) :
      SSet.{u}) _⦋0⦌) :
    ∃ εH : H →ₐ[k] k, u = homVertex (resolutionPointMap εH (groundAlgebra k)) := by
  obtain ⟨εH, hε⟩ := exists_eq_resolutionPointMap
    (mapsUnderFormsEquiv _ _ (op ⦋0⦌) u ≫ pointValue (groundAlgebra k))
  refine ⟨εH, (mapsUnderFormsEquiv _ _ (op ⦋0⦌)).injective ?_⟩
  rw [homVertex, Equiv.apply_symm_apply, ← hε, Category.assoc, pointValue_comp_constants]
  exact (Category.comp_id _).symm

end DerivedGeometry

end
