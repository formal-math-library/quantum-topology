/-
Values of functions at points with values in rings.
-/
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Values of functions at points with values in rings

A point of a scheme with values in a ring `R` is a morphism from the spectrum of `R`.  A function on
an open in which the point lies has a value in `R`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.valueAt`: the value.
* `FurtherTheory.EquivariantSheaf.isUnit_valueAt_iff`: it is invertible where the function is not
  zero.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {R R' : Type u} [CommRing R] [CommRing R'] {X : Scheme.{u}} {U V : X.Opens}

/-- The value at a point with values in a ring of a function on an open in which the point lies. -/
def valueAt (x : Spec (.of R) ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem top_le_preimage_comp {x : Spec (.of R) ⟶ X} (h : ⊤ ≤ x ⁻¹ᵁ U) (f : R →+* R') :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ x) ⁻¹ᵁ U :=
  fun _ _ => h trivial

/-- The value after a change of the ring. -/
theorem valueAt_comp {x : Spec (.of R) ⟶ X} (h : ⊤ ≤ x ⁻¹ᵁ U) (f : R →+* R') (a : Γ(X, U)) :
    valueAt (Spec.map (CommRingCat.ofHom f) ≫ x) (top_le_preimage_comp h f) a =
      f (valueAt x h a) := by
  have h1 : (Spec.map (CommRingCat.ofHom f) ≫ x).appLE U ⊤ (top_le_preimage_comp h f) ≫
      (Scheme.ΓSpecIso (.of R')).hom =
        (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom f := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (x.appLE U ⊤ h ≫ ·) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)).symm)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (Scheme.ΓSpecIso (.of R')).hom) (Eq.trans ?_
      (congrArg (x.appLE U ⊤ h ≫ ·) (Scheme.Hom.app_eq_appLE _).symm))
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ h le_top).symm
  exact ConcreteCategory.congr_hom h1 a

/-- The value of a restriction. -/
theorem valueAt_map {x : Spec (.of R) ⟶ X} (h : ⊤ ≤ x ⁻¹ᵁ V) (i : V ≤ U) (h' : ⊤ ≤ x ⁻¹ᵁ U)
    (a : Γ(X, U)) : valueAt x h (X.presheaf.map (homOfLE i).op a) = valueAt x h' a :=
  congrArg (Scheme.ΓSpecIso (.of R)).hom
    (ConcreteCategory.congr_hom (x.map_appLE h (homOfLE i).op) a)

theorem valueAt_congr {x y : Spec (.of R) ⟶ X} (e : x = y) (h : ⊤ ≤ x ⁻¹ᵁ U) (a : Γ(X, U)) :
    valueAt x h a = valueAt y (e ▸ h) a := by
  subst e
  rfl

/-- The value at a point is invertible exactly if the point lies in the open where the function is
not zero. -/
theorem isUnit_valueAt_iff {x : Spec (.of R) ⟶ X} (h : ⊤ ≤ x ⁻¹ᵁ U) (a : Γ(X, U)) :
    IsUnit (valueAt x h a) ↔ ⊤ ≤ x ⁻¹ᵁ X.basicOpen a := by
  have h1 : IsUnit (valueAt x h a) ↔ IsUnit (x.appLE U ⊤ h a) :=
    isUnit_map_iff (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv _
  have h2 := Scheme.basicOpen_appLE x ⊤ U h a
  rw [top_inf_eq] at h2
  rw [h1, ← h2]
  exact ⟨fun h3 => (Scheme.basicOpen_of_isUnit _ h3).ge, fun h3 =>
    RingedSpace.isUnit_of_isUnit_germ _ _ _ fun y _ =>
      (Scheme.mem_basicOpen_top _ _ y).1 (h3 trivial)⟩

/-- The values at the tautological point of an affine open. -/
theorem valueAt_fromSpec (hU : IsAffineOpen U) (h : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) (a : Γ(X, U)) :
    valueAt (R := Γ(X, U)) hU.fromSpec h a = a := by
  have h1 : hU.fromSpec.appLE U ⊤ h ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = 𝟙 _ := by
    have h2 : hU.fromSpec.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X, U)).inv := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg (_ ≫ ·) ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)
    rw [h2, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom h1 a

/-- A point with values in a local ring lies in every open that contains the image of the closed
point. -/
theorem top_le_preimage_of_isLocalRing [IsLocalRing R] {x : Spec (.of R) ⟶ X}
    (h : x (IsLocalRing.closedPoint R) ∈ U) : ⊤ ≤ x ⁻¹ᵁ U :=
  ((IsLocalRing.closedPoint_mem_iff (x ⁻¹ᵁ U)).1 h).ge

end FurtherTheory.EquivariantSheaf
