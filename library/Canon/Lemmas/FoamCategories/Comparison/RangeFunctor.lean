/-
A functor to vector spaces extended to direct summands of formal sums.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Pi

/-!
# Direct summands of formal sums read in vector spaces

An additive functor to vector spaces takes a matrix to the linear map of the products, so an
idempotent matrix to a projection: its range is the value at the summand.

* `FoamCat.rangeFunctor`: the extension.
* `FoamCat.rangeFunctorEquiv`: its value at a summand given by a retraction.
-/

universe u v v' w

open CategoryTheory Idempotents

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {C : Type v} [Category.{v'} C] [Preadditive C]
  (F : C ⥤ ModuleCat.{w} k) [F.Additive]

/-- The linear map of a matrix. -/
def sumMap {X Y : Mat_ C} (f : X ⟶ Y) : (∀ i, F.obj (X.X i)) →ₗ[k] ∀ j, F.obj (Y.X j) :=
  LinearMap.pi fun j => ∑ i, (F.map (f i j)).hom ∘ₗ LinearMap.proj i

omit [F.Additive] in
/-- The entries of the linear map. -/
theorem sumMap_apply {X Y : Mat_ C} (f : X ⟶ Y) (x : ∀ i, F.obj (X.X i)) (j : Y.ι) :
    sumMap F f x j = ∑ i, F.map (f i j) (x i) := by
  simp [sumMap]

/-- The identity gives the identity. -/
theorem sumMap_id (X : Mat_ C) : sumMap F (𝟙 X) = LinearMap.id :=
  LinearMap.ext fun x => funext fun j => by
    rw [sumMap_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    · simp

/-- A product gives the composite. -/
theorem sumMap_comp {X Y Z : Mat_ C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sumMap F (f ≫ g) = sumMap F g ∘ₗ sumMap F f :=
  LinearMap.ext fun x => funext fun l => by
    simp only [LinearMap.comp_apply, sumMap_apply, Mat_.comp_apply, Functor.map_sum, map_sum,
      ModuleCat.hom_sum, LinearMap.sum_apply, Functor.map_comp, ModuleCat.comp_apply]
    exact Finset.sum_comm

/-- A sum gives the sum. -/
theorem sumMap_add {X Y : Mat_ C} (f g : X ⟶ Y) : sumMap F (f + g) = sumMap F f + sumMap F g :=
  LinearMap.ext fun x => funext fun j => by
    simp only [LinearMap.add_apply, Pi.add_apply, sumMap_apply, Mat_.add_apply, Functor.map_add,
      ModuleCat.hom_add, Finset.sum_add_distrib]

/-- A morphism of summands keeps their ranges. -/
theorem sumMap_mem_range {P Q : Karoubi (Mat_ C)} (f : P ⟶ Q) (x : ∀ i, F.obj (P.X.X i)) :
    sumMap F f.f x ∈ LinearMap.range (sumMap F Q.p) :=
  ⟨sumMap F f.f x, by rw [← LinearMap.comp_apply, ← sumMap_comp, Karoubi.comp_p]⟩

/-- **The extension to summands of formal sums**: the range of the projection of the idempotent. -/
def rangeFunctor : Karoubi (Mat_ C) ⥤ ModuleCat.{w} k where
  obj P := ModuleCat.of k (LinearMap.range (sumMap F P.p))
  map {P Q} f := ModuleCat.ofHom
    ((sumMap F f.f ∘ₗ Submodule.subtype _).codRestrict _ fun x => sumMap_mem_range F f x.1)
  map_id P := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext <| by
    exact (LinearMap.congr_fun (sumMap_comp F P.p P.p) x).symm.trans (by rw [P.idem]; rfl)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    LinearMap.congr_fun (sumMap_comp F f.f g.f) x.1

instance rangeFunctor_additive : (rangeFunctor F).Additive :=
  ⟨fun {_ _ f g} => ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    LinearMap.congr_fun (sumMap_add F f.f g.f) x.1⟩

/-- The value of a morphism on an element. -/
theorem rangeFunctor_map_val {P Q : Karoubi (Mat_ C)} (f : P ⟶ Q) (x : (rangeFunctor F).obj P) :
    ((rangeFunctor F).map f x).1 = sumMap F f.f x.1 :=
  rfl

/-- **The value at a summand given by a retraction**: a space with maps to and from the product,
one way the identity and the other the projection of the idempotent. -/
def rangeFunctorEquiv (P : Karoubi (Mat_ C)) {M : Type*} [AddCommGroup M] [Module k M]
    (r : (∀ i, F.obj (P.X.X i)) →ₗ[k] M) (s : M →ₗ[k] ∀ i, F.obj (P.X.X i))
    (hrs : ∀ y, r (s y) = y) (hsr : ∀ x, s (r x) = sumMap F P.p x) :
    (rangeFunctor F).obj P ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap (r ∘ₗ Submodule.subtype _)
    (s.codRestrict _ fun y => ⟨s y, by rw [← hsr, hrs]⟩)
    (LinearMap.ext hrs)
    (LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext <| by
      show s (r (sumMap F P.p x)) = sumMap F P.p x
      rw [hsr, ← LinearMap.comp_apply, ← sumMap_comp, P.idem])

omit [F.Additive] in
/-- Entries that are multiples give the multiple of the linear map. -/
theorem sumMap_smul {X Y : Mat_ C} (r : k) (f g : X ⟶ Y)
    (h : ∀ i j, F.map (g i j) = r • F.map (f i j)) : sumMap F g = r • sumMap F f :=
  LinearMap.ext fun x => funext fun j => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, sumMap_apply, h, ModuleCat.hom_smul,
      Finset.smul_sum]

/-- Matrices with multiples as entries act as multiples. -/
theorem rangeFunctor_map_smul {P Q : Karoubi (Mat_ C)} (r : k) (f g : P ⟶ Q)
    (h : ∀ i j, F.map (g.f i j) = r • F.map (f.f i j)) :
    (rangeFunctor F).map g = r • (rangeFunctor F).map f :=
  ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    LinearMap.congr_fun (sumMap_smul F r f.f g.f h) x.1

end FoamCat

end
