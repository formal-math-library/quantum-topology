/-
Frobenius algebras as objects of the category of modules and as rings with a coproduct.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Frobenius.ModuleCatObject
import Canon.Other.Proofs.Category.Frobenius.Basic
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Ring.Ext

/-!
# Two descriptions of Frobenius algebras

A Frobenius algebra over a commutative ring `k` can be described as an object of the category of
`k`-modules with a multiplication and a comultiplication (`Canon.FrobeniusAlgebra`), or as a ring
with the structures of an algebra and of a coalgebra over `k` (`FrobeniusAlgebra`). Over a field, a
commutative Frobenius algebra (`Canon.CommFrobeniusAlgebra`) is also a finite-dimensional algebra
with a linear form whose kernel contains no nonzero ideal (`CommFrobeniusAlgebra`). This file
identifies the descriptions, together with their homomorphisms.

## Main results

* `isFrobeniusHom`: `Canon.IsFrobeniusHom` and `CategoryTheory.IsFrobeniusHom` are the same property
  of a morphism of Frobenius objects; `frobeniusObjEquiv` identifies the Frobenius objects.
* `frobeniusAlgebra`: the functor `toFrobAlgCat` from `Canon.FrobeniusAlgebra k` to the rings with
  `FrobeniusAlgebra k` is bijective on objects and on morphisms. It keeps the structure maps.
* `commFrobeniusAlgebra`: over a field, the functor `toForm` from `Canon.CommFrobeniusAlgebra` to
  `CommFrobeniusAlgebra` is bijective on objects and on morphisms. It keeps the product, and the
  counit becomes the linear form.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj TensorProduct

noncomputable section

namespace Published.Links.Frobenius

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A Frobenius object `FrobeniusObj X` is a monoid and a comonoid structure on `X` with
`Canon.IsFrobeniusObj X`. -/
def frobeniusObjEquiv (X : C) :
    FrobeniusObj X ≃ {s : MonObj X × ComonObj X //
      letI := s.1
      letI := s.2
      Canon.IsFrobeniusObj X} where
  toFun F := ⟨(F.toMonObj, F.toComonObj),
    { comul_right_mul := (FrobeniusObj.mul_comul' X).symm
      comul_left_mul := (FrobeniusObj.mul_comul X).symm }⟩
  invFun s :=
    letI := s.1.1
    letI := s.1.2
    haveI := s.2
    { mul_comul := (Canon.IsFrobeniusObj.comul_left_mul X).symm
      mul_comul' := (Canon.IsFrobeniusObj.comul_right_mul X).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Homomorphisms of Frobenius objects.** A morphism between Frobenius objects satisfies
`Canon.IsFrobeniusHom` if and only if it satisfies `CategoryTheory.IsFrobeniusHom`: both say that it
is a homomorphism of monoids and of comonoids. -/
theorem isFrobeniusHom {M N : C} [FrobeniusObj M] [FrobeniusObj N] (f : M ⟶ N) :
    Canon.IsFrobeniusHom f ↔ CategoryTheory.IsFrobeniusHom f :=
  ⟨fun h => { toIsMonHom := h.toIsMonHom, toIsComonHom := h.toIsComonHom },
    fun h => { toIsMonHom := h.toIsMonHom, toIsComonHom := h.toIsComonHom }⟩

end Objects

/-- The rings with an algebra and a coalgebra structure over `k` that satisfy the Frobenius law
`FrobeniusAlgebra k`. -/
structure FrobAlgCat (k : Type u) [CommRing k] where
  /-- The underlying type. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  [coalgebra : Coalgebra k carrier]
  [frobenius : FrobeniusAlgebra k carrier]

namespace FrobAlgCat

variable {k : Type u} [CommRing k]

instance (A : FrobAlgCat k) : Ring A.carrier := A.ring

instance (A : FrobAlgCat k) : Algebra k A.carrier := A.algebra

instance (A : FrobAlgCat k) : Coalgebra k A.carrier := A.coalgebra

instance (A : FrobAlgCat k) : FrobeniusAlgebra k A.carrier := A.frobenius

/-- The morphisms are the linear maps that preserve product, unit, coproduct and counit. -/
instance : Category (FrobAlgCat k) where
  Hom A B := A.carrier →ₐc[k] B.carrier
  id A := BialgHom.id k A.carrier
  comp f g := g.comp f

/-- A Frobenius algebra is determined by its ring, the scalars and the counit. -/
theorem mk_eq_mk {A : Type u} {r r' : Ring A} {a : letI := r; Algebra k A}
    {a' : letI := r'; Algebra k A} {c : letI := r; letI := a; Coalgebra k A}
    {c' : letI := r'; letI := a'; Coalgebra k A}
    {h : letI := r; letI := a; letI := c; FrobeniusAlgebra k A}
    {h' : letI := r'; letI := a'; letI := c'; FrobeniusAlgebra k A} (hr : r = r')
    (ha : ∀ x : k, (letI := r; letI := a; algebraMap k A x) =
      (letI := r'; letI := a'; algebraMap k A x))
    (hc : ∀ x : A, c.counit x = c'.counit x) :
    @mk k _ A r a c h = @mk k _ A r' a' c' h' := by
  subst hr
  obtain rfl := Algebra.algebra_ext a a' ha
  obtain rfl := FrobeniusAlgebra.coalgebra_eq_of_counit_eq c c' h h' (LinearMap.ext hc)
  rfl

end FrobAlgCat

variable {k : Type u} [CommRing k]

section Structure

variable (A : Canon.FrobeniusAlgebra k)

/-- The ring structure of a Frobenius algebra in the category of modules. -/
abbrev ring : Ring A.X := ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing A.X

/-- The algebra structure of a Frobenius algebra in the category of modules. -/
abbrev algebra : letI := ring A; Algebra k A.X :=
  ModuleCat.MonModuleEquivalenceAlgebra.Algebra_of_Mon_ A.X

/-- The coalgebra structure of a Frobenius algebra in the category of modules. -/
abbrev coalgebra : letI := ring A; letI := algebra A; Coalgebra k A.X :=
  letI := ring A
  letI := algebra A
  { comul := Δ[A.X].hom
    counit := ε[A.X].hom
    coassoc := ModuleCat.hom_ext_iff.mp (ComonObj.comul_assoc A.X).symm
    rTensor_counit_comp_comul := ModuleCat.hom_ext_iff.mp (ComonObj.counit_comul A.X)
    lTensor_counit_comp_comul := ModuleCat.hom_ext_iff.mp (ComonObj.comul_counit A.X) }

/-- The product of the ring is the multiplication of the object. -/
theorem mul'_eq : letI := ring A; letI := algebra A; LinearMap.mul' k A.X = μ[A.X].hom :=
  TensorProduct.ext' fun _ _ => rfl

/-- The algebra and the coalgebra structure satisfy the Frobenius law. -/
theorem frobenius :
    letI := ring A
    letI := algebra A
    letI := coalgebra A
    FrobeniusAlgebra k A.X :=
  letI := ring A
  letI := algebra A
  letI := coalgebra A
  have := A.isFrobenius
  { comul_comp_mul_eq_rTensor := by
      rw [mul'_eq]
      exact (ModuleCat.hom_ext_iff.mp (Canon.IsFrobeniusObj.comul_right_mul A.X)).symm
    comul_comp_mul_eq_lTensor := by
      rw [mul'_eq]
      exact (ModuleCat.hom_ext_iff.mp (Canon.IsFrobeniusObj.comul_left_mul A.X)).symm }

end Structure

/-- The linear map of a homomorphism of Frobenius algebras preserves the four structure maps. -/
abbrev toBialgHom {A B : Canon.FrobeniusAlgebra k} (f : A ⟶ B) :
    letI := ring A
    letI := algebra A
    letI := coalgebra A
    letI := ring B
    letI := algebra B
    letI := coalgebra B
    A.X →ₐc[k] B.X :=
  letI := ring A
  letI := algebra A
  letI := coalgebra A
  letI := ring B
  letI := algebra B
  letI := coalgebra B
  have := f.isFrobeniusHom_hom
  { toLinearMap := f.hom.hom
    counit_comp := ModuleCat.hom_ext_iff.mp (IsComonHom.hom_counit f.hom)
    map_comp_comul := (ModuleCat.hom_ext_iff.mp (IsComonHom.hom_comul f.hom)).symm
    map_one' := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsMonHom.one_hom f.hom)) (1 : k)
    map_mul' := fun x y =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsMonHom.mul_hom f.hom)) (x ⊗ₜ y) }

/-- The functor that sends a Frobenius algebra in the category of modules to its module, as a ring
with a coproduct and a counit. -/
def toFrobAlgCat : Canon.FrobeniusAlgebra k ⥤ FrobAlgCat k where
  obj A :=
    letI := ring A
    letI := algebra A
    letI := coalgebra A
    haveI := frobenius A
    ⟨A.X⟩
  map f := toBialgHom f

section Values

variable (A : Canon.FrobeniusAlgebra k)

/-- The product of the ring is the multiplication of the object. -/
theorem toFrobAlgCat_mul : LinearMap.mul' k (toFrobAlgCat.obj A).carrier = μ[A.X].hom := mul'_eq A

/-- The scalars in the ring are given by the unit of the object. -/
theorem toFrobAlgCat_unit : Algebra.linearMap k (toFrobAlgCat.obj A).carrier = η[A.X].hom := rfl

/-- The coproduct is the comultiplication of the object. -/
theorem toFrobAlgCat_comul :
    Coalgebra.comul (R := k) (A := (toFrobAlgCat.obj A).carrier) = Δ[A.X].hom := rfl

/-- The counit is the counit of the object. -/
theorem toFrobAlgCat_counit :
    Coalgebra.counit (R := k) (A := (toFrobAlgCat.obj A).carrier) = ε[A.X].hom := rfl

variable {A} in
/-- A morphism keeps its values. -/
theorem toFrobAlgCat_map_apply {B : Canon.FrobeniusAlgebra k} (f : A ⟶ B) (a : A.X) :
    (show (toFrobAlgCat.obj A).carrier →ₐc[k] (toFrobAlgCat.obj B).carrier from
      toFrobAlgCat.map f) a = f.hom a := rfl

end Values

/-- The object of the category of modules given by a ring with `FrobeniusAlgebra k`. -/
abbrev ofFrobAlgCat (A : FrobAlgCat k) : Canon.FrobeniusAlgebra k :=
  letI := ModuleCat.monObjOfAlgebra k A.carrier
  letI := ModuleCat.comonObjOfCoalgebra k A.carrier
  { X := ModuleCat.of k A.carrier
    isFrobenius := ⟨ModuleCat.mul_comul'_of_frobeniusAlgebra.symm,
      ModuleCat.mul_comul_of_frobeniusAlgebra.symm⟩ }

/-- A Frobenius algebra in the category of modules is recovered from its ring and its coproduct. -/
theorem ofFrobAlgCat_toFrobAlgCat (A : Canon.FrobeniusAlgebra k) :
    ofFrobAlgCat (toFrobAlgCat.obj A) = A := by
  obtain @⟨X, m, c, h⟩ := A
  have key : ∀ (m' : MonObj X) (h' : @Canon.IsFrobeniusObj _ _ _ X m' c), m' = m →
      @Canon.FrobeniusAlgebra.mk k _ X m' c h' = @Canon.FrobeniusAlgebra.mk k _ X m c h := by
    rintro _ _ rfl
    rfl
  exact key _ _ (MonObj.ext _ _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)))

/-- A ring with `FrobeniusAlgebra k` is recovered from its object of the category of modules. -/
theorem toFrobAlgCat_ofFrobAlgCat (A : FrobAlgCat k) : toFrobAlgCat.obj (ofFrobAlgCat A) = A :=
  FrobAlgCat.mk_eq_mk (Ring.ext rfl rfl) (fun _ => rfl) fun _ => rfl

/-- **Frobenius algebras.** The Frobenius algebras `Canon.FrobeniusAlgebra k` in the category of
modules are the rings with `FrobeniusAlgebra k`, and their morphisms are the maps that preserve
product, unit, coproduct and counit: the functor `toFrobAlgCat` is bijective on objects and on
morphisms. -/
theorem frobeniusAlgebra (k : Type u) [CommRing k] :
    Function.Bijective (toFrobAlgCat (k := k)).obj ∧
      ∀ A B, Function.Bijective ((toFrobAlgCat (k := k)).map (X := A) (Y := B)) := by
  refine ⟨Function.bijective_iff_has_inverse.2
    ⟨ofFrobAlgCat, ofFrobAlgCat_toFrobAlgCat, toFrobAlgCat_ofFrobAlgCat⟩, fun A B =>
    ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · change toBialgHom f = toBialgHom g at h
    exact Canon.FrobeniusAlgebra.hom_ext
      (ModuleCat.hom_ext (LinearMap.ext fun a => DFunLike.congr_fun h a))
  · change (toFrobAlgCat.obj A).carrier →ₐc[k] (toFrobAlgCat.obj B).carrier at g
    have h : Canon.IsFrobeniusHom (X := A.X) (Y := B.X) (ModuleCat.ofHom g.toLinearMap) :=
      { one_hom := ModuleCat.hom_ext (LinearMap.ext fun r => AlgHomClass.commutes g r)
        mul_hom := ModuleCat.hom_ext (TensorProduct.ext' fun a b =>
          map_mul (M := (toFrobAlgCat.obj A).carrier) g a b)
        hom_counit := ModuleCat.hom_ext g.toCoalgHom.counit_comp
        hom_comul := ModuleCat.hom_ext g.toCoalgHom.map_comp_comul.symm }
    exact ⟨⟨ModuleCat.ofHom g.toLinearMap⟩, rfl⟩

section Commutative

variable {K : Type u} [Field K]

/-- The commutative ring structure of a commutative Frobenius algebra in the category of modules. -/
abbrev commRing (A : Canon.CommFrobeniusAlgebra K) : CommRing A.obj.X :=
  { ring A.obj with
    mul_comm := fun a b =>
      have : IsCommMonObj A.obj.X := A.property
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm A.obj.X)) (b ⊗ₜ[K] a) }

/-- The ring of a commutative Frobenius algebra in the category of vector spaces, with the counit as
linear form. -/
def withCounit (A : Canon.CommFrobeniusAlgebra K) : CommFrobeniusAlgebra.{u, u} K :=
  letI := commRing A
  letI := algebra A.obj
  letI := coalgebra A.obj
  haveI := frobenius A.obj
  { carrier := A.obj.X
    form := ε[A.obj.X].hom
    isFrobeniusForm := ⟨FrobeniusAlgebra.moduleFinite K A.obj.X,
      fun I h => FrobeniusAlgebra.ideal_eq_bot_of_counit_eq_zero I h⟩ }

/-- A homomorphism of commutative Frobenius algebras is an isomorphism of algebras that preserves
the counit. -/
def toHom {A B : Canon.CommFrobeniusAlgebra K} (f : A ⟶ B) :
    CommFrobeniusAlgebra.Hom (withCounit A) (withCounit B) where
  toAlgEquiv :=
    letI := commRing A
    letI := algebra A.obj
    letI := coalgebra A.obj
    letI := commRing B
    letI := algebra B.obj
    letI := coalgebra B.obj
    haveI := frobenius A.obj
    haveI := frobenius B.obj
    AlgEquiv.ofBijective (AlgHomClass.toAlgHom (toBialgHom f.hom))
      (FrobeniusAlgebra.bialgHom_bijective (toBialgHom f.hom))
  form_apply a := LinearMap.congr_fun (toBialgHom f.hom).counit_comp a

/-- The functor that sends a commutative Frobenius algebra in the category of vector spaces to its
ring, with the counit as linear form. -/
def toForm : Canon.CommFrobeniusAlgebra K ⥤ CommFrobeniusAlgebra.{u, u} K where
  obj := withCounit
  map f := toHom f
  map_id _ := CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext fun _ => rfl)
  map_comp _ _ := CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext fun _ => rfl)

/-- The product is the multiplication of the object. -/
theorem toForm_mul (A : Canon.CommFrobeniusAlgebra K) :
    LinearMap.mul' K (toForm.obj A) = μ[A.obj.X].hom := mul'_eq A.obj

/-- The scalars are given by the unit of the object. -/
theorem toForm_unit (A : Canon.CommFrobeniusAlgebra K) :
    Algebra.linearMap K (toForm.obj A) = η[A.obj.X].hom := rfl

/-- The linear form is the counit of the object. -/
theorem toForm_form (A : Canon.CommFrobeniusAlgebra K) : (toForm.obj A).form = ε[A.obj.X].hom := rfl

/-- A morphism keeps its values. -/
theorem toForm_map_apply {A B : Canon.CommFrobeniusAlgebra K} (f : A ⟶ B) (a : A.obj.X) :
    (toForm.map f).toAlgEquiv a = f.hom.hom a := rfl

/-- A linear form whose kernel contains no nonzero ideal is the counit of a coproduct. -/
theorem exists_coalgebra (B : CommFrobeniusAlgebra.{u, u} K) :
    ∃ c : Coalgebra K B, c.counit = B.form ∧ FrobeniusAlgebra K B :=
  have := B.isFrobeniusForm.finite
  FrobeniusAlgebra.exists_coalgebra_of_form B.form fun a ha =>
    Ideal.span_singleton_eq_bot.1 <|
      B.isFrobeniusForm.eq_bot_of_le_ker (Ideal.span {a}) fun x hx => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        exact ha b

/-- The coproduct of an algebra with a linear form whose kernel contains no nonzero ideal. -/
abbrev withCoproduct (B : CommFrobeniusAlgebra.{u, u} K) : FrobAlgCat K :=
  letI := (exists_coalgebra B).choose
  haveI := (exists_coalgebra B).choose_spec.2
  ⟨B⟩

/-- The object of the category of vector spaces given by an algebra with a linear form whose kernel
contains no nonzero ideal. -/
abbrev ofForm (B : CommFrobeniusAlgebra.{u, u} K) : Canon.CommFrobeniusAlgebra K :=
  ⟨ofFrobAlgCat (withCoproduct B), ModuleCat.isCommMonObj_iff.2 (mul_comm (G := B))⟩

/-- A commutative Frobenius algebra in the category of vector spaces is recovered from its product
and its counit. -/
theorem ofForm_toForm (A : Canon.CommFrobeniusAlgebra K) : ofForm (toForm.obj A) = A := by
  have h : withCoproduct (toForm.obj A) = toFrobAlgCat.obj A.obj :=
    FrobAlgCat.mk_eq_mk rfl (fun _ => rfl)
      (LinearMap.congr_fun (exists_coalgebra (toForm.obj A)).choose_spec.1)
  exact ObjectProperty.FullSubcategory.ext
    ((congrArg ofFrobAlgCat h).trans (ofFrobAlgCat_toFrobAlgCat A.obj))

/-- An algebra with a linear form is determined by its ring, the scalars and the form. -/
theorem mk_eq_mk {A : Type u} {r r' : CommRing A} {a : letI := r; Algebra K A}
    {a' : letI := r'; Algebra K A} {f : letI := r; letI := a; A →ₗ[K] K}
    {f' : letI := r'; letI := a'; A →ₗ[K] K}
    {h : letI := r; letI := a; f.IsFrobeniusForm} {h' : letI := r'; letI := a'; f'.IsFrobeniusForm}
    (hr : r = r')
    (ha : ∀ x : K, (letI := r; letI := a; algebraMap K A x) =
      (letI := r'; letI := a'; algebraMap K A x))
    (hf : ∀ x : A, f x = f' x) :
    @CommFrobeniusAlgebra.mk K _ A r a f h = @CommFrobeniusAlgebra.mk K _ A r' a' f' h' := by
  subst hr
  obtain rfl := Algebra.algebra_ext a a' ha
  obtain rfl := LinearMap.ext hf
  rfl

/-- An algebra with a linear form is recovered from its object of the category of vector spaces. -/
theorem toForm_ofForm (B : CommFrobeniusAlgebra.{u, u} K) : toForm.obj (ofForm B) = B :=
  mk_eq_mk (CommRing.ext rfl rfl) (fun _ => rfl)
    (LinearMap.congr_fun (exists_coalgebra B).choose_spec.1)

/-- **Commutative Frobenius algebras over a field.** The commutative Frobenius algebras
`Canon.CommFrobeniusAlgebra K` in the category of vector spaces are the algebras with a linear form
of `CommFrobeniusAlgebra K`, and their morphisms are the isomorphisms of algebras that preserve the
form: the functor `toForm` is bijective on objects and on morphisms. -/
theorem commFrobeniusAlgebra (K : Type u) [Field K] :
    Function.Bijective (toForm (K := K)).obj ∧
      ∀ A B, Function.Bijective ((toForm (K := K)).map (X := A) (Y := B)) := by
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨ofForm, ofForm_toForm, toForm_ofForm⟩, fun A B =>
    ⟨fun f g h => ?_, fun g => ?_⟩⟩
  · change toHom f = toHom g at h
    exact ObjectProperty.hom_ext _ (Canon.FrobeniusAlgebra.hom_ext (ModuleCat.hom_ext
      (LinearMap.ext (AlgEquiv.congr_fun (congrArg CommFrobeniusAlgebra.Hom.toAlgEquiv h)))))
  · change CommFrobeniusAlgebra.Hom (withCounit A) (withCounit B) at g
    let e : (toFrobAlgCat.obj A.obj).carrier ≃ₐ[K] (toFrobAlgCat.obj B.obj).carrier := g.toAlgEquiv
    obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e g.form_apply
    obtain ⟨φ, rfl⟩ := ((frobeniusAlgebra K).2 A.obj B.obj).2 f
    exact ⟨ObjectProperty.homMk φ, CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext hf)⟩

end Commutative

end Published.Links.Frobenius
