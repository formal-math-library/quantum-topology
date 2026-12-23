/-
The functor to the completed orbit category of a boson.
-/
import Canon.Lemmas.Links.Proofs.TensorCat.OrbitCategory
import Canon.Lemmas.TensorCat.BosonOrbit
import Canon.Published.TensorCat.OrbitCompletion
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# The completed orbit category of a boson

A boson `b` of a braided category `C` is an object `Z` with `Z ⊗ Z ≅ 𝟙`. The group with two elements
acts on `C` by `X ↦ X ⊗ Z`, and `Published.TensorCat.OrbitCategory.completedFunctor` is the functor
from `C` to the completed orbit category of this action. The functor `TensorCat.Boson.img b χ` goes
to a larger category, the completed orbit category of the objects of `C` with an action of `ℤˣ`, and
lets `ℤˣ` act on every object through the character `χ`.

Between objects on which `ℤˣ` acts through one character, all morphisms of `C` are equivariant. So
the first category is a full subcategory of the second, and the two functors agree.

## Main definitions

* `Published.Links.OrbitCompletion.completedOrbitFunctor b χ`: the functor between the completed
  orbit categories, with `Published.Links.OrbitCompletion.fullyFaithful b χ`.
* `Published.Links.OrbitCompletion.completedFunctorCompIso b χ`: the two functors from `C` agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Published.TensorCat Idempotents

namespace Published.Links.OrbitCompletion

universe w v u

/-- The extension of a fully faithful functor to the idempotent completions is fully faithful. -/
def fullyFaithfulExtension {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (h : F.FullyFaithful) : ((functorExtension₂ C D).obj F).FullyFaithful where
  preimage {P Q} f := ⟨h.preimage (X := P.X) (Y := Q.X) f.f, by
    have key (g : F.obj P.X ⟶ F.obj Q.X) (hg : F.map P.p ≫ g ≫ F.map Q.p = g) :
        P.p ≫ h.preimage g ≫ Q.p = h.preimage g := h.map_injective (by simpa using hg)
    exact key f.f f.comm⟩
  map_preimage f := Karoubi.Hom.ext (h.map_preimage f.f)
  preimage_map f := Karoubi.Hom.ext (h.preimage_map f.f)

section Boson

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A boson of a braided category `C` as a central involution of `C`. -/
def involution (b : Boson C) : CentralInvolution C where
  Z := (Center.ofBraided C).obj b.Z
  ι := b.ι
  braiding_self := b.braiding_self
  assoc := b.assoc
  central W := by
    have h := (braiding_comp_braiding_comp_whiskerLeft b.Z b.ι.hom (𝟙 W) (Category.comp_id _)).symm
    rw [whiskerLeft_id, Category.id_comp] at h
    exact h

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] (b : Boson C) (χ : ℤˣ →* k)

/-- The contraction of two factors `Z` is that of `C`. -/
theorem contract_hom (V : C) :
    (Orbit.contract b.involution (scalarAction χ V)).hom = Orbit.contract (involution b) V := by
  simp only [Orbit.contract, Action.comp_hom, Action.associator_hom_hom, Action.whiskerLeft_hom,
    Action.rightUnitor_hom_hom]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring with a boson keeps the character by which `ℤˣ` acts. -/
theorem isScalarAction_tensor (V : C) :
    IsScalarAction χ (scalarAction χ V ⊗ b.involution.Z.1) := by
  have h := (isScalarAction_scalarAction χ V).tensor (isScalarAction_one (k := k) b.Z)
  rw [mul_one] at h
  exact h

/-- The functor between the orbit categories, with pairs of morphisms as morphisms. -/
def pairFunctor : Orbit (involution b) ⥤ Orbit b.involution where
  obj V := .of (scalarAction χ V.obj)
  map {V W} f := ⟨(homEquivOfIsScalarAction (isScalarAction_scalarAction χ V.obj)
      (isScalarAction_scalarAction χ W.obj)).symm f.f₀,
    (homEquivOfIsScalarAction (isScalarAction_scalarAction χ V.obj)
      (isScalarAction_tensor b χ W.obj)).symm f.f₁⟩
  map_id _ := Orbit.hom_ext (Action.Hom.ext rfl) (Action.Hom.ext rfl)
  map_comp {_ _ U} f g := Orbit.hom_ext (Action.Hom.ext (congrArg
    (fun c => f.f₀ ≫ g.f₀ + f.f₁ ≫ g.f₁ ▷ b.Z ≫ c) (contract_hom b χ U.obj).symm))
    (Action.Hom.ext rfl)

/-- The functor from the orbit category of `C` by the action of the group with two elements to that
of the objects with an action of `ℤˣ`. -/
def orbitFunctor :
    letI := OrbitCategory.shift (involution b)
    haveI := OrbitCategory.additive_shiftFunctor (involution b)
    Published.TensorCat.OrbitCategory C (ZMod 2) ⥤ Orbit b.involution :=
  letI := OrbitCategory.shift (involution b)
  haveI := OrbitCategory.additive_shiftFunctor (involution b)
  { obj V := .of (scalarAction χ V)
    map {V W} F := (pairFunctor b χ).map
      ((OrbitCategory.fullyFaithful (involution b)).preimage (X := .of V) (Y := .of W) F)
    map_id V := (congrArg (pairFunctor b χ).map ((OrbitCategory.fullyFaithful
      (involution b)).preimage_id (X := .of V))).trans ((pairFunctor b χ).map_id _)
    map_comp {V W U} F G := (congrArg (pairFunctor b χ).map ((OrbitCategory.fullyFaithful
      (involution b)).preimage_comp (X := .of V) (Y := .of W) (Z := .of U) F G)).trans
        ((pairFunctor b χ).map_comp _ _) }

/-- The functor between the completed orbit categories. -/
def completedOrbitFunctor :
    letI := OrbitCategory.shift (involution b)
    haveI := OrbitCategory.additive_shiftFunctor (involution b)
    Karoubi (Published.TensorCat.OrbitCategory C (ZMod 2)) ⥤ Karoubi (Orbit b.involution) :=
  letI := OrbitCategory.shift (involution b)
  haveI := OrbitCategory.additive_shiftFunctor (involution b)
  (functorExtension₂ _ _).obj (orbitFunctor b χ)

/-- The functor between the completed orbit categories is fully faithful. -/
def fullyFaithful :
    letI := OrbitCategory.shift (involution b)
    haveI := OrbitCategory.additive_shiftFunctor (involution b)
    (completedOrbitFunctor b χ).FullyFaithful :=
  letI := OrbitCategory.shift (involution b)
  haveI := OrbitCategory.additive_shiftFunctor (involution b)
  fullyFaithfulExtension
    { preimage {V W} f := (OrbitCategory.orbitFunctor (involution b)).map (X := .of V)
        (Y := .of W) ⟨f.f₀.hom, f.f₁.hom⟩
      map_preimage {V W} _ := congrArg (pairFunctor b χ).map
        ((OrbitCategory.fullyFaithful (involution b)).preimage_map (X := .of V) (Y := .of W) _)
      preimage_map {V W} F :=
        (OrbitCategory.fullyFaithful (involution b)).map_preimage (X := .of V) (Y := .of W) F }

/-- The canonical functors to the orbit categories agree. -/
theorem functor_comp_orbitFunctor :
    letI := OrbitCategory.shift (involution b)
    haveI := OrbitCategory.additive_shiftFunctor (involution b)
    OrbitCategory.functor C (ZMod 2) ⋙ orbitFunctor b χ =
      scalarActionFunctor χ ⋙ Orbit.functor b.involution := by
  let _ := OrbitCategory.shift (involution b)
  have := OrbitCategory.additive_shiftFunctor (involution b)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun V W f => ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : (OrbitCategory.fullyFaithful (involution b)).preimage (X := .of V) (Y := .of W)
      ((OrbitCategory.functor C (ZMod 2)).map f) = Orbit.inc f := by
    rw [← OrbitCategory.map_inc (involution b) f]
    exact (OrbitCategory.fullyFaithful (involution b)).preimage_map _
  exact (congrArg (pairFunctor b χ).map h).trans
    (Orbit.hom_ext (Action.Hom.ext rfl) (Action.Hom.ext rfl))

/-- The functor `TensorCat.Boson.img b χ` is the functor
`Published.TensorCat.OrbitCategory.completedFunctor` for the action of the group with two elements
on `C` by tensoring with the boson, followed by a fully faithful functor. -/
def completedFunctorCompIso :
    letI := OrbitCategory.shift (involution b)
    haveI := OrbitCategory.additive_shiftFunctor (involution b)
    OrbitCategory.completedFunctor C (ZMod 2) ⋙ completedOrbitFunctor b χ ≅ b.img χ :=
  letI := OrbitCategory.shift (involution b)
  haveI := OrbitCategory.additive_shiftFunctor (involution b)
  Functor.isoWhiskerLeft (OrbitCategory.functor C (ZMod 2))
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (orbitFunctor b χ)) ≪≫
    eqToIso (congrArg (· ⋙ toKaroubi (Orbit b.involution)) (functor_comp_orbitFunctor b χ))

end Boson

end Published.Links.OrbitCompletion
