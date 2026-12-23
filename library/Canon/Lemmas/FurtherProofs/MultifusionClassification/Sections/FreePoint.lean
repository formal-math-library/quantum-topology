import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FamilyMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Probe
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Category.ULift

/-!
# The category with one object and the morphisms `ℤ/2`

Equivariant functors from this category to a category `V` with an involution are the objects of `V`.
Its nerve is `Bℤ/2` itself, so the cylinders on it are the standard simplices with a free action.

## Main definitions

* `FreePoint`: the category, and `FreePoint.involution`.
* `FreePoint.nerveEval θ`: the map from the nerve of the equivariant functors to that of `V`.
* `FreePoint.toCylinder`: the isomorphism from the standard simplices to the cylinders.

## Main results

* `FreePoint.nerveEval_comp_probeMap`: the probing of a superspace on the nerve of `V`.
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The object of the category with one object and the morphisms `ℤ/2`, in any universe. -/
structure FreePoint : Type w

namespace FreePoint

instance : Category.{v} FreePoint.{w} where
  Hom _ _ := Parity.{v}
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- The involution that exchanges the two morphisms. -/
def involution : IdInvolution.{v} FreePoint.{w} where
  app _ := (Parity.odd : Parity.{v})
  naturality f := mul_comm (G := Parity.{v}) f Parity.odd
  square _ := Parity.mul_self _

/-- The powers of the involution. -/
theorem pow_eq (z : Parity.{max w v}) (x : FreePoint.{w}) :
    involution.{v, w}.pow z x = (ULift.up z.down : Parity.{v}) := by
  have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  obtain ⟨z⟩ := z
  rcases h z with rfl | rfl
  · exact involution.pow_one x
  · exact involution.pow_odd x

/-- The involution is free. -/
theorem comp_app_ne {x y : FreePoint.{w}} (f : (x ⟶ y : Type v)) : f ≫ involution.app y ≠ f := by
  intro h
  have h' : (Parity.odd : Parity.{v}) = 1 :=
    mul_left_cancel (G := Parity.{v}) (a := f) (h.trans (mul_one (M := Parity.{v}) f).symm)
  exact absurd (congrArg ULift.down h') (by decide)

instance : Small.{u} FreePoint.{w} :=
  small_of_injective (β := Unit) (f := fun _ => ()) fun _ _ _ => rfl

instance : LocallySmall.{u, v} FreePoint.{w} where
  hom_small _ _ := inferInstanceAs (Small.{u} Parity.{v})

/-- The constant string. -/
def string (n : SimplexCategoryᵒᵖ) : (nerve FreePoint.{w} : SSet.{max w v}).obj n :=
  ((Functor.const _).obj ⟨⟩ : ComposableArrows FreePoint.{w} n.unop.len)

/-- The elements of `ℤ/2` of the morphisms. -/
def signs : FreePoint.{w} ⥤ ParityCat.{max w v} where
  obj _ := SingleObj.star _
  map {x y} (f : (x ⟶ y : Type v)) := (ULift.up f.down : Parity.{max w v})
  map_comp f g := congrArg ULift.up (mul_comm f.down g.down)

/-- Every string is the constant one, changed by one string of signs. -/
theorem bijective_smulApp_string (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun g : BZTwo.{max w v}.X.obj n =>
      smulApp BZTwo.X involution.{v, w}.superspace.X g (string n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun c : ComposableArrows FreePoint.{w} _ =>
    c ⋙ signs.{v, w}, fun g => CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_,
    fun c => CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_⟩ <;>
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have h (z : Parity.{max w v}) :
        (ULift.up ((1 : Parity.{v}) * involution.pow z ⟨⟩).down : Parity.{max w v}) = z := by
      rw [pow_eq, one_mul]
    exact h _
  · have h (z : Parity.{v}) :
        (1 : Parity.{v}) * involution.pow (ULift.up z.down) ⟨⟩ = z := by
      rw [pow_eq, one_mul]
    exact h _

variable {V : Type w} [Category.{v} V] (θ : IdInvolution V)

/-- An object as an equivariant functor. -/
noncomputable def functor (X : V) : EquivariantFunctor involution.{v, w} θ :=
  ⟨{ obj := fun _ => X
     map := fun {x y} (f : (x ⟶ y : Type v)) => θ.pow (ULift.up f.down) X
     map_id := fun _ => θ.pow_one X
     map_comp := fun f g => (θ.pow_comp_pow (ULift.up f.down) (ULift.up g.down) X).symm },
    fun _ => θ.pow_odd X⟩

/-- Equivariant functors from the category with one object are objects. -/
def eval : EquivariantFunctor involution.{v, w} θ ⥤ V :=
  ObjectProperty.ι _ ⋙ (evaluation FreePoint.{w} V).obj ⟨⟩

instance : (eval θ).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => h))⟩
  full := ⟨fun {F G} g => ⟨ObjectProperty.homMk
    { app := fun _ => g
      naturality := fun x y f => by
        have h (F : EquivariantFunctor involution.{v, w} θ) :
            F.obj.map f = θ.pow (ULift.up f.down) (F.obj.obj ⟨⟩) :=
          (congrArg F.obj.map (pow_eq (ULift.up f.down) ⟨⟩).symm).trans (F.map_pow _ _)
        rw [h, h]
        exact (θ.pow_naturality _ g).symm }, rfl⟩⟩
  essSurj := ⟨fun X => ⟨functor θ X, ⟨eqToIso rfl⟩⟩⟩

/-- Strings of equivariant functors are evaluated at the object. -/
def nerveEval : nerve (EquivariantFunctor involution.{v, w} θ) ⟶ θ.superspace.X where
  app n := ↾fun F => F ⋙ eval θ

/-- This is a weak equivalence. -/
theorem isWeakEquivalence_nerveEval : IsWeakEquivalence (nerveEval θ) := by
  let e : (nerve V : SSet.{max w v}) ≅ nerve (AsSmall.{0} V) :=
    { hom := { app := fun n => ↾fun x => x ⋙ AsSmall.up }
      inv := { app := fun n => ↾fun x => x ⋙ AsSmall.down } }
  have : IsIso e.inv := e.isIso_inv
  let i : V ⥤ AsSmall.{0} V := AsSmall.up
  have : i.IsEquivalence := AsSmall.equiv.isEquivalence_functor
  exact (isWeakEquivalence_nerveMap_of_isEquivalence (eval θ ⋙ i)).comp
    (isWeakEquivalence_of_isIso e.inv)

/-- The standard simplices are the cylinders on the nerve of the category with one object. -/
noncomputable def toCylinder : ActionSimplex.inclusion BZTwo.{max w v}.X ⋙ yoneda ⟶
    cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj involution.{v, w}.superspace) where
  app n := yonedaEquiv.symm
    ((string (op n), 𝟙 n) : (nerve FreePoint.{w} : SSet.{max w v}).obj (op n) × (n ⟶ n))
  naturality n n' b := by
    refine (yonedaEquiv_symm_naturality_left _ _ _).trans
      ((congrArg yonedaEquiv.symm ?_).trans (yonedaEquiv_symm_naturality_right _ _ _).symm)
    exact Prod.ext (oneApp_smulApp BZTwo.X involution.{v, w}.superspace.X (string (op n)))
      ((Category.comp_id b).trans (Category.id_comp b).symm)

instance (n : SimplexCategory) : IsIso (toCylinder.{v, w}.app n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun m => (isIso_iff_bijective _).2 ?_
  have h := bijective_smulApp_string.{v, w} (op m.unop.of)
  refine ⟨fun x y hxy => Prod.ext (h.injective (congrArg Prod.fst hxy)) ?_, fun x => ?_⟩
  · exact (Category.comp_id x.2).symm.trans ((congrArg Prod.snd hxy).trans (Category.comp_id y.2))
  · obtain ⟨g, hg⟩ := h.surjective x.1
    exact ⟨(g, x.2), Prod.ext hg (Category.comp_id x.2)⟩

variable {θ}

/-- The value of a string of functors at the constant string is its evaluation. -/
theorem stringValue_string {n : SimplexCategory}
    (F : ComposableArrows (EquivariantFunctor involution.{v, w} θ) n.len) :
    stringValue (𝟙 n) F (string (op n)) = F ⋙ eval θ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (· ≫ _) ((F.obj i).obj.map_id _)).trans (Category.id_comp _)

/-- The probing of a superspace, on the strings of morphisms of a category. -/
theorem nerveEval_comp_probeMap {W : Superspace.{max w v}} (e : θ.superspace ⟶ W)
    (Φ : ((ActionSimplex BZTwo.{max w v}.X)ᵒᵖ ⥤ Type (max w v))ᵒᵖ ⥤ Type (max w v))
    (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W))) :
    nerveEval θ ≫ e.hom ≫ (probeMap Φ t).hom = familyValue e ≫
      pullElement involution.{v, w}.superspace Φ t ≫
        Functor.whiskerRight (NatTrans.op toCylinder.{v, w}) Φ := by
  refine NatTrans.ext (funext fun n => ?_)
  ext F
  refine Eq.trans ?_ (Φ.map_comp_apply (cylinderMap ((familyValue e).app n F)).op
    (toCylinder.{v, w}.app n.unop).op t)
  refine congrArg (fun g => Φ.map (Quiver.Hom.op g) t) (Eq.symm ?_)
  refine (yonedaEquiv_symm_naturality_right _ _ _).trans (congrArg yonedaEquiv.symm ?_)
  exact congrArg (e.hom.app n) (stringValue_string F)

end FreePoint

end FurtherProofs.MultifusionClassification
