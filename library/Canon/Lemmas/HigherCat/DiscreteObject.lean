import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.ToConstGamma
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Sets as (∞,n)-categories

A set is an (∞,n)-category without other morphisms than identities, and every (∞,n)-category maps
to the set of its connected components.  Levelwise weak equivalences are bijective on connected
components, and a set is its own set of connected components.

## Main definitions

* `HigherCat.InftyNCat.discreteObject n`: a set as an (∞,n)-category.
* `HigherCat.InftyNCat.componentSet n`: the set of connected components of an (∞,n)-category.
* `HigherCat.InftyNCat.toDiscreteObject`: the map to the connected components.

## Main results

* `HigherCat.InftyNCat.isInvertedBy_componentSet`: levelwise weak equivalences are bijective on
  connected components.
* `HigherCat.InftyNCat.isIso_toDiscreteObject_app`: the map to the connected components is an
  isomorphism for a set.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace HigherCat.InftyNCat

variable (n : ℕ)

/-- A set as an (∞,n)-category, all of whose morphisms are identities. -/
def discreteObject : Type u ⥤ InftyNCat.{u} n :=
  ObjectProperty.lift _ (discrete ⋙ Functor.const _) fun S =>
    isCompleteNFoldSegal_const_of_kanComplex n (discrete.obj S)

/-- The set of connected components of an (∞,n)-category: the colimit of the sets of connected
components of its levels. -/
def componentSet : InftyNCat.{u} n ⥤ Type u :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.π₀Functor ⋙ colim

variable {n}

/-- Levelwise weak equivalences are bijective on connected components. -/
theorem isInvertedBy_componentSet :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (componentSet n) := by
  intro X Y f hf
  have : ∀ k, IsIso ((Functor.whiskerRight f.hom SSet.π₀Functor).app k) := fun k =>
    (isIso_iff_bijective _).2 (hf k.unop).bijective_mapπ₀
  have : IsIso (Functor.whiskerRight f.hom SSet.π₀Functor) := NatIso.isIso_of_isIso_app _
  exact inferInstanceAs (IsIso (colim.map (Functor.whiskerRight f.hom SSet.π₀Functor)))

/-- The connected component in which a component of a level lies. -/
def component (X : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SSet.π₀ (X.obj k)) : colimit (X ⋙ SSet.π₀Functor) :=
  colimit.ι (X ⋙ SSet.π₀Functor) k c

/-- The structure maps preserve connected components. -/
theorem component_mapπ₀ (X : NUpleSimplicialSpace.{u} n) {k l : (Fin n → SimplexCategory)ᵒᵖ}
    (f : k ⟶ l) (c : SSet.π₀ (X.obj k)) :
    component X l (SSet.mapπ₀ (X.map f) c) = component X k c :=
  ConcreteCategory.congr_hom (colimit.w (X ⋙ SSet.π₀Functor) f) c

/-- The map of connected components of a functor. -/
theorem componentSet_map_component {X Y : InftyNCat.{u} n} (f : X ⟶ Y)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SSet.π₀ (X.obj.obj k)) :
    (componentSet n).map f (component X.obj k c) =
      component Y.obj k (SSet.mapπ₀ (f.hom.app k) c) :=
  ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerRight f.hom SSet.π₀Functor) k) c

/-- The map from an n-uple simplicial space to its connected components. -/
def toConstComponents (X : NUpleSimplicialSpace.{u} n) :
    X ⟶ NUpleSimplicialSpace.const n (discrete.obj (colimit (X ⋙ SSet.π₀Functor))) where
  app k := discreteHomEquiv.symm (component X k)
  naturality k l f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply discreteHomEquiv.injective
    rw [discreteHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact funext (component_mapπ₀ X f)

/-- The map to the connected components sends a vertex of a level to its component. -/
theorem toConstComponents_app_app (X : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (x : (X.obj k) _⦋0⦌) :
    ((toConstComponents X).app k).app _ x = component X k (SSet.π₀.mk x) :=
  congrFun (discreteHomEquiv.apply_symm_apply (component X k)) (SSet.π₀.mk x)

/-- The map from an (∞,n)-category to its connected components. -/
def toDiscreteObject : 𝟭 (InftyNCat.{u} n) ⟶ componentSet n ⋙ discreteObject n where
  app X := ObjectProperty.homMk (toConstComponents X.obj)
  naturality X Y f := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => ?_))
    refine discreteHomEquiv.injective (funext fun c => ?_)
    induction c with | _ x
    exact (toConstComponents_app_app Y.obj k _).trans ((componentSet_map_component f k _).symm.trans
      (congrArg ((componentSet n).map f) (toConstComponents_app_app X.obj k x).symm))

/-- The connected components of a constant n-uple simplicial space are those of its value. -/
theorem bijective_component_const (K : SSet.{u}) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (component (NUpleSimplicialSpace.const n K) k) := by
  have e {l m : (Fin n → SimplexCategory)ᵒᵖ} (f : l ⟶ m) :
      (NUpleSimplicialSpace.const n K ⋙ SSet.π₀Functor).map f = 𝟙 _ :=
    SSet.π₀Functor.map_id K
  have h (l : (Fin n → SimplexCategory)ᵒᵖ) (c : SSet.π₀ K) :
      component (NUpleSimplicialSpace.const n K) l c =
        component (NUpleSimplicialSpace.const n K) (op (zeroIndex n)) c := by
    have := component_mapπ₀ (NUpleSimplicialSpace.const n K) (toZero l.unop).op c
    rwa [show SSet.mapπ₀ ((NUpleSimplicialSpace.const n K).map (toZero l.unop).op) c = c from
      ConcreteCategory.congr_hom (e (toZero l.unop).op) c] at this
  constructor
  · intro c d hcd
    let C : Cocone (NUpleSimplicialSpace.const n K ⋙ SSet.π₀Functor) :=
      { pt := SSet.π₀ K
        ι := { app := fun _ => 𝟙 _, naturality := fun _ _ f => by rw [e f]; rfl } }
    have e' (c) : colimit.desc _ C (component (NUpleSimplicialSpace.const n K) k c) = c :=
      ConcreteCategory.congr_hom (colimit.ι_desc C k) c
    rw [← e' c, hcd, e']
  · intro c
    obtain ⟨l, d, rfl⟩ := Types.jointly_surjective' c
    exact ⟨d, (h k d).trans (h l d).symm⟩

/-- A set is its own set of connected components. -/
instance isIso_toDiscreteObject_app (S : Type u) :
    IsIso (toDiscreteObject.app ((discreteObject n).obj S)) := by
  let X : NUpleSimplicialSpace.{u} n := NUpleSimplicialSpace.const n (discrete.obj S)
  have : ∀ k, IsIso ((toConstComponents X).app k) := fun k => by
    let g : S ⟶ colimit (X ⋙ SSet.π₀Functor) :=
      ↾fun s => component X k ((π₀DiscreteEquiv S).symm s)
    have hg : IsIso g := (isIso_iff_bijective _).2
      ((bijective_component_const _ k).comp (π₀DiscreteEquiv S).symm.bijective)
    have e : (toConstComponents X).app k = discrete.map g := by
      refine discreteHomEquiv.injective (funext fun c => ?_)
      induction c with | _ x
      exact toConstComponents_app_app X k x
    rw [e]
    infer_instance
  have : IsIso ((ObjectProperty.ι _).map (toDiscreteObject.app ((discreteObject n).obj S))) :=
    NatIso.isIso_of_isIso_app (toConstComponents X)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

end HigherCat.InftyNCat
