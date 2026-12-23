import Canon.Lemmas.Links3.Proofs.HigherCat.SegalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ComponentCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MorphismIso

/-!
# The category of components of morphisms

Let `Y` be an injectively fibrant multi-simplicial space that is a Segal space in the first
direction.  The line of `Y` along the first index is then a Segal space.  Its official homotopy
category `HigherCat.segalHomotopyCategory`, which is `HigherCat.hoCat` of the line, is isomorphic to
the category `Canon.MultiSimplicialSpace.componentCategory`, whose morphisms are the components of
the spaces of morphisms with exact ends.

## Main definitions and results

* `Published3.Links.ComponentCategory.objectEquiv`: the objects.
* `Published3.Links.ComponentCategory.homEquiv`: the morphisms, with
  `Published3.Links.ComponentCategory.homEquiv_componentComp` for their composites.
* `Published3.Links.ComponentCategory.componentCategoryIso`: the categories.
-/

namespace Published3.Links.ComponentCategory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon Canon.MultiSimplicialSpace

variable {n : ℕ} {Y : MultiSimplicialSpace.{0} (n + 1)}

/-- The objects of `Y` are the objects of the line along the first index. -/
def objectEquiv : Y.Object ≃ ((firstLine Y) _⦋0⦌) _⦋0⦌ where
  toFun := lineObject
  invFun := (Y.map (Quiver.Hom.op (fun i ↦ Fin.cases (𝟙 _) (fun _ ↦ 𝟙 _) i :
    MultiSimplex.zero (n + 1) ⟶ (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n)))).app _
  left_inv z := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _).symm _) z).trans ?_
    refine (congrArg (fun u ↦ (Y.map u).app _ z) (Quiver.Hom.unop_inj (funext fun j ↦
      Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ (𝟙 _)) : _ = 𝟙 _)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id _) _) z
  right_inv z := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _).symm _) z).trans ?_
    refine (congrArg (fun u ↦ (Y.map u).app _ z) (Quiver.Hom.unop_inj (funext fun j ↦ ?_) :
      _ = 𝟙 _)).trans ?_
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
      · exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id _) _) z

variable (hY : IsInjectivelyFibrant Y) (hS : ∀ l, (Y.direction 0 l).IsSegalSpace)

/-- The components of morphisms from `x` to `y` are the morphisms of the official homotopy
category. -/
noncomputable def homEquiv (x y : Y.Object) :
    SSet.π₀ ((Hom x y).obj (op (MultiSimplex.zero n))) ≃
      ((hoCat.mk (lineObject x) : hoCat (ofSimplicial.obj (firstLine Y))) ⟶
        hoCat.mk (lineObject y)) :=
  have := (isSegalSpace_firstLine hY hS).isKan
  (Equiv.ofBijective
    (SSet.π₀.lift morphismClass fun _ _ e ↦ morphismClass_eq_of_π₀_mk_eq (SSet.π₀.sound e)) <| by
    constructor
    · intro φ ψ h
      obtain ⟨f, rfl⟩ := φ.mk_surjective
      obtain ⟨g, rfl⟩ := ψ.mk_surjective
      exact π₀_mk_eq_of_morphismClass_eq hY h
    · intro c
      obtain ⟨f, rfl⟩ := morphismClass_surjective hY c
      exact ⟨SSet.π₀.mk f, rfl⟩).trans
    (SegalHomotopy.homClassEquiv (isSegalSpace_firstLine hY hS) (lineObject x) (lineObject y))

/-- The component of a morphism goes to the class of that morphism, read as an edge. -/
theorem homEquiv_mk {x y : Y.Object} (f : (Hom x y).Object) :
    homEquiv hY hS x y (SSet.π₀.mk f) =
      hoCat.homOfEdge (X := ofSimplicial.obj (firstLine Y)) f.1
        ((vertexMap_hom f 0).symm.trans (ofSimplicial_objZero (firstLine Y) (lineObject x)).symm)
        ((vertexMap_hom f 1).symm.trans (ofSimplicial_objZero (firstLine Y) (lineObject y)).symm) :=
  SegalHomotopy.homClassEquiv_ofSimplex (X := firstLine Y) (isSegalSpace_firstLine hY hS)
    (x := lineObject x) (y := lineObject y) f.1 (vertexMap_hom f 0).symm (vertexMap_hom f 1).symm
    (vertexMap_hom f)

/-- The component of an identity morphism is an identity. -/
theorem homEquiv_identity (x : Y.Object) :
    homEquiv hY hS x x (SSet.π₀.mk (identity x)) = 𝟙 _ := by
  have := (isSegalSpace_firstLine hY hS).isKan
  refine Eq.trans ?_ (SegalHomotopy.homClassEquiv_id (isSegalSpace_firstLine hY hS) (lineObject x))
  exact congrArg (SegalHomotopy.homClassEquiv _ _ _) (morphismClass_identity x)

/-- **Composites of components** are composites in the official homotopy category. -/
theorem homEquiv_componentComp {x y z : Y.Object}
    (φ : SSet.π₀ ((Hom x y).obj (op (MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom y z).obj (op (MultiSimplex.zero n)))) :
    homEquiv hY hS x z (componentComp hY hS φ ψ) =
      homEquiv hY hS x y φ ≫ homEquiv hY hS y z ψ := by
  obtain ⟨f, rfl⟩ := φ.mk_surjective
  obtain ⟨g, rfl⟩ := ψ.mk_surjective
  obtain ⟨h, e, hc⟩ := exists_morphismClass_comp hY hS f g
  rw [e]
  refine Eq.trans ?_ (SegalHomotopy.homClassEquiv_comp (isSegalSpace_firstLine hY hS)
    (morphismClass f) (morphismClass g))
  exact congrArg (SegalHomotopy.homClassEquiv _ _ _) hc

section Bijective

variable {C D : Type} [Category.{0} C] [Category.{0} D] {F : C ⥤ D} (hF : F.FullyFaithful)
  (e : C ≃ D) (he : ∀ c, F.obj c = e c)

/-- The inverse of a fully faithful functor that is a bijection `e` on objects. -/
noncomputable def inverse : D ⥤ C where
  obj := e.symm
  map {a b} f := hF.preimage (eqToHom ((he _).trans (e.apply_symm_apply a)) ≫ f ≫
    eqToHom ((he _).trans (e.apply_symm_apply b)).symm)
  map_id _ := hF.map_injective (by simp)
  map_comp _ _ := hF.map_injective (by simp)

/-- A fully faithful functor that is bijective on objects is an isomorphism of categories. -/
noncomputable def isoOfBijective : Cat.of C ≅ Cat.of D where
  hom := F.toCatHom
  inv := (inverse hF e he).toCatHom
  hom_inv_id := by
    have h₀ (c : C) : (F ⋙ inverse hF e he).obj c = (𝟭 C).obj c :=
      (congrArg e.symm (he c)).trans (e.symm_apply_apply c)
    have h : F ⋙ inverse hF e he = 𝟭 C := CategoryTheory.Functor.ext h₀ fun _ _ f ↦
      hF.map_injective (by
        rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
        simp [inverse])
    exact congrArg Functor.toCatHom h
  inv_hom_id := by
    have h : inverse hF e he ⋙ F = 𝟭 D := CategoryTheory.Functor.ext
      (fun d ↦ (he _).trans (e.apply_symm_apply d)) fun _ _ f ↦ by simp [inverse]
    exact congrArg Functor.toCatHom h

end Bijective

/-- The functor to the official homotopy category that `homEquiv` gives. -/
noncomputable def componentFunctor : @Functor Y.Object (componentCategory hY hS)
    (hoCat (ofSimplicial.obj (firstLine Y))) _ :=
  letI := componentCategory hY hS
  { obj := fun x ↦ hoCat.mk (lineObject x)
    map := fun {x y} φ ↦ homEquiv hY hS x y φ
    map_id := homEquiv_identity hY hS
    map_comp := homEquiv_componentComp hY hS }

/-- **The two categories are isomorphic**: the category of components of morphisms of `Y` and the
official homotopy category of the line of `Y` along the first index. -/
noncomputable def componentCategoryIso :
    @Cat.of Y.Object (componentCategory hY hS) ≅
      segalHomotopyCategory (ofSimplicial.obj (firstLine Y)) :=
  letI := componentCategory hY hS
  isoOfBijective (F := componentFunctor hY hS)
    { preimage := fun {x y} f ↦ (homEquiv hY hS x y).symm f
      map_preimage := fun {x y} f ↦ (homEquiv hY hS x y).apply_symm_apply f
      preimage_map := fun {x y} f ↦ (homEquiv hY hS x y).symm_apply_apply f }
    (objectEquiv.trans ⟨fun x ↦ hoCat.mk x, fun p ↦ p.as, fun _ ↦ rfl, fun _ ↦ rfl⟩) fun _ ↦ rfl

end Published3.Links.ComponentCategory
