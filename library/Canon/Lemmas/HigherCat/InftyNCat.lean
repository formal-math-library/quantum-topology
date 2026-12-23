import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.InftyNCatProduct
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.PointCompletion
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Morphisms of the homotopy category of (∞,n)-categories

The homotopy category of (∞,n)-categories is the localisation of the category of complete
n-fold Segal spaces at the levelwise weak homotopy equivalences.  This file computes some of
its morphisms.

* Taking the sets of connected components of all levels, as discrete simplicial sets, inverts
  the levelwise weak homotopy equivalences (`HigherCat.InftyNCat.hoComponents`).
* Into a complete n-fold Segal space whose levels are discrete, every morphism of the homotopy
  category is the class of exactly one strict map (`HigherCat.InftyNCat.bijective_Q_map`).
* The point is a terminal object of the homotopy category (`HigherCat.InftyNCat.eq_Q_toPoint`),
  and the product with the point is the identity (`HigherCat.InftyNCat.prodPointIso`).
* Isomorphic objects of the homotopy category have the same sets of connected components in
  every level (`HigherCat.InftyNCat.nonempty_equiv_π₀_of_iso`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-! ### Connected components as a discrete simplicial set -/

/-- The discrete simplicial set on the set of connected components of a simplicial set, as a
functor. -/
abbrev componentsSSet : SSet.{u} ⥤ SSet.{u} :=
  SSet.π₀Functor ⋙ discrete

/-- The map to the connected components that corresponds to the identity sends a vertex to its
component. -/
theorem discreteHomEquiv_symm_id_app (K : SSet.{u}) (x : K _⦋0⦌) :
    (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)).app (op ⦋0⦌) x = SSet.π₀.mk x :=
  congrFun (discreteHomEquiv.apply_symm_apply (id : SSet.π₀ K → SSet.π₀ K)) (SSet.π₀.mk x)

/-- The map from a simplicial set to the discrete simplicial set of its connected components,
natural in the simplicial set. -/
def toComponentsSSet : 𝟭 SSet.{u} ⟶ componentsSSet where
  app K := discreteHomEquiv.symm id
  naturality K L f := by
    apply discreteHomEquiv.injective
    funext c
    induction c with | _ x
    change (discreteHomEquiv.symm id).app _ (f.app _ x) =
      (componentsSSet.map f).app _ ((discreteHomEquiv.symm id).app _ x)
    rw [discreteHomEquiv_symm_id_app, discreteHomEquiv_symm_id_app]
    rfl

/-- The map to the connected components sends a vertex to its component. -/
theorem toComponentsSSet_app_app (K : SSet.{u}) (x : K _⦋0⦌) :
    (toComponentsSSet.app K).app (op ⦋0⦌) x = SSet.π₀.mk x :=
  discreteHomEquiv_symm_id_app K x

/-- A weak homotopy equivalence induces an isomorphism of the discrete simplicial sets of
connected components. -/
theorem isIso_componentsSSet_map {K L : SSet.{u}} {f : K ⟶ L} (hf : IsWeakEquivalence f) :
    IsIso (componentsSSet.map f) := by
  have : IsIso (SSet.π₀Functor.map f) := (isIso_iff_bijective _).2 hf.bijective_mapπ₀
  exact Functor.map_isIso discrete _

/-- A discrete simplicial set is the discrete simplicial set of its connected components. -/
theorem isIso_toComponentsSSet_app_discrete (S : Type u) :
    IsIso (toComponentsSSet.app (discrete.obj S)) := by
  have e : toComponentsSSet.app (discrete.obj S) = discrete.map (↾(π₀DiscreteEquiv S).symm) := by
    apply discreteHomEquiv.injective
    funext c
    induction c with | _ x
    exact ((π₀DiscreteEquiv S).symm_apply_apply (SSet.π₀.mk x)).symm
  rw [e]
  have : IsIso (↾(π₀DiscreteEquiv S).symm : S ⟶ SSet.π₀ (discrete.obj S)) :=
    (isIso_iff_bijective _).2 (π₀DiscreteEquiv S).symm.bijective
  exact Functor.map_isIso discrete _

namespace NUpleSimplicialSpace

variable (n : ℕ)

/-- The n-uple simplicial space of the connected components of the levels of an n-uple
simplicial space, with discrete levels, as a functor. -/
abbrev components : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringRight _ _ _).obj componentsSSet

/-- The map from an n-uple simplicial space to the n-uple simplicial space of the connected
components of its levels, natural in the space. -/
def toComponents : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ components n where
  app X :=
    { app := fun k => toComponentsSSet.app (X.obj k)
      naturality := fun _ _ φ => toComponentsSSet.naturality (X.map φ) }
  naturality X Y f := by
    ext k : 2
    exact toComponentsSSet.naturality (f.app k)

variable {n}

/-- An n-uple simplicial space all of whose levels are discrete simplicial sets is the n-uple
simplicial space of the connected components of its levels. -/
theorem isIso_toComponents_app (X : NUpleSimplicialSpace.{u} n)
    (h : ∀ k, IsIso (toComponentsSSet.app (X.obj k))) : IsIso ((toComponents n).app X) := by
  have : ∀ k, IsIso (((toComponents n).app X).app k) := h
  exact NatIso.isIso_of_isIso_app _

end NUpleSimplicialSpace

namespace InftyNCat

variable (n : ℕ)

/-- The n-uple simplicial space of the connected components of the levels of a complete n-fold
Segal space, as a functor. -/
abbrev components : InftyNCat.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
  ObjectProperty.ι _ ⋙ NUpleSimplicialSpace.components n

/-- Taking connected components of the levels turns levelwise weak homotopy equivalences into
isomorphisms. -/
theorem isInvertedBy_components :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (components n) := fun E E' f hf => by
  have : ∀ k, IsIso (((components n).map f).app k) := fun k => by
    induction k using Opposite.rec with | _ k
    exact isIso_componentsSSet_map (hf k)
  exact NatIso.isIso_of_isIso_app _

/-- The connected components of the levels, as a functor on the homotopy category of
(∞,n)-categories. -/
noncomputable def hoComponents :
    (levelwiseWeakEquivalences.{u} n).Localization ⥤ NUpleSimplicialSpace.{u} n :=
  Localization.Construction.lift (components n) (isInvertedBy_components n)

variable {n}

/-- The map of connected components of the levels induced by a morphism of the homotopy
category. -/
noncomputable def hoComponentsMap {E E' : InftyNCat.{u} n}
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E') :
    (NUpleSimplicialSpace.components n).obj E.obj ⟶
      (NUpleSimplicialSpace.components n).obj E'.obj :=
  (hoComponents n).map φ

/-- The map of connected components induced by an identity is the identity. -/
theorem hoComponentsMap_id (E : InftyNCat.{u} n) :
    hoComponentsMap (𝟙 ((levelwiseWeakEquivalences.{u} n).Q.obj E)) = 𝟙 _ :=
  (hoComponents n).map_id _

/-- The map of connected components induced by a composite is the composite. -/
theorem hoComponentsMap_comp {E E' E'' : InftyNCat.{u} n}
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E')
    (ψ : (levelwiseWeakEquivalences.{u} n).Q.obj E' ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj E'') :
    hoComponentsMap (φ ≫ ψ) = hoComponentsMap φ ≫ hoComponentsMap ψ :=
  (hoComponents n).map_comp _ _

/-- On the class of a strict map, the map of connected components induced on the homotopy
category is the map of connected components. -/
theorem hoComponentsMap_Q {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    hoComponentsMap ((levelwiseWeakEquivalences.{u} n).Q.map f) =
      (NUpleSimplicialSpace.components n).map f.hom :=
  Category.id_comp _

/-- The map of connected components induced by the inverse of the class of a levelwise weak
homotopy equivalence `w` is the inverse of the map of connected components of `w`. -/
theorem hoComponentsMap_isoOfHom_inv {E E' : InftyNCat.{u} n} (w : E ⟶ E')
    (hw : levelwiseWeakEquivalences.{u} n w)
    [IsIso ((NUpleSimplicialSpace.components n).map w.hom)] :
    hoComponentsMap (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
      (levelwiseWeakEquivalences.{u} n) w hw).inv =
        inv ((NUpleSimplicialSpace.components n).map w.hom) := by
  rw [← cancel_epi ((NUpleSimplicialSpace.components n).map w.hom), IsIso.hom_inv_id,
    ← hoComponentsMap_Q, ← hoComponentsMap_comp, ← Localization.isoOfHom_hom
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) w hw,
    Iso.hom_inv_id, hoComponentsMap_id]

/-- The product with `C` on the homotopy category sends the class of a strict map `f` to the
class of `f × 𝟙 C`. -/
theorem hoProdRight_map_Q (C : InftyNCat.{u} n) {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    C.hoProdRight.map ((levelwiseWeakEquivalences.{u} n).Q.map f) =
      (levelwiseWeakEquivalences.{u} n).Q.map (C.prodRight.map f) :=
  rfl

/-- The product with `C` of a morphism of the homotopy category, as a morphism between the
classes of the products. -/
noncomputable def hoProdRightMap (C : InftyNCat.{u} n) {E E' : InftyNCat.{u} n}
    (F : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E') :
    (levelwiseWeakEquivalences.{u} n).Q.obj (C.prodRight.obj E) ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj (C.prodRight.obj E') :=
  C.hoProdRight.map F

/-- The product with `C` of an identity is the identity. -/
theorem hoProdRightMap_id (C E : InftyNCat.{u} n) :
    hoProdRightMap C (𝟙 ((levelwiseWeakEquivalences.{u} n).Q.obj E)) = 𝟙 _ :=
  C.hoProdRight.map_id _

/-- The product with `C` of a composite is the composite of the products. -/
theorem hoProdRightMap_comp (C : InftyNCat.{u} n) {E E' E'' : InftyNCat.{u} n}
    (F : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E')
    (G : (levelwiseWeakEquivalences.{u} n).Q.obj E' ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj E'') :
    hoProdRightMap C (F ≫ G) = hoProdRightMap C F ≫ hoProdRightMap C G :=
  C.hoProdRight.map_comp _ _

/-- The product with `C` of the class of a strict map `f` is the class of `f × 𝟙 C`. -/
theorem hoProdRightMap_Q (C : InftyNCat.{u} n) {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    hoProdRightMap C ((levelwiseWeakEquivalences.{u} n).Q.map f) =
      (levelwiseWeakEquivalences.{u} n).Q.map (C.prodRight.map f) :=
  rfl

section Discrete

/-- The strict map to a complete n-fold Segal space `D` with discrete levels obtained from a
morphism `φ` of the homotopy category from `E` to `Y` and a strict map `m` from `Y` to `D`: on
connected components it is the composite of the maps induced by `φ` and by `m`. -/
noncomputable def strictOfHo {E Y D : InftyNCat.{u} n}
    [IsIso ((NUpleSimplicialSpace.toComponents n).app D.obj)]
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj Y)
    (m : Y ⟶ D) : E ⟶ D :=
  ObjectProperty.homMk ((NUpleSimplicialSpace.toComponents n).app E.obj ≫ hoComponentsMap φ ≫
    (NUpleSimplicialSpace.components n).map m.hom ≫
      inv ((NUpleSimplicialSpace.toComponents n).app D.obj))

/-- A strict map to a space with discrete levels is recovered from its map of connected
components. -/
theorem toComponents_comp_map_comp_inv {Y D : InftyNCat.{u} n}
    [IsIso ((NUpleSimplicialSpace.toComponents n).app D.obj)] (m : Y ⟶ D) :
    (NUpleSimplicialSpace.toComponents n).app Y.obj ≫
      (NUpleSimplicialSpace.components n).map m.hom ≫
        inv ((NUpleSimplicialSpace.toComponents n).app D.obj) = m.hom := by
  have h := (NUpleSimplicialSpace.toComponents n).naturality m.hom
  simp only [Functor.id_map] at h
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Into a complete n-fold Segal space with discrete levels, two strict maps with the same class
in the homotopy category are equal. -/
theorem injective_Q_map (E D : InftyNCat.{u} n)
    [IsIso ((NUpleSimplicialSpace.toComponents n).app D.obj)] :
    Function.Injective fun f : E ⟶ D => (levelwiseWeakEquivalences.{u} n).Q.map f := by
  intro f f' h
  have hP : (NUpleSimplicialSpace.components n).map f.hom =
      (NUpleSimplicialSpace.components n).map f'.hom := by
    rw [← hoComponentsMap_Q, ← hoComponentsMap_Q]
    exact congrArg _ h
  apply ObjectProperty.hom_ext
  rw [← toComponents_comp_map_comp_inv f, ← toComponents_comp_map_comp_inv f', hP]

/-- Into a complete n-fold Segal space with discrete levels, every morphism of the homotopy
category is the class of a strict map. -/
theorem surjective_Q_map (E D : InftyNCat.{u} n)
    [IsIso ((NUpleSimplicialSpace.toComponents n).app D.obj)] :
    Function.Surjective fun f : E ⟶ D => (levelwiseWeakEquivalences.{u} n).Q.map f := by
  have key : ∀ g : StructuredArrow ((levelwiseWeakEquivalences.{u} n).Q.obj E)
      (levelwiseWeakEquivalences.{u} n).Q, ∀ m : g.right ⟶ D,
      g.hom ≫ (levelwiseWeakEquivalences.{u} n).Q.map m =
        (levelwiseWeakEquivalences.{u} n).Q.map (strictOfHo g.hom m) := by
    intro g
    induction g using Localization.induction_structuredArrow
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) with
    | hP₀ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right]
      intro m
      rw [Category.id_comp]
      refine congrArg _ (ObjectProperty.hom_ext _ ?_)
      change m.hom = _ ≫ hoComponentsMap (𝟙 _) ≫ _
      rw [hoComponentsMap_id, Category.id_comp, toComponents_comp_map_comp_inv]
    | hP₁ f φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      intro m
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hφ (f ≫ m)]
      refine congrArg _ (ObjectProperty.hom_ext _ ?_)
      change _ ≫ _ ≫ (NUpleSimplicialSpace.components n).map (f.hom ≫ m.hom) ≫ _ =
        _ ≫ hoComponentsMap (φ ≫ _) ≫ _
      rw [CategoryTheory.Functor.map_comp, hoComponentsMap_comp, hoComponentsMap_Q]
      simp only [Category.assoc]
    | hP₂ w hw φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      intro m
      have hw' : IsIso ((NUpleSimplicialSpace.components n).map w.hom) :=
        isInvertedBy_components n w hw
      let m' : _ ⟶ D := ObjectProperty.homMk
        ((NUpleSimplicialSpace.toComponents n).app _ ≫
          inv ((NUpleSimplicialSpace.components n).map w.hom) ≫
            (NUpleSimplicialSpace.components n).map m.hom ≫
              inv ((NUpleSimplicialSpace.toComponents n).app D.obj))
      have hm : w ≫ m' = m := by
        apply ObjectProperty.hom_ext
        have h₁ := (NUpleSimplicialSpace.toComponents n).naturality w.hom
        simp only [Functor.id_map] at h₁
        change w.hom ≫ (NUpleSimplicialSpace.toComponents n).app _ ≫ _ = m.hom
        rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc,
          toComponents_comp_map_comp_inv]
      have hP : (NUpleSimplicialSpace.components n).map m'.hom =
          inv ((NUpleSimplicialSpace.components n).map w.hom) ≫
            (NUpleSimplicialSpace.components n).map m.hom := by
        rw [IsIso.eq_inv_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg (fun t : _ ⟶ D => (NUpleSimplicialSpace.components n).map t.hom) hm
      have e₁ : (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
          (levelwiseWeakEquivalences.{u} n) w hw).inv ≫
          (levelwiseWeakEquivalences.{u} n).Q.map m =
            (levelwiseWeakEquivalences.{u} n).Q.map m' := by
        rw [Iso.inv_comp_eq, Localization.isoOfHom_hom, ← CategoryTheory.Functor.map_comp, hm]
      rw [Category.assoc, e₁, hφ m']
      refine congrArg _ (ObjectProperty.hom_ext _ ?_)
      change _ ≫ _ ≫ (NUpleSimplicialSpace.components n).map m'.hom ≫ _ =
        _ ≫ hoComponentsMap (φ ≫ _) ≫ _
      rw [hoComponentsMap_comp, hoComponentsMap_isoOfHom_inv, hP]
      simp only [Category.assoc]
  intro φ
  have h := key (StructuredArrow.mk φ) (𝟙 D)
  dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at h
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact ⟨_, h.symm⟩

/-- Into a complete n-fold Segal space with discrete levels, the morphisms of the homotopy
category are the strict maps: every isomorphism class of functors contains exactly one strict
map. -/
theorem bijective_Q_map (E D : InftyNCat.{u} n)
    [IsIso ((NUpleSimplicialSpace.toComponents n).app D.obj)] :
    Function.Bijective fun f : E ⟶ D => (levelwiseWeakEquivalences.{u} n).Q.map f :=
  ⟨injective_Q_map E D, surjective_Q_map E D⟩

end Discrete

/-! ### Connected components of the levels -/

/-- Two complete n-fold Segal spaces that are isomorphic in the homotopy category have, in every
level, the same set of connected components up to a bijection. -/
theorem nonempty_equiv_π₀_of_iso {E E' : InftyNCat.{u} n}
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj E ≅ (levelwiseWeakEquivalences.{u} n).Q.obj E')
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty (SSet.π₀ (E.obj.obj k) ≃ SSet.π₀ (E'.obj.obj k)) :=
  ⟨(((evaluation _ _).obj (op ⦋0⦌)).mapIso
    (((evaluation _ _).obj k).mapIso ((hoComponents n).mapIso e))).toEquiv⟩

/-! ### The point -/

variable (n) in
/-- The point as an (∞,n)-category: the constant n-uple simplicial space at the point. -/
def point : InftyNCat.{u} n :=
  ⟨NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}), isCompleteNFoldSegal_const_point n⟩

/-- Two maps from an n-uple simplicial space to the constant one at the point are equal. -/
theorem hom_ext_const_point {A : NUpleSimplicialSpace.{u} n}
    (f g : A ⟶ NUpleSimplicialSpace.const n (Δ[0] : SSet.{u})) : f = g := by
  ext k : 2
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict functor from an (∞,n)-category to the point. -/
def toPoint (E : InftyNCat.{u} n) : E ⟶ point n :=
  ObjectProperty.homMk
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }

/-- Two strict functors to the point are equal. -/
theorem eq_toPoint {E : InftyNCat.{u} n} (f g : E ⟶ point n) : f = g :=
  ObjectProperty.hom_ext _ (hom_ext_const_point f.hom g.hom)

/-- The point is a terminal object of the homotopy category of (∞,n)-categories: every morphism
to the point is the class of the strict functor to the point. -/
theorem eq_Q_toPoint {E : InftyNCat.{u} n}
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj (point n)) :
    φ = (levelwiseWeakEquivalences.{u} n).Q.map (toPoint E) := by
  have key : ∀ g : StructuredArrow ((levelwiseWeakEquivalences.{u} n).Q.obj E)
      (levelwiseWeakEquivalences.{u} n).Q,
      g.hom ≫ (levelwiseWeakEquivalences.{u} n).Q.map (toPoint g.right) =
        (levelwiseWeakEquivalences.{u} n).Q.map (toPoint E) := by
    intro g
    induction g using Localization.induction_structuredArrow
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) with
    | hP₀ => exact Category.id_comp _
    | hP₁ f φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
        eq_toPoint (f ≫ toPoint _) (toPoint _), hφ]
    | hP₂ w hw φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      rw [eq_toPoint (toPoint _) (w ≫ toPoint _), CategoryTheory.Functor.map_comp,
        Category.assoc, ← Localization.isoOfHom_hom (levelwiseWeakEquivalences.{u} n).Q
          (levelwiseWeakEquivalences.{u} n) w hw, Iso.inv_hom_id_assoc, hφ]
  have h := key (StructuredArrow.mk φ)
  dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at h
  rwa [eq_toPoint (toPoint (point n)) (𝟙 _), CategoryTheory.Functor.map_id,
    Category.comp_id] at h

/-- Two morphisms of the homotopy category to the point are equal. -/
theorem eq_of_hom_point {E : InftyNCat.{u} n}
    (φ ψ : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj (point n)) : φ = ψ :=
  (eq_Q_toPoint φ).trans (eq_Q_toPoint ψ).symm

/-- The product of an (∞,n)-category with the point is the (∞,n)-category itself: the first
projection is an isomorphism. -/
def prodPointIso (E : InftyNCat.{u} n) : (point n).prodRight.obj E ≅ E where
  hom := ObjectProperty.homMk (fst E.obj (point n).obj)
  inv := ObjectProperty.homMk (lift (𝟙 E.obj) (toPoint E).hom)
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    change fst E.obj (point n).obj ≫ lift (𝟙 E.obj) (toPoint E).hom = 𝟙 _
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact hom_ext_const_point _ _
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact lift_fst _ _

/-- The first projection from the product with the point is natural. -/
theorem prodRight_map_comp_prodPointIso_hom {E E' : InftyNCat.{u} n} (f : E ⟶ E') :
    (point n).prodRight.map f ≫ (prodPointIso E').hom = (prodPointIso E).hom ≫ f := by
  apply ObjectProperty.hom_ext
  exact whiskerRight_fst f.hom (point n).obj

/-- The first projection from the product with the point is natural for all morphisms of the
homotopy category. -/
theorem hoProdRightMap_point_comp {E E' : InftyNCat.{u} n}
    (F : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E') :
    hoProdRightMap (point n) F ≫ (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E').hom =
      (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).hom ≫ F := by
  have key : ∀ g : StructuredArrow ((levelwiseWeakEquivalences.{u} n).Q.obj E)
      (levelwiseWeakEquivalences.{u} n).Q,
      hoProdRightMap (point n) g.hom ≫
          (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso g.right).hom =
        (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso E).hom ≫ g.hom := by
    intro g
    induction g using Localization.induction_structuredArrow
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) with
    | hP₀ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right]
      rw [hoProdRightMap_id, Category.id_comp, Category.comp_id]
    | hP₁ f φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      rw [hoProdRightMap_comp, Category.assoc, hoProdRightMap_Q,
        ← CategoryTheory.Functor.map_comp, prodRight_map_comp_prodPointIso_hom,
        CategoryTheory.Functor.map_comp, ← Category.assoc, hφ, Category.assoc]
    | hP₂ w hw φ hφ =>
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at hφ ⊢
      have hn : hoProdRightMap (point n) ((levelwiseWeakEquivalences.{u} n).Q.map w) ≫
          (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso _).hom =
            (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso _).hom ≫
              (levelwiseWeakEquivalences.{u} n).Q.map w := by
        rw [hoProdRightMap_Q, ← CategoryTheory.Functor.map_comp,
          prodRight_map_comp_prodPointIso_hom, CategoryTheory.Functor.map_comp]
      have hi : hoProdRightMap (point n) (Localization.isoOfHom
          (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) w hw).inv ≫
          (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso _).hom =
            (levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso _).hom ≫
              (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
                (levelwiseWeakEquivalences.{u} n) w hw).inv := by
        have h₁ : hoProdRightMap (point n) (Localization.isoOfHom
            (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) w hw).inv ≫
            hoProdRightMap (point n) ((levelwiseWeakEquivalences.{u} n).Q.map w) = 𝟙 _ := by
          rw [← hoProdRightMap_comp, ← Localization.isoOfHom_hom
            (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) w hw,
            Iso.inv_hom_id, hoProdRightMap_id]
        rw [← Category.comp_id (hoProdRightMap (point n) _ ≫ _), ← Iso.hom_inv_id
          (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
            (levelwiseWeakEquivalences.{u} n) w hw), Localization.isoOfHom_hom]
        simp only [Category.assoc]
        rw [← Category.assoc ((levelwiseWeakEquivalences.{u} n).Q.map (prodPointIso _).hom),
          ← hn, Category.assoc, reassoc_of% h₁]
      rw [hoProdRightMap_comp, Category.assoc, hi, ← Category.assoc, hφ, Category.assoc]
  exact key (StructuredArrow.mk F)

end InftyNCat

end HigherCat
