/-
Oriented topological field theories in the two parts of the library.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Links.Proofs.Bordism.Category
import Canon.Other.Proofs.TQFT.Basic

/-!
# Topological field theories in the two parts of the library

A topological field theory is a symmetric monoidal functor from the category of closed oriented
`m`-manifolds and classes of bordisms to the category of `k`-modules.  It is defined in the library
twice: as `BordismB.TQFT m (ModuleCat k)`, on the bordism category of
`BordismB.ClosedOrientedManifold m`, and as `Canon.TQFT k m`, on the bordism category
`Canon.Bord m`.  Composition with the symmetric monoidal equivalence
`Published.Links.Bordism.functor m` of the two bordism categories is a bijection between the two
kinds of theories, and an isomorphism of their categories.

## Main results

* `Published.Links.TQFT.tqftEquiv`: the bijection between the two kinds of theories.
* `Published.Links.TQFT.tqftEquivalence`: the equivalence of their categories, with the bijection
  on objects.
-/

open BordismB CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Published.Links.Bordism

noncomputable section

universe u

namespace Published.Links.TQFT

variable {k : Type u} [CommRing k] {m : ℕ}

/-- A theory on `Canon.Bord m`, as a theory on the bordism category of closed oriented manifolds. -/
def ofBord (Z : Canon.TQFT k m) : BordismB.TQFT m (ModuleCat.{u} k) :=
  BordismB.TQFT.ofBraided (functor m ⋙ Z.toFunctor) inferInstance

/-- A theory on the bordism category of closed oriented manifolds, as a theory on `Canon.Bord m`. -/
def toBord (Z : BordismB.TQFT m (ModuleCat.{u} k)) : Canon.TQFT k m where
  toFunctor := inverse m ⋙ Z.toFunctor

/-! ### The round trips -/

/-- Two theories with the same functor and the same comparison maps are equal. -/
theorem theory_ext {Z Z' : BordismB.TQFT m (ModuleCat.{u} k)} (h : Z.toFunctor = Z'.toFunctor)
    (hε : HEq (ε Z.toFunctor) (ε Z'.toFunctor))
    (hμ : ∀ M N, HEq (μ Z.toFunctor M N) (μ Z'.toFunctor M N)) : Z = Z' := by
  obtain @⟨F, b, _, _⟩ := Z
  obtain @⟨G, c, _, _⟩ := Z'
  obtain rfl : F = G := h
  obtain rfl : b = c := by
    have key : b.toLaxMonoidal = c.toLaxMonoidal := Functor.LaxMonoidal.ext (eq_of_heq hε)
      (funext fun M => funext fun N => eq_of_heq (hμ M N))
    cases b
    cases c
    congr 1
  rfl

/-- Two theories on `Canon.Bord m` with the same functor and the same comparison maps are equal. -/
theorem bordTheory_ext {Z Z' : Canon.TQFT k m} (h : Z.toFunctor = Z'.toFunctor)
    (hε : HEq (ε Z.toFunctor) (ε Z'.toFunctor))
    (hμ : ∀ X Y, HEq (μ Z.toFunctor X Y) (μ Z'.toFunctor X Y)) : Z = Z' := by
  obtain ⟨F⟩ := Z
  obtain ⟨G⟩ := Z'
  obtain rfl : F = G := h
  congr 1
  refine Functor.Braided.toMonoidal_injective F (Functor.Monoidal.toLaxMonoidal_injective F ?_)
  exact Functor.LaxMonoidal.ext (eq_of_heq hε) (funext fun X => funext fun Y => eq_of_heq (hμ X Y))

/-- The unit map of a theory after the round trip. -/
theorem ε_toBord_ofBord (Z : Canon.TQFT k m) :
    ε (toBord (ofBord Z)).toFunctor = ε Z.toFunctor := by
  change (ε Z.toFunctor ≫ Z.toFunctor.map (ε (functor m))) ≫
    Z.toFunctor.map ((functor m).map (ε (inverse m))) = _
  rw [Category.assoc, ← Z.toFunctor.map_comp, ε_functor_comp_map_ε_inverse]
  exact (congrArg (CategoryStruct.comp _) (Z.toFunctor.map_id _)).trans (Category.comp_id _)

/-- The tensorators of a theory after the round trip. -/
theorem μ_toBord_ofBord (Z : Canon.TQFT k m) (X Y : Canon.Bord m) :
    μ (toBord (ofBord Z)).toFunctor X Y = μ Z.toFunctor X Y := by
  change (μ Z.toFunctor _ _ ≫ Z.toFunctor.map (μ (functor m) _ _)) ≫
    Z.toFunctor.map ((functor m).map (μ (inverse m) X Y)) = _
  rw [Category.assoc, ← Z.toFunctor.map_comp, μ_functor_comp_map_μ_inverse]
  exact (congrArg (CategoryStruct.comp _) (Z.toFunctor.map_id _)).trans (Category.comp_id _)

/-- The round trip from `Canon.Bord m` changes nothing. -/
theorem toBord_ofBord (Z : Canon.TQFT k m) : toBord (ofBord Z) = Z :=
  bordTheory_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg Z.toFunctor.map (functor_map_inverse_map f)))
    (heq_of_eq (ε_toBord_ofBord Z)) fun X Y => heq_of_eq (μ_toBord_ofBord Z X Y)

/-- The round trip to `Canon.Bord m` changes nothing. -/
theorem ofBord_toBord (Z : BordismB.TQFT m (ModuleCat.{u} k)) :
    ofBord (toBord Z) = Z := by
  refine theory_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun M N f =>
    heq_of_eq (congrArg Z.map (inverse_map_functor_map f))) (heq_of_eq ?_) fun M N => heq_of_eq ?_
  · change (ε Z.toFunctor ≫ Z.map (ε (inverse m))) ≫ Z.map ((inverse m).map (ε (functor m))) = _
    rw [Category.assoc, ← Z.map_comp, ε_inverse_comp_map_ε_functor]
    exact (congrArg (CategoryStruct.comp _) (Z.map_id _)).trans (Category.comp_id _)
  · change (μ Z.toFunctor _ _ ≫ Z.map (μ (inverse m) _ _)) ≫
      Z.map ((inverse m).map (μ (functor m) M N)) = _
    rw [Category.assoc, ← Z.map_comp, μ_inverse_comp_map_μ_functor]
    exact (congrArg (CategoryStruct.comp _) (Z.map_id _)).trans (Category.comp_id _)

/-! ### The bijection -/

/-- **Topological field theories.**  The theories `Canon.TQFT k m` on the bordism category
`Canon.Bord m` are in bijection with the theories `BordismB.TQFT m (ModuleCat k)` on the bordism
category of `BordismB.ClosedOrientedManifold m`: a theory of the first kind is composed with the
symmetric monoidal equivalence between the two bordism categories. -/
def tqftEquiv : Canon.TQFT k m ≃ BordismB.TQFT m (ModuleCat.{u} k) where
  toFun := ofBord
  invFun := toBord
  left_inv := toBord_ofBord
  right_inv := ofBord_toBord

/-- Corresponding theories have the same modules. -/
theorem tqftEquiv_obj (Z : Canon.TQFT k m) (M : ClosedOrientedManifold m) :
    (tqftEquiv Z).obj M = Z.toFunctor.obj ⟨M.toOther⟩ :=
  rfl

/-- Corresponding theories have the same maps for a bordism: the value of the second at the class of
`W` is the value of the first at the class of the bordism `(-1)^m W` over the other model. -/
theorem tqftEquiv_map_mk (Z : Canon.TQFT k m) {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    (tqftEquiv Z).map (Hom.mk W) = Z.toFunctor.map (Canon.Bord.homMk (toOther W)) :=
  rfl

/-- Corresponding theories have the same unit map. -/
theorem tqftEquiv_ε (Z : Canon.TQFT k m) :
    ε (tqftEquiv Z).toFunctor = ε Z.toFunctor :=
  (congrArg (CategoryStruct.comp _) (Z.toFunctor.map_id _)).trans (Category.comp_id _)

/-- Corresponding theories have the same tensorators, up to the identity of the disjoint union. -/
theorem tqftEquiv_μ (Z : Canon.TQFT k m) (M N : ClosedOrientedManifold m) :
    μ (tqftEquiv Z).toFunctor M N =
      μ Z.toFunctor ⟨M.toOther⟩ ⟨N.toOther⟩ ≫ Z.toFunctor.map (Canon.Bord.ofDiffeomorph
        (X := ⟨M.toOther.disjointUnion N.toOther⟩) (Y := ⟨(M.sum N).toOther⟩)
        (sumRefl M N) (isOrientationPreserving_sumRefl M N)) :=
  rfl

/-! ### Morphisms of theories -/

/-- The natural transformation underlying a morphism of theories on `Canon.Bord m`. -/
abbrev natTrans {Z Z' : Canon.TQFT k m} (η : Z ⟶ Z') : Z.toFunctor ⟶ Z'.toFunctor :=
  InducedCategory.Hom.hom (InducedCategory.Hom.hom η) |>.hom

/-- The underlying natural transformation of a morphism of theories is monoidal. -/
instance isMonoidal_natTrans {Z Z' : Canon.TQFT k m} (η : Z ⟶ Z') :
    NatTrans.IsMonoidal (natTrans η) :=
  (InducedCategory.Hom.hom (InducedCategory.Hom.hom η)).isMonoidal

/-- The bijection `tqftEquiv` on morphisms of theories, which are monoidal natural transformations:
the component of a morphism at a manifold is unchanged. -/
def tqftFunctor : Canon.TQFT k m ⥤ BordismB.TQFT m (ModuleCat.{u} k) where
  obj := tqftEquiv
  map {Z Z'} η := ⟨⟨Functor.whiskerLeft (functor m) (natTrans η),
    NatTrans.IsMonoidal.whiskerLeft (F₁ := functor m) (natTrans η)⟩⟩

/-- Two morphisms of theories with the same components are equal. -/
instance faithful_tqftFunctor : (tqftFunctor (k := k) (m := m)).Faithful where
  map_injective {Z Z' η θ} h := by
    have h' : Functor.whiskerLeft (functor m) (natTrans η) =
        Functor.whiskerLeft (functor m) (natTrans θ) :=
      congrArg (fun t : ofBord Z ⟶ ofBord Z' => (InducedCategory.Hom.hom t).hom) h
    have : natTrans η = natTrans θ := by
      ext1
      funext X
      exact congrArg (fun t => t.app (ClosedOrientedManifold.ofOther X.manifold)) h'
    exact InducedCategory.hom_ext (InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext this))

/-- The components of a morphism of theories of one kind make one of the other kind. -/
instance full_tqftFunctor : (tqftFunctor (k := k) (m := m)).Full where
  map_surjective {Z Z'} α := by
    let β : Z.toFunctor ⟶ Z'.toFunctor :=
      { app X := (InducedCategory.Hom.hom α).hom.app (ClosedOrientedManifold.ofOther X.manifold)
        naturality X Y f := by
          have h := (InducedCategory.Hom.hom α).hom.naturality ((inverse m).map f)
          have e₁ := congrArg Z.toFunctor.map (functor_map_inverse_map f)
          have e₂ := congrArg Z'.toFunctor.map (functor_map_inverse_map f)
          exact (congrArg (fun t => CategoryStruct.comp t _) e₁.symm).trans
            (h.trans (congrArg (CategoryStruct.comp _) e₂)) }
    have hβ : NatTrans.IsMonoidal β := by
      have h : NatTrans.IsMonoidal
          (Functor.whiskerLeft (inverse m) (InducedCategory.Hom.hom α).hom) := inferInstance
      exact ⟨(congrArg (fun t => CategoryStruct.comp t _) (ε_toBord_ofBord Z).symm).trans
          (h.unit.trans (ε_toBord_ofBord Z')),
        fun X Y => (congrArg (fun t => CategoryStruct.comp t _)
          (μ_toBord_ofBord Z X Y).symm).trans ((h.tensor X Y).trans
            (congrArg (CategoryStruct.comp _) (μ_toBord_ofBord Z' X Y)))⟩
    exact ⟨⟨⟨β, hβ⟩⟩, rfl⟩

/-- Every theory corresponds to one on `Canon.Bord m`. -/
instance essSurj_tqftFunctor : (tqftFunctor (k := k) (m := m)).EssSurj where
  mem_essImage Z := ⟨tqftEquiv.symm Z, ⟨eqToIso (tqftEquiv.apply_symm_apply Z)⟩⟩

/-- The functor between the categories of theories is an equivalence. -/
instance isEquivalence_tqftFunctor : (tqftFunctor (k := k) (m := m)).IsEquivalence where

/-- **The categories of topological field theories.**  The categories of the theories
`Canon.TQFT k m` and `BordismB.TQFT m (ModuleCat k)`, with monoidal natural transformations, are
equivalent; the equivalence is the bijection `tqftEquiv` on theories and keeps the components of
the morphisms. -/
def tqftEquivalence : Canon.TQFT k m ≌ BordismB.TQFT m (ModuleCat.{u} k) :=
  tqftFunctor.asEquivalence

end Published.Links.TQFT
