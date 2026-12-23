/-
The product with a closed manifold and the disjoint union.
-/
import Canon.Lemmas.Bordism.Oriented.BordismData
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Pseudofunctor
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Sum

/-!
# Squares between the bordisms of points and their products with a closed manifold

The pseudofunctor `- × S` takes the bordism of a diffeomorphism to that of a diffeomorphism and
commutes with disjoint unions up to the bordisms of the distributivity diffeomorphisms.

## Main definitions

* `objTight S φ`, `pairTight S φ ψ`, `emptyTight S`.
* `IsSquare S φ ψ f g`: through `φ` and `ψ` the product of `f` with `S` is isomorphic to `g`.

## Main results

* `IsSquare.comp`, `IsSquare.sum`, `IsSquare.of_tight`, `IsSquare.nonempty_iso_id`.
-/

open scoped Manifold ContDiff Topology CategoryTheory.Prod
open CategoryTheory Bicategory Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat

variable {k : ℕ} (S : ClosedOrientedManifold k)

/-- The product of an object of dimension zero with `S`. -/
abbrev timesObj (X : CobBicat 0) : CobBicat k :=
  CobBicat.of (obj X.as S)

/-- The product of an oriented diffeomorphism with the identity of `S`. -/
def objTight {X Y : CobBicat 0} (φ : Tight X Y) : Tight (timesObj S X) (timesObj S Y) :=
  ⟨objMap φ.1 S, preserves_objMap φ.2 S⟩

/-- The product of a diffeomorphism with the identity, on a point. -/
theorem objTight_apply {X Y : CobBicat 0} (φ : Tight X Y) (a : X.as.carrier) (s : S.carrier) :
    (objTight S φ).1 ((objDiffeo X.as S).symm (a, s)) = (objDiffeo Y.as S).symm (φ.1 a, s) := by
  refine (objDiffeo Y.as S).injective ?_
  simp [objTight, objMap, liftDiffeomorph_apply]

/-- A disjoint union times `S` is the disjoint union of the products. -/
def distribTight (X Y : CobBicat 0) :
    Tight (timesObj S (X.sum Y)) ((timesObj S X).sum (timesObj S Y)) :=
  ⟨distribute (objDiffeo X.as S) (objDiffeo Y.as S)
      (objDiffeo (ClosedOrientedManifold.sum X.as Y.as) S),
    preserves_distribute _ _ _ (preserves_objDiffeo X.as S) (preserves_objDiffeo Y.as S)
      (preserves_objDiffeo _ S)⟩

/-- Identifications of two products with `S` give one of the product of the disjoint union. -/
def pairTight {X Y : CobBicat 0} {A B : CobBicat k} (φ : Tight (timesObj S X) A)
    (ψ : Tight (timesObj S Y) B) : Tight (timesObj S (X.sum Y)) (A.sum B) :=
  (distribTight S X Y).trans (φ.sum ψ)

/-- The paired identification on the first summand. -/
theorem pairTight_inl {X Y : CobBicat 0} {A B : CobBicat k} (φ : Tight (timesObj S X) A)
    (ψ : Tight (timesObj S Y) B) (a : X.as.carrier) (s : S.carrier) :
    (pairTight S φ ψ).1 ((objDiffeo (X.sum Y) S).symm (Sum.inl a, s)) =
      Sum.inl (φ.1 ((objDiffeo X.as S).symm (a, s))) :=
  congrArg (Sum.map φ.1 ψ.1)
    (distribute_inl (objDiffeo X.as S) (objDiffeo Y.as S)
      (objDiffeo (ClosedOrientedManifold.sum X.as Y.as) S) a s)

/-- The paired identification on the second summand. -/
theorem pairTight_inr {X Y : CobBicat 0} {A B : CobBicat k} (φ : Tight (timesObj S X) A)
    (ψ : Tight (timesObj S Y) B) (b : Y.as.carrier) (s : S.carrier) :
    (pairTight S φ ψ).1 ((objDiffeo (X.sum Y) S).symm (Sum.inr b, s)) =
      Sum.inr (ψ.1 ((objDiffeo Y.as S).symm (b, s))) :=
  congrArg (Sum.map φ.1 ψ.1)
    (distribute_inr (objDiffeo X.as S) (objDiffeo Y.as S)
      (objDiffeo (ClosedOrientedManifold.sum X.as Y.as) S) b s)

/-- The empty manifold times `S` has no points. -/
theorem isEmpty_timesObj_empty : IsEmpty (timesObj S (emptyObj 0)).as.carrier :=
  ⟨fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 0).carrier) (objDiffeo _ S x).1⟩

/-- The empty manifold times `S` is empty. -/
def emptyTight : Tight (timesObj S (emptyObj 0)) (emptyObj k) :=
  haveI := isEmpty_timesObj_empty S
  ⟨Diffeomorph.empty (n := ∞), fun x => isEmptyElim x⟩

/-- The isomorphism of the product of the bordism of a diffeomorphism with the bordism of the
product of the diffeomorphism. -/
def companionObjIso {X Y : CobBicat 0} (φ : Tight X Y) :
    CollarDiffeo (bordism (M := X.as) (N := Y.as) (companion φ) S)
      (BordismB.ofDiffeo (objTight S φ).1 (objTight S φ).2) :=
  ⟨(bordismDiffeo (companion φ) S).trans (cylinderObjDiffeo X.as S).symm,
    (preserves_bordismDiffeo (companion φ) S).diffeomorph_trans
      (preserves_cylinderObjDiffeo X.as S).diffeomorph_symm,
    ⟨1, one_pos, fun p _ => (cylinderObjDiffeo X.as S).injective
      (((cylinderObjDiffeo X.as S).apply_symm_apply _).trans
        (bordismDiffeo_inCollar (companion φ) S p))⟩,
    ⟨1, one_pos, fun p _ => (cylinderObjDiffeo X.as S).injective
      (((cylinderObjDiffeo X.as S).apply_symm_apply _).trans
        (bordismDiffeo_outCollar (companion φ) S p))⟩⟩

/-- The pseudofunctor on the bordism of a diffeomorphism. -/
def mapCompanion {X Y : CobBicat 0} (φ : Tight X Y) :
    (pseudofunctor S).map (companion φ) ≅ companion (objTight S φ) :=
  mapCyl (companionObjIso S φ)

/-- The identification of a disjoint union of bordisms times `S` with the disjoint union of the
products. -/
def bordismSumDiffeo {M M' N N' : ClosedOrientedManifold 0} (f : BordismB M M')
    (g : BordismB N N') :
    (bordism (BordismB.sum f g) S).carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯
      (BordismB.sum (bordism f S) (bordism g S)).carrier :=
  distribute (bordismDiffeo f S) (bordismDiffeo g S) (bordismDiffeo (BordismB.sum f g) S)

/-- A collar times `S` on a point. -/
theorem bordismCollar_symm {M M' L : ClosedOrientedManifold 0} (f : BordismB M M')
    (c : EuclideanHalfSpace 1 × L.carrier → f.carrier) (t : EuclideanHalfSpace 1) (a : L.carrier)
    (s : S.carrier) :
    bordismCollar f S c (t, (objDiffeo L S).symm (a, s)) =
      (bordismDiffeo f S).symm (c (t, a), s) :=
  congrArg (fun q : L.carrier × S.carrier => (bordismDiffeo f S).symm (c (t, q.1), q.2))
    ((objDiffeo L S).apply_symm_apply (a, s))

/-- The identification on a collar, from those on the summands. -/
theorem bordismSumDiffeo_lift {M M' N N' L L' : ClosedOrientedManifold 0} (f : BordismB M M')
    (g : BordismB N N') (c : EuclideanHalfSpace 1 × L.carrier → f.carrier)
    (c' : EuclideanHalfSpace 1 × L'.carrier → g.carrier) (t : EuclideanHalfSpace 1)
    (z : (obj (L.sum L') S).carrier) :
    bordismSumDiffeo S f g (bordismCollar (BordismB.sum f g) S (Manifold.sumCollar c c') (t, z)) =
      Manifold.sumCollar (bordismCollar f S c) (bordismCollar g S c')
        (t, distribute (objDiffeo L S) (objDiffeo L' S) (objDiffeo (L.sum L') S) z) := by
  obtain ⟨⟨a | a, s⟩, rfl⟩ := (objDiffeo (L.sum L') S).symm.surjective z
  · have h₁ := bordismCollar_symm S (L := L.sum L') (BordismB.sum f g)
      (Manifold.sumCollar c c') t (Sum.inl a) s
    have h₂ := distribute_inl (bordismDiffeo f S) (bordismDiffeo g S)
      (bordismDiffeo (BordismB.sum f g) S) (c (t, a)) s
    have h₃ := bordismCollar_symm S f c t a s
    have h₄ := distribute_inl (objDiffeo L S) (objDiffeo L' S) (objDiffeo (L.sum L') S) a s
    refine (congrArg (bordismSumDiffeo S f g) h₁).trans (h₂.trans ?_)
    erw [h₄]
    exact (congrArg Sum.inl h₃).symm
  · have h₁ := bordismCollar_symm S (L := L.sum L') (BordismB.sum f g)
      (Manifold.sumCollar c c') t (Sum.inr a) s
    have h₂ := distribute_inr (bordismDiffeo f S) (bordismDiffeo g S)
      (bordismDiffeo (BordismB.sum f g) S) (c' (t, a)) s
    have h₃ := bordismCollar_symm S g c' t a s
    have h₄ := distribute_inr (objDiffeo L S) (objDiffeo L' S) (objDiffeo (L.sum L') S) a s
    refine (congrArg (bordismSumDiffeo S f g) h₁).trans (h₂.trans ?_)
    erw [h₄]
    exact (congrArg Sum.inr h₃).symm

/-- The identification of the products lies over the distributivity of the ends. -/
theorem isOver_bordismSumDiffeo {M M' N N' : ClosedOrientedManifold 0} (f : BordismB M M')
    (g : BordismB N N') :
    BordismB.IsOver (distribTight S (CobBicat.of M) (CobBicat.of N)).1
      (distribTight S (CobBicat.of M') (CobBicat.of N')).1 (bordismSumDiffeo S f g) :=
  ⟨preserves_distribute _ _ _ (preserves_bordismDiffeo f S) (preserves_bordismDiffeo g S)
    (preserves_bordismDiffeo _ S), 1, one_pos,
    fun p _ => bordismSumDiffeo_lift S f g f.inCollar g.inCollar p.1 p.2,
    fun p _ => bordismSumDiffeo_lift S f g f.outCollar g.outCollar p.1 p.2⟩

/-- Through the diffeomorphisms `φ` and `ψ` of the ends the product of `f` with `S` is isomorphic
to `g`. -/
def IsSquare {X Y : CobBicat 0} {A B : CobBicat k} (φ : Tight (timesObj S X) A)
    (ψ : Tight (timesObj S Y) B) (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  Nonempty ((pseudofunctor S).map f ≫ companion ψ ≅ companion φ ≫ g)

namespace IsSquare

variable {S} {X Y Z : CobBicat 0} {A B C : CobBicat k} {φ : Tight (timesObj S X) A}
  {ψ : Tight (timesObj S Y) B} {χ : Tight (timesObj S Z) C}

/-- Squares compose. -/
theorem comp {f : X ⟶ Y} {f' : A ⟶ B} {g : Y ⟶ Z} {g' : B ⟶ C} (hf : IsSquare S φ ψ f f')
    (hg : IsSquare S ψ χ g g') : IsSquare S φ χ (f ≫ g) (f' ≫ g') := by
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := hg
  exact ⟨whiskerRightIso ((pseudofunctor S).mapComp f g) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ j ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i g' ≪≫ α_ _ _ _⟩

/-- The identity is a square. -/
theorem id (φ : Tight (timesObj S X) A) : IsSquare S φ φ (𝟙 X) (𝟙 A) :=
  ⟨whiskerRightIso ((pseudofunctor S).mapId X) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm⟩

/-- The bordisms of compatible diffeomorphisms form a square. -/
theorem of_tight {χ : Tight X Y} {χ' : Tight A B} (h : (objTight S χ).trans ψ = φ.trans χ') :
    IsSquare S φ ψ (companion χ) (companion χ') :=
  ⟨compareMarks (markComp (mapCompanion S χ) (Iso.refl _)) (markComp (Iso.refl _) (Iso.refl _))
    h⟩

/-- Disjoint unions of squares are squares. -/
theorem sum {X' Y' : CobBicat 0} {A' B' : CobBicat k} {φ' : Tight (timesObj S X') A'}
    {ψ' : Tight (timesObj S Y') B'} {f : X ⟶ Y} {f' : A ⟶ B} {g : X' ⟶ Y'} {g' : A' ⟶ B'}
    (hf : IsSquare S φ ψ f f') (hg : IsSquare S φ' ψ' g g') :
    IsSquare S (pairTight S φ φ') (pairTight S ψ ψ') (homSum f g) (homSum f' g') := by
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := hg
  exact ⟨whiskerLeftIso _ (companionComp (distribTight S Y Y') (ψ.sum ψ')).symm ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (squareCell (X := timesObj S (X.sum X')) (Y := timesObj S (Y.sum Y'))
      (f := (pseudofunctor S).map (homSum f g))
      (g := homSum ((pseudofunctor S).map f) ((pseudofunctor S).map g))
      (φ := distribTight S X X') (ψ := distribTight S Y Y')
      (bordismSumDiffeo S f g) (isOver_bordismSumDiffeo S f g)) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (companionSum ψ ψ').symm ≪≫
      (tensorMapComp _ _ _ _).symm ≪≫
      (CobBicat.tensor k).map₂Iso (Iso.prod i j : ((_ ×ₘ _) : (timesObj S X, timesObj S X') ⟶
        (B, B')) ≅ (_ ×ₘ _)) ≪≫
      tensorMapComp _ _ _ _ ≪≫ whiskerRightIso (companionSum φ φ') _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (companionComp (distribTight S X X') (φ.sum φ')) _⟩

/-- A square over one diffeomorphism on the identity has a lower side isomorphic to the
identity. -/
theorem nonempty_iso_id {f : X ⟶ X} {f' : A ⟶ A} (hf : IsSquare S φ φ f f') (i : f ≅ 𝟙 X) :
    Nonempty (f' ≅ 𝟙 A) := by
  obtain ⟨a⟩ := hf
  exact ⟨(λ_ f').symm ≪≫ whiskerRightIso (cancelMarks (Tight.symm_trans φ)).symm f' ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (a.symm ≪≫ whiskerRightIso ((pseudofunctor S).map₂Iso i ≪≫
      (pseudofunctor S).mapId X) _ ≪≫ λ_ _) ≪≫
    cancelMarks (Tight.symm_trans φ)⟩

end IsSquare

end HandleCalculus.ClosedFactor
