/-
Field theories in holomorphic symplectic varieties are functors to the category of Moore and
Tachikawa.
-/
import Canon.Lemmas.Bordism.DiffeoAssignment
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FieldTheory.Morphisms

/-!
# Field theories as functors between categories with duality

A field theory for a reductive group `G` whose values are holomorphic symplectic varieties with
finitely many symplectic leaves is the same as a symmetric monoidal functor from the two-dimensional
bordism category to the category of Moore and Tachikawa that sends the circle to `G`.  It respects
duality exactly when the functor sends the tube with two incoming circles to the evaluation of `G`.

## Main results

* `HamiltonianAlgebra.isFieldTheory_iff_exists_braided`: a field theory is such a functor.
* `HamiltonianAlgebra.exists_isFieldTheory_of_braided`: every such functor is a field theory.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BordismB BordismB.ClosedOrientedManifold
open FurtherTheorems.MooreTachikawa FurtherTheorems.MooreTachikawa.HS
open GarsideBaxter.MooreTachikawa (IsHolonomic)

attribute [local instance] finite_connectedComponents isEmpty_components_empty

/-- The power of `G` indexed by the only component of the circle. -/
def FurtherTheorems.MooreTachikawa.HS.powCircle (G : HS) :
    G ≅ G.powers.obj (ConnectedComponents circle.carrier) :=
  ofIso (powerUnique G.group (circleComponent ()) fun _ ↦ circleComponent.symm.injective rfl)

namespace HamiltonianAlgebra

variable {G : HS}

section Laws

variable {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
    (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G.group) True}
  (h : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsHolonomic (Z f).poisson) {dual : Prop}

/-- The laws of a field theory other than duality are those of a symmetric monoidal functor. -/
theorem isFunctorial_toHom_iff :
    G.powers.diffeoFunctor.IsFunctorial (fun f ↦ (Z f).toHom (h f)) ↔ IsFieldTheory Z False := by
  have h₁ : (Z (𝟙 circle)).toHom (h _) = 𝟙 _ ↔ _ := toHom_eq_id_iff circleComponent
  have h₂ : (Z (𝟙 (empty 1))).toHom (h _) = 𝟙 _ ↔ _ := toHom_eq_id_iff_bijective
  refine ⟨fun H ↦ ⟨⟨h₁.1 H.map_circle, h₂.1 H.map_empty, fun f g ↦
    (tensorHom_toHom_eq_iff _ _).1 (H.map_sum f g), fun d hd g ↦
      toHom_eq_iff.1 ((H.map_diffeo d hd g).trans (toHom_reindex _).symm), False.elim⟩, fun f g ↦
      ⟨fun _ ↦ toHom_comp_eq_iff.1 (H.map_comp f g).symm, fun h ↦ (h trivial).elim⟩⟩, fun H ↦
    ⟨h₁.2 H.1.1, h₂.2 H.1.2.1, fun f g ↦ (toHom_comp_eq_iff.2 ((H.2 f g).1 trivial)).symm,
      fun f g ↦ (tensorHom_toHom_eq_iff _ _).2 (H.1.2.2.1 f g), fun d hd g ↦
        (toHom_eq_iff.2 (H.1.2.2.2.1 d hd g)).trans (toHom_reindex _)⟩⟩

/-- The tube with two incoming circles is the evaluation exactly when it is the cotangent bundle. -/
theorem toHom_twoIncoming_iff : (G.powers.diffeoFunctor.sum circle circle).hom ≫
    (Z twoIncoming).toHom (h _) ≫ G.powers.diffeoFunctor.empty.inv =
      evaluation (G.powers.diffeoFunctor.obj circle) ↔
        ((Z twoIncoming).reindex tubeEnds).split.IsCotangentValue :=
  toHom_eq_evaluation_iff circleComponent (componentsSum circle circle)

/-- **Field theories are functors between categories with duality.**  An assignment of holomorphic
symplectic varieties with finitely many symplectic leaves to classes of bordisms is a field theory
exactly when it is a symmetric monoidal functor from bordisms to the category of Moore and Tachikawa
that sends the tube with two incoming circles to the evaluation, closed one-manifolds going to the
powers of `G` indexed by their components. -/
theorem isFieldTheory_iff_exists_braided : IsFieldTheory Z dual ↔
    ∃ (F : ClosedOrientedManifold 1 ⥤ HS) (_ : F.Braided)
      (φ : ∀ M, F.obj M ≅ G.powers.obj (ConnectedComponents M.carrier)),
      (∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
        (hd : M.orientation.Preserves N.orientation d), F.map (Hom.ofDiffeo d hd : M ⟶ N) ≫
          (φ N).hom = (φ M).hom ≫ (G.powers.congr (componentsCongr d)).hom) ∧
      (∀ M N, μ F M N ≫ (φ (M.sum N)).hom =
        ((φ M).hom ⊗ₘ (φ N).hom) ≫ (G.powers.sum (componentsSum M N)).hom) ∧
      ε F ≫ (φ (empty 1)).hom = (G.powers.empty _).hom ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        F.map f ≫ (φ N).hom = (φ M).hom ≫ (Z f).toHom (h f)) ∧
      (dual → μ F circle circle ≫ F.map twoIncoming ≫ η F =
        ((φ circle).hom ⊗ₘ (φ circle).hom) ≫ evaluation _) := by
  refine ⟨fun H ↦ ?_, fun ⟨F, _, φ, h₁, h₂, h₃, h₄, h₅⟩ ↦ ?_⟩
  · obtain ⟨F, _, φ, h₁, h₂, h₃, h₄⟩ := DiffeoFunctor.isFunctorial_iff_exists_braided.1
      ((isFunctorial_toHom_iff h).2 ⟨⟨H.1.1, H.1.2.1, H.1.2.2.1, H.1.2.2.2.1, False.elim⟩, H.2⟩)
    exact ⟨F, ‹_›, φ, h₁, h₂, h₃, h₄, fun hd ↦ (DiffeoFunctor.μ_comp_map_comp_η_eq_iff (h₂ _ _) h₃
      (h₄ _)).2 ((toHom_twoIncoming_iff h).2 (H.1.2.2.2.2 hd))⟩
  · have H := (isFunctorial_toHom_iff h).1
      (DiffeoFunctor.isFunctorial_iff_exists_braided.2 ⟨F, ‹_›, φ, h₁, h₂, h₃, h₄⟩)
    exact ⟨⟨H.1.1, H.1.2.1, H.1.2.2.1, H.1.2.2.2.1, fun hd ↦ (toHom_twoIncoming_iff h).1
      ((DiffeoFunctor.μ_comp_map_comp_η_eq_iff (h₂ _ _) h₃ (h₄ _)).1 (h₅ hd))⟩, H.2⟩

end Laws

/-- **Functors between categories with duality are field theories.**  A symmetric monoidal functor
from bordisms to the category of Moore and Tachikawa that sends the circle to `G` is given by a
field theory, which respects duality if the functor sends the tube with two incoming circles to the
evaluation of `G`. -/
theorem exists_isFieldTheory_of_braided (F : ClosedOrientedManifold 1 ⥤ HS) [F.Braided]
    (i : F.obj circle ≅ G) :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G.group) True)
      (h : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsHolonomic (Z f).poisson)
      (φ : ∀ M, F.obj M ≅ G.powers.obj (ConnectedComponents M.carrier)),
      φ circle = i ≪≫ G.powCircle ∧
      (∀ M N, μ F M N ≫ (φ (M.sum N)).hom =
        ((φ M).hom ⊗ₘ (φ N).hom) ≫ (G.powers.sum (componentsSum M N)).hom) ∧
      ε F ≫ (φ (empty 1)).hom = (G.powers.empty _).hom ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        F.map f ≫ (φ N).hom = (φ M).hom ≫ (Z f).toHom (h f)) ∧
      IsFieldTheory Z (μ F circle circle ≫ F.map twoIncoming ≫ η F =
        (i.hom ⊗ₘ i.hom) ≫ evaluation G) := by
  obtain ⟨v, hv, φ, h₁, h₃, h₂⟩ := DiffeoFunctor.exists_isFunctorial G.powers.diffeoFunctor F
    (i ≪≫ G.powCircle)
  choose Z h hZ using fun {M N : ClosedOrientedManifold 1} (f : M ⟶ N) ↦ exists_toHom_eq (v f)
  obtain rfl : (fun {M N} (f : M ⟶ N) ↦ (Z f).toHom (h f)) = @v := funext₃ fun _ _ f ↦ hZ f
  have H := (isFunctorial_toHom_iff h).1 hv
  refine ⟨Z, h, φ.app, h₁, h₂, h₃, fun f ↦ φ.hom.naturality f, ⟨H.1.1, H.1.2.1, H.1.2.2.1,
    H.1.2.2.2.1, fun hd ↦ (toHom_twoIncoming_iff h).1 ((DiffeoFunctor.μ_comp_map_comp_η_eq_iff
      (φ := φ.app) (h₂ _ _) h₃ (φ.hom.naturality _)).1 (hd.trans ?_))⟩, H.2⟩
  rw [h₁, ← tensorHom_comp_evaluation (H := G.powers.obj _) (powerUnique G.group
    (circleComponent ()) fun _ ↦ circleComponent.symm.injective rfl)]
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

end HamiltonianAlgebra
