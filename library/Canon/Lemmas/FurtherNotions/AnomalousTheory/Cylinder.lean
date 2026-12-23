/-
The linear map of the cylinder over a filled surface.
-/
import Canon.Bordism.Higher.DBrane
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledSurface
import Canon.FurtherNotions.AnomalousTheory

/-!
# Cylinders give isomorphisms

The cylinder over a surface with a filling `H` is a filled cobordism of signature zero, with the
product of a segment and `H` as its 4-manifold.  It goes between two places of the filling, one
behind the other, and is an isomorphism of filled surfaces, so every anomalous theory gives an
isomorphism to it.

* `Supplements.exists_isIso_cobordismMap_cylinder`: this statement.
-/

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB PrTensor FurtherNotions
open scoped Manifold ContDiff

namespace Supplements

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- The cylinder over a filled surface is a filled cobordism that is an isomorphism. -/
theorem exists_isIso_cylinder {M : ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) M) :
    ∃ N₀ N₁ : FilledSurface hφ,
      (⟨N₀.surface, N₀.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M, H⟩ ∧
      (⟨N₁.surface, N₁.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M, H⟩ ∧
      ∃ (f : N₀ ⟶ N₁) (F : FilledCobordism f), IsIso f ∧ F.signature = 0 ∧
        (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') = ⟨M, M, cylinder M⟩ :=
  exists_filledCobordism_cylinder hφ H

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {S : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj}
  {k : Type} [Field k] {T : SubBrTens k} {Q : BrTensPresentation T B}

/-- Every anomalous theory gives an isomorphism to the cylinder over a filled surface. -/
theorem exists_isIso_cobordismMap_cylinder (hQ : Q.IsStrictAtUnit) {M : ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) M) :
    ∃ N₀ N₁ : FilledSurface hφ,
      (⟨N₀.surface, N₀.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M, H⟩ ∧
      (⟨N₁.surface, N₁.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M, H⟩ ∧
      ∃ (f : N₀ ⟶ N₁) (F : FilledCobordism f), F.signature = 0 ∧
        (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') = ⟨M, M, cylinder M⟩ ∧
        ∀ R : {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj //
          IsDBrane R S}, IsIso ((anomalousTheory hφ hQ R).1.map f) := by
  obtain ⟨N₀, N₁, h₀, h₁, f, F, hf, hs, hW⟩ := exists_isIso_cylinder hφ H
  exact ⟨N₀, N₁, h₀, h₁, f, F, hs, hW, fun R => Functor.map_isIso _ f⟩

end Supplements
