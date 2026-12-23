import Canon.Bridge.Proofs.InfinityCat.KanExtensions.LeftAdjoint
import Canon.Lemmas.InfinityCat.UniversalArrowContraction
import Canon.Lemmas.InfinityFoundations.Proofs.KanExtension.Comparison

/-!
# Pointwise left Kan extensions are universal

The transformation of a pointwise left Kan extension of `Φ` along `f : C ⟶ D` is a universal arrow
from `Φ` to restriction along `f`: maps from `Ψ` to a functor `Ψ'` on `D` are maps from `Φ` to the
restriction of `Ψ'`.  No other functor on `C` is asked to have a left Kan extension.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main result

* `InfinityFoundations.IsPointwiseLeftKanExtension.isUniversalArrow`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open MonoidalClosed (curry uncurry pre)
open InfinityCat hiding mapVertex
open InfinityCat.KanExtensions
open InfinityCat.TwoCells (funSimplex funSimplex_injective)
open InfinityCat.MapEdge (cls mapVertex mapVertex_injective)

universe u

noncomputable section

namespace InfinityFoundations

variable {C D E M Y : SSet.{u}} {f : C ⟶ D}

/-- A family of functors that does not depend on its parameter is constant. -/
theorem curry_fst_eq_const (Φ : M ⟶ E) :
    (curry (fst M Y ≫ Φ) : Y ⟶ (ihom M).obj E) = SSet.const (mapVertex Φ) :=
  SSet.hom_ext fun ⟨⟨_⟩⟩ => rfl

/-- The member at a vertex of a family of transformations, as an edge of functors. -/
theorem funSimplex_fibreIncl (a : (M ⊗ Y) ⊗ Δ[1] ⟶ E) (y : Y _⦋0⦌) :
    funSimplex (fibreIncl y ▷ Δ[1] ≫ a) =
      SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ curryTransformation a) := by
  rw [← yonedaEquiv_curry_eq_funSimplex, curryTransformation, ← MonoidalClosed.curry_natural_left]
  rfl

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- **Pointwise left Kan extensions are universal.** -/
theorem IsPointwiseLeftKanExtension.isUniversalArrow {Φ : C ⟶ E} {Ψ : D ⟶ E} {η : C ⊗ Δ[1] ⟶ E}
    (hη : IsPointwiseLeftKanExtension f Φ Ψ η)
    (e : Edge (X := (ihom C).obj E) (mapVertex Φ) (((pre f).app E).app _ (mapVertex Ψ)))
    (he : e.edge = funSimplex η) : IsUniversalArrow ((pre f).app E) e := by
  let X := underObjects ((pre f).app E) (mapVertex Φ)
  let b : X ⟶ (ihom D).obj E := underObjects.base _ _
  let H : X ⊗ Δ[1] ⟶ (ihom C).obj E := underObjects.homotopy (𝟙 X)
  have : Quasicategory X := underObjects.quasicategory _ _
  let h : (C ⊗ X) ⊗ Δ[1] ⟶ E := (α_ C X Δ[1]).hom ≫ uncurry H
  have hH : curryTransformation h = H := by
    rw [curryTransformation, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]
  obtain ⟨H₀, H₁⟩ := underObjects.homotopy_ends (𝟙 X)
  have h₀ : ι₀ ≫ h = fst C X ≫ Φ := by
    refine MonoidalClosed.curry_injective ?_
    rw [← ι₀_curryTransformation, hH]
    exact H₀.trans (curry_fst_eq_const Φ).symm
  have h₁ : ι₁ ≫ h = f ▷ X ≫ uncurry b := by
    refine MonoidalClosed.curry_injective ?_
    rw [← ι₁_curryTransformation, hH, ← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry]
    exact H₁.trans (congrArg (· ≫ _) (Category.id_comp b))
  obtain ⟨w, w₀, w₁, hw, hinv⟩ := hη.exists_transformation h₀ h₁
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hw
  have face (i : Fin 3) : (X ◁ stdSimplex.δ i) ≫ curry ((α_ C X Δ[2]).inv ≫ σ) =
      curryTransformation (((C ⊗ X) ◁ stdSimplex.δ i) ≫ σ) := by
    rw [curryTransformation, ← MonoidalClosed.curry_natural_left,
      associator_inv_naturality_right_assoc]
  have x₀ : ι₀ ≫ curryTransformation w = SSet.const (mapVertex Ψ) := by
    rw [ι₀_curryTransformation, w₀, curry_fst_eq_const]
  have x₁ : ι₁ ≫ curryTransformation w = b := by
    rw [ι₁_curryTransformation, w₁, MonoidalClosed.curry_uncurry]
  refine isUniversalArrow_of_transformation e x₀ x₁ ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨curry ((α_ C X Δ[2]).inv ≫ σ), ?_, ?_, ?_⟩) ?_
  · have hc : constEdge X e = snd X Δ[1] ≫ curry η := congrArg (snd X Δ[1] ≫ ·)
      ((Equiv.symm_apply_eq _).2 (he.trans (yonedaEquiv_curry_eq_funSimplex η).symm))
    rw [face, s₂, hc, ← MonoidalClosed.curry_natural_left]
    rfl
  · rw [face, s₀, curryTransformation, curryTransformation, MonoidalClosed.curry_pre_app,
      associator_inv_naturality_left_assoc]
  · rw [face, s₁, hH]
  · let v : X _⦋0⦌ := underObjects.ofEdge e
    have v₁ : fibreIncl v ≫ uncurry b = Ψ := mapVertex_injective
      ((mapVertex_fibreIncl_uncurry b v).trans (underObjects.base_ofEdge e))
    have k := congrArg (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ ·)
      (underObjects.homotopy_comp (SSet.const v : Δ[1] ⟶ X) (𝟙 X))
    simp only [Category.comp_id, CartesianMonoidalCategory.lift_whiskerRight_assoc,
      Category.id_comp] at k
    have v₂ : fibreIncl v ▷ Δ[1] ≫ h = η := by
      refine funSimplex_injective ((funSimplex_fibreIncl h v).trans ?_)
      rw [hH]
      refine (congrArg SSet.yonedaEquiv (k.symm.trans (congrArg (lift (𝟙 _) (𝟙 _) ≫ ·)
        (underObjects.homotopy_const_ofEdge e _)))).trans ?_
      refine Eq.trans ?_ he
      refine (congrArg SSet.yonedaEquiv (CartesianMonoidalCategory.lift_snd_assoc _ _ _)).trans ?_
      rw [Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    have := MapEdge.isIso_cls _ rfl rfl (hinv v (by rwa [v₁, v₂]))
    exact (congrArg (((ihom D).obj E).IsInvertibleEdge) (funSimplex_fibreIncl w v)).mp
      ((isInvertibleEdge_iff_isIso_homMk (MapEdge.mapEdge _ rfl rfl)).2 this)

end InfinityFoundations
