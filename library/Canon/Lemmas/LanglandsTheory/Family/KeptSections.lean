import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Sections over a tuple and restriction to kept colours

Restricting a family on correspondences to kept colours takes the sections over a tuple to their
restrictions along the kept points over it.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `LanglandsTheory.toFamily_keep`: restriction to kept colours on sections over a tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain toLevel vertexSections vertexFamily toFamily)

noncomputable section

namespace LanglandsTheory

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ₀ : ComposableArrows O 0)

/-- Kept points commute with levels. -/
theorem keep_toLevel (n : ℕ) :
    partPoints.keep ι α hω (constantChain σ₀ n) ≫ toLevel ω σ₀ n =
      toLevel ω' (σ₀ ⋙ Φ) n ≫ partPoints.keep ι α hω (constantChain σ₀ 0) ▷ Δ[n] := by
  refine (comp_lift _ _ _).trans (Eq.trans ?_ (lift_whiskerRight _ _ _).symm)
  refine congrArg₂ lift
    (partPoints.restrict_keep ι α hω (constantChain σ₀ 0) (OrderHom.const _ (0 : Fin 1))) ?_
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rfl

/-- **Restriction to kept colours on the sections over a tuple.** -/
theorem toFamily_keep
    {G : vertexSections ω β p σ₀ ⟶ vertexSections ω' β' p (σ₀ ⋙ Φ)}
    (hG : partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ◁ G ≫ vertexFamily ω' β' p (σ₀ ⋙ Φ) =
      partPoints.keep ι α hω (constantChain σ₀ 0) ▷ _ ≫ vertexFamily ω β p σ₀) :
    toFamily ω β p σ₀ ≫ correspondenceFamily.keep ι p α hω hβ =
      G ≫ toFamily ω' β' p (σ₀ ⋙ Φ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change partPoints.keep ι α hω (constantChain σ₀ d.unop.len) ≫
      toLevel ω σ₀ _ ≫ _ ◁ SSet.yonedaEquiv.symm x ≫ _ =
    toLevel ω' (σ₀ ⋙ Φ) _ ≫ _ ◁ SSet.yonedaEquiv.symm (G.app d x) ≫ _
  rw [← SSet.yonedaEquiv_symm_comp]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (keep_toLevel ι α hω σ₀ d.unop.len)).trans
      ((Category.assoc _ _ _).trans ?_))
  exact congrArg (toLevel ω' (σ₀ ⋙ Φ) d.unop.len ≫ ·)
    (MarkedPair.whiskerLeft_restrict_sectionFamily hG _).symm

end LanglandsTheory

end
