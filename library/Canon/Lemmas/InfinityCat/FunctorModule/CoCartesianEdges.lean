import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Family

/-!
# Natural coCartesian edges of a restricted module

Let `f : W ⟶ V` be a symmetric monoidal functor and `(s, r)` a module over `V`.  Natural
coCartesian edges of the module restricted along `f` are those of `(s, r)` together with natural
coCartesian edges of `W` that have the same images in `V`.

See more: Lurie, *Higher algebra*, Definition 4.5.1.3.

## Main results

* `InfinityCat.hasCoCartesianEdges_restrictAlong_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K V M W : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {f : W ⟶ V}
  {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **Natural coCartesian edges of a restricted module** are those of the module and of the new
base with the same images. -/
theorem hasCoCartesianEdges_restrictAlong_iff (hm : IsCommutativeModule q s r)
    (hW : IsSymmetricMonoidal qW) (hf : IsSymMonFunctor qW q f) {F G : K ⟶ pullback r f}
    {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj W} :
    HasCoCartesianEdges (pullback.fst r f ≫ s) (pullback.snd r f) F G φ e ↔
      HasCoCartesianEdges s r (F ≫ pullback.fst _ _) (G ≫ pullback.fst _ _) φ
          (e ≫ (ihom (Δ[1] : SSet.{u})).map f) ∧
        (∀ x, IsCoCartesianEdge qW (ihomEdge (e.app _ x))) ∧
          F ≫ pullback.snd _ _ = e ≫ arrowEnd W 0 ∧ G ≫ pullback.snd _ _ = e ≫ arrowEnd W 1 := by
  constructor
  · intro h
    have hr := h.comp_algebra
    obtain ⟨ε, hε, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨⟨ε ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _), fun x => ?_, ?_, ?_, ?_, ?_⟩,
      fun x => ?_, hr⟩
    · rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact (hm.isCoCartesianEdge_components hW hf (hε x)).1
    · rw [Category.assoc, map_arrowEnd, Category.assoc]
    · rw [Category.assoc, map_arrowEnd, Category.assoc]
    · rw [Category.assoc, ← Functor.map_comp]
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        pullback.condition]
    · rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact (hm.isCoCartesianEdge_components hW hf (hε x)).2
  · rintro ⟨h, he, h₀, h₁⟩
    obtain ⟨H, hH, hH₀, hH₁, hHs, hHr⟩ := hasCoCartesianEdges_iff.1 h
    let L : K ⊗ Δ[1] ⟶ pullback r f :=
      pullback.lift H (arrowHomotopy e) (hHr.trans (arrowHomotopy_comp e f).symm)
    have hL₁ : L ≫ pullback.fst _ _ = H := pullback.lift_fst _ _ _
    have hL₂ : L ≫ pullback.snd _ _ = arrowHomotopy e := pullback.lift_snd _ _ _
    refine hasCoCartesianEdges_iff.2 ⟨L, fun k => hm.isCoCartesianEdge_restrictAlong hf.1 ?_ ?_,
      pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, by rw [reassoc_of% hL₁, hHs], hL₂⟩
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hL₁]
      exact hH k
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hL₂, yonedaEquiv_arrowHomotopy]
      exact he k
    · rw [Category.assoc, hL₁, hH₀]
    · rw [Category.assoc, hL₂, h₀, ι₀_arrowHomotopy]
    · rw [Category.assoc, hL₁, hH₁]
    · rw [Category.assoc, hL₂, h₁, ι₁_arrowHomotopy]

end InfinityCat
