import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy

/-!
# Lifting transformations along equivalences

An equivalence of quasicategories induces one on maps out of any simplicial set, so a
transformation between the images of two maps is, up to homotopy, the image of one between them.

## Main results

* `InfinityCat.IsEquivalence.exists_lift_transformation`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {M N K : SSet.{u}} {F : M ⟶ N}

/-- **Transformations lift along equivalences**, with given ends and, at each vertex, the same
class of image. -/
theorem IsEquivalence.exists_lift_transformation (hF : IsEquivalence F) {a b : K ⟶ M}
    (H : K ⊗ Δ[1] ⟶ N) (h₀ : ι₀ ≫ H = a ≫ F) (h₁ : ι₁ ≫ H = b ≫ F) :
    ∃ (L : K ⊗ Δ[1] ⟶ M) (l₀ : ι₀ ≫ L = a) (l₁ : ι₁ ≫ L = b), ∀ z,
      HomotopyCategory.homMk (V := (truncation 2).obj N)
          ((MapEdge.component L l₀ l₁ z).map F).toTruncated =
        HomotopyCategory.homMk (MapEdge.component H h₀ h₁ z).toTruncated := by
  have := hF.1
  have := hF.2.1
  let ψ := (ihom K).map F
  let pt : ∀ f : K ⟶ M, ((ihom K).obj M) _⦋0⦌ := fun f =>
    SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f))
  have hpt : ∀ f, ψ.app _ (pt f) = SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f ≫ F)) := fun f => by
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  let e₀ : Edge (ψ.app _ (pt a)) (ψ.app _ (pt b)) := Edge.mk (SSet.yonedaEquiv (curry H))
    ((δ_rev_yonedaEquiv_curry H 0).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) h₀).trans (hpt a).symm))
    ((δ_rev_yonedaEquiv_curry H 1).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) h₁).trans (hpt b).symm))
  have := isEquivalence_hoFunctor_map (hF.ihom_map K)
  obtain ⟨m, hm⟩ := this.full.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj M)) (pt a))
    (Y := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj M)) (pt b))
    (HomotopyCategory.homMk e₀.toTruncated)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := (ihom K).obj M) (x := pt a) (y := pt b) m
  have hcm : HomotopyCategory.homMk (c.map ψ).toTruncated =
      HomotopyCategory.homMk e₀.toTruncated :=
    (congrArg (hoFunctor.map ψ).toFunctor.map hc).trans hm
  let L : K ⊗ Δ[1] ⟶ M := uncurry (SSet.yonedaEquiv.symm c.edge)
  have hL : SSet.yonedaEquiv (curry L) = c.edge := by rw [curry_uncurry, Equiv.apply_symm_apply]
  have hend : ∀ (j : Fin 2) (f : K ⟶ M), ((ihom K).obj M).δ j.rev c.edge = pt f →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ L = f := fun j f hf => by
    rw [← hL, δ_rev_yonedaEquiv_curry] at hf
    have h' := congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (curry_injective (SSet.yonedaEquiv.injective hf))
    simpa only [lift_fst_assoc, Category.id_comp] using h'
  refine ⟨L, hend 0 a c.src_eq, hend 1 b c.tgt_eq, fun z => ?_⟩
  have hk : ∀ {X : SSet.{u}} (θ : K ⊗ Δ[1] ⟶ X),
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ θ) =
        (evalAt X z).app _ (SSet.yonedaEquiv (curry θ)) := fun {X} θ => by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    conv_lhs => rw [← uncurry_curry θ, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    rw [evalAt, ← Category.assoc (curry θ), comp_lift, comp_const, Category.comp_id]
  refine Operators.homMk_eq_of_edge_eq (e := (c.map ψ).map (evalAt N z))
    (f := e₀.map (evalAt N z)) ?_ (hk H).symm
    (congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (evalAt N z))).map hcm)
  change (evalAt N z).app _ (ψ.app _ c.edge) =
    F.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ L))
  rw [← hL, ← SSet.yonedaEquiv_comp (curry L) ψ, ← curry_natural_right, ← hk,
    ← SSet.yonedaEquiv_comp, Category.assoc]

end InfinityCat
