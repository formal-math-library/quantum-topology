import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# Maps into the underlying infinity-category

Two maps into the underlying infinity-category of a monoidal infinity-category `q : E ⟶ N(Δᵒᵖ)`
are naturally equivalent as soon as they are so as maps into `E`: the interval `[1]` has no
automorphism but the identity, so that the equivalence stays in the fibre over `[1]`.

## Main results

* `FurtherTheory.ExteriorProduct.areNaturallyEquivalent_of_comp_ι`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FurtherTheory.ExteriorProduct

/-- An invertible transformation into a nerve from a constant map at an object without other
automorphisms than the identity to itself is constant. -/
theorem eq_const_of_isInvertibleTransformation {D : Type u} [Category.{0} D] {K : SSet.{u}} {d : D}
    (hd : ∀ (f : d ⟶ d) [IsIso f], f = 𝟙 d) {H : K ⊗ Δ[1] ⟶ nerve D}
    (h₀ : ι₀ ≫ H = SSet.const (nerveEquiv.symm d)) (h₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm d))
    (hH : IsInvertibleTransformation H) : H = SSet.const (nerveEquiv.symm d) := by
  refine FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext (h₀.trans (SSet.comp_const _ _).symm)
    (h₁.trans (SSet.comp_const _ _).symm) fun k => ?_
  have hk : ∀ G : K ⊗ Δ[1] ⟶ nerve D, G.app _ (K.σ 0 k, stdSimplex.objMk₁ 1) =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ G) := fun G => by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (G.app _) (Prod.ext ?_ ?_)
    · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => K.map θ.op k) (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have hs : (SSet.const (nerveEquiv.symm d) : K ⟶ nerve D).app _ k = nerveEquiv.symm d :=
    const_app_zero _ _
  let c := MapEdge.component H h₀ h₁ k
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective
    (Edge.mk c.edge (c.src_eq.trans hs) (c.tgt_eq.trans hs))
  have hf' : (nerve.edgeMk f).edge = c.edge := congrArg Edge.edge hf
  have := isIso_of_isInvertibleEdge_edgeMk f (isInvertibleEdge_of_edge_eq
    (f := Edge.mk' c.edge) hf'.symm (hH k))
  rw [hk, hk]
  refine hf'.symm.trans (Eq.trans ?_ (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).symm)
  rw [hd f, nerve.edgeMk_id]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map θ.op _) (Subsingleton.elim _ _)

/-- Maps into the underlying infinity-category that are naturally equivalent as maps into the total
space are naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_ι {K E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}
    [InnerFibration q] {P P' : K ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (h : AreNaturallyEquivalent (P ≫ (deltaUnderlying 1 q).ι) (P' ≫ (deltaUnderlying 1 q).ι)) :
    AreNaturallyEquivalent P P' := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hq : ∀ {G : K ⟶ (deltaUnderlying 1 q : SSet.{u})} {j : K ⟶ K ⊗ Δ[1]},
      j ≫ H = G ≫ (deltaUnderlying 1 q).ι → j ≫ H ≫ q = SSet.const (NDelta.corolla 1) :=
    fun {G j} h => by rw [← Category.assoc, h, Category.assoc, fibre_ι_comp, SSet.comp_const]
  refine areNaturallyEquivalent_fibre H h₀ h₁
    (eq_const_of_isInvertibleTransformation (d := op (DeltaN.corolla.{u} 1)) (fun f _ => ?_) (hq h₀)
      (hq h₁) fun k => ?_) hH
  · refine Quiver.Hom.unop_inj (funext fun k => ?_)
    have : IsIso (f.unop k) :=
      ⟨(inv f.unop) k, congrFun (IsIso.hom_inv_id f.unop) k, congrFun (IsIso.inv_hom_id f.unop) k⟩
    exact SimplexCategory.eq_id_of_isIso _
  · refine isInvertibleEdge_of_edge_eq ?_ ((hH k).map q)
    exact ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)).symm

end FurtherTheory.ExteriorProduct
