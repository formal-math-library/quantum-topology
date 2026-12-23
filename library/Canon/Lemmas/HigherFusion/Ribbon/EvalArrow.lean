import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Evaluation of coherent transformations is natural up to homotopy

A coherent transformation `F ⟶ G` gives for an arrow `g : d ⟶ d'` and a vertex `x` of `F(d)` a
path from the image under `G(g)` of its value at `x` to its value at the image of `x`.  So
evaluation at `x` followed by `G(g)` is homotopic to evaluation at the image of `x`.

## Main results

* `HigherCat.coherentNat.homotopyClass_evalAt_comp_map`: naturality up to homotopy.
* `HigherCat.coherentNat.homotopyClass_evalAt_congr`: only the component of the vertex matters.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {d d' : D}

set_option backward.isDefEq.respectTransparency false in
/-- The value of a transformation along an arrow at a vertex, with a time. -/
def coherentNat.evalArrowAt (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    coherentNat F G ⊗ Δ[1] ⟶ G.obj d' where
  app Δ := ↾fun p => SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) ≫
    (lift (SSet.const x) (𝟙 (Δ[1] ⊗ _)) ≫ p.1.1 1 (ComposableArrows.mk₁ g)))
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine (congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_naturality f.unop (lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) ≫
        (lift (SSet.const x) (𝟙 (Δ[1] ⊗ _)) ≫ p.1.1 1 (ComposableArrows.mk₁ g)))).symm
    have h₀ : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f p.2) =
        SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm p.2 :=
      (SSet.yonedaEquiv_symm_naturality_left f.unop p.2).symm
    change lift (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f p.2)) (𝟙 _) ≫
      (lift (SSet.const x) (𝟙 _) ≫
        (p.1.1.comap (SSet.stdSimplex.map f.unop)) 1 (ComposableArrows.mk₁ g)) = _
    rw [h₀]
    simp only [CoherentFamily.comap, ← Category.assoc]
    congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The value along an arrow at the two ends of the time. -/
theorem coherentNat.lift_const_evalArrowAt (g : d ⟶ d') (x : F.obj d _⦋0⦌)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) {Δ : SimplexCategoryᵒᵖ} (φ : (coherentNat F G).obj Δ) :
    (lift (𝟙 (coherentNat F G)) (SSet.const v) ≫ coherentNat.evalArrowAt g x).app Δ φ =
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫
        (lift (SSet.const x) (𝟙 (Δ[1] ⊗ _)) ≫ φ.1 1 (ComposableArrows.mk₁ g))) := by
  have hv : SSet.yonedaEquiv.symm ((SSet.const (X := coherentNat F G) v).app Δ φ) =
      SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  change SSet.yonedaEquiv
      (lift (SSet.yonedaEquiv.symm ((SSet.const (X := coherentNat F G) v).app Δ φ)) (𝟙 _) ≫ _) = _
  rw [hv]
  rfl

/-- **Evaluation is natural up to homotopy.** -/
theorem coherentNat.homotopyClass_evalAt_comp_map (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    HomotopyClass.mk (coherentNat.evalAt (G := G) d x ≫ G.map g) =
      HomotopyClass.mk (coherentNat.evalAt (G := G) d' ((F.map g).app _ x)) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := coherentNat.evalArrowAt g x
      h₀ := by
        ext Δ φ
        refine (coherentNat.lift_const_evalArrowAt g x _ φ).trans ?_
        refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
        exact congrArg SSet.yonedaEquiv (φ.2.evalAt_eq_lift_const_comp g x).1.symm
      h₁ := by
        ext Δ φ
        refine (coherentNat.lift_const_evalArrowAt g x _ φ).trans ?_
        exact congrArg SSet.yonedaEquiv (φ.2.evalAt_eq_lift_const_comp g x).2.symm
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Evaluations at two vertices of one component are homotopic. -/
theorem coherentNat.homotopyClass_evalAt_congr (d : D) {x y : F.obj d _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (coherentNat.evalAt (G := G) d x) =
      HomotopyClass.mk (coherentNat.evalAt (G := G) d y) :=
  congrArg (SSet.π₀.lift (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z))
    fun _ _ e => by
      refine (congrArg (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z))
        e.src_eq.symm).trans (Eq.trans ?_ (congrArg
          (fun z => HomotopyClass.mk (coherentNat.evalAt (G := G) d z)) e.tgt_eq))
      exact HomotopyClass.mk_eq_of_homotopy (coherentNat.evalAtHomotopy G d e.edge)) h

end HigherCat
