import Canon.Lemmas.InfinityCat.CommutativeModules.SegalCone

/-!
# Maps out of discrete cones

A map out of the nerve of a discrete category is given by its vertices, and one out of the nerve
of a cone on a discrete category by its edges.

## Main results

* `InfinityCat.NerveCone.hom_ext_of_isDiscrete`, `InfinityCat.NerveCone.hom_ext_of_edges`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K] [IsDiscrete K] {X : SSet.{u}}

/-- Maps out of the nerve of a discrete category with the same vertices are equal. -/
theorem hom_ext_of_isDiscrete {φ ψ : nerve K ⟶ X}
    (h : ∀ k, φ.app (op ⦋0⦌) (nerveEquiv.symm k) = ψ.app (op ⦋0⦌) (nerveEquiv.symm k)) :
    φ = ψ := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  have hz : z = (nerve K).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm ((z : ComposableArrows K d.unop.len).obj 0)) := by
    let z' : ComposableArrows K d.unop.len := z
    exact ComposableArrows.ext
      (fun i ↦ (IsDiscrete.eq_of_hom (z'.map (homOfLE (Fin.zero_le i)))).symm)
      fun i hi ↦ Subsingleton.elim _ _
  refine ((congrArg (φ.app d) hz).trans (NatTrans.naturality_apply φ _ _)).trans ?_
  exact (congrArg _ (h _)).trans
    ((NatTrans.naturality_apply ψ _ _).symm.trans (congrArg (ψ.app d) hz.symm))

/-- The map of a leg is the one given by its edge. -/
theorem leftChain_comp_eq (c : K) (φ : nerve (Join K (Fin 1)) ⟶ X) :
    leftChain c ≫ φ = SSet.yonedaEquiv.symm
      (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine congrArg (φ.app (op ⦋1⦌)) (chain_ext fun i ↦ ?_)
  refine (leftChain_obj c _ i).trans ?_
  fin_cases i <;> rfl

/-- Maps out of a cone on a discrete category with the same apex and legs are equal. -/
theorem hom_ext_of_edges {φ ψ : nerve (Join K (Fin 1)) ⟶ X}
    (h₀ : φ.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1) : Join K (Fin 1))) =
      ψ.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1) : Join K (Fin 1))))
    (h₁ : ∀ c, φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))) : φ = ψ := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rcases exists_chain (d := d.unop.len) z with ⟨w, rfl⟩ | ⟨c, w, rfl, -⟩
  · have hw : (freeChain K 0).app d w = (nerve (Join K (Fin 1))).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm (Join.right (0 : Fin 1))) :=
      chain_ext fun i ↦ (freeChain_obj _ i).trans
        (congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))
    exact ((congrArg (φ.app d) hw).trans (NatTrans.naturality_apply φ _ _)).trans
      ((congrArg _ h₀).trans ((NatTrans.naturality_apply ψ _ _).symm.trans
        (congrArg (ψ.app d) hw.symm)))
  · change (leftChain c ≫ φ).app d w = (leftChain c ≫ ψ).app d w
    rw [leftChain_comp_eq, leftChain_comp_eq, h₁]

end InfinityCat.NerveCone
