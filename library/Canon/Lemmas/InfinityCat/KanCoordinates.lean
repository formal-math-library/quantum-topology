import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Kan fibrations whose fibres are products of Kan complexes

If the simplices over each simplex `y` of the base are the families of simplices of Kan complexes
`K j`, with `j` in a set that the simplicial operators do not enlarge, then the map is a Kan
fibration.

## Main results

* `SSet.fibration_of_existsUnique`.
-/

universe w u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

/-- A map of simplicial sets is a Kan fibration if its simplices over each simplex of the base are
the families of simplices of some of the given Kan complexes. -/
theorem fibration_of_existsUnique {X Y : SSet.{u}} (p : X ⟶ Y) {ι : Type w} {K : ι → SSet.{u}}
    [∀ j, KanComplex (K j)] (c : ∀ j, X ⟶ K j) (I : ∀ d, Y.obj d → Set ι)
    (hI : ∀ (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (y : Y.obj d), I d' (Y.map θ y) ⊆ I d y)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (y : Y.obj d) (a : ∀ j, (K j).obj d),
      ∃! x : X.obj d, p.app d x = y ∧ ∀ j ∈ I d y, (c j).app d x = a j) :
    Fibration p := by
  rw [fibration_iff, J]
  intro _ _ i hi
  simp only [MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨v⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  choose κ hκ using fun j => KanComplex.hornFilling (t ≫ c j)
  obtain ⟨x, ⟨hx, hxc⟩, -⟩ := h _ (yonedaEquiv b) fun j => yonedaEquiv (κ j)
  have hr : yonedaEquiv.symm x ≫ p = b := yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx])
  refine ⟨⟨{ l := yonedaEquiv.symm x, fac_left := ?_, fac_right := hr }⟩⟩
  ext d s
  have key : ∀ {Z : SSet.{u}} (τ : Δ[n + 1] ⟶ Z),
      τ.app d s.1 = Z.map (stdSimplex.objEquiv s.1).op (yonedaEquiv τ) := fun τ => by
    simp [stdSimplex.map_objEquiv_op_apply]
  refine (h d (b.app d s.1) fun j => (κ j).app d s.1).unique
    ⟨?_, fun j hj => ?_⟩ ⟨?_, fun j _ => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr d) s.1
  · rw [key] at hj
    refine (NatTrans.naturality_apply (c j) _ _).trans ?_
    exact (congrArg _ (hxc j (hI _ _ _ _ hj))).trans (key _).symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) s
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hκ j) d) s

end SSet
