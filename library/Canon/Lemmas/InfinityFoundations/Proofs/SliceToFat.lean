import Canon.Lemmas.Links2.Proofs.InfinityCat.SliceToFat
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.DiskSlices
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# The slice of an infinity-category at an object is equivalent to its fat slice

For an object `x` of an infinity-category `C` the canonical maps `C_{/x} ⟶ C^{/x}` and
`C_{x/} ⟶ C^{x/}` over `C` are equivalences of infinity-categories.

See more: Lurie, *Higher topos theory*, Proposition 4.2.1.5.

## Main results

* `InfinityFoundations.isEquivalence_sliceOverToFat`: the slices over an object.
* `InfinityFoundations.isEquivalence_sliceUnderToFat`: the slices under an object.
-/

universe u

open CategoryTheory Simplicial SSet Opposite ComparisonTheorems.ColimitSlice
open AugmentedSimplexCategory (inl' inr' tensorHomOf inl_comp_tensorHom inr_comp_tensorHom)
open Published2.Links (InfinityCat.overVertexIso_comp_sliceOverToFat Quasicategory.overVertexIso)

namespace InfinityFoundations

variable {C : SSet.{u}}

/-- For a diagram with one vertex the comparison of the slices under it is the one of the slices
under the vertex. -/
theorem comparison_const (x : C _⦋0⦌) :
    comparison (SSet.const x : Δ[0] ⟶ C) = sliceUnderToFat x := by
  ext n η
  refine Subtype.ext (Prod.ext ?_ ?_)
  · ext m z
    let c : m.unop ⟶ ⦋0⦌ := SimplexCategory.const m.unop ⦋0⦌ 0
    have hk : (Δ[0] : SSet.{u}).map c.op conePoint = z.1.1 :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    refine Eq.trans (congrArg (C.map _)
      ((congrArg (onJoin η) hk.symm).trans (onJoin_map η c.op _))) ?_
    refine (Functor.map_comp_apply C _ _ _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm)
    refine congrArg (fun φ ↦ C.map (Quiver.Hom.op φ) (coneUnder η))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
    have h₁ : inl' m.unop n.unop ≫ tensorHomOf c (𝟙 n.unop) = c ≫ inl' ⦋0⦌ n.unop :=
      inl_comp_tensorHom (x₁ := .of m.unop) (y₁ := .of ⦋0⦌) c (𝟙 (WithInitial.of n.unop))
    have h₂ : inr' m.unop n.unop ≫ tensorHomOf c (𝟙 n.unop) = 𝟙 _ ≫ inr' ⦋0⦌ n.unop :=
      inr_comp_tensorHom (x₁ := .of m.unop) (y₁ := .of ⦋0⦌) c (𝟙 (WithInitial.of n.unop))
    exact (apply_ite (tensorHomOf c (𝟙 n.unop)).toOrderHom _ _ _).trans
      (ite_congr rfl (fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom i) h₁)
        fun _ ↦ congrArg (fun φ ↦ φ.toOrderHom ((stdSimplex.objEquiv z.1.2).toOrderHom i)) h₂)
  · exact congrArg SSet.yonedaEquiv.symm (C.map_id_apply n _).symm

variable [Quasicategory C] (x : C _⦋0⦌)

/-- The canonical map from the slice over an object of an infinity-category to the fat slice is an
equivalence of infinity-categories. -/
theorem isEquivalence_sliceOverToFat : InfinityCat.IsEquivalence (sliceOverToFat x) := by
  have h : InfinityCat.IsEquivalence (InfinityCat.altSliceOver.ofSlim x) :=
    Published3.Links.DiskSlices.isEquivalence_of_comp_ofSlim (f := 𝟙 C) (b := 𝟙 _) (b' := 𝟙 _)
      (.of_vert_isIso (by simp)) (.of_vert_isIso (by simp)) _
      (InfinityCat.altSliceOver.ofSlim_forget x) (by simp)
  obtain ⟨_, _, -⟩ := id h
  refine (InfinityCat.isEquivalence_of_isIso (Quasicategory.overVertexIso x).hom).of_comp_left ?_
  rw [InfinityCat.overVertexIso_comp_sliceOverToFat]
  exact h.comp (InfinityCat.isEquivalence_of_isIso _)

/-- The canonical map from the slice under an object of an infinity-category to the fat slice is an
equivalence of infinity-categories. -/
theorem isEquivalence_sliceUnderToFat : InfinityCat.IsEquivalence (sliceUnderToFat x) :=
  comparison_const x ▸ ComparisonTheorems.ColimitSlice.isEquivalence_comparison _

end InfinityFoundations
