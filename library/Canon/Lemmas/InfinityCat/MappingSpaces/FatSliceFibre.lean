import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# The fibres of the fat slice over a vertex are the mapping spaces

A simplex of the fat slice over a vertex `y` lying over a vertex `a` is a cylinder with the two
ends `a` and `y`, that is a simplex of `Map(a, y)`.

## Main definitions and results

* `InfinityCat.altSliceOver.ofHomSpace`: the map `Map(a, y) ⟶ W // y`.
* `InfinityCat.altSliceOver.isPullback_ofHomSpace`: it exhibits the fibre over `a`.
* `InfinityCat.altSliceOver.kanComplex_fibre`: the fibres of a quasicategory's fat slice are Kan.
-/

universe u

open CategoryTheory SSet modelCategoryQuillen Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.altSliceOver

variable {W : SSet.{u}} {a y : W _⦋0⦌}

/-- Exchanging the factors turns the end at `0` of `Δ[1] ⊗ Z` into that of `Z ⊗ Δ[1]`. -/
theorem ι₀_braiding (Z : SSet.{u}) :
    ι₀ ≫ (β_ Z Δ[1]).hom = CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := by
  ext : 1 <;> rfl

/-- Exchanging the factors turns the end at `1` of `Δ[1] ⊗ Z` into that of `Z ⊗ Δ[1]`. -/
theorem ι₁_braiding (Z : SSet.{u}) :
    ι₁ ≫ (β_ Z Δ[1]).hom = CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) := by
  ext : 1 <;> rfl

/-- The map from `Map(a, y)` to the fat slice over `y`. -/
noncomputable def ofHomSpace (a y : W _⦋0⦌) :
    homSpace W a y ⟶ altSliceOver (yonedaEquiv.symm y) :=
  altSliceOver.lift ((fst _ _ ▷ Δ[1]) ≫ (β_ _ _).hom ≫ homSpaceCylinder (𝟙 _)) (const a)
    (by rw [ι₀_comp_assoc, reassoc_of% ι₀_braiding, lift_const_zero_homSpaceCylinder])
    (by
      rw [ι₁_comp_assoc, reassoc_of% ι₁_braiding, lift_const_one_homSpaceCylinder, comp_const,
        show (yonedaEquiv.symm y : Δ[0] ⟶ W) = const y from
          (Equiv.symm_apply_eq _).2 (yonedaEquiv_const y).symm, comp_const])

/-- The image of `Map(a, y)` lies over `a`. -/
theorem ofHomSpace_forget : ofHomSpace a y ≫ forget _ = const a :=
  lift_forget _ _ _ _

/-- The cocone of the map from `Map(a, y)` is the cylinder of the identity. -/
theorem ofHomSpace_cocone :
    ofHomSpace a y ▷ Δ[1] ≫ cocone y = (β_ _ _).hom ≫ homSpaceCylinder (𝟙 _) := by
  have h := (whiskerRight_comp_cocone (ofHomSpace a y)).trans (lift_eval _ _ _ _)
  have e : CartesianMonoidalCategory.lift (𝟙 (homSpace W a y)) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1] ≫
      fst (homSpace W a y) Δ[0] ▷ Δ[1] = 𝟙 _ := by
    rw [← comp_whiskerRight, CartesianMonoidalCategory.lift_fst, id_whiskerRight]
  have := congrArg
    (CartesianMonoidalCategory.lift (𝟙 (homSpace W a y)) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1] ≫ ·) h
  rwa [reassoc_of% e, reassoc_of% e] at this

/-- The cylinder of a map into `Map(a, y)`, read in the fat slice. -/
theorem comp_ofHomSpace_cocone {Z : SSet.{u}} (k : Z ⟶ homSpace W a y) :
    (k ≫ ofHomSpace a y) ▷ Δ[1] ≫ cocone y = (β_ _ _).hom ≫ homSpaceCylinder k := by
  rw [comp_whiskerRight_assoc, ofHomSpace_cocone, BraidedCategory.braiding_naturality_left_assoc,
    ← homSpaceCylinder_comp, Category.comp_id]

/-- `Map(a, y)` is the fibre of the fat slice over `y` over the vertex `a`. -/
theorem isPullback_ofHomSpace :
    IsPullback (ofHomSpace a y) (stdSimplex.isTerminalObj₀.from _) (forget _)
      (const a : Δ[0] ⟶ W) := by
  have w : CommSq (ofHomSpace a y) (stdSimplex.isTerminalObj₀.from _) (forget _)
      (const a : Δ[0] ⟶ W) := ⟨by rw [ofHomSpace_forget, comp_const]⟩
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ (fun s ↦
    (exists_homSpaceCylinder_eq ((β_ _ _).hom ≫ s.fst ▷ Δ[1] ≫ cocone y) ?_ ?_).choose) ?_
    (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  · rw [← ι₀_braiding, Category.assoc, SymmetricCategory.symmetry_assoc, ι₀_comp_assoc, ι₀_cocone,
      s.condition, comp_const]
  · rw [← ι₁_braiding, Category.assoc, SymmetricCategory.symmetry_assoc, ι₁_comp_assoc, ι₁_cocone,
      comp_const]
  · intro s
    refine hom_ext_cocone ?_
    rw [comp_ofHomSpace_cocone, Exists.choose_spec
      (p := fun k ↦ homSpaceCylinder k = (β_ _ _).hom ≫ s.fst ▷ Δ[1] ≫ cocone y),
      SymmetricCategory.symmetry_assoc]
  · intro s m hm _
    refine homSpaceCylinder_injective ?_
    rw [Exists.choose_spec (p := fun k ↦ homSpaceCylinder k = (β_ _ _).hom ≫ s.fst ▷ Δ[1] ≫ cocone y),
      ← hm, comp_ofHomSpace_cocone, SymmetricCategory.symmetry_assoc]

/-- The fibres of the fat slice over a vertex of a quasicategory are Kan complexes. -/
theorem kanComplex_fibre [Quasicategory W] {M : SSet.{u}}
    {j : M ⟶ altSliceOver (yonedaEquiv.symm y)} {p : M ⟶ Δ[0]}
    (h : IsPullback j p (forget _) (const a : Δ[0] ⟶ W)) : KanComplex M :=
  let e := h.isoIsPullback _ _ isPullback_ofHomSpace
  have := kanComplex_homSpace_of_quasicategory a y
  have : HomotopicalAlgebra.Fibration e.hom := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.rlp_of_isIso (T := _) e.hom
  HomotopicalAlgebra.isFibrant_of_fibration e.hom

end InfinityCat.altSliceOver
