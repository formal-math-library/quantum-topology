import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# The fibres of objects over a vertex, and discrete mapping spaces

The fibre of `F / d` over an object `c` is the mapping space from `F c` to `d`.  In the nerve of a
category the simplices of a mapping space are degenerate.

## Main results

* `InfinityCat.overObjects.fibreToMapSpace`, `InfinityCat.overObjects.isIso_fibreToMapSpace`.
* `InfinityCat.nerveMapSpace_eq_from_comp`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section

variable {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) (c : C _⦋0⦌)

/-- The cylinders of the objects over `d` in the fibre over `c`, as arrows from `F c` to `d`. -/
noncomputable def overObjects.fibreToMapSpace :
    pullback (overObjects.base F d) (SSet.const (X := Δ[0]) c) ⟶ D.mapSpace (F.app _ c) d :=
  mapSpace.ofArrows ((β_ Δ[1] _).hom ≫ overObjects.homotopy (pullback.fst _ _))
    (by
      have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          (β_ (Δ[1] : SSet.{u}) (pullback (overObjects.base F d) (SSet.const (X := Δ[0]) c))).hom =
          ι₀ := by
        ext <;> rfl
      rw [reassoc_of% e, overObjects.ι₀_homotopy, pullback.condition, Category.assoc,
        SSet.const_comp, SSet.comp_const])
    (by
      have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          (β_ (Δ[1] : SSet.{u}) (pullback (overObjects.base F d) (SSet.const (X := Δ[0]) c))).hom =
          ι₁ := by
        ext <;> rfl
      rw [reassoc_of% e, overObjects.ι₁_homotopy])

/-- The fibre of `F / d` over `c` is the mapping space from `F c` to `d`. -/
theorem overObjects.isIso_fibreToMapSpace : IsIso (overObjects.fibreToMapSpace F d c) := by
  let M := D.mapSpace (F.app _ c) d
  let g : M ⟶ overObjects F d := overObjects.mk (SSet.const c) (MappingClass.cylinder (𝟙 M))
    (by rw [MappingClass.ι₀_cylinder, SSet.const_comp]) (MappingClass.ι₁_cylinder _)
  refine ⟨pullback.lift g (stdSimplex.isTerminalObj₀.from M)
    (by rw [overObjects.mk_base, SSet.comp_const]), ?_, ?_⟩
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, SSet.comp_const, pullback.condition, SSet.comp_const]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, MappingClass.cylinder,
        BraidedCategory.braiding_naturality_left_assoc, ← mapSpace.arrows_comp, Category.comp_id,
        fibreToMapSpace, mapSpace.arrows_ofArrows, SymmetricCategory.symmetry_assoc]
  · refine mapSpace.hom_ext ?_
    rw [fibreToMapSpace, mapSpace.arrows_comp, mapSpace.arrows_ofArrows,
      BraidedCategory.braiding_naturality_right_assoc, ← overObjects.homotopy_comp,
      pullback.lift_fst, overObjects.homotopy_mk, MappingClass.cylinder,
      SymmetricCategory.symmetry_assoc]

end

/-- In the nerve of a category every simplex of a mapping space is constant. -/
theorem nerveMapSpace_eq_from_comp {E : Type u} [Category.{v} E] {n : ℕ}
    {x y : (nerve E : SSet.{max u v}) _⦋0⦌}
    (g : (Δ[n] : SSet.{max u v}) ⟶ (nerve E).mapSpace x y) (w : (Δ[n] : SSet.{max u v}) _⦋0⦌) :
    g = stdSimplex.isTerminalObj₀.from Δ[n] ≫ (SSet.const w : Δ[0] ⟶ Δ[n]) ≫ g := by
  refine mapSpace.hom_ext ?_
  rw [← Category.assoc, mapSpace.arrows_comp, comp_const,
    nerve.whiskerLeft_const_comp_of_ends _ (mapSpace.lift_const_zero_comp_arrows g)
      (mapSpace.lift_const_one_comp_arrows g) w]

end InfinityCat
