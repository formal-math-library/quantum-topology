import Canon.Lemmas.DerivedGeometry.MappingPrestack.HornContraction

/-!
# Arrows growing out of their sources

A family of arrows grows out of the constant arrows at its sources: at time `τ` the arrow runs
from the source to the point `τ` of the given one.

## Main definitions

* `LanglandsSpectral.grow`: the growing arrows.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open SSet SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {B M N : SSet.{u}}

/-- The minimum with `0` on the left is `0`. -/
theorem lift_zero_minMap (f : N ⟶ (Δ[1] : SSet.{u})) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) f ≫ minMap =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.zero_le _)

/-- The minimum with `0` on the right is `0`. -/
theorem lift_minMap_zero (f : N ⟶ (Δ[1] : SSet.{u})) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ minMap =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ min_eq_right (Fin.zero_le _)

/-- The minimum with `1` on the left is the other point. -/
theorem lift_one_minMap (f : N ⟶ (Δ[1] : SSet.{u})) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ minMap = f := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ min_eq_right (Fin.le_last _)

/-- The minimum with `1` on the right is the other point. -/
theorem lift_minMap_one (f : N ⟶ (Δ[1] : SSet.{u})) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ minMap = f := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.le_last _)

/-- A family of arrows grown out of their sources: at time `τ` the arrow runs from the source of
the given one to its point `τ`. -/
def grow (g : M ⟶ (ihom Δ[1]).obj B) : M ⊗ Δ[1] ⟶ (ihom Δ[1]).obj B :=
  toArrows ((α_ _ _ _).hom ≫ (M ◁ minMap) ≫ toHomotopy g)

/-- The arrows grow out of their sources. -/
theorem ι₀_grow (g : M ⟶ (ihom Δ[1]).obj B) :
    ι₀ ≫ grow g = (g ≫ source B) ≫ constArrow B := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, grow, toHomotopy_toArrows, toHomotopy_comp_constArrow, comp_source,
    ← Category.assoc, ← Category.assoc, ← Category.assoc (fst M Δ[1])]
  congr 1

/-- The arrows grow to the given ones. -/
theorem ι₁_grow (g : M ⟶ (ihom Δ[1]).obj B) : ι₁ ≫ grow g = g := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₁]
  · have : (ι₁ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (snd M Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_one_minMap, Category.id_comp]

/-- The sources of the growing arrows do not move. -/
theorem grow_source (g : M ⟶ (ihom Δ[1]).obj B) :
    grow g ≫ source B = fst M Δ[1] ≫ g ≫ source B := by
  rw [comp_source, comp_source g, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc,
    ← Category.assoc (fst M Δ[1])]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₀]
  · have : (ι₀ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_minMap_zero, ι₀_snd, comp_const]

/-- The ends of the growing arrows run along the given ones. -/
theorem grow_target (g : M ⟶ (ihom Δ[1]).obj B) : grow g ≫ target B = toHomotopy g := by
  rw [comp_target, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₁]
  · have : (ι₁ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_minMap_one, Category.id_comp]

end LanglandsSpectral
