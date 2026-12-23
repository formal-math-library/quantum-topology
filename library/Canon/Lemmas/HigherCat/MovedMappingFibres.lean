/-
Homotopy fibres of composition over the ends of a path.
-/
import Canon.Lemmas.HigherCat.MappingFibres

/-!
# Moving maps with homotopies of their images along a path

A path of the target identifies the components of the maps with homotopies of their images to the
constant maps at its two ends.  A map whose image stands still at the start goes to that map with
the path, the same for all parameters.

## Main definitions

* `HigherCat.constPath`: a path, as a path of constant maps.
* `HigherCat.mappingFibre.move`: the bijection of components.

## Main results

* `HigherCat.mappingFibre.move_still`: **a map whose image stands still.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

variable {K X Y : SSet.{u}}

/-- A path as a path of constant maps. -/
abbrev constPath (K : SSet.{u}) (δ : Δ[1] ⟶ Y) : Δ[1] ⟶ (ihom K).obj Y :=
  MonoidalClosed.curry (snd K Δ[1] ≫ δ)

/-- The ends of a path of constant maps are the constant maps at the ends. -/
theorem ofHom_constPath_ev (δ : Δ[1] ⟶ Y) (i : Fin 2) {z : Y _⦋0⦌}
    (hz : δ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = z) :
    pathSpace.ofHom (constPath K δ) ≫ pathSpace.ev _ i = constMapPoint K z := by
  rw [ofHom_curry_ev (snd K Δ[1] ≫ δ) i (s := SSet.const z)
    (by rw [lift_snd_assoc, SSet.const_comp, hz]), constMapPoint, SSet.comp_const]

namespace mappingFibre

variable [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y} (δ : Δ[1] ⟶ Y) {z₀ z₁ : Y _⦋0⦌}
  (h₀ : δ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = z₀)
  (h₁ : δ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = z₁)

/-- **Moving along a path** of the target, the same for all parameters. -/
def move : SSet.π₀ (mappingFibre K f z₀) ≃ SSet.π₀ (mappingFibre K f z₁) :=
  hoPullback.homotopyEquiv ((ihom K).map f ≫ pathSpace.const _) (constPath K δ)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (ofHom_constPath_ev δ 0 h₀) (ofHom_constPath_ev δ 1 h₁)

/-- **A map whose image stands still** at the start goes to that map with the path. -/
theorem move_still (x : K ⟶ X) (hx : x ≫ f = SSet.const z₀) :
    move δ h₀ h₁ (SSet.π₀.mk (SSet.yonedaEquiv
        (point x (SSet.const z₀) ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _)))) =
      SSet.π₀.mk (SSet.yonedaEquiv (point x (snd K Δ[1] ≫ δ)
        (by rw [hx, SSet.ι₀, lift_snd_assoc, SSet.const_comp, h₀])
        (by rw [SSet.ι₁, lift_snd_assoc, SSet.const_comp, h₁]))) := by
  let s : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X := MonoidalClosed.curry (fst K Δ[0] ≫ x)
  have hs : s ≫ (ihom K).map f = 𝟙 _ ≫ constMapPoint K z₀ := by
    rw [Category.id_comp, constMapPoint, ← MonoidalClosed.curry_natural_right, Category.assoc, hx,
      SSet.comp_const]
  have e₀ : point x (SSet.const z₀) ((SSet.comp_const _ _).trans hx.symm) (SSet.comp_const _ _) =
      hoPullback.lift hs := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [point, hoPullback.mk_fst, hoPullback.lift_fst]
    · rw [point, hoPullback.mk_snd, hoPullback.lift_snd]
    · rw [point, hoPullback.mk_path, hoPullback.lift_path, ← Category.assoc, hs, Category.id_comp]
      refine MonoidalClosed.uncurry_injective ?_
      rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        pathSpace.const, MonoidalClosed.uncurry_curry, whiskerLeft_snd, constMapPoint,
        ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, SSet.comp_const,
        SSet.comp_const]
  rw [e₀]
  exact hoPullback.homotopyEquiv_still _ _ _ _ _ _ s rfl hs _ _

end mappingFibre

end HigherCat

end
