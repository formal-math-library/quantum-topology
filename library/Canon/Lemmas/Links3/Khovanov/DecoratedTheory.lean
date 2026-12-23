/-
The action of a dotted cobordism in the field theory of `R[X]/(X² - t)`.
-/
import Canon.Published3.Khovanov.DecoratedTheory

/-!
# The action of a dotted cobordism in the field theory of `R[X]/(X² - t)`

The functor `Published3.decoratedFieldTheory t` is additive, and the class of a dotted cobordism
acts by the matrix `Published3.dottedEntry 0 t`.
-/

open CategoryTheory BarNatan KhovanovB

namespace Published3

universe u

variable {R : Type u} [CommRing R] [Algebra (ZMod 2) R] (t : R) {O O' : Smoothing 0}

/-- The class of a dotted cobordism acts by the matrix of the dotted cobordism. -/
theorem decoratedFieldTheory_map_homMk (C : DottedCobordism O O') :
    (decoratedFieldTheory t).map (Wehrli.CobEll.homMk C) =
      ModuleCat.ofHom (Matrix.vecMulLinear (Matrix.of (dottedEntry 0 t C))) :=
  ModuleCat.hom_ext <| LinearMap.ext fun v =>
    congrArg (Matrix.vecMul v) (decoratedMatrix_freeMk t C)

/-- The matrix entries of the action of the class of a dotted cobordism. -/
theorem decoratedFieldTheory_map_homMk_single (C : DottedCobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    (ModuleCat.Hom.hom ((decoratedFieldTheory t).map (Wehrli.CobEll.homMk C)) :
      (Finset O.Loop → R) →ₗ[R] (Finset O'.Loop → R)) (Pi.single S 1) S' =
        dottedEntry 0 t C S S' := by
  rw [decoratedFieldTheory_map_homMk]
  exact congrFun (Matrix.single_one_vecMul S (Matrix.of (dottedEntry 0 t C))) S'

instance decoratedFieldTheory_additive : (decoratedFieldTheory t).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (Wehrli.CobEll.quotient 0).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (Wehrli.CobEll.quotient 0).map_surjective (X := X.as) (Y := Y.as) g
    refine (congrArg (decoratedFieldTheory t).map
      ((Wehrli.CobEll.quotient 0).map_add (f := f) (g := g)).symm).trans ?_
    refine ModuleCat.hom_ext <| LinearMap.ext fun v => ?_
    exact (congrArg (Matrix.vecMul v) (map_add (decoratedMatrix t (Cob3Dot.smoothing X.as)
      (Cob3Dot.smoothing Y.as)) f g)).trans (Matrix.vecMul_add _ _ _)

end Published3
