import Canon.Lemmas.Links2.TensorPowerTower.DirectLimit
import Canon.Lemmas.Links2.TensorPowerTower.LevelFrame
import Canon.Published2.TensorPowerTower.Sector

/-!
# Amplimorphisms on a level

The amplimorphism of a frame that comes from a power is computed on this power.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Published2.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C} {ι : Type*} [Fintype ι]

/-- The entries of the amplimorphism on the endomorphisms of the power with the frame: the entry of
`x` in the row `a` and the column `b` is `(u a)† ∘ (x ⊗ 1_c) ∘ u b`. -/
theorem frameHom_ofLevel {n : ℕ} {u : ι → (BraidRep.tensorPow A n ⟶ BraidRep.tensorPow A n ⊗ c)}
    (hu : DaggerFrame.IsFrame u) (x : BraidRep.tensorPow A n ⟶ BraidRep.tensorPow A n) (a b : ι) :
    frameHom _ (isFrame_levelFamily hu) (LimitAlgebra.ofLevel n x) a b =
      LimitAlgebra.ofLevel n (u b ≫ x ▷ c ≫ dagger (u a)) := by
  let X := powers A
  let Y := (Limit.tensorRight c).obj (powers A)
  refine Eq.trans (congrArg (Limit.ofLevel X Y n (u b) ≫ · ≫ dagger (Limit.ofLevel X Y n (u a))) ?_)
    (Limit.ofLevel_comp_comp_dagger (X := X) (Y := Y) (X' := X) (Y' := Y) n.zero_le n.zero_le
      n.zero_le n.zero_le (u b) (x ▷ c) (u a)).symm
  exact Limit.tensorRight_map_ofLevel (X := X) (Y := X) n.zero_le n.zero_le x c

end Published2.TensorPowerTower
