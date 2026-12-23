import Canon.Lemmas.Links2.TensorPowerTower.Level
import Canon.Published2.DaggerFrame

/-!
# Frames on a level

A frame of `A^{⊗n} ⊗ c` over a power `A^{⊗n}` gives a frame of `c` over the powers of `A` in the
limit category.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Published2.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C} {ι : Type*}

/-- The family in the limit category that a family of morphisms from `A^{⊗n}` to `A^{⊗n} ⊗ c`
gives. -/
def levelFamily (n : ℕ) (u : ι → (BraidRep.tensorPow A n ⟶ BraidRep.tensorPow A n ⊗ c)) (a : ι) :
    powers A ⟶ (Limit.tensorRight c).obj (powers A) :=
  Limit.ofLevel (powers A) ((Limit.tensorRight c).obj (powers A)) n (u a)

theorem isFrame_levelFamily [Fintype ι] {n : ℕ}
    {u : ι → (BraidRep.tensorPow A n ⟶ BraidRep.tensorPow A n ⊗ c)} (hu : DaggerFrame.IsFrame u) :
    DaggerFrame.IsFrame (levelFamily n u) := by
  let Y := (Limit.tensorRight c).obj (powers A)
  have hY : Y.obj.start ≤ n := n.zero_le
  have h := map_sum (AddMonoidHom.mk' (Limit.ofLevel Y Y n) (Limit.ofLevel_add hY hY))
    (fun a => dagger (u a) ≫ u a) Finset.univ
  rw [hu] at h
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h.symm.trans (Limit.ofLevel_id hY))
  refine (congrArg (· ≫ _) (Limit.dagger_ofLevel (X := powers A) n.zero_le hY (u a))).trans ?_
  exact (Limit.ofLevel_comp (Y := powers A) hY n.zero_le hY _ _).symm

end Published2.TensorPowerTower
