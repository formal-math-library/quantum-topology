/-
The higher relative commutants of a Jones tower in the union of its algebras.
-/
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion

/-!
# Higher relative commutants in the union of a Jones tower

`Canon.Subfactor.JonesTower.commutantRegion` is, for all levels `i` and `j` of a Jones tower, the
relative commutant `Subfactor.relativeCommutant` of the level `i` in the level `j`, both read in the
union of the tower.

## Main results

* `Published2.Links.CommutantRegion.commutantRegion_eq_relativeCommutant`
-/

namespace Published2.Links.CommutantRegion

open Canon Canon.Subfactor.JonesTower

universe u

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Canon.Subfactor M} (T : N.JonesTower)

/-- **Higher relative commutants.**  For all levels `i` and `j` of a Jones tower the subalgebra
`commutantRegion i j` of the union is the relative commutant of the level `i` in the level `j`. -/
theorem commutantRegion_eq_relativeCommutant (i j : ℕ) :
    T.commutantRegion i j =
      _root_.Subfactor.relativeCommutant (T.toUnion i).range (T.toUnion j).range := by
  ext x
  rw [_root_.Subfactor.Tower.mem_relativeCommutant_iff]
  rcases le_total i j with h | h
  · rw [T.mem_commutantRegion h]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨⟨X, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩
      have := congrArg (T.toUnion j) ((T.mem_higherRelativeCommutant_iff h X).1 hX a)
      rwa [map_mul, map_mul, T.toUnion_inclLE] at this
    · rintro ⟨⟨X, rfl⟩, hX⟩
      refine ⟨X, (T.mem_higherRelativeCommutant_iff h X).2 fun a => T.toUnion_injective j ?_, rfl⟩
      rw [map_mul, map_mul, T.toUnion_inclLE]
      exact hX _ ⟨a, rfl⟩
  · rw [T.commutantRegion_eq_bot h]
    constructor
    · intro hx
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
      exact ⟨algebraMap_mem _ c, fun s _ => (Algebra.commutes c s).symm⟩
    · rintro ⟨⟨X, rfl⟩, hX⟩
      have hc : T.inclLE h X ∈ Set.center (T.obj i) := Semigroup.mem_center_iff.2 fun a =>
        T.toUnion_injective i (by
          rw [map_mul, map_mul, T.toUnion_inclLE]
          exact hX _ ⟨a, rfl⟩)
      rw [IIOneFactor.center_eq] at hc
      obtain ⟨c, hc⟩ := hc
      refine StarSubalgebra.mem_bot.2 ⟨c, ?_⟩
      rw [← AlgHomClass.commutes (T.toUnion i), hc]
      exact T.toUnion_inclLE h X

end Published2.Links.CommutantRegion
