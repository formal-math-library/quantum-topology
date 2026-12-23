/-
The counts of discs between the crossings of the two waves.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Vertex

/-!
# Counts on the two waves

The index and the multiplicity at the first basepoint of a class are those of its ends, so a count
vanishes at every other index and multiplicity, and an odd free lens counts once.

## Main results

* `FloerTheory.GenusOneExample.levelCount_eq_zero`, `FloerTheory.GenusOneExample.levelCount_free`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer
open FurtherTheory

noncomputable section

namespace FloerTheory.GenusOneExample

/-- A count of a path vanishes where the index is not one or the multiplicity is another. -/
theorem levelCount_eq_zero (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) {i j : Fin 3} {n : ℤ}
    (h : TrefoilDiagram.height i - TrefoilDiagram.height j ≠ 1 ∨
      (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i ≠ n) :
    levelCount SymmetricProductSpace.mk (range ∘ TrefoilDiagram.lowerCurve)
      (range ∘ TrefoilDiagram.upperCurve) TrefoilDiagram.wPoint J
      (TrefoilDiagram.gen i).1 (TrefoilDiagram.gen j).1 n = 0 := by
  rw [levelCount]
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
  rintro ⟨hμ, -, hm⟩
  rcases h with h | h
  · exact h ((TrefoilDiagram.isMaslovIndex_iff φ 1).1 hμ).symm
  · exact h ((TrefoilDiagram.multiplicity_wPoint_iff φ _).1 ((hm n).2 rfl)).symm

/-- A path with an odd free lens counts it once. -/
theorem levelCount_free {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : TrefoilDiagram.IsOddPath J) :
    levelCount SymmetricProductSpace.mk (range ∘ TrefoilDiagram.lowerCurve)
      (range ∘ TrefoilDiagram.upperCurve) TrefoilDiagram.wPoint J
      (TrefoilDiagram.gen 1).1 (TrefoilDiagram.gen 2).1 0 = 1 := by
  have := TrefoilDiagram.subsingleton_whitneyClass 1 2
  rw [levelCount, if_neg (lt_irrefl 0)]
  refine (finsum_eq_single _ TrefoilDiagram.freeClass
    fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_
  rw [if_pos ⟨(TrefoilDiagram.isMaslovIndex_iff _ 1).2 rfl,
    fun μ h => (TrefoilDiagram.isMaslovIndex_iff _ μ).1 h,
    fun n => by simp [TrefoilDiagram.multiplicity_wPoint_iff]⟩]
  exact (ZMod.natCast_mod _ 2).symm.trans
    ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hJ)).trans Nat.cast_one)

end FloerTheory.GenusOneExample

end
