/-
Local maps given by coefficients, as cobordism maps are.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Local maps given by coefficients

The map of a cobordism sends `[x, i]` to the sum of `f x y n • [y, i - n]`.  If it is a graded chain
map, bijective on `HF^∞`, and commutes with the maps `ι` up to a homotopy of the same kind, then on
the minus complexes it is a local map, so the correction terms can only increase along it.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)
open FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.HeegaardFloer.Involutive.LocalMap

open _root_.HeegaardFloer

variable {G G' : Type*} [Finite G']

/-- A map given by coefficients of one degree is homogeneous on every flavour. -/
theorem isHomogeneous_levelMap {L : Set ℤ} {f : G → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ}
    {t : ℤ} (hfin : IsSummable f L)
    (hdeg : ∀ x y n, f x y n ≠ 0 → M' y = M x + t + 2 * n) :
    IsHomogeneous (levelDegree (L := L) M) (levelDegree M') t (levelMap f L) := by
  rintro ⟨x, i⟩ ⟨y, k⟩ hq
  rw [Finsupp.mem_support_iff, levelMap_single_apply hfin, one_mul] at hq
  have := hdeg x y _ hq
  simp only [levelDegree]
  omega

end FurtherProofs.RationalSurgery.HeegaardFloer.Involutive.LocalMap
