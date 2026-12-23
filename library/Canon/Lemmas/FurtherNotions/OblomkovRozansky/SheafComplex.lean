/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BraidWeights
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CommutingSupport
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulWeights

/-!
# The complex of a braid on the free flag Hilbert scheme

The complex `braidSheafComplex` does not depend on the word of the braid, and its homology lives
where the two matrices commute.  For a crossing of two strands it is a Koszul complex.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_mk`: the complex by any word.
* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_σ`: the crossing of two strands.
* `FurtherNotions.OblomkovRozansky.isSupportedOnCommutingLocus_braidSheafComplex`: the support.
-/

open Braid CategoryTheory MatrixFactorization
open OblomkovRozansky FurtherTheory FurtherTheory.CrossingTwist

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The complex of a braid is given by the Koszul matrices of the letters of any word. -/
theorem nonempty_braidSheafComplex_wordFactorization (v : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj ((wordFactorization v).twist
        (scalingCharacter _ n 2 (n * (n - 1) + wordExponent v) (wordExponent v))))) := by
  obtain ⟨a⟩ := nonempty_crossingProduct_iso
    (exists_braidWord (BraidGroup.mk n (FreeGroup.mk v))).choose
  obtain ⟨e⟩ := nonempty_wordFactorization_congr
    (exists_braidWord (BraidGroup.mk n (FreeGroup.mk v))).choose_spec
  exact ⟨(closureFunctor n).mapIso (twistIso _ _ (a ≪≫ e))⟩

/-- **Any word.**  The complex of a braid is that of the product of the crossings in any word, up to
isomorphism in the derived category. -/
theorem nonempty_braidSheafComplex_mk (v : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk v))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj ((crossingProduct v).twist
        (scalingCharacter _ n 2 (n * (n - 1) + wordExponent v) (wordExponent v))))) := by
  obtain ⟨a⟩ := nonempty_braidSheafComplex_wordFactorization v
  obtain ⟨b⟩ := nonempty_crossingProduct_iso v
  exact ⟨a ≪≫ (closureFunctor n).mapIso (twistIso _ _ b.symm)⟩

/-- **The crossing of two strands** has the Koszul complex `[x₁₁ - x₂₂, 0]`. -/
theorem nonempty_braidSheafComplex_σ :
    Nonempty ((stableQuasiIsos 2).Q.obj (braidSheafComplex (BraidGroup.σ (0 : Fin 1))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueKoszul 0 0 0)) := by
  obtain ⟨a⟩ := nonempty_braidSheafComplex_wordFactorization (n := 2) [((0 : Fin 1), true)]
  obtain ⟨b⟩ := nonempty_twist_letter true 3 1
  exact ⟨a ≪≫ b⟩

/-- **The support.**  The homology of the complex lives where `X` and `Y` commute. -/
theorem isSupportedOnCommutingLocus_braidSheafComplex (β : BraidGroup n) :
    (braidSheafComplex β).IsSupportedOnCommutingLocus :=
  (nonempty_braidSheafComplex_iso β).elim (isSupportedOnCommutingLocus_closureComplex _).of_iso

end FurtherNotions.OblomkovRozansky
