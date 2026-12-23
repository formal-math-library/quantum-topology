/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulWeights
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue

/-!
# Closures of factorizations for two strands

The closure of a factorization for two strands whose class is that of a crossing, with another
action of the scalings, is a Koszul complex.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_strandClosure_iso`: the closure.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky FurtherTheory
open FurtherNotions.KnorrerMatrix

namespace FurtherNotions.OblomkovRozansky

/-- If the image of a factorization for two strands is a crossing, with another action of the
scalings, then its closure is a Koszul complex. -/
theorem nonempty_strandClosure_iso
    {K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z} {t : Bool}
    {p r : ℤ} (e : (homotopyClass 2).obj (strandImage 0 K) ≅ (homotopyClass 2).obj
      ((letterFactorization ((0 : Fin (2 - 1)), t)).twist (scalingCharacter _ 2 2 p r))) (a b : ℤ) :
    Nonempty ((closureFunctor 2).obj ((homotopyClass 2).obj ((degreeShift a b).obj
        ((knorrerFunctor 2).obj ((inclusionFunctor (strands_le (n := 2) 0)).obj
          ((Quotient.functor _).obj K))).as)) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueKoszul (p - a - 1) (r - b - 1)
        (if t then 0 else 1))) := by
  have f := twistIso (2 - a) (-b) e
  rw [strandImage, degreeShift_obj, twist_twist, twist_twist] at f
  obtain ⟨c⟩ := nonempty_twist_letter t (2 - a + p) (-b + r)
  rw [degreeShift_obj, show -a = 2 - a + -((2 : ℕ) * ((2 : ℕ) - 1) : ℤ) by push_cast; ring,
    show -b = -b + -0 by ring, show p - a - 1 = 2 - a + p - 3 by ring,
    show r - b - 1 = -b + r - 1 by ring]
  exact ⟨(closureFunctor 2).mapIso f ≪≫ c⟩

end FurtherNotions.OblomkovRozansky

end
