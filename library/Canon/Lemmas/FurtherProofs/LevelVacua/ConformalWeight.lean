/-
Conformal weights of the modules of one level.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.ConformalWeight
import Canon.Lemmas.FurtherProofs.AffineModules.WeightForm
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# Conformal weights

## Main results

* `LevelVacua.LevelData.conformalWeight_nonneg`: conformal weights are not negative.
* `LevelVacua.LevelData.conformalWeight_eq`: the conformal weight of the weight `x` at level `k` is
  `(x, x + 2 ρ) / (2 (k + h))`, `h` the dual Coxeter number.
-/

open LieAlgebra.AffineLaurent QuantumGroup

namespace LevelVacua.LevelData

variable (D : LevelData)

/-- Conformal weights are not negative. -/
theorem conformalWeight_nonneg (w : D.Label) : 0 ≤ D.conformalWeight w := by
  obtain ⟨q, hq, -, h⟩ := (D.isIntegrable w).exists_energy_nonneg (hρ := D.isSmoothModule_rep w)
  have e := smul_left_injective ℂ (D.isIntegrable w).ne_zero
    ((D.sugawara_zero_highestVector w).symm.trans h)
  rwa [Complex.ofReal_inj.1 e]

/-- **The conformal weights** in the coordinates of the fundamental weights. -/
theorem conformalWeight_eq {C : CartanDatum D.index} (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)
    (w : D.Label) : (D.conformalWeight w : ℂ) =
      C.scaledWeightForm (fun i => w.1 i) ((fun i => (w.1 i : ℤ)) + 2 • C.rho) /
        (2 * (C.lacingNumber * (D.level + C.dualCoxeterNumber) * C.index)) :=
  smul_left_injective ℂ (D.isIntegrable w).ne_zero ((D.sugawara_zero_highestVector w).symm.trans
    (LieAlgebra.AffineDatum.IsHighest.energy_eq hC hA hcm (hρ := D.isSmoothModule_rep w)
      (x := fun i => (w.1 i : ℤ)) (by simpa using (D.isIntegrable w).toIsHighest)))

end LevelVacua.LevelData
