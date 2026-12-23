/-
The monodromy on a splitting.
-/
import Canon.Lemmas.FusionTheory.Adjoint
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour

/-!
# Monodromy in the category of a braided fusion theory

The double exchange of two simple objects acts on each splitting by the monodromy phase.

## Main results

* `LatticeConjectures.splitting_comp_monodromy`: the monodromy on a splitting.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The double exchange of two simple objects is the monodromy phase on each splitting. -/
theorem splitting_comp_monodromy (B : T.Braiding) {a b c : M} (i : T.V a b c) :
    splitting i ≫ exchange B.R (simpleObj T a) (simpleObj T b) ≫
        exchange B.R (simpleObj T b) (simpleObj T a) =
      monodromyPhase B a b c • splitting i := by
  rw [← Category.assoc, FusionTheory.Braiding.splitting_comp_exchange, Preadditive.sum_comp]
  simp only [Linear.smul_comp, FusionTheory.Braiding.splitting_comp_exchange, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, B.R_mul_R, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Matrix.one_apply_ne hk.symm]) (by simp),
    Matrix.one_apply_eq, mul_one]
  rfl

end LatticeConjectures
