import Canon.Lemmas.Cluster.QuantumIntertwiner.Phase
import Canon.Published3.Cluster.DoubleWeylOperator

/-!
# The Weyl operators of the quantum double

The proofs on quantum intertwiners take the Weyl operators of the double from the Schrödinger
representation of phase space. They are the official ones.

## Main result

* `Published3.Links.DoubleWeylOperator.doubleSystem_eq`
-/

open Cluster MeasureTheory

namespace Published3.Links.DoubleWeylOperator

variable {I : Type*} [Fintype I]

/-- **The Weyl system of the double** on `L²(ℝ^I)` consists of the official Weyl operators. -/
theorem doubleSystem_eq (f : RationalFeed I) (ħ : ℝ) (u : (I → ℝ) × (I → ℝ)) :
    f.doubleSystem ħ u = doubleWeylOperator f ħ u := by
  ext h : 1
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ))
    fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2)).quasiMeasurePreserving
  have h1 := hq.ae_eq_comp (Schrodinger.coeFn_translation
    (fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2)) h)
  refine .symm ((Schrodinger.coeFn_translation _ _).trans ?_)
  refine (hq.ae_eq_comp (Schrodinger.coeFn_phase _ _)).trans ?_
  filter_upwards [h1, WeylSystem.coeFn_schrodinger (f.phaseMap ħ u) h] with a h1 h2
  rw [RationalFeed.doubleSystem, h2, RationalFeed.phaseMap_apply]
  refine (congrArg (_ * ·) h1).trans ?_
  refine congrArg₂ (fun (r : ℝ) y => Complex.exp (r * Complex.I) * h y) ?_ (funext fun p => ?_)
  · have key : ∀ g : I → ℝ, ∑ p, u.1 p * ∑ q, (f.ε p q : ℝ) * g q
        = ∑ q, Matrix.vecMul u.1 (Matrix.of fun p q => (f.ε p q : ℝ)) q * g q :=
      Matrix.dotProduct_mulVec u.1 (Matrix.of fun p q => (f.ε p q : ℝ))
    simp only [ContinuousMap.coe_mk, RationalFeed.logMonomial, dotProduct, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, key,
      Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_div]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  · simp only [Pi.add_apply]
    ring

end Published3.Links.DoubleWeylOperator
