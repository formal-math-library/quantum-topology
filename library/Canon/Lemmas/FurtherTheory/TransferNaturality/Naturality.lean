/-
Twisted transfer matrices of finite-dimensional modules.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Trace

/-!
# Twisted transfer matrices of finite-dimensional modules

The coefficients of the transfer matrix of a finite-dimensional module vanish for all but finitely
many weights, so that it has a value at every point of the torus.  This holds for every `q`: at a
root of unity the Cartan factor, hence the transfer matrix, vanishes unless there are no nodes.

## Main statements

* `FurtherTheory.TransferNaturality.finite_support_coeff_transferMatrix`: the coefficients vanish
  for all but finitely many weights.
* `FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum`: the value is a finite sum.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter GarsideBaxter.Transfer
open scoped ModuleCat

namespace FurtherTheory.TransferNaturality

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- At a root of unity every weight space occurs twice. -/
theorem exists_ne_weightSpace_eq [Nonempty I] (hq : IsOfFinOrder q) (W : TypeOneModule C q)
    (z : I → ℤ) : ∃ z' ≠ z, weightSpace C q W z' = weightSpace C q W z := by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hq
  refine ⟨fun i => z i + n, fun h => ?_, ?_⟩
  · have := congrFun h (Classical.arbitrary I)
    omega
  · have h2 : ∀ i, qPow C q i ^ (z i + n) = qPow C q i ^ z i := fun i => by
      have : qPow C q i ^ n = 1 := by
        change (q ^ _) ^ n = 1
        rw [pow_right_comm, h1, one_pow]
      rw [zpow_add, zpow_natCast, this, mul_one]
    ext v
    change (∀ i, _ = _) ↔ ∀ i, _ = _
    simp only [h2]

/-- At a root of unity the operator `q^{-(λ, ·)}` is zero. -/
theorem cartanFactor_eq_zero [Nonempty I] (hq : IsOfFinOrder q) (h : ℂ) (y : I → ℤ)
    (W : TypeOneModule C q) : cartanFactor C q h y W = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
  have : componentProjection (weightSpace C q W) z = 0 := by
    rw [componentProjection]
    split_ifs with hz
    · obtain ⟨z', hne, he⟩ := exists_ne_weightSpace_eq hq W z
      have hbot : weightSpace C q W z = ⊥ :=
        disjoint_self.1 (hz.disjoint.mono_right (he ▸ le_iSup₂ (f := fun j (_ : j ≠ z) =>
          weightSpace C q W j) z' hne))
      have := Submodule.subsingleton_iff_eq_bot.2 hbot
      exact Subsingleton.elim _ _
    · rfl
  rw [this, LinearMap.comp_zero, smul_zero]

/-- The coefficients of the transfer matrix of a finite-dimensional module vanish for all but
finitely many weights. -/
theorem finite_support_coeff_transferMatrix {h : ℂ} (hh : Complex.exp h = q)
    (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V] (m : ℕ) :
    (Function.support ((transferMatrix C q hh V).coeff m)).Finite := by
  by_cases hq : IsOfFinOrder q
  · cases isEmpty_or_nonempty I
    · exact Set.toFinite _
    · refine Set.finite_empty.subset fun y hy => hy (Subtype.ext (funext fun W => ?_))
      change twistedTrace C q _ h V W m y = 0
      rw [twistedTrace, cartanFactor_eq_zero hq, mul_zero]
  · refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
      ((GarsideBaxter.Borel.iSupIndep_weightSpace C q V).comp
        (weightCharacter_injective (C := C) hq))).subset fun y hy hbot => hy ?_
    exact Subtype.ext (funext fun W => transferCoefficient_eq_zero h V W m hbot)

/-- The transfer matrix of a finite-dimensional module is a finite sum over the torus. -/
theorem transferMatrix_eq_torusSum {h : ℂ} (hh : Complex.exp h = q)
    (V : ModuleCat.{0} (borel C q)) [Module.Finite ℂ V] (W : TypeOneModule C q) (u : I → ℂˣ)
    (m : ℕ) : (transferMatrix C q hh V u m).1 W = torusSum (transferCoefficient C q hh V W m) u :=
  map_finsum ((LinearMap.proj W).comp (completedBorel C q).val.toLinearMap)
    ((finite_support_coeff_transferMatrix hh V m).subset fun _ hy h0 => hy (by
      dsimp only
      rw [h0, smul_zero]))

end FurtherTheory.TransferNaturality
