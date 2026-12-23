import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.Exchange
import Canon.Lemmas.GarsideBaxter.Borel.Recurrence
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces

/-!
# Highest ℓ-weights with finite weight spaces are rational

Let `v` be a weight vector killed by all `x^+_{i,r}`, `r ≥ 0`, on which the `φ^+_{i,n}` act by the
coefficients of `Ψ`. If the weight space one simple root `α_i` below is finite-dimensional, some
combination of the `x^-_{i,r+1} v` vanishes, and applying the `x^+_{i,s}` to it gives a linear
recurrence for the coefficients of `Ψ_i`.

## Main statements

* `GarsideBaxter.Borel.isRationalLWeight_of_finite_weightSpace`.
-/

open Module Polynomial QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- **A highest ℓ-weight is rational if the weight spaces just below it are finite-dimensional.**
-/
theorem isRationalLWeight_of_finite_weightSpace (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {ω : I → ℂˣ} {v : V} (hv0 : v ≠ 0)
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (hx : ∀ (i : I) (r : ℕ), xPlus C q V i r v = 0) {Ψ : I → PowerSeries ℂ}
    (hphi : ∀ i n, phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v)
    (hfin : ∀ i : I, Module.Finite ℂ
      (QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-Pi.single i 1)))) :
    QuantumAffine.Borel.IsRationalLWeight Ψ := by
  intro i
  have hscal : ∀ c d : ℂ, c • v = d • v → c = d := fun c d h => by
    by_contra hne
    exact hv0 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self] : (c - d) • v = 0)).resolve_left
      (sub_ne_zero.2 hne))
  refine ⟨?_, ?_⟩
  · have h := hphi i 0
    rw [phiPlus_zero_apply, mem_weightSpace_iff.1 hv i, PowerSeries.coeff_zero_eq_constantCoeff]
      at h
    rw [← hscal _ _ h]
    exact Units.ne_zero _
  have hmem : ∀ n : ℕ, xMinus C q V i (n + 1 : ℕ) v ∈
      QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-Pi.single i 1)) := fun n =>
    xMinus_apply_mem_weightSpace (xMinus_mem_borel hC hind hq i (by omega)) hv
  have hfin' := hfin i
  have hdep : ¬ LinearIndependent ℂ fun n : ℕ =>
      (⟨xMinus C q V i (n + 1 : ℕ) v, hmem n⟩ :
        QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-Pi.single i 1))) :=
    fun h => not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) h.finite
  simp only [linearIndependent_iff, not_forall] at hdep
  obtain ⟨l, hl, hl0⟩ := hdep
  have hcomb : (l.sum fun n c => c • xMinus C q V i (n + 1 : ℕ) v) = 0 := by
    have := congrArg Subtype.val hl
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  refine (coeff_mem_recurrent_iff (Ψ i)).1 (mem_recurrent_of_seqShift ?_)
  refine mem_recurrent.2 ⟨⟨⟨l⟩⟩, fun h => hl0 ?_, funext fun s => ?_⟩
  · exact congrArg AddMonoidAlgebra.coeff (Polynomial.ofFinsupp_eq_zero.1 h)
  have hq' : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_qPow hq i)
  have happ := congrArg (xPlus C q V i s) hcomb
  simp only [Finsupp.sum, map_sum, map_smul, map_zero] at happ
  have hterm : ∀ n : ℕ, xPlus C q V i s (xMinus C q V i (n + 1 : ℕ) v) =
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ *
        PowerSeries.coeff (s + (n + 1)) (Ψ i)) • v := fun n => by
    rw [← End.mul_apply, xPlus_mul_xMinus (fun a m => xPlus_mem_borel hC hind hq a (by omega))
        (fun a m => xMinus_mem_borel hC hind hq a (by omega))
        (fun a m => phi_mem_borel hC hind hq a m), if_pos rfl, LinearMap.add_apply,
      End.mul_apply, hx, map_zero, zero_add, LinearMap.smul_apply, hphi, smul_smul]
  simp only [hterm, smul_smul, ← Finset.sum_smul] at happ
  have := hscal _ 0 (by rw [happ, zero_smul])
  simp only [mul_left_comm _ ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹, ← Finset.mul_sum,
    mul_eq_zero, inv_eq_zero, hq', false_or] at this
  rw [aeval_seqShift_apply, Pi.zero_apply, ← this]
  simp only [Polynomial.sum, Polynomial.support_ofFinsupp, Polynomial.coeff_ofFinsupp,
    smul_eq_mul, seqShift, LinearMap.funLeft_apply, Nat.succ_eq_add_one, add_assoc]

end GarsideBaxter.Borel
