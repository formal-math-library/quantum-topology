import Canon.Lemmas.GarsideBaxter.Borel.Finiteness

/-!
# The highest vector of a polynomial highest ℓ-weight

Let `V` be a simple module of highest ℓ-weight `Ψ` with `Ψ_j` of degree at most `d`. The mode
`x^-_{j,r}` kills the highest vector for `r > d`: every `x^+_{l,t}` turns it into a multiple of
`φ^+_{j,t+r}`, which is zero there.

## Main statements

* `GarsideBaxter.Borel.xMinus_apply_eq_zero_of_coeff`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {ω : I → ℂˣ} {v : V} {Ψ : I → PowerSeries ℂ}

include hC hind hq

/-- **The modes `x^-_{j,r}` beyond the degree of the highest ℓ-weight at `j` kill the highest
vector** of a simple module. -/
theorem xMinus_apply_eq_zero_of_coeff [IsSimpleModule (borel C q) V] (hv0 : v ≠ 0)
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
    (htop : (⊤ : Submodule ℂ V) = ℂ ∙ v ⊔ strictBelow C q V ω)
    (hx : ∀ i (r : ℕ), xPlus C q V i r v = 0)
    (hφ : ∀ i n, phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v) (d : ℕ)
    (j : I) (hΨ : ∀ n, d < n → PowerSeries.coeff n (Ψ j) = 0) (r : ℤ) (hr : (d : ℤ) < r) :
    xMinus C q V j r v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = (m + 1 : ℕ) := ⟨(r - 1).toNat, by omega⟩
  have hxm : ∀ i (r : ℕ), toLoop C q (x C q (-1) i (r + 1 : ℕ)) ∈ borel C q :=
    fun i r => xMinus_mem_borel hC hind hq i (by omega)
  refine eq_zero_of_forall_xPlus hC hind hq hv0 hv htop (fun h => ?_)
    (xMinus_apply_mem_lowerSpace (hxm j m) (β := 0) (by rwa [lowerSpace, lowerWeight_zero]))
    fun l t => ?_
  · simpa using congrFun (lowerWeight_injective hC hq ω (h.trans (lowerWeight_zero ω).symm)) j
  · rw [← Module.End.mul_apply, xPlus_mul_xMinus
      (fun i k => xPlus_mem_borel hC hind hq i (Int.natCast_nonneg k)) hxm
      (fun i k => phi_mem_borel hC hind hq i k), LinearMap.add_apply, Module.End.mul_apply, hx,
      map_zero, zero_add]
    split_ifs with hl
    · rw [LinearMap.smul_apply, hφ, hl, hΨ _ (by omega), zero_smul, smul_zero]
    · simp

end GarsideBaxter.Borel
