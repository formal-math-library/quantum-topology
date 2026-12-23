import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetProduct
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetUnion

/-!
# Products of the nets of disjoint selections of curves

The product of the nets of two disjoint selections of curves is the net of their union.

## Main results

* `LatticeConjectures.Modular.netOperator_mul_netOperator`: two nets as one.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
variable {P : Type*} (L : PlaquetteCurves Γ P) (lab : P → M) (B : T.Braiding)

variable (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
include hΓ

/-- **Nets multiply to the net of their union.** Two nets of disjoint selections of curves, with
the same labels, multiply to the net of the union. -/
theorem netOperator_mul_netOperator {act₁ act₂ : P → Bool}
    (hd : ∀ p, act₁ p = true → act₂ p = false) :
    netOperator L act₁ lab B b * netOperator L act₂ lab B b =
      netOperator L (fun p => act₁ p || act₂ p) lab B b :=
  networkOperator_mul_eq_of_intertwines hΓ
    (fun r => netFamily L act₁ b.1 lab B r (decide (b.1 (Γ.edge r) = r)))
    (fun r => netFamily L act₂ b.1 lab B r (decide (b.1 (Γ.edge r) = r)))
    (fun r => netFamily L _ b.1 lab B r (decide (b.1 (Γ.edge r) = r)))
    (netShuffle L act₁ act₂ b.1 lab B)
    (netShuffle_comp_adjointHom hd B) (adjointHom_netShuffle_comp hd B)
    (fun r _ => netKernels_eq_ite L act₁ lab B r) (fun r _ => netKernels_eq_ite L act₂ lab B r)
    (fun r _ => netKernels_eq_ite L _ lab B r)
    fun _ hr => netFamily_union hd b.2 hr (decide_eq_true_iff).symm B

end LatticeConjectures.Modular
