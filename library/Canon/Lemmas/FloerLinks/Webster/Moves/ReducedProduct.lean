/-
Bimodules of crossed red strands along reduced products of permutations.
-/
import Canon.Lemmas.FloerLinks.Webster.BraidingCompose
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# Reduced products of the bimodules of crossed red strands

When the inversions of `σ` and `τ` add up, the product `B_σ ⊗ B_τ → B_(τσ)` over the algebra
between the two ought to be bijective and the higher `Tor` of the two bimodules over it ought to
vanish. Then tensoring with one after the other is tensoring with `B_(τσ)`, also after deriving.

## Main definitions

* `FloerLinks.Webster.composeBraidingTensor`: the product on the balanced tensor product.
* `FloerLinks.Webster.HasReducedProducts`: both properties for all reduced products.
-/

universe u v

open MulOpposite

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I} {σ τ : Equiv.Perm (Fin l)}

/-- The product `B_σ ⊗ B_τ → B_(τσ)` over the algebra between the two. -/
def composeBraidingTensor (hlen : inversions (τ * σ) = inversions σ + inversions τ) :
    BalancedTensorProduct (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν) (BraidingBimodule Q lam σ ν)
      (BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) →+ BraidingBimodule Q lam (τ * σ) ν :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun x => (composeBraiding hlen Q x).toAddMonoidHom)
      fun x y => AddMonoidHom.ext fun z => by simp)
    fun x a y => composeBraiding_balanced hlen Q a x y

variable (k) in
/-- For all reduced products of permutations of red strands the product of the bimodules is
bijective and their higher `Tor` over the algebra between them vanishes. -/
def HasReducedProducts : Prop :=
  ∀ {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) (σ τ : Equiv.Perm (Fin l))
    (hlen : inversions (τ * σ) = inversions σ + inversions τ),
    IsTorAcyclic (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν) (BraidingBimodule Q lam σ ν)
        (BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) ∧
      Function.Bijective (composeBraidingTensor Q hlen : BalancedTensorProduct _
        (BraidingBimodule Q lam σ ν) (BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) →+ _)

end FloerLinks.Webster

end
