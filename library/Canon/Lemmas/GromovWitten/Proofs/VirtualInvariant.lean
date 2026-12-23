/-
The Gromov-Witten invariants of the resolved conifold as integrals over the virtual class.
-/
import Canon.Lemmas.GromovWitten.Proofs.AnyLift
import Canon.Lemmas.GromovWitten.Proofs.CoverContribution
import Canon.Lemmas.GromovWitten.VirtualClass.ConifoldVirtual

/-!
# The invariants of the resolved conifold are integrals over the virtual class

The number `conifoldInvariant` is the integral of the Euler class of the bundle of the spaces
`H¹(C, f^*(O(-1) ⊕ O(-1)))` over the virtual class of the space of stable maps `f` to the sphere.
So is the equivariant Gromov-Witten invariant of the resolved conifold.

## Main results

* `GromovWitten.FixedMaps.conifoldInvariant_eq_integral`
* `GromovWitten.FixedMaps.gwInvariant_eq_integral`
-/

open StableMappingClass.Recon StatementNotions.GromovWitten

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d r : ℕ}

/-- **The invariants of the resolved conifold are integrals over the virtual class.**  The space of
stable maps of genus `g` and degree `d > 0` to the sphere has exactly one virtual class `c`, and the
virtual dimension `r = 2 g - 2 + 2 d`.  The bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` has the
rank `r`, and it has Chern classes `k`.  The integral of its Euler class `k r` over the virtual
class is the number `conifoldInvariant g d`.  The multiplicative group acts on the two copies of
`O(-1)` with any weights `w`. -/
theorem conifoldInvariant_eq_integral (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (w : Fin 2 → ℤ) :
    (∃! c : MapCohomology g d →ₗ[ℂ] _, IsVirtualClass hd c) ∧
      (∃ k, IsChernClasses (conifoldObstruction g hd w) r k) ∧
        ∀ c k, IsVirtualClass hd c → IsChernClasses (conifoldObstruction g hd w) r k →
          c (k r) = LaurentPolynomial.C (conifoldInvariant g d : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := virtualIntegral_eq_integral hd hr w
  exact ⟨h1, h2, fun c k hc hk => (h3 c k hc hk).trans
    (congrArg _ (AnyLift.virtualIntegral_eq_conifoldInvariant g hd one_ne_zero _ _))⟩

/-- **The equivariant invariants** of the resolved conifold are the same integrals. -/
theorem gwInvariant_eq_integral (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {w : Fin 2 → ℤ} {c}
    (hc : IsVirtualClass hd c) {k} (hk : IsChernClasses (conifoldObstruction g hd w) r k) :
    ∃ N : ℚ, resolvedConifold.gwInvariant g (conifoldClass d) = N ∧
      c (k r) = LaurentPolynomial.C (N : ℂ) :=
  ⟨_, gwInvariant_eq_conifoldInvariant g hd, (conifoldInvariant_eq_integral hd hr w).2.2 c k hc hk⟩

end GromovWitten.FixedMaps
