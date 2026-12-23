/-
The virtual integrals of the resolved conifold as integrals over virtual classes.
-/
import Canon.Lemmas.GromovWitten.Proofs.ConifoldDegree
import Canon.Lemmas.GromovWitten.ToricMaps.ToricInvariant

/-!
# The virtual integrals of the resolved conifold

The number `virtualIntegral` is a sum over the graphs of the stable maps that a torus fixes. It is
an integral over a virtual class: in positive degree over that of the space of all stable maps to
the line, and in every degree over that of the space of the fixed maps to the threefold.

## Main results

* `GromovWitten.FixedMaps.virtualIntegral_eq_degree_cap`: all stable maps to the line.
* `GromovWitten.ToricMaps.virtualIntegral_eq_integral`: the fixed maps.
-/

open StatementNotions.GromovWitten

namespace GromovWitten

namespace FixedMaps

open EquivariantHomology StableMappingClass.Recon

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

/-- **The virtual integral is the degree of the virtual class.** In positive degree `d` and for all
complex weights `t ≠ 0`, `a` and `b` of the torus, the number `virtualIntegral t g d a b` is the
degree of the Euler class `e` of `R¹π_* f^*(O(-1) ⊕ O(-1))` capped with the virtual fundamental
class `v` of the space of stable maps `f` of genus `g` and degree `d` to the line. There is exactly
one such `v`, and there is such an `e` (`GromovWitten.FixedMaps.conifoldInvariant_eq_degree_cap`).
-/
theorem virtualIntegral_eq_degree_cap {g d r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    {w : Fin 2 → ℤ} {v} (hv : IsVirtualFundamentalClass hd v) {e}
    (he : IsEulerClass (conifoldObstruction g hd w) r e) {t : ℂ} (ht : t ≠ 0) (a b : ℂ) :
    (cap e v).degree = LaurentPolynomial.C (virtualIntegral t g d a b) :=
  ((conifoldInvariant_eq_degree_cap hd hr w).2.2 v e hv he).trans
    (congrArg _ (AnyLift.virtualIntegral_eq_conifoldInvariant g hd ht a b).symm)

end FixedMaps

namespace ToricMaps

/-- **The virtual integral is the one by which Fang and Zong define the invariants**: that over the
virtual class of the space of the stable maps to the resolved conifold that the torus fixes, over
the Euler class of the virtual normal bundle of this space. The degree may be zero. The weights of
the torus are generic. -/
theorem virtualIntegral_eq_integral {t a b : ℂ} (ht : t ≠ 0)
    (hu : resolvedConifold.IsGeneric ![a, b, a + b + t]) (g d : ℕ) : virtualIntegral t g d a b =
      FixedSpace.integral (FixedSpace.virtualClass g 0 (conifoldClass d) hu *
        Ring.inverse (FixedSpace.normalClass g 0 (conifoldClass d) hu)) :=
  (virtualIntegral_eq_fixedIntegral ht g d a b).trans
    ((fixedIntegral_eq_integral resolvedConifold g (conifoldClass d) hu _ _).trans
      (by rw [List.ofFn_zero, List.prod_nil, mul_one]))

end ToricMaps

end GromovWitten
