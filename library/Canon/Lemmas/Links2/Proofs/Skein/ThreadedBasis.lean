import Canon.Lemmas.Links2.Proofs.Skein.CoreSkein
import Canon.Other.Proofs.Lemmas.Skein.Torus.Independence
import Canon.Published2.TorusSkein.ThreadedBasis

/-!
# The threaded curves of the torus

The comparison of the two skein algebras of the torus takes the threaded element `(p, q)_T` of the
proofs to the official one, for every pair of integers.  So it takes the family of threaded curves
of the proofs to the official basis.

## Main results

* `Published2.Links.TorusSkein.torusSkeinEquiv_threaded_apply`
* `Published2.Links.TorusSkein.torusSkeinEquiv_threadedFamily`
-/

noncomputable section

namespace Published2.Links.TorusSkein

open GluingEpimorphism

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The threaded elements of the skein algebra of the torus are the same in the proofs and
officially, for all pairs of integers. -/
theorem torusSkeinEquiv_threaded_apply (p q : ℤ) :
    torusSkeinEquiv R A (Canon.Skein.Torus.threaded A p q) =
      _root_.Skein.torusThreaded R A (p, q) := by
  by_cases h : Int.gcd p q = 0
  · rw [Canon.Skein.Torus.threaded, dif_pos h, map_ofNat]
    change 2 = Polynomial.aeval _ (Polynomial.Chebyshev.C R (Int.gcd p q : ℤ))
    rw [h, Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat]
  · have hc : IsCoprime (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) :=
      Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h))
    have := Skein.torusSkeinEquiv_threaded R A hc
    rw [Canon.Skein.Torus.threaded_of_isCoprime A _ _ hc,
      _root_.Skein.torusThreaded_of_isCoprime R A hc] at this
    rw [Canon.Skein.Torus.threaded, dif_neg h, ← Polynomial.aeval_algHom_apply, this]
    rfl

/-- **The threaded basis.**  The family of the empty link and the threaded curves in the proofs is
the official basis of the skein algebra of the torus, over every ring and for every unit. -/
theorem torusSkeinEquiv_threadedFamily (i : Option Canon.Skein.Torus.Vacuum.Half) :
    torusSkeinEquiv R A (Canon.Skein.Torus.threadedFamily A i) =
      Published2.TorusSkein.threadedBasis R A i := by
  rw [Published2.TorusSkein.threadedBasis, Module.Basis.mk_apply]
  rcases i with _ | v
  · exact map_one _
  · exact torusSkeinEquiv_threaded_apply R A v.1.1 v.1.2

end Published2.Links.TorusSkein
