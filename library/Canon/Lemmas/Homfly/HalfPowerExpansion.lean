/-
The expansion of rational functions in `a` and `q` at `q = 0`.
-/
import Canon.Lemmas.Soergel.Singular.Outer.CableEuler

/-!
# The expansion at `q = 0`

The expansion of `ℚ(a, q)` in powers of `v = q ^ (1/2)` is the only homomorphism of rings that keeps
`a` and takes `q` to `v ^ 2`.

* `Homfly.eq_halfPowerExpansion_iff`.
-/

namespace Homfly

/-- A homomorphism of rings from `ℚ(a, q)` to the Laurent series in `v` over `ℚ(a)` is the expansion
at `q = 0` exactly when it keeps `a` and takes `q` to `v ^ 2`. -/
theorem eq_halfPowerExpansion_iff (φ : AQField →+* LaurentSeries (RatFunc ℚ)) :
    φ = halfPowerExpansion ↔
      φ AQField.a = HahnSeries.C RatFunc.X ∧ φ AQField.q = HahnSeries.single 2 1 := by
  have ha := Soergel.Singular.halfPowerExpansion_a
  have hq := Soergel.Singular.halfPowerExpansion_q
  refine ⟨fun h => h ▸ ⟨ha, hq⟩, fun h => ?_⟩
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact RingHom.congr_fun (Subsingleton.elim ((φ.comp (algebraMap _ AQField)).comp MvPolynomial.C)
      ((halfPowerExpansion.comp (algebraMap _ AQField)).comp MvPolynomial.C)) c
  · exact h.1.trans ha.symm
  · exact h.2.trans hq.symm

end Homfly
