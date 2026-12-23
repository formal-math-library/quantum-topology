/-
The series of the cofactor with all colours `-1` as moments of integral exponents.
-/
import Canon.Lemmas.Lescop.CycleRowsLine
import Canon.Lemmas.Lescop.GammaExpansion
import Canon.Lemmas.Lescop.KernelForm

/-!
# The exponential series on integral exponents

The coefficients of `Lescop.expSeries` on the last cofactor with all colours `-1` are the values
at `1` of the components in one variable of the same cofactor over `ℤ[ℤ]`.

## Main results

* `Lescop.coeff_expSeries_adjugate_colourChar_one`
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra Alexander

/-- The series of an element with integral exponents. -/
theorem coeff_expSeries_mapDomain_intCast (d : ℕ) (p : AddMonoidAlgebra ℤ ℤ) :
    PowerSeries.coeff d (expSeries (mapDomainRingHom ℤ (Int.castAddHom ℝ) p)) =
      ((MvPolynomial.eval (1 : Fin 1 → ℚ) (component d
        (AddMonoidAlgebra.mapDomain (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ)) p)) : ℚ) :
        ℝ) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.mapDomain_add, component_add, hp, hq, Rat.cast_add]
  | single t c =>
    rw [AddMonoidAlgebra.mapDomain_single, eval_component, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, coeff_expSeries_single]
    simp

variable {m : ℕ} {ι : Type*}

/-- The coefficients of the series of the last cofactor with all colours `-1`. -/
theorem coeff_expSeries_adjugate_colourChar_one (w : List (Fin (m + 1 - 1) × Bool))
    (g : Fin (m + 1) → ι) (d : ℕ) :
    PowerSeries.coeff d (expSeries ((multiMatrix (Braid.artinRelator w)
        (colourChar g (1 : ι → ℝ))).adjugate (Fin.last m) (Fin.last m))) =
      ((MvPolynomial.eval (1 : Fin 1 → ℚ) (component d
        (AddMonoidAlgebra.mapDomain (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ))
          ((multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
              (Fin.last m) (Fin.last m)))) : ℚ) : ℝ) := by
  have hχ : colourChar g (1 : ι → ℝ) = (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp
      (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ)) :=
    FreeGroup.ext_hom _ _ fun p => by simp [colourChar_of]
  rw [← coeff_expSeries_mapDomain_intCast, hχ, ← map_multiMatrix_mapDomain,
    ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rfl

end Lescop

end
