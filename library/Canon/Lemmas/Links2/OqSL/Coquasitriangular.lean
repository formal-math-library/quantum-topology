/-
The universal R-form of the quantized coordinate ring of `SL_n` is coquasitriangular.
-/
import Canon.Lemmas.Comodule.RFormCoquasitriangular
import Canon.Published2.OqSL.RForm

/-!
# The universal R-form of `O_q(SL_n)` is coquasitriangular

* `Published2.OqSL.isCoquasitriangular_rForm`: the universal R-form satisfies the axioms of a
  coquasitriangular form.
-/

namespace Published2.OqSL

/-- The universal R-form of `O_q(SL_n)` is coquasitriangular. -/
theorem isCoquasitriangular_rForm {k : Type*} [Field k] {q : kˣ} {n : ℕ} {c : k}
    (hc : c ^ n * (q : k) = 1) : HopfAlgebra.IsCoquasitriangular (rForm hc) :=
  (QuantumGroup.OqSL.rForm hc).isCoquasitriangular

end Published2.OqSL
