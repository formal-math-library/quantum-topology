/-
The quantum trace of an operator that acts on one of the two factors only.
-/
import Canon.Lemmas.YangBaxter.PartialTrace
import Canon.Published3.Hecke.QuantumTrace

/-!
# The quantum trace of an operator on one factor

The quantum trace over a module `V` of an operator on `V` alone is a scalar: the trace of the
operator after the enhancement.

## Main result

* `Published3.quantumTrace_lTensor`
-/

namespace Published3

open scoped TensorProduct

/-- The quantum trace over `V` of an operator `f` on `V` is the scalar `Tr (f μ)`. -/
theorem quantumTrace_lTensor {k U V : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [Module.Free k U] [Module.Finite k U] [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (μ f : Module.End k V) :
    quantumTrace U V μ (f.lTensor U) = LinearMap.trace k V (f * μ) • 1 := by
  change YangBaxter.partialTraceRight k U V (f.lTensor U * μ.lTensor U) = _
  rw [← LinearMap.lTensor_mul, YangBaxter.partialTraceRight_lTensor, Module.End.one_eq_id]

end Published3
