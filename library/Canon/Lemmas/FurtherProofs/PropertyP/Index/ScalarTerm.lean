/-
Multiples of the identity as bounded terms of an operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow

/-!
# Scalar terms

## Main result

* `FurtherProofs.PropertyP.smul_id_mem_symmOps`: multiples of the identity are symmetric.
-/

open FarTopology.InstantonClosed

namespace FurtherProofs.PropertyP

/-- Multiples of the identity are symmetric. -/
theorem smul_id_mem_symmOps {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (δ : ℝ) :
    δ • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 :=
  smul_mem_symmOps (fun _ _ => rfl) δ

end FurtherProofs.PropertyP
