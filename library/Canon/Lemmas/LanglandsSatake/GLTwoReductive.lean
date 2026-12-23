import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.LanglandsSatake.ReductiveIso

/-!
# The group `GL₂` of the examples is reductive and connected

The examples write the coordinate ring of `GL₂` as a base change from `k` to itself. Reductivity
passes along isomorphisms of Hopf algebras, so this ring is that of a connected reductive group.

## Main results

* `LanglandsSatake.isReductive_glTwo`, `LanglandsSatake.connectedSpace_glTwo`.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra WithConv

namespace LanglandsSatake

section GLTwo

open GLTwoBorelTorus

variable (k : Type) [Field k]

/-- `GL₂`, written as a base change to itself, is reductive. -/
theorem isReductive_glTwo : IsReductive k (G k) := by
  refine isReductive_of_bialgEquiv (Bialgebra.TensorProduct.lid k (HopfPoint.GLTwo k)).symm
    ⟨HopfPoint.GLTwo.smooth k, ⟨⟨?_, fun h hh b => ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit _ _
        smooth := HopfPoint.smooth_quotient_ker_counit _ _
        connected := HopfPoint.connectedSpace_quotient_ker_counit _ _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J ⟨hJ, hu⟩
  have := hJ.smooth
  exact HopfPoint.GLTwo.ker_counit_le_of_normal_of_unipotent hJ.isHopfIdeal
    (fun g h hh => hJ.normal _ g h hh) hu

/-- `GL₂`, written as a base change to itself, is connected. -/
theorem connectedSpace_glTwo : ConnectedSpace (PrimeSpectrum (G k)) :=
  inferInstance

end GLTwo

end LanglandsSatake

end
