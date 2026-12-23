/-
The derivative of a smooth function along a smooth field is smooth.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Derivatives along fields

The derivative of a smooth function along a smooth vector field is a smooth function.

## Main result

* `FurtherProofs.PropertyP.contMDiffAt_mfderiv_field`
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.PropertyP

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiffAt_mfderiv_field {f : M → G} {V : Π y : M, TangentSpace I y} {x : M} {O : Set M}
    (hO : IsOpen O) (hx : x ∈ O) (hf : ContMDiffOn I 𝓘(ℝ, G) ∞ f O)
    (hV : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => (mfderiv I 𝓘(ℝ, G) f y (V y) : G)) x := by
  have h := ((hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn).contMDiffAt
    ((hO.preimage (FiberBundle.continuous_proj E _)).mem_nhds hx)).comp x hV
  refine ((contMDiff_snd_tangentBundle_modelSpace G 𝓘(ℝ, G)).contMDiffAt.comp x
    h).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hx] with y hy
  exact DFunLike.congr_fun (mfderivWithin_of_isOpen hO hy).symm (V y)

end FurtherProofs.PropertyP
