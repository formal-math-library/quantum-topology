/-
The atlas of local parametrisations of the model of a Dehn filling along long slopes.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelTransitions
import Canon.Lemmas.Riemannian.ParamAtlas

/-!
# The atlas of the model of a filling

Let `D` be filling data for a complete hyperbolic structure, and let `ρ > 0` be a radius such
that the seam of each filled cusp lies at radius at least `ρ + 1` in its tube: the slopes are
long. Then the parametrisations of the model `D.Model` of the filled manifold, of the thick
part, of the tubes and of the cores of the solid tori, with their metrics
(`Canon/Lemmas/Hyperbolic/PinchedFilling/ModelAtlas.lean`), fit together:

* `Hyperbolic.CompleteStructure.FillingData.paramAtlas`: they form an atlas of local
  parametrisations with compatible metrics, a `Riemannian.ParamAtlas`; the changes of parameter
  are those of `FillingData.exists_atlasTransition`.
-/

open Metric Set Topology Riemannian

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

namespace FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
variable {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] (D : S.FillingData ι)
  {ρ : ℝ}

/-- The atlas of the model of a filling: the parametrisations of the thick part, of the tubes of
the filled cusps and of the cores of radius `ρ` of the solid tori, with the hyperbolic metric on
the thick part and the cores and the warped metric of the tubes, when the seams lie at radius at
least `ρ + 1`. -/
def paramAtlas (hρ : 0 < ρ) (hR : ∀ i, ρ + 1 ≤ (D.chart i).seamRadius) :
    ParamAtlas 3 D.Model where
  ι := Unit ⊕ (ι ⊕ ι)
  dom := D.atlasDom ρ
  param := D.atlasParam
  metric := D.atlasMetric ρ
  isOpen_dom := D.isOpen_atlasDom ρ
  isLocalHomeomorphOn := D.isLocalHomeomorphOn_atlasParam ρ
    (fun i => by linarith [hR i]) fun i => by linarith [hR i]
  cover := D.exists_atlasParam_eq ρ (fun i => by linarith [hR i]) hρ
  contDiffOn_metric a := (D.contDiff_atlasMetric ρ a).contDiffOn
  symm a y _ u v := D.atlasMetric_comm ρ a y u v
  pos a _ hy _ hu := D.atlasMetric_self_pos ρ a hy hu
  transition a b _ hy _ hy' h := D.exists_atlasTransition hρ hR a b hy hy' h

end FillingData

end CompleteStructure

end Hyperbolic
