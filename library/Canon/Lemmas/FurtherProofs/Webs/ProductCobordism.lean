/-
Product cobordisms of webs with any perturbations on their ends.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.FurtherProofs.Webs.Collars

/-!
# Product cobordisms with perturbations

The product of the line with the data of a web is a cobordism.  Its equation depends on the
perturbations which are added on the ends.

## Main definition

* `InstantonWeb.FloerData.product`: the product cobordism with perturbations on its ends.
-/

open scoped Manifold
open Set GaugeAnalysis.WebProductCylinder

noncomputable section

namespace InstantonWeb.FloerData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}

/-- The product cobordism with the perturbations `l` and `r` on its ends. -/
def product (a : FloerData I S U w) (l r : CollarPerturbation a.atlas U w) :
    CylinderCobordism a.metric a.perturbation a.metric a.perturbation (univ ×ˢ S)
      (univ ×ˢ U : Set (ℝ × M)) (univ ×ˢ w) :=
  { cobordism a.isOriented a.convex_domain a.metric a.perturbation with
    leftCollar := l.start
    rightCollar := r.start
    collar_pos := ⟨l.pos, r.pos⟩
    leftPerturbation := l.profile
    rightPerturbation := r.profile }

end InstantonWeb.FloerData
