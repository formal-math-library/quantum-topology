/-
The operator `d^c` on the forms of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Variety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Ddc
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.FubiniStudy

/-!
# The second differential on the forms of a variety

The operator `d^c` acts on the forms of each component of a smooth projective variety.  It commutes
with the pull-backs along regular maps, and with `d` it satisfies the lemma of `d` and `d^c`, as the
components have Kähler metrics.

## Main definitions

* `FurtherNotions.WeightFiltration.varietyConjDeriv`: the operator `d^c` on the forms of a variety.

## Main results

* `FurtherNotions.WeightFiltration.varietyConjDeriv_map`
* `FurtherNotions.WeightFiltration.isDdc_varietyConjDeriv`
-/

open Module Module.Grassmannian

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The operator `d^c` on the forms of a smooth projective variety. -/
def varietyConjDeriv (S : SmoothProjectiveVariety) (q : ℕ) :
    componentForms.product.X S q →ₗ[ℝ] componentForms.product.X S (q + 1) :=
  LinearMap.piMap fun c => conjFormDeriv (commutesWithCharts_complexStructure (c := c)) q

/-- The operator `d^c` commutes with the pull-backs along regular maps. -/
theorem varietyConjDeriv_map {S T : SmoothProjectiveVariety} {f : S.points → T.points}
    (hf : IsRegularPairMap _ _ f) (q : ℕ) (η : componentForms.product.X T q) :
    varietyConjDeriv S q (componentForms.product.map hf q η) =
      componentForms.product.map hf (q + 1) (varietyConjDeriv T q η) :=
  funext fun c => conjFormDeriv_pullbackForms commutesWithCharts_complexStructure
    commutesWithCharts_complexStructure (contMDiff_componentMap hf c)
    (mfderiv_complexStructure hf fun _ => rfl) (η _)

/-- **The lemma of `d` and `d^c`** for a smooth projective variety. -/
theorem isDdc_varietyConjDeriv (S : SmoothProjectiveVariety) :
    IsDdc (componentForms.product.d S) (varietyConjDeriv S) :=
  IsDdc.pi fun c => (exists_isKahler c).choose_spec.isDdc

end FurtherNotions.WeightFiltration
