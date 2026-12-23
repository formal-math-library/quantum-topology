/-
The map of a cobordism of links whose almost complex structure is orthogonal.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.HomologyMap
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductIdentity

/-!
# The map of a cobordism with an orthogonal almost complex structure

An almost complex structure which is orthogonal for the metric is its own orthogonal part.  So the
theorems on the map of a cobordism on singular instanton homology hold for it without further
data.

## Main results

* `SingularInstanton.CobordismData.cobordismMap_mk_of_isOrthogonal`: classes of cycles.
* `SingularInstanton.CobordismData.IsProduct.cobordismMap_eq_id_of_isOrthogonal`: products.
-/

open scoped Quaternion
open Metric (sphere)

namespace SingularInstanton.CobordismData

/-- **The map of a cobordism** on singular instanton homology carries the class of a cycle `x` to
the class of `m x`, for the chain map `m` of the cobordism.  Here the almost complex structure is
orthogonal for the metric, the data are regular, the perturbations are tame, and the surface has no
closed component. -/
theorem cobordismMap_mk_of_isOrthogonal {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
    {S : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (j : AlmostComplexStructure S J₁ J₀) (_hj : j.IsOrthogonal c.metric) (hT : IsClosedPart S ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) (τ₁ : baseFramings a₁ J₁)
    (τ₀ : baseFramings a₀ J₀) (x : (floerDifferential a₁ J₁).ker) :
    ∃ hx : cobordismChainMap c j hT hreg τ₁ τ₀ x ∈ (floerDifferential a₀ J₀).ker,
      cobordismMap c j hT hreg τ₁ τ₀ (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨_, hx⟩ :=
  c.cobordismMap_mk hs₁ hs₀ ha₁ ha₀ j hT hreg τ₁ τ₀ x

/-- **The map of a product cobordism** with regular data is the identity, for equal framings of the
base point, if the almost complex structure is orthogonal and the same at all times. -/
theorem IsProduct.cobordismMap_eq_id_of_isOrthogonal {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {c : CobordismData Γ.linkCylinder a a} (hc : c.IsProduct)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {J : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J J) (hj : j.IsOrthogonal c.metric)
    (h : ∀ t, j.toFun t = j.toFun 0) (hT : IsClosedPart Γ.linkCylinder ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) (τ : baseFramings a J) :
    cobordismMap c j hT hreg τ τ = .id _ :=
  hc.cobordismMap_eq_id ha j hT hreg hj.isOrthogonalPart h τ

end SingularInstanton.CobordismData
