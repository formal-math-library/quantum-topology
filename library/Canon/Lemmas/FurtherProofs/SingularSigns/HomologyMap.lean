/-
The map that a cobordism of links induces on singular instanton homology, on classes of cycles.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ChainMap

/-!
# The map of a cobordism on classes of cycles

For regular data between links with tame auxiliary data, over a surface without closed component,
the map of a cobordism on singular instanton homology is the map that its chain map induces.

## Main results

* `SingularInstanton.CobordismData.cobordismMap_mk`: the class of a cycle goes to the class of its
  image under the chain map.
-/

open scoped Quaternion
open Metric (sphere)

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])}

/-- **The map of a cobordism** on singular instanton homology carries the class of a cycle `x` to
the class of `m x`, for the chain map `m` of the cobordism: the data are regular, the perturbations
are tame, and the surface has no closed component. -/
theorem cobordismMap_mk (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (j : AlmostComplexStructure S J₁ J₀) (hT : IsClosedPart S ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) (τ₁ : baseFramings a₁ J₁)
    (τ₀ : baseFramings a₀ J₀) (x : (floerDifferential a₁ J₁).ker) :
    ∃ hx : cobordismChainMap c j hT hreg τ₁ τ₀ x ∈ (floerDifferential a₀ J₀).ker,
      cobordismMap c j hT hreg τ₁ τ₀ (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨_, hx⟩ := by
  have h := c.isChainHom_of_isTame hs₁ hs₀ ha₁ ha₀ j hT hreg τ₁ τ₀
  have e : cobordismMap c j hT hreg τ₁ τ₀ =
      QuotientAddGroup.lift _ h.cycleHom h.range_le_ker := dif_pos h
  exact ⟨h.map_cycle_mem x, DFunLike.congr_fun e (QuotientAddGroup.mk x)⟩

end SingularInstanton.CobordismData
