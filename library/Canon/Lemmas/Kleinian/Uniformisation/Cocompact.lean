/-
Representations of deck groups of regions of the Riemann sphere.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.Surface.FlatCover.LiftBasic

/-!
# Cocompact deck groups on regions of the sphere

When the total space of a covering is a subset `W` of the Riemann sphere and the deck group
acts through a homomorphism `ρ` to `PSL(2, ℂ)`, that homomorphism is injective; an injective
homomorphism with discrete image tends to infinity.

## Main results

* `Kleinian.Uniformisation.tendsto_cocompact`, `tendsto_lift_cocompact`: an injective
  representation with discrete image tends to infinity.
* `Kleinian.Uniformisation.injective_of_covering`: the deck representation is injective.
-/

open Filter Topology Set
open scoped MatrixGroups

namespace IsQuotientCoveringMap

variable {E S G : Type*} [TopologicalSpace E] [TopologicalSpace S] [Group G] [MulAction G E]
  {p : E → S} (hp : IsQuotientCoveringMap p G)
include hp

end IsQuotientCoveringMap

namespace Kleinian.Uniformisation

open Hyperbolic

/-- Matrices with one class in `PSL(2, ℂ)` move the sphere in one way. -/
theorem moebiusAtInfinity_eq_of_coe_eq {M N : SL(2, ℂ)}
    (h : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = N) (x : OnePoint ℂ) :
    moebiusAtInfinity M x = moebiusAtInfinity N x := by
  rcases (Pleated.coe_eq_coe_iff M N).1 h with rfl | rfl
  · rfl
  · rw [← neg_one_mul M, moebiusAtInfinity_mul, moebiusAtInfinity_neg_one]

variable {G : Type*} [Group G] {ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {W : Set (OnePoint ℂ)}

/-- An injective representation with discrete image tends to infinity. -/
theorem tendsto_cocompact (hinj : Function.Injective ρ) (hdisc : DiscreteTopology ρ.range) :
    Tendsto ρ cofinite (cocompact (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) := by
  have := isClosed_center_sl
  have h : Tendsto (Subtype.val : ρ.range → _) cofinite (cocompact _) := by
    rw [← cocompact_eq_cofinite]
    exact Subgroup.isClosed_of_discrete.isClosedEmbedding_subtypeVal.tendsto_cocompact
  exact h.comp (ρ.rangeRestrict_injective_iff.2 hinj).tendsto_cofinite

/-- Lifts to `SL(2, ℂ)` along an injective representation with discrete image leave every compact
set when the group elements leave every finite set. -/
theorem tendsto_lift_cocompact (hinj : Function.Injective ρ) (hdisc : DiscreteTopology ρ.range)
    {ι : Type*} {l : Filter ι} {g : ι → G} {M : ι → SL(2, ℂ)}
    (hM : ∀ i, (M i : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (g i))
    (hg : Tendsto g l cofinite) : Tendsto M l (cocompact SL(2, ℂ)) := by
  have h : Tendsto (fun i => (M i : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) l
      (cocompact _) :=
    ((tendsto_cocompact hinj hdisc).comp hg).congr fun i => (hM i).symm
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  filter_upwards [h.eventually (hK.image QuotientGroup.continuous_mk).compl_mem_cocompact]
    with i hi hmem
  exact hi ⟨M i, hmem, rfl⟩

variable [MulAction G W] {S : Type*} [TopologicalSpace S] {p : W → S}
  (hρ : ∀ (g : G) (M : SL(2, ℂ)), (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ g →
    ∀ w : W, ((g • w : W) : OnePoint ℂ) = moebiusAtInfinity M w)
  (hp : IsQuotientCoveringMap p G)

include hρ hp

/-- The deck representation of a covering by a subset of the sphere is injective. -/
theorem injective_of_covering (w : W) : Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun g hg => ?_
  have := hp.isCancelSMul
  refine IsCancelSMul.right_cancel g 1 w (Subtype.ext ?_)
  rw [hρ g 1 (hg.trans (QuotientGroup.mk_one _).symm).symm, moebiusAtInfinity_one, one_smul]

end Kleinian.Uniformisation
