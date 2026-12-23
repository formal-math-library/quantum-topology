/-
The singular set of the cone manifolds of a fundamental shadow link and the official one.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.Lemmas.Topology.FundamentalShadowLink.Realisation
import Canon.Published2.ConeSingularLocus

/-!
# The singular points of a cone manifold on a fundamental shadow link

The proofs put the metric of a hyperbolic cone manifold on the space of a fundamental shadow link
without the cusps, and call all points of the link singular.  Officially a point is singular when no
ball about it is isometric to a ball of hyperbolic space.  The two sets are equal unless a cone
angle is `2π`, and they are equal for the metrics that the proofs construct.

## Main results

* `Published2.Links.FundamentalShadowLink.mem_singularLocus_iff`: which points are officially
  singular.
* `Published2.Links.FundamentalShadowLink.singularSet_eq_singularLocus`: the sets are equal if no
  cone angle is `2π`.
* `Published2.Links.FundamentalShadowLink.singularSet_toSpace_eq_singularLocus`: they are equal
  for the metrics glued from truncated tetrahedra.
-/

open Hyperbolic Hyperbolic.ConeModel FundamentalShadowLink

namespace Published2.Links.FundamentalShadowLink

variable {g : ℕ} {D : _root_.FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}

/-- In a cone manifold on the space of a fundamental shadow link the officially singular points are
the points of the link with a cone angle other than `2π`. -/
theorem mem_singularLocus_iff
    (hcone : IsConeManifold Y (singularSet e) (deformedLinkVolume.angle D.link a ∘ e.symm))
    {y : Y} : y ∈ ConeManifold.singularLocus Y ↔
      y ∈ singularSet e ∧ deformedLinkVolume.angle D.link a (e.symm y) ≠ 2 * Real.pi := by
  refine ⟨fun hy => ?_, fun ⟨hL, hα⟩ hs =>
    hα (eq_two_pi_of_charts (hcone.2 y hL).1 hL (hcone.2 y hL).2 hs)⟩
  have hL : y ∈ singularSet e := by_contra fun hL => hy (hcone.1 y hL)
  refine ⟨hL, fun hα => hy ?_⟩
  have hc := (hcone.2 y hL).2
  rw [Function.comp_apply, hα] at hc
  exact HasConeChart.hasSmoothChart hc

/-- **The singular points of the proofs are the official ones** in every cone manifold on the space
of a fundamental shadow link without the cone angle `2π`. -/
theorem singularSet_eq_singularLocus
    (hcone : IsConeManifold Y (singularSet e) (deformedLinkVolume.angle D.link a ∘ e.symm))
    (hα : ∀ y ∈ singularSet e, deformedLinkVolume.angle D.link a (e.symm y) ≠ 2 * Real.pi) :
    singularSet e = ConeManifold.singularLocus Y :=
  Set.ext fun y => ⟨fun hy => (mem_singularLocus_iff hcone).2 ⟨hy, hα y hy⟩,
    fun hy => ((mem_singularLocus_iff hcone).1 hy).1⟩

/-- **The singular points of the proofs are the official ones** for the metrics that the proofs glue
from truncated tetrahedra. -/
theorem singularSet_toSpace_eq_singularLocus (B : D.BlockModel a) :
    singularSet B.toSpace = ConeManifold.singularLocus B.Space := by
  refine singularSet_eq_singularLocus B.isConeManifold_space fun y hy h => ?_
  obtain ⟨v, q, k, l, hkl, hk, hl, rfl⟩ := exists_blockPoint_eq B.toSpace hy
  obtain ⟨i, j, hij, hq⟩ : ∃ i j : Fin 4, i ≠ j ∧ ∀ m, m ≠ i → m ≠ j → m = k ∨ m = l := by
    revert hkl
    clear hk hl hy h
    revert k l
    decide
  rw [(angle_blockPoint v false q hij fun m hi hj => (hq m hi hj).elim (fun e => e ▸ hk)
    fun e => e ▸ hl).2] at h
  nlinarith [B.small v (strandBetween i j), Real.pi_pos]

end Published2.Links.FundamentalShadowLink
