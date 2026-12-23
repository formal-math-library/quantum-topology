/-
A four-chain that touches the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Plane

/-!
# A four-chain that touches the disc on the toric brane

## Main result

* `SkeinCount.ToricDisc.exists_not_isTransverse_disc`: the disc is not transverse to all four-chains
  of the toric brane.
-/

open Canon.Models.CayleyDisc Filter Manifold Set SkeinsOnBranes
open scoped ContDiff Manifold Topology

noncomputable section

namespace SkeinCount.ToricDisc

/-- The plane `z = 0` with the cube of a coordinate, which the disc touches in one point. -/
def cubicPlane (v : openHalf) : ℂ × ℂ × ℂ :=
  Prod.map id (Prod.map (· ^ 3) id) (plane v)

/-- The disc is not transverse to a four-chain with this plane. -/
theorem exists_not_isTransverse_disc :
    ∃ C : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _),
      ¬ C.IsTransverse disc := by
  have hc : ContDiff ℝ ∞ fun b : ℂ × ℂ × ℂ => (b.1, b.2.1 ^ 3, b.2.2) := by fun_prop
  have hp : IsProperMap fun z : ℂ => z ^ 3 :=
    isProperMap_iff_tendsto_cocompact.2 ⟨continuous_pow 3, by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_pow_cobounded_cobounded three_ne_zero⟩
  obtain ⟨o, -⟩ := exists_orientation
  refine ⟨chain.addCycle boundary_openHalf o
    (f := cubicPlane) (hc.contMDiff.comp contMDiff_plane)
    ((isProperMap_id.prodMap (hp.prodMap isProperMap_id)).comp isProperMap_plane) ?_, fun h => ?_⟩
  · rintro v ⟨m, hm⟩
    have h0 := mem_thickening_punctured.1 m.2
    have h1 : horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖ToricDisc.level m.1‖ ^ 2) = 0 :=
      congrArg Prod.fst hm
    refine mul_ne_zero (div_ne_zero h0 ?_) ?_ h1
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  have hm : Disc.middle ∈ (𝓡∂ 2).interior Surface :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h0 => by
      have h1 := (mem_boundary_iff Disc.middle).1 h0
      rw [Disc.val_middle, norm_zero] at h1
      exact zero_ne_one h1
  have h1 : cubicPlane hit = disc Disc.middle := by
    rw [disc_middle]
    simp [cubicPlane, plane, planeFormula, hit]
  obtain ⟨x, hx⟩ := h.surjective_sumDeriv Disc.middle hm (Sum.inr hit) h1.symm (0, 1, 0)
  -- the second coordinates of the tangent vectors vanish
  obtain ⟨L, hL, -⟩ := hasFDerivAt_planeFormula hit.2.ne'
  have h2 : HasFDerivAt (fun v => (planeFormula v).2.1 ^ 3) (0 : _ →L[ℝ] ℂ) hit.1.1 := by
    refine (hL.snd.fst.pow 3).congr_fderiv ?_
    ext v
    simp [planeFormula, hit]
  have h3 := hasMFDerivAt_wall (hL.fst.prodMk (h2.prodMk hL.snd.snd))
  have h4 : (show ℂ × ℂ × ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) disc Disc.middle x.1) +
      (show ℂ × ℂ × ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) cubicPlane hit x.2) = (0, 1, 0) :=
    (congrArg (fun b : ℂ × ℂ × ℂ => _ + b) (DFunLike.congr_fun
      (Manifold.mfderiv_comp_inr (Sum.elim chain.toFun cubicPlane) hit) x.2)).trans hx
  rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) disc Disc.middle x.1 = (velocity Disc.middle x.1, 0, 0)
    from mfderiv_disc Disc.middle x.1, show mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) cubicPlane hit = _ from
      h3.mfderiv] at h4
  exact zero_ne_one ((zero_add (0 : ℂ)).symm.trans (congrArg (fun b => b.2.1) h4))

end SkeinCount.ToricDisc
