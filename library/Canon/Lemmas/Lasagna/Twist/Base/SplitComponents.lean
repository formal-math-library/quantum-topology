/-
The components and the value of a split diagram.
-/
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.Lasagna.UnlinkValues
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The components and the value of a split diagram

The surface of a split diagram retracts along its segments onto the output link, so none of its
components meets two components of that link.  Over a field the value of a split diagram on nonzero
labels is not zero, if the algebra has the values of `gl₂` homology on unlinks.

## Main results

* `Lasagna.Diagram.IsSplit.mem_connectedComponentIn`: the components.
* `Lasagna.Theory.HasUnlinkValues.exists_evaluate_ne_zero_of_isSplit`: a value that is not zero.
-/

open scoped Manifold ContDiff RealInnerProductSpace DirectSum TensorProduct Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The exit of the segment from the centre `b` through a point. -/
def splitEnd (b : Bool) (x : E4) : E4 :=
  splitCentre b + reach (splitCentre b) (‖x - splitCentre b‖⁻¹ • (x - splitCentre b)) •
    (‖x - splitCentre b‖⁻¹ • (x - splitCentre b))

theorem continuousAt_splitEnd {b : Bool} {x : E4} (hx : x ≠ splitCentre b) :
    ContinuousAt (splitEnd b) x := by
  have hd : ‖x - splitCentre b‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hp : ContinuousAt (fun x => ‖x - splitCentre b‖⁻¹ • (x - splitCentre b)) x := by fun_prop
  have hq : Continuous fun p : E4 => splitCentre b + reach (splitCentre b) p • p := by
    unfold reach
    fun_prop
  exact hq.continuousAt.comp hp

namespace Diagram.IsSplit

variable {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T}

/-- **The components of a split diagram.**  None meets two components of the output link. -/
theorem mem_connectedComponentIn (hE : E.IsSplit) :
    ∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
      (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
        q ∈ connectedComponentIn T.carrier p := by
  classical
  intro p hp q hq hqp
  let Φ : E4 → E4 := fun x =>
    if 0 < ⟪splitCentre true, x⟫ then splitEnd true x else splitEnd false x
  have hpt : ∀ x ∈ E.surface.carrier, ∃ b, ∃ v ∈ (L b).carrier, ∃ t : ℝ, 1 / 4 ≤ t ∧
      x = splitCentre b + t • (v : E4) ∧ 0 < ⟪splitCentre b, x⟫ ∧
      splitEnd b x = splitCentre b + reach (splitCentre b) v • (v : E4) := fun x hx => by
    rw [hE.2.2] at hx
    obtain ⟨b, v, hv, -, t, ht, rfl⟩ := hx
    refine ⟨b, v, hv, t, ht, rfl, inSplitHemisphere_add_smul (hE.2.1 b v hv) (by linarith), ?_⟩
    have hdir : ‖splitCentre b + t • (v : E4) - splitCentre b‖⁻¹ •
        (splitCentre b + t • (v : E4) - splitCentre b) = v := by
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_of_nonneg (by linarith), inv_smul_smul₀ (by linarith : t ≠ 0)]
    rw [splitEnd, hdir]
  have hΦ : ∀ x ∈ E.surface.carrier, ∀ b, 0 < ⟪splitCentre b, x⟫ → Φ x = splitEnd b x :=
    fun x _ b hb => by
    by_cases h : 0 < ⟪splitCentre true, x⟫
    · simp [Φ, if_pos h, eq_of_inSplitHemisphere hb h]
    · obtain rfl : b = false := by
        cases b
        · rfl
        · exact absurd hb h
      simp [Φ, if_neg h]
  -- the retraction
  have hcont : ContinuousOn Φ E.surface.carrier := fun x hx => by
    obtain ⟨b, v, hv, t, ht, hxe, hpos, -⟩ := hpt x hx
    have hne : x ≠ splitCentre b := fun h => by
      have h' : ‖t • (v : E4)‖ = 0 := by
        rw [norm_eq_zero]
        simpa [h] using hxe
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_of_nonneg (by linarith)] at h'
      linarith
    refine (continuousAt_splitEnd hne).continuousWithinAt.congr_of_eventuallyEq ?_
      (hΦ x hx b hpos)
    have hev : ∀ᶠ y in 𝓝[E.surface.carrier] x, 0 < ⟪splitCentre b, y⟫ :=
      nhdsWithin_le_nhds (Continuous.continuousAt (by fun_prop) |>.eventually_const_lt hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hyc
    exact hΦ y hyc b hy
  have hout : ∀ x ∈ E.surface.carrier, Φ x ∈ Subtype.val '' T.carrier := fun x hx => by
    obtain ⟨b, v, hv, t, ht, -, hpos, hend⟩ := hpt x hx
    rw [hΦ x hx b hpos, hend]
    have hv1 : ‖(v : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hc : ‖splitCentre b‖ ≤ 1 / 2 := (norm_splitCentre b).le
    have hexit : 1 / 4 ≤ reach (splitCentre b) v := by linarith [half_le_reach hc hv1]
    have hnorm : ‖splitCentre b + reach (splitCentre b) v • (v : E4)‖ = 1 :=
      norm_add_reach_smul (norm_lt_one_of_le_half hc) hv1
    obtain ⟨z, hz, he⟩ := E.crosses_standard'.1.subset
      ⟨hE.2.2.symm.subset ⟨b, v, hv, hnorm.le, _, hexit, rfl⟩,
        ⟨⟨_, mem_sphere_zero_iff_norm.2 hnorm⟩, rfl⟩⟩
    exact ⟨z, hz, he⟩
  have hfix : ∀ z ∈ T.carrier, Φ z = z := fun z hz => by
    have hzC : (z : E4) ∈ E.surface.carrier :=
      (E.crosses_standard'.1.symm.subset ⟨z, hz, rfl⟩).1
    obtain ⟨b, v, hv, t, ht, hze, hpos, hend⟩ := hpt _ hzC
    rw [hΦ _ hzC b hpos, hend]
    have h1 := eq_reach (norm_lt_one_of_le_half (norm_splitCentre b).le)
      (mem_sphere_zero_iff_norm.1 v.2) (by linarith : (0 : ℝ) < t)
      (hze ▸ mem_sphere_zero_iff_norm.1 z.2)
    rw [← h1, ← hze]
  have hsub : connectedComponentIn E.surface.carrier (p : E4) ⊆ E.surface.carrier :=
    connectedComponentIn_subset _ _
  have hpC : (p : E4) ∈ E.surface.carrier :=
    (E.crosses_standard'.1.symm.subset ⟨p, hp, rfl⟩).1
  set s : Set (sphere (0 : E4) 1) :=
    Subtype.val ⁻¹' (Φ '' connectedComponentIn E.surface.carrier (p : E4))
  have hs : Subtype.val '' s = Φ '' connectedComponentIn E.surface.carrier (p : E4) :=
    image_preimage_eq_of_subset fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact image_subset_range _ _ (hout x (hsub hx))
  have hpre : IsPreconnected s := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hs]
    exact isPreconnected_connectedComponentIn.image _ (hcont.mono hsub)
  have hsT : s ⊆ T.carrier := fun z hz => by
    obtain ⟨x, hx, he⟩ := hz
    obtain ⟨w, hw, he'⟩ := hout x (hsub hx)
    exact Subtype.ext (he'.trans he) ▸ hw
  exact hpre.subset_connectedComponentIn
    (show p ∈ s from ⟨_, _root_.mem_connectedComponentIn hpC, hfix p hp⟩) hsT
    (show q ∈ s from ⟨_, hqp, hfix q hq⟩)

end Diagram.IsSplit

/-- A tensor product of nonzero vectors over a field is not zero. -/
private theorem tprod_ne_zero_of_forall_ne_zero {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {v : ∀ i, M i}
    (hv : ∀ i, v i ≠ 0) : PiTensorProduct.tprod k v ≠ 0 := by
  choose f hf using fun i => Module.Projective.exists_dual_ne_zero k (hv i)
  intro h
  have := congrArg
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k ι k).compLinearMap f)) h
  rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hf i) this

/-- **A split diagram has a value that is not zero**, if the input links have nonzero labels. -/
theorem Theory.HasUnlinkValues.exists_evaluate_ne_zero_of_isSplit {k : Type} [Field k]
    {A : Theory.{0} k 2} (hA : A.HasUnlinkValues) {L : Bool → SphereLink} {T : SphereLink}
    {E : Diagram L T} (hE : E.IsSplit) (hL : ∀ b, ∃ d, ∃ x : A.space (L b) d, x ≠ 0) :
    ∃ d v, A.evaluate E d v ≠ 0 := by
  choose d x hx using hL
  refine ⟨d, x, fun h0 => tprod_ne_zero_of_forall_ne_zero (k := k) hx ?_⟩
  have hz : A.totalEvaluate E
      (DirectSum.lof k (Bool → ℤ × ℤ) (fun d => ⨂[k] b, A.space (L b) (d b)) d
        (PiTensorProduct.tprod k x)) = 0 := by
    rw [Theory.totalEvaluate, DirectSum.toModule_lof, LinearMap.comp_apply,
      PiTensorProduct.lift.tprod, h0, map_zero]
  exact DirectSum.of_injective (β := fun d => ⨂[k] b, A.space (L b) (d b)) d
    (((hA.bijective_totalEvaluate hE).1 (hz.trans (map_zero _).symm)).trans (map_zero _).symm)

end Lasagna

end
