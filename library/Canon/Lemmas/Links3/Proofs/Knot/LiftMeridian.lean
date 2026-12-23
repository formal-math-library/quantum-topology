/-
The meridian of the lift of a knot, for a cover that is a 3-sphere.
-/
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# The meridian of the lift of a knot

For a branched cover `p : M → S³` along a knot and a tube `ν` about the lift of the knot, a proof on
the zero surgery of `M` runs around the lift along the circle `v ↦ ν (1, c v)`, `0 < c < 1`. The
official meridian `KnotTube.meridian` is that of a closed tube about a knot of the 3-sphere. Both
speak of the same situation when `M` is a 3-sphere, for instance when `p` is the identity, and then
they agree: the circle is the official meridian of the closed tube of radius `c` inside `ν`.

## Main results

* `Published3.Links.LiftMeridian.range_core`: the complement of the core of `ν` is that of the lift.
* `Published3.Links.LiftMeridian.exists_knotTube_meridian_eq`: the two meridians agree.
-/

open scoped Manifold ContDiff Topology
open Metric Set Knot Knot.IsZeroSurgeryOfLift

namespace Published3.Links.LiftMeridian

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

/-- The core of a zero-framed tube is the whole lift of the knot, so that the proof and the official
definition take their loops in the same complement. -/
theorem range_core (hν : IsZeroFramedTube K o p ν) {n : ℕ}
    (h : IsSmoothCyclicBranchedCover n K o p) : range (fun u => ν (u, 0)) = p ⁻¹' K.carrier := by
  have hval (s : ℝ) : p (ν (Circle.exp s, 0)) ∈ K.carrier :=
    hν.2.1 s ▸ K.carrier_fin_one ▸ mem_range_self s
  refine Subset.antisymm (range_subset_iff.2 fun u => Circle.exp_arg u ▸ hval _) fun x hx => ?_
  obtain ⟨s, hs⟩ : p x ∈ range (K 0) := K.carrier_fin_one ▸ hx
  exact ⟨Circle.exp s, h.injOn_preimage_carrier (hval s) hx ((hν.2.1 s).trans hs)⟩

/-- **The two meridians agree.** Let the cover `M` be a 3-sphere, by a homeomorphism `e`. For every
zero-framed tube `ν` about the lift of the knot and every `0 < c < 1`, the map
`(u, z) ↦ e (ν (u, c z))` is an official closed tube about the lift, and its official meridian is
the circle of the proof around the lift, run through once. -/
theorem exists_knotTube_meridian_eq (hν : IsZeroFramedTube K o p ν)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : Ioo (0 : ℝ) 1) :
    ∃ T : KnotTube fun u => e (ν (u, 0)),
      (∀ u z, T.toFun (u, z) = e (ν (u, (c : ℝ) • (z : ℂ)))) ∧
      ∀ t : unitInterval, (T.meridian t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        e (hν.roundCurve c (Circle.exp (2 * Real.pi * t))) := by
  have hmem (x : Circle × closedBall (0 : ℂ) 1) : (x.1, (c : ℝ) • (x.2 : ℂ)) ∈ ν.source := by
    rw [hν.1]
    refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
    rw [norm_smul, Real.norm_of_nonneg c.2.1.le]
    exact (mul_le_of_le_one_right c.2.1.le (mem_closedBall_zero_iff.1 x.2.2)).trans_lt c.2.2
  have hcont : Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      e (ν (x.1, (c : ℝ) • (x.2 : ℂ))) :=
    e.continuous.comp (ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) hmem)
  have hinj : Function.Injective fun x : Circle × closedBall (0 : ℂ) 1 =>
      e (ν (x.1, (c : ℝ) • (x.2 : ℂ))) := fun x y hxy => by
    have h := Prod.ext_iff.1 (ν.toPartialEquiv.injOn (hmem x) (hmem y) (e.injective hxy))
    exact Prod.ext h.1 (Subtype.ext (smul_right_injective ℂ c.2.1.ne' h.2))
  exact ⟨⟨_, (hcont.isClosedEmbedding hinj).isEmbedding, fun u => by simp⟩, fun _ _ => rfl,
    fun _ => rfl⟩

end Published3.Links.LiftMeridian
