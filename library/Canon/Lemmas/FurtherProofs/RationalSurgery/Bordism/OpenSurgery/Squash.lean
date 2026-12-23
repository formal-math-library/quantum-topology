/-
Making a map constant along the fibres of a tube, and squashing the line into an interval.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Homotopy.Basic

/-!
# Maps constant along the fibres of a tube

An openly embedded tube `T : V × C → N` of a compact space in a Hausdorff space has a motion of
`N`, supported in the tube, which pushes the closed unit balls of the fibres to the core.  So
every map of `N` is homotopic to one which is constant on these balls.

## Main results

* `ContinuousMap.exists_homotopic_forall_tube_eq`: the homotopic map.
* `Manifold.exists_squashLine`: the line squashed into an interval, preserving orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.RationalSurgery

/-- **Maps constant along the fibres of a tube.** -/
theorem ContinuousMap.exists_homotopic_forall_tube_eq {V C N Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace N] [T2Space N] [TopologicalSpace Y] {T : V × C → N}
    (hT : Topology.IsOpenEmbedding T) (f : C(N, Y)) :
    ∃ f' : C(N, Y), f.Homotopic f' ∧ ∀ q, ‖q.1‖ ≤ 1 → f' (T q) = f (T (0, q.2)) := by
  -- the factor by which the point of norm `r` is scaled at time `t`
  let lam : ℝ → ℝ → ℝ := fun t r => (1 - t) + t * min 1 (max 0 (r - 1))
  have hlam : Continuous fun p : ℝ × ℝ => lam p.1 p.2 := by fun_prop
  let S : ℝ × N → N := fun p => extend T (fun q => T (lam p.1 ‖q.1‖ • q.1, q.2)) id p.2
  have hST : ∀ t q, S (t, T q) = T (lam t ‖q.1‖ • q.1, q.2) := fun t q =>
    hT.injective.extend_apply _ _ q
  have hSout : ∀ t x, x ∉ T '' {q | ‖q.1‖ ≤ 2} → S (t, x) = x := fun t x hx => by
    by_cases hx' : x ∈ range T
    · obtain ⟨q, rfl⟩ := hx'
      have hq : 2 < ‖q.1‖ := not_le.1 fun h => hx ⟨q, h, rfl⟩
      rw [hST]
      have h1 : lam t ‖q.1‖ = 1 := by
        show (1 - t) + t * min 1 (max 0 (‖q.1‖ - 1)) = 1
        rw [min_eq_left (le_trans (by linarith) (le_max_right _ _))]
        ring
      rw [h1, one_smul]
    · exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hx' ⟨q, hq⟩
  have hclosed : IsClosed (T '' {q | ‖q.1‖ ≤ 2}) := by
    have h : IsClosed (T '' (Metric.closedBall (0 : V) 2 ×ˢ univ)) :=
      (((isCompact_closedBall (0 : V) 2).prod (isCompact_univ (X := C))).image
        hT.continuous).isClosed
    rwa [show Metric.closedBall (0 : V) 2 ×ˢ (univ : Set C) = {q | ‖q.1‖ ≤ 2} from
      Set.ext fun q => by simp [Metric.mem_closedBall, dist_zero_right]] at h
  have hS : Continuous S := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨t, x⟩ := p
    by_cases hx : x ∈ range T
    · obtain ⟨q, rfl⟩ := hx
      have hopen : Topology.IsOpenEmbedding (Prod.map (id : ℝ → ℝ) T) :=
        Topology.IsOpenEmbedding.id.prodMap hT
      refine (hopen.continuousAt_iff (x := (t, q))).1 ?_
      rw [show S ∘ Prod.map id T = fun p : ℝ × (V × C) =>
        T (lam p.1 ‖p.2.1‖ • p.2.1, p.2.2) from funext fun p => hST p.1 p.2]
      exact (hT.continuous.comp (((hlam.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd).norm)).smul
          (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).continuousAt
    · refine continuousAt_snd.congr ?_
      filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show x ∉ T '' {q | ‖q.1‖ ≤ 2} from fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩)] with p hp
      exact (hSout p.1 p.2 hp).symm
  refine ⟨f.comp ⟨fun x => S (1, x), hS.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toFun := fun p => f (S ((p.1 : ℝ), p.2))
       continuous_toFun := f.continuous.comp
         (hS.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
       map_zero_left := fun x => ?_
       map_one_left := fun x => rfl }⟩, fun q hq => ?_⟩
  · show f (S (0, x)) = f x
    by_cases hx : x ∈ range T
    · obtain ⟨q, rfl⟩ := hx
      rw [hST]
      simp [lam]
    · rw [hSout 0 x fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩]
  · show f (S (1, T q)) = f (T (0, q.2))
    rw [hST]
    have h1 : lam 1 ‖q.1‖ = 0 := by
      show (1 - 1) + (1 : ℝ) * min 1 (max 0 (‖q.1‖ - 1)) = 0
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      ring
    rw [h1, zero_smul]

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-- The line is squashed into every symmetric interval by an increasing diffeomorphism fixing
zero, which preserves the orientation. -/
theorem exists_squashLine {r : ℝ} (hr : 0 < r) :
    ∃ sq : ℝ → ℝ, ContDiff ℝ ∞ sq ∧ Injective sq ∧ (∀ t, |sq t| < r) ∧
      (∀ t, sq t = 0 ↔ t = 0) ∧ (∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ sq t) ∧
      ∀ t, lineOrientation.PreservesAt lineOrientation sq t := by
  have hpi : 0 < 2 * r / Real.pi := by positivity
  let sq : ℝ → ℝ := fun t => 2 * r / Real.pi * Real.arctan t
  have hd : ∀ t, HasDerivAt sq (2 * r / Real.pi * (1 / (1 + t ^ 2))) t := fun t =>
    (Real.hasDerivAt_arctan t).const_mul _
  have hd0 : ∀ t : ℝ, 0 < 2 * r / Real.pi * (1 / (1 + t ^ 2)) := fun t => by positivity
  have hs : ContDiff ℝ ∞ sq := contDiff_const.mul Real.contDiff_arctan
  refine ⟨sq, hs, fun a b h => Real.arctan_injective (mul_left_cancel₀ hpi.ne' h), fun t => ?_,
    fun t => by simp [sq, hpi.ne', Real.arctan_eq_zero_iff], fun t => ?_, fun t =>
    Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd t) (hd0 t) _⟩
  · show |2 * r / Real.pi * Real.arctan t| < r
    rw [abs_mul, abs_of_pos hpi]
    calc 2 * r / Real.pi * |Real.arctan t| < 2 * r / Real.pi * (Real.pi / 2) := by
          refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, Real.arctan_lt_pi_div_two t⟩) hpi
          exact Real.neg_pi_div_two_lt_arctan t
      _ = r := by field_simp
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hs.contMDiff y)
      (by
        rw [mfderiv_eq_fderiv, (hd t).hasFDerivAt.fderiv]
        have hb : Bijective fun u : ℝ => u * (2 * r / Real.pi * (1 / (1 + t ^ 2))) :=
          ⟨fun _ _ h => mul_right_cancel₀ (hd0 t).ne' h,
            fun u => ⟨u / _, div_mul_cancel₀ u (hd0 t).ne'⟩⟩
        exact hb)

end FurtherProofs.RationalSurgery.Manifold
