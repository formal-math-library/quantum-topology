/-
The balls of necks are framed zero-spheres.
-/
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Joined
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckSphere

/-!
# The framed zero-spheres of necks

The two balls of a neck on a link, made smaller, are a framed zero-sphere on the link.

## Main results

* `FurtherNotions.KnotFloer.IsLinkNecks.exists_framedSphere`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {i : N → M}

/-- The balls of a neck, made smaller and extended to smooth maps of the whole space. -/
theorem exists_extension {ι : Type*} {b : ι → Bool → V3 → M}
    (hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j k) y) :
    ∃ b' : ι → Bool → V3 → M, (∀ j k, ContMDiff (𝓡 3) (𝓡 3) ∞ (b' j k)) ∧
      ∀ j k, ∀ y ∈ ball (0 : V3) 1, b' j k y = b j k ((1 / 2 : ℝ) • y) := by
  obtain ⟨ψ, -, hψ, -, hψ1, -, -, hψc, -⟩ :=
    Manifold.exists_radialSqueeze (E := V3) (b := 1) (c := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨fun j k y => b j k (ψ ((1 / 2 : ℝ) • y)), fun j k y => ?_, fun j k y hy => ?_⟩
  · exact ContMDiffAt.comp y (hb j k _ (mem_ball_zero_iff.2 (hψ1 _))).contMDiffAt
      (hψ.comp (contDiff_const_smul _)).contMDiff.contMDiffAt
  · refine congrArg (b j k) (hψc _ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.1 hy]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {ι : Type*} {l l' : ℕ} {L : Knot.Link (𝓡 3) M l}
  {L' : Knot.Link (𝓡 3) N l'} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The balls of necks are framed zero-spheres** on the link. -/
theorem IsLinkNecks.exists_framedSphere (h : IsLinkNecks i G b L L')
    (hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b j k) y)
    (hne : ∀ j a, b j true 0 ∈ range (L a) → b j false 0 ∉ range (L a)) :
    ∃ S : ι → Manifold.FramedSphere.Embedding o 0 3,
      (∀ j, (S j).IsBeltSphere i (G j '' ({0} ×ˢ univ)) ∧ JoinsComponents.IsOnLink (S j) L ∧
        (S j).core = range fun k => b j k 0) ∧
      ∀ j u (w : closedBall (0 : V3) 1), (S j).toFun (u, w) =
        b j (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)) ((1 / 4 : ℝ) • (w : V3)) := by
  obtain ⟨b', hb's, hb'⟩ := exists_extension h.isLocalDiffeomorphAt_ball
  have h' := h.scale (show (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num) hb'
  have hhalf : ∀ y ∈ ball (0 : V3) 1, (1 / 2 : ℝ) • y ∈ ball (0 : V3) 1 := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg y]
  have hm : ∀ j, (fun q : ℝ × S2 => G j (1 / 2 * q.1, q.2)) '' ({0} ×ˢ univ) =
      G j '' ({0} ×ˢ univ) := fun j =>
    (middles_unit fun _ q => G j (1 / 2 * q.1, q.2)).symm.trans
      ((IsNecks.middles_scale (fun _ : Unit => G j) _).trans (middles_unit _))
  have hex : ∀ j, ∃ S : Manifold.FramedSphere.Embedding o 0 3,
      S.IsBeltSphere i (G j '' ({0} ×ˢ univ)) ∧ ∀ u (w : closedBall (0 : V3) 1), S.toFun (u, w) =
        b' j (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)) ((1 / 2 : ℝ) • (w : V3)) := fun j => by
    rw [← hm j]
    refine exists_framedSphere_of_polar (fun s hs v => h'.isLocalDiffeomorphAt_neck j (s, v) hs)
      (fun q hq q' hq' e => (h'.eq_of_neck_eq j j q q' hq.1 hq'.1 e).2)
      (fun k k' y hy y' hy' e => (h'.eq_of_ball_eq j j k k' y hy y' hy' e).2)
      (fun s hs v => ⟨?_, ?_⟩) (hb's j) (fun k y hy => ?_)
    · rw [h'.apply_neck j s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne', decide_eq_true hs.1,
        abs_of_pos hs.1]
    · rw [h'.apply_neck j (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_ne_zero.2 hs.1.ne'),
        decide_eq_false (by linarith [hs.1]), abs_neg, abs_of_pos hs.1]
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        ((hb j k _ (hhalf y hy)).comp (preserves_smul (by norm_num) y)
          ((h.isLocalDiffeomorphAt_ball j k _ (hhalf y hy)).mdifferentiableAt (by simp))
          (differentiableAt_fun_id.fun_const_smul _).mdifferentiableAt) ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact (hb' j k z hz).symm
  choose S hSB hS using hex
  have hmem : ∀ w ∈ closedBall (0 : V3) 1, (1 / 2 : ℝ) • w ∈ ball (0 : V3) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hS' : ∀ j (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (w : closedBall (0 : V3) 1),
      (S j).toFun (u, w) =
        b j (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)) ((1 / 4 : ℝ) • (w : V3)) := by
    intro j u w
    rw [hS, hb' _ _ _ (hmem w w.2), smul_smul]
    norm_num
  refine ⟨S, fun j => ⟨hSB j, ?_, ?_⟩, hS'⟩
  swap
  · rw [Manifold.FramedSphere.Embedding.core]
    simp only [hS', smul_zero]
    refine subset_antisymm (range_comp_subset_range _ fun k => b j k 0) ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨EuclideanSpace.single 0 (bif k then 1 else -1), by cases k <;> simp⟩, ?_⟩
    cases k <;> norm_num
  choose a r hr hU using fun k => exists_circleParam (h.contMDiffAt_axis j k) (h.runsAlong_ball j k)
  have hε : ∀ k, min (r k) (1 / 4) ∈ Ioc 0 (r k) := fun k =>
    ⟨lt_min (hr k) (by norm_num), min_le_left _ _⟩
  choose U hU₁ hU₂ hU₃ hU₄ using fun k => hU k _ (hε k)
  have h0 : ∀ k, b j k 0 = L (a k) (U k 0) := fun k => by
    have := hU₄ k 0 (by simp)
    rwa [mul_zero, axis_zero] at this
  have ha : Injective a := Bool.injective_iff.2 fun e =>
    hne j _ ⟨_, (h0 true).symm⟩ (e ▸ ⟨_, (h0 false).symm⟩)
  refine ⟨fun u => a (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)), fun u v e => ?_, fun u =>
    ⟨fun w => ?_, U (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)) 0, ?_, ?_⟩⟩
  · exact zeroSphere_eq_of_pos_iff (decide_eq_decide.1 (ha e))
  · rw [hS, h'.ball_mem_link j _ _ (hmem w w.2)]
    simp
  · rw [hS', smul_zero, h0]
  · set k := decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0) with hk
    filter_upwards [Ioo_mem_nhdsGT (strictMono_of_deriv_pos (hU₂ k) zero_lt_one)] with t ht
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Ioo zero_le_one (hU₁ k).continuous.continuousOn ht
    have hε' := hε k
    have hε4 : min (r k) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    rw [← hU₄ k τ ⟨by linarith [hτ.1], hτ.2.le⟩]
    generalize min (r k) (1 / 4) = ε at hε' hε4
    have hετ : 0 < ε * τ := mul_pos hε'.1 hτ.1
    refine ⟨⟨(4 : ℝ) • axis k (ε * τ), ?_⟩, ?_, ?_⟩
    · have hn : ‖axis k (ε * τ)‖ = ε * τ := by
        cases k <;> simp [axis, abs_of_pos hε'.1, abs_of_pos hτ.1]
      rw [mem_closedBall_zero_iff, norm_smul, hn, Real.norm_of_nonneg (by norm_num)]
      nlinarith [hτ.1, hτ.2, hε'.1]
    · rw [hS', smul_smul]
      norm_num
      rfl
    · show 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 * ((4 : ℝ) • axis k (ε * τ)) 0
      rcases Manifold.coe_sphere_zero_apply_eq_one_or u with hu | hu
      · have : k = true := by rw [hk, hu]; simp
        rw [this, hu]
        simpa [axis] using hετ
      · have : k = false := by rw [hk, hu]; norm_num
        rw [this, hu]
        simpa [axis] using hετ

end FurtherNotions.KnotFloer
