/-
Straight wall systems of rate one are carried to built walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.CornerMoves
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Normalise.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Straight

/-!
# From straight walls to built walls

Straight walls whose last two walls rise at rate one near the surface are carried to the walls
built from the second of them, with the same side.

## Main results

* `HandleCalculus.Trisect.IsWallSystem.isTimed`: such walls are timed.
* `HandleCalculus.Trisect.IsWallSystem.exists_isCarried_builtWalls`: built walls over the side.
-/

noncomputable section

open Set Filter Function Canon IsFlowCut
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {W : WallTriple M}

namespace IsWallSystem

variable (h : IsWallSystem X φ W) (hW : W.IsStraight)
  (hrate : ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y (X y) = 1 ∧
    differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y (X y) = 1)
include h hW hrate

/-- Near the surface the first of such walls rises at rate two. -/
theorem eventually_rate_left {x : M} (hx : x ∈ W.surface) :
    ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.left y (X y) = 2 := by
  filter_upwards [(eventually_nhdsSet_iff_forall.1 hW x hx).eventually_nhds, hrate x hx]
    with y hy ⟨hb, hc⟩
  have e : differential (𝓡 4) 𝓘(ℝ, ℝ) W.left y =
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => 1 * W.top z + 1 * W.right z) y :=
    Filter.EventuallyEq.mfderiv_eq (hy.mono fun z hz => by simp [hz])
  rw [e, differential_combination h.isFlow h.cut_top.contMDiff h.cut_right.contMDiff, hb, hc]
  norm_num

/-- Straight walls of rate one are timed. -/
theorem isTimed : W.IsTimed φ := by
  rintro x ⟨hax, hbx⟩
  have hS : x ∈ W.surface := ⟨hax, hbx⟩
  have hcx : W.top x = 0 := (h.isRegular.top_eq_zero_iff hax).2 hbx
  filter_upwards [eventually_crossTime_eq h.isFlow h.cut_left two_pos hax
      (h.eventually_rate_left hW hrate hS),
    eventually_crossTime_eq h.isFlow h.cut_right one_pos hbx ((hrate x hS).mono fun _ h => h.1),
    eventually_crossTime_eq h.isFlow h.cut_top one_pos hcx ((hrate x hS).mono fun _ h => h.2),
    eventually_nhdsSet_iff_forall.1 hW x hS] with y ⟨_, ea⟩ ⟨_, eb⟩ ⟨_, ec⟩ e
  exact ⟨by linarith, by linarith⟩

variable [T2Space M] [CompactSpace M]

/-- **Built walls**: straight walls of rate one are carried to the walls built on the second one
with the same side, at all small scales. -/
theorem exists_isCarried_builtWalls (o : Manifold.Orientation (𝓡 4) M) :
    ∃ ν v : M → ℝ, (Corner.mk W.right ν v).IsOf X φ ∧
      {y | W.right y = 0 ∧ ν y < 0} = W.side ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsWallSystem X φ (builtWalls W.right ν v δ η) ∧
          IsCarried o W.piece (builtWalls W.right ν v δ η).piece := by
  have hφ := h.isFlow
  have hX := h.contMDiff_field
  set ν : M → ℝ := fun y => 1 * W.left y + (-2) * W.right y with hν
  set v : M → ℝ := fun y => W.top (φ 1 y)
  have hνb : ∀ y, W.right y = 0 → ν y = W.left y := fun y hy => by simp [hν, hy]
  have hνs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν :=
    (contMDiff_const.mul h.cut_left.contMDiff).add (contMDiff_const.mul h.cut_right.contMDiff)
  have hv : IsFlowCut X v := h.cut_top.comp_flow hφ 1
  have hA : (Corner.mk W.right ν v).IsOf X φ :=
    { flow := fun _ => h.toIsConvergentFlow
      cut_level := isCutFamily_const hX h.cut_right
      rated_side := isRatedFamily_const hX hνs
      cut_top := isCutFamily_const hX hv
      level_neg_iff := fun _ => h.right_neg_iff
      top_neg_iff := fun _ q i hq => by
        show W.top (φ 1 q) < 0 ↔ i ≤ 2
        rw [hφ.eq_self_of_field_eq_zero hX hq.field_eq_zero]
        exact h.top_neg_iff q i hq
      indep := fun _ x hx hn => by
        have ha : W.left x = 0 := (hνb x hx).symm.trans hn
        show LinearIndependent ℝ
          ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x]
        have e : differential (𝓡 4) 𝓘(ℝ, ℝ) ν x =
            (1 : ℝ) • differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x +
              (-2 : ℝ) • differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x :=
          ((((h.cut_left.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul 1).add
            (((h.cut_right.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul
              (-2 : ℝ))).mfderiv
        rw [e, LinearIndependent.pair_iff]
        intro s t hst
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.indep_left_right x ha hx) t (s - 2 * t)
          (by rw [← hst]; module)
        exact ⟨by linarith, h1⟩
      top_pos := fun _ x hx hn => by
        have ha : 0 ≤ W.left x := by rw [← hνb x hx]; exact hn
        refine h.cut_top.pos_of_lt hφ (s := 0) ?_ zero_lt_one
        rw [hφ.map_zero]
        rcases ha.eq_or_lt with e | e
        · exact ((h.isRegular.top_eq_zero_iff e.symm).2 hx).ge
        · exact (h.top_pos e hx.le).le }
  refine ⟨ν, v, hA, ?_, ?_⟩
  · ext y
    exact ⟨fun ⟨hb, hn⟩ => ⟨hb, by rwa [← hνb y hb]⟩, fun ⟨hb, ha⟩ => ⟨hb, by rwa [hνb y hb]⟩⟩
  obtain ⟨δ₀, hδ₀, hthin⟩ := hA.exists_isThinScale
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
  have hev := hA.eventually_isWallSystem (δ := fun _ => δ) continuous_const (hthin δ hδ)
  obtain ⟨c, hc, hcv⟩ := (((isClosed_eq h.cut_right.contMDiff.continuous continuous_const).inter
    (isClosed_le continuous_const hνs.continuous)).isCompact).exists_forall_le'
      hv.contMDiff.continuous.continuousOn (a := 0) fun x hx => hA.top_pos () x hx.1 hx.2
  filter_upwards [hev, Ioo_mem_nhdsGT hc] with η hη hηc
  have h' := hη ()
  refine ⟨h', h.isCarried_of_side h' rfl o ?_ (h.isTimed hW hrate) ?_⟩
  · intro y hy
    show (W.left y < 0 ↔ W.right y + δ * ν y < 0) ∧ (0 ≤ W.left y ↔ 0 ≤ W.right y + δ * ν y) ∧
      (W.left y = 0 ↔ W.right y + δ * ν y = 0)
    rw [hy, hνb y hy, zero_add]
    exact ⟨(smul_neg_iff_of_pos_left hδ.1).symm, (mul_nonneg_iff_of_pos_left hδ.1).symm,
      by simp [hδ.1.ne']⟩
  · intro x hx
    rw [surface_builtWalls hδ.1.ne'] at hx
    obtain ⟨hbx, hnx⟩ := hx
    have hS : x ∈ W.surface := ⟨(hνb x hbx).symm.trans hnx, hbx⟩
    have hcs : Continuous fun z => W.right z + 2 * δ * ν z - v z :=
      (h.cut_right.contMDiff.continuous.add (continuous_const.mul hνs.continuous)).sub
        hv.contMDiff.continuous
    have hnear : ∀ᶠ y in 𝓝 x, roundMin η (W.right y + 2 * δ * ν y) (v y) =
        W.right y + 2 * δ * ν y := by
      filter_upwards [(hcs.tendsto x).eventually (eventually_lt_nhds (b := -(η / 16))
        (by linarith [hcv x ⟨hbx, hnx.ge⟩, hηc.1, hηc.2, show W.right x = 0 from hbx,
          show 2 * δ * ν x = 0 by rw [show ν x = 0 from hnx]; ring]))] with y hy
      exact roundMin_eq_left hηc.1 (by linarith)
    have hνrate : ∀ᶠ y in 𝓝 x, ∀ r, differential (𝓡 4) 𝓘(ℝ, ℝ)
        (fun z => W.right z + r * ν z) y (X y) = 1 := by
      filter_upwards [h.eventually_rate_left hW hrate hS, hrate x hS] with y h2 ⟨hb, _⟩ r
      have e : (fun z => W.right z + r * ν z) = fun z => 1 * W.right z + r * ν z := by simp
      rw [e, differential_combination hφ h.cut_right.contMDiff hνs, hb]
      simp only [hν, differential_combination hφ h.cut_left.contMDiff h.cut_right.contMDiff, h2, hb]
      ring
    have ht' : ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ)
        (builtWalls W.right ν v δ η).top y (X y) = 1 := by
      filter_upwards [hnear.eventually_nhds, hνrate] with y hy hr
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (builtWalls W.right ν v δ η).top y =
        differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => W.right z + 2 * δ * ν z) y from
          Filter.EventuallyEq.mfderiv_eq hy]
      exact hr _
    have hx' : (builtWalls W.right ν v δ η).top x = 0 := by
      show roundMin η (W.right x + 2 * δ * ν x) (v x) = 0
      rw [hnear.self_of_nhds, show W.right x = 0 from hbx, show ν x = 0 from hnx]
      ring
    filter_upwards [eventually_crossTime_eq hφ h.cut_right one_pos hbx
        ((hrate x hS).mono fun _ h => h.1),
      eventually_crossTime_eq hφ h'.cut_left one_pos
        (by
          show W.right x + δ * ν x = 0
          rw [show W.right x = 0 from hbx, show ν x = 0 from hnx]
          ring)
        (hνrate.mono fun _ hr => hr δ),
      eventually_crossTime_eq hφ h'.cut_top one_pos hx' ht', hnear]
      with y ⟨_, eb⟩ ⟨_, ea⟩ ⟨_, ec⟩ en
    have ea' : crossTime φ (builtWalls W.right ν v δ η).left y = W.right y + δ * ν y := by
      rw [← one_mul (crossTime φ _ y)]; exact ea
    have ec' : crossTime φ (builtWalls W.right ν v δ η).top y = W.right y + 2 * δ * ν y := by
      rw [← one_mul (crossTime φ _ y), ← en]; exact ec
    have eb' : crossTime φ W.right y = W.right y := by rw [← one_mul (crossTime φ _ y)]; exact eb
    refine ⟨eb', ?_⟩
    show 2 * crossTime φ (builtWalls W.right ν v δ η).left y = _ + crossTime φ W.right y
    rw [ea', ec', eb']
    ring

end IsWallSystem

end HandleCalculus.Trisect

end
