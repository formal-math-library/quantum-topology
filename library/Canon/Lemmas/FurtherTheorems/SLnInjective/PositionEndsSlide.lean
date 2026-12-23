/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsUp

/-!
# Sliding an end of a web on a wall

In a chart at the wall an edge with upward framing is moved near an end on the wall, as long as the
end does not pass another end in height.

## Main results

* `FurtherTheorems.SLnInjective.exists_isCompact_rest`: the part of a web away from some ends.
* `FurtherTheorems.SLnInjective.exists_isotopic_slide`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {j₀ : Fin nE} {b : Bool} {ρ : ℝ} {O : Set (S × ℝ)}
  {ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

omit [T2Space S] in
/-- The part of a web away from the times within `ρ` of some ends is compact, and it meets the walls
only in the other ends. -/
theorem exists_isCompact_rest (hp : IsWebParam n c e) (A : Set (Fin nE × Bool))
    {ρ : Fin nE × Bool → ℝ} (hρ : ∀ x ∈ A, 0 < ρ x) :
    ∃ Q : Set (S × ℝ), IsCompact Q ∧ (∀ i t, (c i t).proj ∈ Q) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, (j, b) ∈ A → ρ (j, b) ≤ depth b t) → (e j t).proj ∈ Q) ∧
      ∀ p ∈ Q, p.1 ∈ (𝓡∂ 2).boundary S → ∃ y ∉ A, (endFrame e y).proj = p := by
  set P : Fin nE → Set ℝ := fun j => Icc 0 1 ∩ ⋂ b, ⋂ (_ : (j, b) ∈ A), {t | ρ (j, b) ≤ depth b t}
    with hP
  have hPc : ∀ j, IsCompact (P j) := fun j => isCompact_Icc.inter_right
    (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (IsBase.continuous_depth b))
  refine ⟨(⋃ i, (fun t => (c i t).proj) '' Icc (0 : ℝ) 1) ∪ ⋃ j, (fun t => (e j t).proj) '' P j,
    (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((hp.1 i).1.1.continuousOn.mono (subset_univ _))).union (isCompact_iUnion fun j =>
        (hPc j).image_of_continuousOn ((hp.2.1 j).1.1.continuousOn.mono inter_subset_left)),
    fun i t => .inl (mem_iUnion.2 ⟨i, ?_⟩), fun j t ht h1 =>
      .inr (mem_iUnion.2 ⟨j, t, ⟨ht, mem_iInter₂.2 h1⟩, rfl⟩), fun p hp' hb => ?_⟩
  · have hper : Periodic (fun t => (c i t).proj) 1 := fun t =>
      congrArg TotalSpace.proj ((hp.1 i).2.1 t)
    have h1 := hper.image_Icc one_pos 0
    rw [zero_add] at h1
    rw [h1]
    exact mem_range_self t
  · have hdis := Set.disjoint_right.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hb
    rcases hp' with h1 | h1
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 h1
      exact absurd ((hp.1 i).2.2 t) hdis
    · obtain ⟨j, t, ⟨ht, htA⟩, rfl⟩ := mem_iUnion.1 h1
      have h3 : t = 0 ∨ t = 1 := by
        by_contra h3
        push Not at h3
        exact hdis ((hp.2.1 j).2 t ⟨lt_of_le_of_ne ht.1 (Ne.symm h3.1), lt_of_le_of_ne ht.2 h3.2⟩)
      obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases h3 with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      refine ⟨(j, b), fun h4 => ?_, rfl⟩
      have h5 : ρ (j, b) ≤ depth b (endTime b) := mem_iInter₂.1 htA b h4
      rw [depth_endTime] at h5
      exact h5.not_gt (hρ _ h4)

/-- **Sliding an upward framed end in a chart at the wall.**  The curves `γ` and `γ'` are as in
`exists_isotopic_interpolate`; it is enough that the segment of the end avoids the heights of the
other ends on this wall. -/
theorem exists_isotopic_slide (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hO : IsOpen O) {γ γ' : ℝ → ModelVec} (hγ : ContDiffOn ℝ ∞ γ (endTimes b ρ))
    (hγ' : ContDiffOn ℝ ∞ γ' (endTimes b ρ)) (hγm : MapsTo γ (endTimes b ρ) (wallRegion ch))
    (he : ∀ t ∈ endTimes b ρ, e j₀ t = upAt (wallAt ch (γ t)))
    (hpos : ∀ t ∈ endTimes b ρ, 0 < depth b t → 0 < (γ t).1 0 ∧ 0 < (γ' t).1 0)
    (hend : (γ (endTime b)).1 0 = 0 ∧ (γ' (endTime b)).1 0 = 0) {β : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t ∈ endTimes b ρ, HasDerivWithinAt (fun t => (γ t).1 0 + β * (γ t).1 1) (d t)
      (endTimes b ρ) t ∧ 0 < endSign b * d t)
    (hl : ∀ t ∈ endTimes b ρ, (γ' t).1 0 + β * (γ' t).1 1 = (γ t).1 0 + β * (γ t).1 1)
    (hK : ∀ w ∈ Icc (0 : ℝ) 1,
      γ (endTime b) + w • (γ' (endTime b) - γ (endTime b)) ∈ wallRegion ch ∧
      wallAt ch (γ (endTime b) + w • (γ' (endTime b) - γ (endTime b))) ∈ O)
    (hheight : ∀ w ∈ Icc (0 : ℝ) 1, ∀ y, y ≠ (j₀, b) →
      (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S)
          (wallAt ch (γ (endTime b) + w • (γ' (endTime b) - γ (endTime b)))).1 →
      (endFrame e y).proj.2 ≠ (γ (endTime b) + w • (γ' (endTime b) - γ (endTime b))).2) :
    ∃ (R : ℝ) (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n),
      0 < R ∧ R < ρ ∧ IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        (∀ t ∈ endTimes b R, γ' t ∈ wallRegion ch ∧ g t = upAt (wallAt ch (γ' t))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ depth b t → g t = e j₀ t) ∧ W'.vertices = W.vertices ∧
        W'.frames \ pairsOver O = W.frames \ pairsOver O := by
  have hp := hW.1
  obtain ⟨Q, hQ, hQc, hQe, hQm⟩ := exists_isCompact_rest hp {(j₀, b)} (ρ := fun _ => ρ)
    fun _ _ => hρ0
  have hb : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, by show depth b (endTime b) < ρ; rw [depth_endTime]; exact hρ0⟩
  set Ξ : ℝ × ℝ → ModelVec := fun z => γ z.1 + z.2 • (γ' z.1 - γ z.1) with hΞ
  have hΞx : ∀ z : ℝ × ℝ, (Ξ z).1 0 = (1 - z.2) * (γ z.1).1 0 + z.2 * (γ' z.1).1 0 := fun z => by
    simp only [hΞ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  -- the segment of the end avoids the rest of the web
  have hKQ : ∀ w ∈ Icc (0 : ℝ) 1, wallAt ch (Ξ (endTime b, w)) ∉ Q := by
    intro w hw hwQ
    have hbd : (wallAt ch (Ξ (endTime b, w))).1 ∈ (𝓡∂ 2).boundary S := by
      rw [wallAt_mem_boundary_iff (hK w hw).1]
      show (Ξ (endTime b, w)).1 0 = 0
      rw [hΞx]
      simp only [hend.1, hend.2, mul_zero, add_zero]
    obtain ⟨y, hy, h5⟩ := hQm _ hwQ hbd
    exact hheight w hw y hy (by rw [h5]; exact hbd) (by rw [h5]) (by rw [h5]; rfl)
  have hNo : IsOpen (O \ Q) := hO.sdiff hQ.isClosed
  -- near the end all segments are in the open set
  have hev : ∀ᶠ t in 𝓝 (endTime b), ∀ w ∈ Icc (0 : ℝ) 1, t ∈ endTimes b ρ →
      (𝓡∂ 2).symm (Ξ (t, w)).1 ∈ ch.target ∧ wallAt ch (Ξ (t, w)) ∈ O \ Q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun w hw => ?_
    have hΞc : ContinuousWithinAt Ξ (endTimes b ρ ×ˢ univ) (endTime b, w) := by
      have h1 : ContinuousWithinAt (fun z : ℝ × ℝ => γ z.1) (endTimes b ρ ×ˢ univ)
          (endTime b, w) := (hγ.continuousOn _ hb).comp (f := Prod.fst) (x := (endTime b, w))
        continuous_fst.continuousWithinAt fun z hz => hz.1
      have h2 : ContinuousWithinAt (fun z : ℝ × ℝ => γ' z.1) (endTimes b ρ ×ˢ univ)
          (endTime b, w) := (hγ'.continuousOn _ hb).comp (f := Prod.fst) (x := (endTime b, w))
        continuous_fst.continuousWithinAt fun z hz => hz.1
      exact h1.add (continuous_snd.continuousWithinAt.smul (h2.sub h1))
    obtain ⟨h1, h2⟩ := hK w hw
    have h3 : ContinuousAt (fun q : ModelVec => (𝓡∂ 2).symm q.1) (Ξ (endTime b, w)) :=
      ((𝓡∂ 2).continuous_symm.comp continuous_fst).continuousAt
    have h4 : ContinuousAt (wallAt ch) (Ξ (endTime b, w)) :=
      ((ch.continuousAt_symm h1.2).comp (f := fun q : ModelVec => (𝓡∂ 2).symm q.1) h3).prodMk
        continuous_snd.continuousAt
    have h5 : ∀ᶠ z in 𝓝[endTimes b ρ ×ˢ univ] (endTime b, w),
        (𝓡∂ 2).symm (Ξ z).1 ∈ ch.target ∧ wallAt ch (Ξ z) ∈ O \ Q :=
      ((h3.comp_continuousWithinAt hΞc).eventually (ch.open_target.mem_nhds h1.2)).and
        ((h4.comp_continuousWithinAt hΞc).eventually (hNo.mem_nhds ⟨h2, hKQ w hw⟩))
    rw [eventually_nhdsWithin_iff] at h5
    exact h5.mono fun z hz hz1 => hz ⟨hz1, trivial⟩
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 hev
  set R := min δ ρ / 2 with hR
  have hR0 : 0 < R := half_pos (lt_min hδ hρ0)
  have hRδ : R < δ := (half_lt_self (lt_min hδ hρ0)).trans_le (min_le_left _ _)
  have hRρ : R < ρ := (half_lt_self (lt_min hδ hρ0)).trans_le (min_le_right _ _)
  have hseg : ∀ t ∈ endTimes b ρ, depth b t ≤ R → ∀ w ∈ Icc (0 : ℝ) 1,
      Ξ (t, w) ∈ wallRegion ch ∧ wallAt ch (Ξ (t, w)) ∈ O \ Q := fun t ht h1 w hw => by
    obtain ⟨h2, h3⟩ := hδt (by
      rw [Real.dist_eq, ← depth_eq_abs ht.1]
      exact h1.trans_lt hRδ) w hw ht
    refine ⟨⟨?_, h2⟩, h3⟩
    show 0 ≤ (Ξ (t, w)).1 0
    rw [hΞx]
    rcases eq_or_lt_of_le (depth_mem (b := b) ht.1).1 with h4 | h4
    · rw [eq_endTime_of_depth_eq_zero (b := b) h4.symm]
      simp only [hend.1, hend.2, mul_zero, add_zero, le_refl]
    · obtain ⟨h5, h6⟩ := hpos t ht h4
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hw.2) h5.le) (mul_nonneg hw.1 h6.le)
  obtain ⟨g, W', hW', hiso, hg, hg', hv, hfr⟩ := exists_isotopic_interpolate hch hch' hW
    (N := O \ Q) hρ hR0 hRρ (fun i t h => h.2 (hQc i t)) (fun j t ht h => by
      by_contra h1
      refine h.2 (hQe j t ht fun b' h2 => not_lt.1 fun h3 => h1 ?_)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨rfl, h3⟩) hγ hγ' hγm he hseg
    hpos hend hd hl hheight
  refine ⟨R / 2, g, W', half_pos hR0, (half_lt_self hR0).trans hRρ, hW', hiso,
    fun t ht => ⟨?_, hg t ht⟩, fun t ht h1 => hg' t ht (hRρ.le.trans h1), hv, ?_⟩
  · have h1 : depth b t < R / 2 := ht.2
    have h2 := (hseg t ⟨ht.1, h1.trans ((half_lt_self hR0).trans hRρ)⟩
      (h1.le.trans (half_le_self hR0.le)) 1 (right_mem_Icc.2 zero_le_one)).1
    simpa only [hΞ, one_smul, add_sub_cancel] using h2
  ext x
  refine and_congr_left fun hxO => ?_
  have h1 : x ∉ pairsOver (O \ Q) := fun h => hxO h.1
  exact ⟨fun h => (hfr.subset ⟨h, h1⟩).1, fun h => (hfr.superset ⟨h, h1⟩).1⟩

end FurtherTheorems.SLnInjective
