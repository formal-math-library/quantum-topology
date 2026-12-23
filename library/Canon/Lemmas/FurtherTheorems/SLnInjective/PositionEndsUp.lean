/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsChart
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse

/-!
# Upward framing near an end of a web on a wall

The framing of a web at an end on a wall is upward.  By an isotopy that changes only the framing of
one edge near this end it becomes upward near the end.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_upward`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

section Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- Independence of two continuous lifts of one map to a vector bundle persists near a point. -/
theorem eventually_linearIndependent_pair [FiniteDimensional ℝ F] {α : Type*}
    [TopologicalSpace α] {p : α → B} {f g : ∀ t, V (p t)} {s : Set α} {t₀ : α}
    (hf : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (f t)) s t₀)
    (hg : ContinuousWithinAt (fun t => TotalSpace.mk' F (p t) (g t)) s t₀)
    (hind : LinearIndependent ℝ ![f t₀, g t₀]) :
    ∀ᶠ t in 𝓝[s] t₀, LinearIndependent ℝ ![f t, g t] := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hf hg
  set e := trivializationAt F V (p t₀)
  set r : ∀ t, Fin 2 → F := fun t i => (e ⟨p t, ![f t, g t] i⟩).2 with hr
  have hc : ContinuousWithinAt r s t₀ := continuousWithinAt_pi.2 fun i => by
    fin_cases i
    exacts [hf.2, hg.2]
  have h0 : r t₀ ∈ {x : Fin 2 → F | LinearIndependent ℝ x} :=
    (linearIndependent_trivializationAt_iff (mem_baseSet_trivializationAt F V (p t₀))).2 hind
  have hp : ∀ᶠ t in 𝓝[s] t₀, p t ∈ e.baseSet :=
    hf.1.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (p t₀)))
  filter_upwards [hc.preimage_mem_nhdsWithin
    (isOpen_setOfPred_linearIndependent.mem_nhds h0), hp] with t ht hpt
  exact (linearIndependent_trivializationAt_iff hpt).1 ht

end Bundle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {j₀ : Fin nE} {b : Bool}

/-- Near an end on a wall every combination of the framing and the upward vector is independent of
the velocity. -/
theorem eventually_linearIndependent_up (hp : IsWebParam n c e)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) :
    ∀ᶠ t in 𝓝 (endTime b), ∀ w ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → LinearIndependent ℝ
      ![curveVelocity (e j₀) (Icc 0 1) t, (1 - w) • (e j₀ t).2 + w • upTangent (e j₀ t).proj] := by
  have hF := (hp.2.1 j₀).1
  have hb := endTime_mem_Icc b
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun w hw => ?_
  have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ univ] (endTime b, w),
      LinearIndependent ℝ ![curveVelocity (e j₀) (Icc 0 1) z.1,
        (1 - z.2) • (e j₀ z.1).2 + z.2 • upTangent (e j₀ z.1).proj] := by
    have hfst : ContinuousWithinAt Prod.fst (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (endTime b, w) :=
      continuous_fst.continuousWithinAt
    have hm : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (Icc 0 1) := fun z hz => hz.1
    have hf := (hF.2.1 _ hb).comp (f := Prod.fst) (x := (endTime b, w)) hfst hm
    have hv := (continuousOn_curveVelocity (F := fun z : ℝ × ℝ => e j₀ z.2)
      uniqueDiffOn_Icc_zero_one (hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
      (0, endTime b) ⟨trivial, hb⟩).comp (f := fun z : ℝ × ℝ => ((0 : ℝ), z.1))
      (x := (endTime b, w)) (s := Icc 0 1 ×ˢ univ)
      (continuous_const.prodMk continuous_fst).continuousWithinAt fun z hz => ⟨trivial, hz.1⟩
    refine eventually_linearIndependent_pair (p := fun z : ℝ × ℝ => (e j₀ z.1).proj)
      (f := fun z => curveVelocity (e j₀) (Icc 0 1) z.1) hv
      (continuousWithinAt_fibre_combination hf
        (continuous_upAt.continuousAt.comp_continuousWithinAt
          ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
            (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))).continuousAt.comp_continuousWithinAt hf))
        (continuous_const.sub continuous_snd).continuousWithinAt
        continuous_snd.continuousWithinAt) ?_
    obtain ⟨r, hr, hfr⟩ := hp.2.2.2.2.2.1 (j₀, b) hx
    have h0 : 0 < (1 - w) * r + w := by
      rcases eq_or_lt_of_le hw.1 with h1 | h1
      · rw [← h1]
        simpa using hr
      · have h3 := mul_nonneg (sub_nonneg.2 hw.2) hr.le
        linarith
    have h1 : (1 - w) • (e j₀ (endTime b)).2 + w • upTangent (e j₀ (endTime b)).proj =
        (((1 - w) * r + w) / r) • (e j₀ (endTime b)).2 := by
      have h3 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (e j₀ (endTime b)).2 (0, r) := hfr
      have h4 : (1 - w) • ((0 : EuclideanSpace ℝ (Fin 2)), r) +
          w • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
          (((1 - w) * r + w) / r) • ((0 : EuclideanSpace ℝ (Fin 2)), r) := by
        refine Prod.ext (by simp) ?_
        show (1 - w) * r + w * 1 = ((1 - w) * r + w) / r * r
        rw [div_mul_cancel₀ _ hr.ne', mul_one]
      rw [← h3] at h4
      exact h4
    show LinearIndependent ℝ ![curveVelocity (e j₀) (Icc 0 1) (endTime b),
      (1 - w) • (e j₀ (endTime b)).2 + w • upTangent (e j₀ (endTime b)).proj]
    rw [h1]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [smul_smul] at hxy
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 (hF.2.2 _ hb) _ _ hxy
    exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (div_pos h0 hr).ne'⟩
  rw [eventually_nhdsWithin_iff] at h2
  exact h2.mono fun z hz hz1 => hz ⟨hz1, trivial⟩

/-- A time of depth `0` is the time of the end. -/
theorem eq_endTime_of_depth_eq_zero {t : ℝ} (h : depth b t = 0) : t = endTime b := by
  have h5 := depth_depth b t
  rw [h] at h5
  rw [← h5]
  cases b <;> simp [depth, endTime]

/-- A time near an end, but not the end, is inside the edge. -/
theorem mem_Ioo_of_mem_endTimes {ρ t : ℝ} (hρ : ρ ≤ 1) (ht : t ∈ endTimes b ρ)
    (h : 0 < depth b t) : t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := ht
  change depth b t < ρ at h2
  cases b <;> simp only [depth, cond_true, cond_false] at h h2 <;> constructor <;> linarith

/-- An edge is embedded near an end on a wall. -/
theorem injOn_proj_endTimes (hp : IsWebParam n c e)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) {ρ : ℝ} (hρ : ρ ≤ 1) :
    InjOn (fun t => (e j₀ t).proj) (endTimes b ρ) := fun t ht t' ht' heq => by
  rcases hp.2.2.2.2.1 j₀ j₀ t ht.1 t' ht'.1 heq with ⟨-, h1⟩ | ⟨h1, -, h2⟩
  · exact h1
  · have h3 : t = endTime b := by
      refine eq_endTime_of_depth_eq_zero (le_antisymm (not_lt.1 fun h3 => ?_) (depth_mem ht.1).1)
      have h4 := mem_Ioo_of_mem_endTimes hρ ht h3
      rcases h1 with rfl | rfl
      exacts [h4.1.ne rfl, h4.2.ne rfl]
    rw [h3] at h2
    exact absurd hx (Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) h2)

variable [T2Space S]

/-- Near an end on a wall a web consists of one short piece. -/
theorem exists_nhds_end (hp : IsWebParam n c e)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) {η : ℝ} (hη : 0 < η) :
    ∃ N, IsOpen N ∧ (endFrame e (j₀, b)).proj ∈ N ∧ (∀ i t, (c i t).proj ∉ N) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N → j = j₀ ∧ depth b t < η := by
  obtain ⟨N, hN, hxN, hcirc, honly⟩ := hp.exists_nhds_ends (j₀, b) hη
  refine ⟨N, hN, hxN, hcirc, fun j t ht htN => ?_⟩
  obtain ⟨y, rfl, hy, hty⟩ := honly j t ht htN
  rw [eq_of_proj_eq hp hx hy] at hty ⊢
  exact ⟨rfl, (depth_eq_abs ht).trans_lt hty⟩

/-- **Upward framing near an end on a wall.** -/
theorem exists_isotopic_upward {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n}
    (hW : IsDrawing W c e s) (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) {O : Set (S × ℝ)} (hO : IsOpen O)
    (hxO : (endFrame e (j₀, b)).proj ∈ O) :
    ∃ (ρ : ℝ) (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n),
      0 < ρ ∧ ρ < η ∧ IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (g t).proj = (e j₀ t).proj) ∧
        (∀ t ∈ endTimes b ρ, g t = upAt (e j₀ t).proj) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, η ≤ depth b t → g t = e j₀ t) ∧ W'.vertices = W.vertices ∧
        W'.frames \ pairsOver O = W.frames \ pairsOver O := by
  have hp := hW.1
  have hF := (hp.2.1 j₀).1
  have hb := endTime_mem_Icc b
  obtain ⟨N, hN, hxN, hcirc, honly⟩ := exists_nhds_end hp hx hη
  -- the times near the end
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, depth b t < δ → (e j₀ t).proj ∈ N ∩ O ∧
      ∀ w ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity (e j₀) (Icc 0 1) t,
        (1 - w) • (e j₀ t).2 + w • upTangent (e j₀ t).proj] := by
    have h1 := hF.1.continuousOn _ hb ((hN.inter hO).mem_nhds ⟨hxN, hxO⟩)
    rw [mem_map, mem_nhdsWithin_iff_eventually] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.and (eventually_linearIndependent_up hp hx))
    refine ⟨δ, hδ, fun t ht htδ => ?_⟩
    obtain ⟨h3, h4⟩ := h2 (by rwa [Real.dist_eq, ← depth_eq_abs ht])
    exact ⟨h3 ht, fun w hw => h4 w hw ht⟩
  set R := min δ η / 2 with hR
  have hR0 : 0 < R := half_pos (lt_min hδ hη)
  have hRδ : R < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hRη : R < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  set G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u t =>
    ⟨(e j₀ t).proj, (1 - endWeight R u (depth b t)) • (e j₀ t).2 +
      endWeight R u (depth b t) • upTangent (e j₀ t).proj⟩ with hG
  have hG0 : ∀ u t, endWeight R u (depth b t) = 0 → G u t = e j₀ t := fun u t h => by
    simp only [hG, h, sub_zero, one_smul, zero_smul, add_zero]
  have hωc : Continuous fun z : ℝ × ℝ => endWeight R z.1 (depth b z.2) := by
    have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => endWeight R z.1 (depth b z.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul ((contDiff_depth b).comp contDiff_snd))))
    exact h3.continuous
  have hfam : IsWallFamily c e j₀ b η R (N ∩ O) G := by
    refine ⟨hη1, hR0, hRη, fun i t h => hcirc i t h.1, fun j t ht h => honly j t ht h.1,
      hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2.1, fun z hz => ?_,
      fun u t ht => ?_, fun t ht => hG0 0 t (endWeight_zero _ _), fun u t ht h1 =>
        hG0 u t (endWeight_of_le hR0 u h1), fun u t ht h1 => (hδt t ht.1 (h1.trans_lt hRδ)).1,
      fun u => injOn_proj_endTimes hp hx hη1.le, fun u t ht h1 =>
        (hp.2.1 j₀).2 t (mem_Ioo_of_mem_endTimes hη1.le ht h1), fun u => hx, fun u => ?_,
      fun u y hy hyb hc hh => hy (hp.2.2.2.2.2.2.1 y (j₀, b) hyb hx hc hh)⟩
    · have hf := (hF.2.1 z.2 hz.2.1).comp (f := Prod.snd) (x := z) (s := univ ×ˢ endTimes b η)
        continuous_snd.continuousWithinAt fun z hz => hz.2.1
      exact continuousWithinAt_fibre_combination hf
        (continuous_upAt.continuousAt.comp_continuousWithinAt
          ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
            (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))).continuousAt.comp_continuousWithinAt hf))
        (continuous_const.sub hωc).continuousWithinAt hωc.continuousWithinAt
    · have h1 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (G u) (endTimes b η) t)
          (curveVelocity (e j₀) (Icc 0 1) t) :=
        (curveVelocity_endTimes (G u) ht).trans (curveVelocity_congr ht.1 fun r _ => rfl)
      have h2 : LinearIndependent ℝ ![(curveVelocity (e j₀) (Icc 0 1) t :
          EuclideanSpace ℝ (Fin 2) × ℝ), (G u t).2] := by
        rcases lt_or_ge (depth b t) δ with h3 | h3
        · exact (hδt t ht.1 h3).2 _ (endWeight_mem R u _)
        · rw [hG0 u t (endWeight_of_le hR0 u (hRδ.le.trans h3))]
          exact hF.2.2 t ht.1
      rw [← h1] at h2
      exact h2
    · obtain ⟨r, hr, hfr⟩ := hp.2.2.2.2.2.1 (j₀, b) hx
      have h3 : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (e j₀ (endTime b)).2 (0, r) := hfr
      obtain ⟨h4, h5⟩ := endWeight_mem R u (depth b (endTime b))
      refine ⟨(1 - endWeight R u (depth b (endTime b))) * r + endWeight R u (depth b (endTime b)),
        ?_, ?_⟩
      · rcases eq_or_lt_of_le h4 with h1 | h1
        · rw [← h1]
          simpa using hr
        · have h3 := mul_nonneg (sub_nonneg.2 h5) hr.le
          linarith
      · show (1 - endWeight R u (depth b (endTime b))) •
            (show EuclideanSpace ℝ (Fin 2) × ℝ from (e j₀ (endTime b)).2) +
          endWeight R u (depth b (endTime b)) • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = _
        rw [show (show EuclideanSpace ℝ (Fin 2) × ℝ from (e j₀ (endTime b)).2) = (0, r) from h3]
        refine Prod.ext (by simp) ?_
        simp
  obtain ⟨g, W', hW', hiso, hg, hg', hv, hfr⟩ := hfam.exists_isotopic hW hx
  have hgp : ∀ t ∈ Icc (0 : ℝ) 1, (g t).proj = (e j₀ t).proj := fun t ht => by
    rcases lt_or_ge (depth b t) η with h1 | h1
    · rw [hg ⟨ht, h1⟩]
    · rw [hg' t ht (hRη.le.trans h1)]
  refine ⟨R / 2, g, W', half_pos hR0, (half_lt_self hR0).trans hRη, hW', hiso, hgp, fun t ht => ?_,
    fun t ht h1 => hg' t ht (hRη.le.trans h1), hv, ?_⟩
  · have h1 : depth b t < R / 2 := ht.2
    rw [hg ⟨ht.1, h1.trans ((half_lt_self hR0).trans hRη)⟩]
    simp only [hG, endWeight_one hR0 h1.le, sub_self, zero_smul, one_smul, zero_add]
    rfl
  · ext x
    refine and_congr_left fun hxO' => ?_
    have h1 : x ∉ pairsOver (N ∩ O) := fun h => hxO' h.2
    exact ⟨fun h => (hfr.subset ⟨h, h1⟩).1, fun h => (hfr.superset ⟨h, h1⟩).1⟩

end FurtherTheorems.SLnInjective
