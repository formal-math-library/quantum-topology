/-
The components of a four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseGap

/-!
# Components of a four-manifold with ends

Each component of the four-manifold has an end.  So the spinor of a monopole with limits is not zero
on any component, and the necks where a family is perturbed leave a part of each component free.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_snd_ne_zero`: the spinor.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_isCompact_disjoint`: the free part.
-/

open scoped Manifold ContDiff
open Set Manifold Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- An end is connected. -/
private theorem Ends.isPreconnected_target (W : S.Ends N ε) (k : κ) :
    IsPreconnected (W.map k).target := by
  have h1 : (W.map k).source = {t : ℝ | 0 < ε k * t} ×ˢ univ :=
    ext fun p => (W.mem_source_map k p).trans (and_iff_left (mem_univ p.2)).symm
  have h2 : IsPreconnected {t : ℝ | 0 < ε k * t} :=
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) 0).isPreconnected
  rw [← (W.map k).image_source_eq_target]
  exact (h1 ▸ h2.prod isPreconnected_univ).image _ (W.map k).continuousOn

/-- The points of an end. -/
private theorem Ends.exists_map_time (W : S.Ends N ε) (k : κ) (y : (N k).Slice) {t : ℝ}
    (ht : 0 < t) : W.map k (ε k * t, y) ∈ (W.map k).target ∧ W.time (W.map k (ε k * t, y)) = t := by
  have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h2 : (ε k * t, y) ∈ (W.map k).source := (W.mem_source_map k _).2 (h1.symm ▸ ht)
  exact ⟨(W.map k).map_source h2, (W.isEndSystem.apply_map k _ h2).trans h1⟩

variable (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
include hM

/-- Each component contains an end. -/
private theorem Ends.exists_target_subset {U : Set M} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ k, (W.map k).target ⊆ U := by
  obtain ⟨_, hxU, hx⟩ := hM U hU hne
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  exact ⟨k, (W.isPreconnected_target k).subset_isClopen hU ⟨_, (W.map k).map_source hp, hxU⟩⟩

/-- **Perturbations on necks leave a part of each component free.** -/
theorem Family.IsOver.exists_isCompact_disjoint [Finite κ] [LocallyCompactSpace M]
    (h : P.IsOver W) : ∃ K : Set M, IsCompact K ∧ (∀ m, Disjoint K (P.neckTerm m).support) ∧
      ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty := by
  set O : Set M := ⋂ m, (P.neckTerm m).supportᶜ
  have hO : IsOpen O := isOpen_iInter_of_finite fun m => (P.neckTerm m).isClosed_image.isOpen_compl
  have h1 (k : κ) : ∃ x ∈ O, ∀ U : Set M, IsClopen U → (W.map k).target ⊆ U → x ∈ U := by
    obtain ⟨y⟩ : Nonempty (N k).Slice := inferInstance
    obtain ⟨hx, hxt⟩ := W.exists_map_time k y one_half_pos
    set x := W.map k (ε k * (1 / 2), y)
    obtain ⟨m, hm, -⟩ := h.exists_endTerm k
    by_contra! h2
    have h3 : connectedComponent x ⊆
        (P.neckTerm m).support ∪ ⋃ m' ∈ {m' | m' ≠ m}, (P.neckTerm m').support := fun z hz => by
      by_contra hz'
      obtain ⟨U, hU, hkU, hzU⟩ := h2 z (mem_iInter.2 fun m' hm' => hz' <| by
        by_cases h4 : m' = m
        · exact .inl (h4 ▸ hm')
        · exact .inr (mem_biUnion h4 hm'))
      exact hzU (hU.connectedComponent_subset (hkU hx) hz)
    obtain ⟨z, hz⟩ := W.nonempty_support_endTerm k
    obtain ⟨a, -, ha, hb⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponent _ _
      (P.neckTerm m).isClosed_image ((toFinite _).isClosed_biUnion fun m' _ =>
        (P.neckTerm m').isClosed_image) h3
      ⟨z, (W.isPreconnected_target k).subset_connectedComponent hx
        (Ends.mem_of_mem_support_endTerm hz).1, hm ▸ hz⟩
      ⟨x, mem_connectedComponent, (h3 mem_connectedComponent).resolve_left fun h4 => by
        have h5 := (Ends.mem_of_mem_support_endTerm (hm ▸ h4)).2
        rw [hxt] at h5
        norm_num at h5⟩
    obtain ⟨m', hm', hb⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (h.disjoint hm') hb ha
  choose x hxO hx using h1
  choose K hK hxK hKO using fun k => exists_compact_subset hO (hxO k)
  refine ⟨⋃ k, K k, isCompact_iUnion hK, fun m => disjoint_iUnion_left.2 fun k =>
    disjoint_left.2 fun y hy => mem_iInter.1 (hKO k hy) m, fun U hU hne => ?_⟩
  obtain ⟨k, hk⟩ := Ends.exists_target_subset hM hU hne
  exact ⟨x k, hx k U hU hk, interior_mono (subset_iUnion K k) (hxK k)⟩

variable [Finite κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] {z : Λ × (M → PairSpace)} {Φ : Type*} [Zero Φ]
  {c : Λ → (M → PairSpace) → Φ}

/-- **The spinor of a solution with limits** is not zero on any component. -/
theorem Ends.exists_snd_ne_zero (hN : ∀ k, (N k).IsRegular) (hP : P.HasEnds W.toEnd)
    {x : ∀ k, (N k).CriticalClass} (hz : (P.problem c).IsSolution z)
    (hx : z.2 ∈ withLimits W.toEnd x) {U : Set M} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ y ∈ U, (z.2 y).snd ≠ 0 := by
  obtain ⟨w, hwf, ⟨g, -, hg, rfl⟩, y, hy, hyw⟩ :=
    W.exists_isAsymptotic_of_mem_withLimits hN hP hz hx
  choose q hq using fun k => ne_iff.1 (hy k).isMonopole.spinor_ne_zero
  obtain ⟨k, hk⟩ := Ends.exists_target_subset hM hU hne
  obtain ⟨r, η, hη, hr⟩ := hyw.2 k
  obtain ⟨R, hR⟩ := hr.exists_norm_sub_le hη hwf.1 (hy k).isMonopole.smooth
    (half_pos (norm_pos_iff.2 (hq k)))
  have h1 := W.exists_map_time k (q k) (t := max R 0 + 1) (by positivity)
  refine ⟨_, hk h1.1, fun h0 => ?_⟩
  have h2 := hR (ε k * (max R 0 + 1)) (by
    show R < ε k * _
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact (le_max_left R 0).trans_lt (lt_add_one _)) (q k)
  set p := W.map k (ε k * (max R 0 + 1), q k)
  have h3 : ‖(gauge T g z.2 p).snd‖ = ‖(z.2 p).snd‖ :=
    (norm_phase _ _).trans ((congrArg (_ * ·) (hg p)).trans (mul_one _))
  have h4 : ‖((N k).pathEquiv (0, fun _ => y k) (ε k * (max R 0 + 1), q k)).snd‖ =
    ‖(y k).2 (q k)‖ := norm_toSpinor _ _ _
  have h5 : |‖(gauge T g z.2 p).snd‖ - ‖((N k).pathEquiv (0, fun _ => y k)
      (ε k * (max R 0 + 1), q k)).snd‖| ≤ ‖(y k).2 (q k)‖ / 2 :=
    (abs_norm_sub_norm_le _ _).trans ((WithLp.norm_snd_le _ _).trans h2)
  rw [h3, h0, norm_zero, h4, zero_sub, abs_neg, abs_norm] at h5
  exact (half_lt_self (norm_pos_iff.2 (hq k))).not_ge h5

end FurtherProofs.MonopoleKnot.SpincBundle
