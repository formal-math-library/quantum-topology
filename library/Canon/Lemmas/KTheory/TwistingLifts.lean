/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.ShrinkingLemma

/-!
# Strongly continuous lifts between frames of a twisting

Two continuous families of frames over the same points differ, near each parameter, by a strongly
continuous family of unitary operators, and such a family moves frames continuously.  So a
twisting of a compact metrisable space has a finite atlas of local sections whose transitions are
strongly continuous families on the whole of the overlaps.

## Main results

* `KTheory.CompactOperatorBundle.continuousOn_act_of_strong`: moving frames by a strong family.
* `KTheory.CompactOperatorBundle.exists_act_lift_near`: local lifts.
* `KTheory.CompactOperatorBundle.exists_atlas`: finite atlases with lifted transitions.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y]
  (τ : CompactOperatorBundle G X H P)

/-- Phases do not move frames. -/
theorem act_phase_mul (p : P) (θ : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
    τ.act p (phase θ * u) = τ.act p u :=
  (τ.act_eq_act_iff p _ _).2 ⟨_, coe_phase_mul θ u⟩

/-- Two operators that move a frame alike differ by a phase. -/
theorem exists_phase_of_act_eq {p : P} {u w : unitary (H →L[ℂ] H)}
    (h : τ.act p u = τ.act p w) : ∃ θ, u = phase θ * w := by
  obtain ⟨z, hz⟩ := (τ.act_eq_act_iff p u w).1 h
  exact exists_phase_mul_eq hz

/-- **A strongly continuous family moves a continuous family of frames continuously.** -/
theorem continuousOn_act_of_strong {f : Y → P} {u : Y → unitary (H →L[ℂ] H)} {s : Set Y}
    (hu : IsStrongOn u s) (hf : ContinuousOn f s) :
    ContinuousOn (fun y => τ.act (f y) (u y)) s := by
  intro y₀ hy₀
  obtain ⟨V, hV, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj (f y₀))
  obtain ⟨O, hO, hyO, hOs⟩ : ∃ O, IsOpen O ∧ y₀ ∈ O ∧ O ∩ s ⊆ (τ.proj ∘ f) ⁻¹' V :=
    mem_nhdsWithin.1 ((τ.continuous_proj.comp_continuousOn hf y₀ hy₀).preimage_mem_nhdsWithin
      (hV.mem_nhds hx))
  refine (continuousWithinAt_inter (hO.mem_nhds hyO)).1 ?_
  have hm : ∀ y : ↥(s ∩ O), τ.proj (f y.1) ∈ V := fun y => hOs ⟨y.2.2, y.2.1⟩
  have hma : ∀ y : ↥(s ∩ O), τ.act (f y.1) (u y.1) ∈ τ.proj ⁻¹' V := fun y => by
    rw [mem_preimage, τ.proj_act]
    exact hm y
  have hF : Continuous fun y : ↥(s ∩ O) => φ ⟨f y.1, hm y⟩ :=
    φ.continuous.comp (((hf.mono inter_subset_left).comp_continuous continuous_subtype_val
      fun y => y.2).subtype_mk _)
  have hA : Continuous fun y : ↥(s ∩ O) => (φ ⟨f y.1, hm y⟩).2.act (u y.1) :=
    continuousOn_univ.1 (Frame.continuousOn_act_of_strong
      ((hu.mono inter_subset_left).comp continuous_subtype_val.continuousOn fun y _ => y.2)
      (continuous_snd.comp hF).continuousOn)
  have hc : ContinuousOn (fun y => τ.act (f y) (u y)) (s ∩ O) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (φ.symm.continuous.comp
      ((continuous_fst.comp hF).prodMk hA))).congr fun y => ?_
    change (φ.symm ((φ ⟨f y.1, hm y⟩).1, (φ ⟨f y.1, hm y⟩).2.act (u y.1))).1 = _
    rw [show ((φ ⟨f y.1, hm y⟩).1, (φ ⟨f y.1, hm y⟩).2.act (u y.1)) = φ ⟨_, hma y⟩ from
      Prod.ext (Subtype.ext (by rw [hφ₁, hφ₁, τ.proj_act])) (hφ₂ _ _ (hma y)).symm,
      φ.symm_apply_apply]
    rfl
  exact hc y₀ ⟨hy₀, hyO⟩

/-- **Two families of frames over the same points differ locally by a strongly continuous
family.** -/
theorem exists_act_lift_near {f g : Y → P} {s : Set Y} (hs : IsOpen s) (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (h : ∀ y ∈ s, τ.proj (f y) = τ.proj (g y)) {y₀ : Y} (hy₀ : y₀ ∈ s) :
    ∃ O : Set Y, IsOpen O ∧ y₀ ∈ O ∧ O ⊆ s ∧ ∃ u : Y → unitary (H →L[ℂ] H), IsStrongOn u O ∧
      ∀ y ∈ O, τ.act (g y) (u y) = f y := by
  classical
  obtain ⟨V, hV, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj (f y₀))
  let s' := s ∩ (τ.proj ∘ f) ⁻¹' V
  have hs' : IsOpen s' := (τ.continuous_proj.comp_continuousOn hf).isOpen_inter_preimage hs hV
  have hcoord : ∀ k : Y → P, ContinuousOn k s → (∀ y ∈ s, τ.proj (k y) = τ.proj (f y)) →
      ∃ a : Y → Frame H, ContinuousOn a s' ∧
        ∀ y (hy : τ.proj (k y) ∈ V), y ∈ s' → a y = (φ ⟨k y, hy⟩).2 := by
    intro k hk hkp
    refine ⟨fun y => if hy : τ.proj (k y) ∈ V then (φ ⟨k y, hy⟩).2 else Frame.one, ?_,
      fun y hy _ => dif_pos hy⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ y : s', τ.proj (k y.1) ∈ V := fun y => by rw [hkp _ y.2.1]; exact y.2.2
    refine ((continuous_snd.comp φ.continuous).comp (((hk.mono inter_subset_left).comp_continuous
      continuous_subtype_val fun y => y.2).subtype_mk hm)).congr fun y => ?_
    simp only [Set.domRestrict_apply, dif_pos (hm y)]
    rfl
  obtain ⟨a, hac, ha⟩ := hcoord f hf fun _ _ => rfl
  obtain ⟨b, hbc, hb⟩ := hcoord g hg fun y hy => (h y hy).symm
  obtain ⟨O₁, hO₁, hy₁, hO₁s, wa, hwa, hwa'⟩ := Frame.exists_lift_near hs' hac (x₀ := y₀) ⟨hy₀, hx⟩
  obtain ⟨O₂, hO₂, hy₂, -, wb, hwb, hwb'⟩ := Frame.exists_lift_near hs' hbc (x₀ := y₀) ⟨hy₀, hx⟩
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hy₁, hy₂⟩, fun y hy => (hO₁s hy.1).1,
    fun y => star (wb y) * wa y,
    (hwb.mono inter_subset_right).star.mul (hwa.mono inter_subset_left), fun y hy => ?_⟩
  have hyV : τ.proj (f y) ∈ V := (hO₁s hy.1).2
  have hgV : τ.proj (g y) ∈ V := by rwa [← h y (hO₁s hy.1).1]
  have hm : τ.act (g y) (star (wb y) * wa y) ∈ τ.proj ⁻¹' V := by
    rwa [mem_preimage, τ.proj_act]
  refine congrArg Subtype.val (φ.injective (a₁ := ⟨_, hm⟩) (a₂ := ⟨f y, hyV⟩) (Prod.ext
    (Subtype.ext (by rw [hφ₁, hφ₁, τ.proj_act, h y (hO₁s hy.1).1])) ?_))
  rw [hφ₂ ⟨g y, hgV⟩ _ hm, ← hb y hgV (hO₁s hy.1), ← ha y hyV (hO₁s hy.1), ← hwb' y hy.2,
    ← hwa' y hy.1, Frame.act_mul, ← mul_assoc, Unitary.mul_star_self, one_mul]

/-- **A finite atlas with lifted transitions.** -/
theorem exists_atlas [CompactSpace X] [T2Space X] [TopologicalSpace.MetrizableSpace X] :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set X) (σ : ι → X → P)
      (u : ι → ι → X → unitary (H →L[ℂ] H)), (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i, ContinuousOn (σ i) (U i)) ∧ (∀ i, ∀ x ∈ U i, τ.proj (σ i x) = x) ∧
      (∀ i j, IsStrongOn (u i j) (U i ∩ U j)) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, τ.act (σ i x) (u i j x) = σ j x := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric X
  choose V hV hxV σ hσ hσp using τ.exists_section
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨F, hFc, hFcl, hFV⟩ := exists_subset_iUnion_closed_subset isClosed_univ
    (u := fun a : t => V a.1) (fun a => hV a.1) (fun x _ => toFinite _) (fun x hx => by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩)
  have hlift : ∀ (x : X) (ab : t × t), ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      (x ∈ V ab.1.1 ∩ V ab.2.1 → O ⊆ V ab.1.1 ∩ V ab.2.1 ∧
        ∃ u : X → unitary (H →L[ℂ] H), IsStrongOn u O ∧
          ∀ y ∈ O, τ.act (σ ab.1.1 y) (u y) = σ ab.2.1 y) := by
    intro x ab
    by_cases hx : x ∈ V ab.1.1 ∩ V ab.2.1
    · obtain ⟨O, hO, hxO, hOs, u, hu, hu'⟩ := τ.exists_act_lift_near ((hV _).inter (hV _))
        ((hσ ab.2.1).mono inter_subset_right) ((hσ ab.1.1).mono inter_subset_left)
        (fun y hy => by rw [hσp _ y hy.2, hσp _ y hy.1]) hx
      exact ⟨O, hO, hxO, fun _ => ⟨hOs, u, hu, hu'⟩⟩
    · exact ⟨univ, isOpen_univ, trivial, fun h => absurd h hx⟩
  choose O hO hxO hOu using hlift
  let N : X → Set X := fun x => (⋂ ab, O x ab) ∩ ⋂ a : t, if x ∈ F a then univ else (F a)ᶜ
  have hN : ∀ x, IsOpen (N x) := fun x => (isOpen_iInter_of_finite fun ab => hO x ab).inter
    (isOpen_iInter_of_finite fun a => by
      split_ifs
      exacts [isOpen_univ, (hFcl a).isOpen_compl])
  have hxN : ∀ x, x ∈ N x := fun x => ⟨mem_iInter.2 (hxO x), mem_iInter.2 fun a => by
    split_ifs with h
    exacts [trivial, h]⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hN
    fun x _ => mem_iUnion.2 ⟨x, hxN x⟩
  choose a ha using fun x => mem_iUnion.1 (hFc (mem_univ x))
  obtain ⟨p, hp⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (δ / 4) ∩ V (a x).1)
    (fun x => Metric.isOpen_ball.inter (hV _))
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by positivity), hFV _ (ha x)⟩
  let e := (Fintype.equivFin p).symm
  have hu : ∀ i j : Fin (Fintype.card p), ∃ u : X → unitary (H →L[ℂ] H),
      IsStrongOn u ((Metric.ball (e i).1 (δ / 4) ∩ V (a (e i).1).1) ∩
        (Metric.ball (e j).1 (δ / 4) ∩ V (a (e j).1).1)) ∧
      ∀ y ∈ (Metric.ball (e i).1 (δ / 4) ∩ V (a (e i).1).1) ∩
        (Metric.ball (e j).1 (δ / 4) ∩ V (a (e j).1).1),
        τ.act (σ (a (e i).1).1 y) (u y) = σ (a (e j).1).1 y := by
    intro i j
    rcases eq_empty_or_nonempty ((Metric.ball (e i).1 (δ / 4) ∩ V (a (e i).1).1) ∩
      (Metric.ball (e j).1 (δ / 4) ∩ V (a (e j).1).1)) with h | ⟨w, hw⟩
    · rw [h]
      exact ⟨fun _ => 1, isStrongOn_const 1 _, fun y hy => absurd hy (notMem_empty y)⟩
    obtain ⟨x₀, hx₀⟩ := hball w trivial
    have hmem : ∀ k, w ∈ Metric.ball (e k).1 (δ / 4) → ∀ y ∈ Metric.ball (e k).1 (δ / 4),
        y ∈ N x₀ := fun k hwk y hy => hx₀ (by
      rw [Metric.mem_ball] at hwk hy ⊢
      linarith [dist_triangle_right y w (e k).1])
    have hF : ∀ k, w ∈ Metric.ball (e k).1 (δ / 4) → x₀ ∈ V (a (e k).1).1 := fun k hwk => by
      refine hFV _ ?_
      by_contra hx
      have h := mem_iInter.1 (hmem k hwk _ (Metric.mem_ball_self (by positivity))).2 (a (e k).1)
      rw [if_neg hx] at h
      exact h (ha _)
    obtain ⟨-, u, hu, hu'⟩ := hOu x₀ (a (e i).1, a (e j).1) ⟨hF i hw.1.1, hF j hw.2.1⟩
    exact ⟨u, hu.mono fun y hy => mem_iInter.1 (hmem i hw.1.1 y hy.1.1).1 _,
      fun y hy => hu' y (mem_iInter.1 (hmem i hw.1.1 y hy.1.1).1 _)⟩
  choose u hu hu' using hu
  refine ⟨_, inferInstance, fun i => Metric.ball (e i).1 (δ / 4) ∩ V (a (e i).1).1,
    fun i => σ (a (e i).1).1, u, fun i => Metric.isOpen_ball.inter (hV _), fun x => ?_,
    fun i => (hσ _).mono inter_subset_right, fun i x hx => hσp _ x hx.2, hu, hu'⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hp (mem_univ x))
  exact ⟨e.symm ⟨y, hy⟩, by simp only [e.apply_symm_apply]; exact hxy⟩

end KTheory.CompactOperatorBundle
