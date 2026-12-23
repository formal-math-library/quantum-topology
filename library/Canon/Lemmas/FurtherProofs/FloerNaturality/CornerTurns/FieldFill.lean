/-
A field without zeros off some discs of a surface, continued into them with chosen zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceField

/-!
# Continuing a field into discs

A field without zeros off disjoint discs of a surface turns some number of times round each of
them, in the chart of the disc.  It continues into the discs with one zero or pole in each, at any
chosen point, of that index.

## Main results

* `FurtherProofs.FloerNaturality.exists_winds_rim`: the turns round the discs.
* `FurtherProofs.FloerNaturality.exists_field_fill`: the continued field.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric PoleDegree FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.SpinPairing

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A field turns round each disc** some number of times. -/
theorem exists_winds_rim {κ : Type*} {c : κ → S} {ρ : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρt : ∀ k, closedBall (chartAt ℂ (c k) (c k)) (ρ k) ⊆ (chartAt ℂ (c k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k))
        ((chartAt ℂ (c l)).symm '' closedBall (chartAt ℂ (c l) (c l)) (ρ l))) {Y₀ : S → ℂ}
    (hY₀c : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (TransverseField.component Y₀ φ)
      (φ.source ∩ (⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k))ᶜ))
    (hY₀ : ∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k), Y₀ p ≠ 0) :
    ∃ m : κ → ℤ, ∀ k, Winds (fun θ => TransverseField.component Y₀ (chartAt ℂ (c k))
      ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + ρ k * rim θ))) (m k) := by
  refine ⟨_, fun k => Classical.choose_spec (p := Winds _) ?_⟩
  set φ := chartAt ℂ (c k)
  have hηb : ∀ θ, φ (c k) + ρ k * rim θ ∈ closedBall (φ (c k)) (ρ k) := fun θ => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_rim (hρ k).le]
  have hηs : ∀ θ, φ.symm (φ (c k) + ρ k * rim θ) ∈ φ.source := fun θ => φ.map_target (hρt k (hηb θ))
  have hηO : ∀ θ, φ.symm (φ (c k) + ρ k * rim θ) ∉
      ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k) := fun θ h => by
    obtain ⟨l, u, hu, hup⟩ := mem_iUnion.1 h
    rcases eq_or_ne l k with rfl | hlk
    · have := φ.symm.injOn (hρt l (ball_subset_closedBall hu)) (hρt l (hηb θ)) hup
      rw [this, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_rim (hρ l).le] at hu
      exact lt_irrefl _ hu
    · exact disjoint_left.1 (hd hlk) ⟨u, ball_subset_closedBall hu, hup⟩ ⟨_, hηb θ, rfl⟩
  exact exists_winds ((hY₀c φ (IsManifold.chart_mem_maximalAtlas (c k))).comp_continuous
    (φ.continuousOn_symm.comp_continuous (continuous_const.add (continuous_const.mul
      continuous_rim)) fun θ => hρt k (hηb θ)) fun θ => ⟨hηs θ, hηO θ⟩)
    (fun θ => mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas (c k)) (mem_chart_source ℂ _) (hηs θ)) (hY₀ _ (hηO θ)))
    fun θ => by simp only [periodic_rim θ]

/-- **A field continues into discs** with one zero at any chosen point of each. -/
theorem exists_field_fill {κ : Type*} [Finite κ] {c q : κ → S} {ρ : κ → ℝ}
    (hρt : ∀ k, closedBall (chartAt ℂ (c k) (c k)) (ρ k) ⊆ (chartAt ℂ (c k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k))
        ((chartAt ℂ (c l)).symm '' closedBall (chartAt ℂ (c l) (c l)) (ρ l)))
    (hq : ∀ k, q k ∈ (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k)) {Y₀ : S → ℂ}
    (hY₀c : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (TransverseField.component Y₀ φ)
      (φ.source ∩ (⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k))ᶜ))
    (hY₀ : ∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k), Y₀ p ≠ 0)
    {m : κ → ℤ}
    (hm : ∀ k, Winds (fun θ => TransverseField.component Y₀ (chartAt ℂ (c k))
      ((chartAt ℂ (c k)).symm (chartAt ℂ (c k) (c k) + ρ k * rim θ))) (m k)) :
    ∃ Y : S → ℂ,
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (TransverseField.component Y φ) (φ.source \ range q)) ∧
      (∀ p ∉ range q, Y p ≠ 0) ∧
      (∀ p ∉ ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (ρ k), Y p = Y₀ p) ∧
      ∀ k, ∀ᶠ t : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ (q k))
        ((chartAt ℂ (q k)).symm (chartAt ℂ (q k) (q k) + t * rim θ))) (m k) := by
  classical
  set φ : κ → OpenPartialHomeomorph S ℂ := fun k => chartAt ℂ (c k)
  set B : κ → Set S := fun k => (φ k).symm '' ball (φ k (c k)) (ρ k)
  set D : κ → Set S := fun k => (φ k).symm '' closedBall (φ k (c k)) (ρ k)
  set O : Set S := (⋃ k, B k)ᶜ
  have hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun k =>
    IsManifold.chart_mem_maximalAtlas (c k)
  have hBD : ∀ k, B k ⊆ D k := fun k => image_mono ball_subset_closedBall
  have hDs : ∀ k, ∀ p ∈ D k, p ∈ (φ k).source := fun k p ⟨u, hu, hup⟩ =>
    hup ▸ (φ k).map_target (hρt k hu)
  have hDu : ∀ k, ∀ p ∈ D k, ‖φ k p - φ k (c k)‖ ≤ ρ k := fun k p ⟨u, hu, hup⟩ => by
    rw [← hup, (φ k).right_inv (hρt k hu)]
    simpa [dist_eq_norm] using hu
  have hBo : ∀ k, IsOpen (B k) := fun k => (φ k).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans (hρt k))
  have hO : ∀ p, p ∈ O ↔ ∀ k, p ∉ B k := fun p => by simp [O]
  have hDO : ∀ k, ∀ p ∈ D k, ρ k ≤ ‖φ k p - φ k (c k)‖ → p ∈ O := fun k p hp hle => by
    refine (hO p).2 fun l hl => ?_
    rcases eq_or_ne l k with rfl | hlk
    · obtain ⟨u, hu, hup⟩ := hl
      rw [← hup, (φ l).right_inv (hρt l (ball_subset_closedBall hu)), ← dist_eq_norm] at hle
      exact absurd (mem_ball.1 hu) (not_lt.2 hle)
    · exact disjoint_left.1 (hd hlk) (hBD l hl) hp
  have hqB : ∀ k, q k ∈ B k := hq
  have hqn : ∀ k, ‖φ k (q k) - φ k (c k)‖ < ρ k := fun k => by
    obtain ⟨u, hu, hup⟩ := hqB k
    rw [← hup, (φ k).right_inv (hρt k (ball_subset_closedBall hu))]
    simpa [dist_eq_norm] using hu
  choose E hEc hE0 hEw using fun k => exists_factor_fill (hqn k)
    (w := fun u => TransverseField.component Y₀ (φ k) ((φ k).symm u)) (hm k)
  -- the field
  set g : κ → S → ℂ := fun k p => (φ k p - φ k (q k)) ^ m k * E k (φ k p)
  set e : κ → S → ℂ := fun k p => deriv (φ k ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
  have he : ∀ k p, p ∈ (φ k).source → e k p ≠ 0 := fun k p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) (hφ k) (mem_chart_source ℂ p) hp
  set Y : S → ℂ := fun p =>
    if h : ∃ k, p ∈ B k then g h.choose p / e h.choose p else Y₀ p with hYdef
  have hYB : ∀ k, ∀ p ∈ B k, Y p = g k p / e k p := fun k p hp => by
    have hh : ∃ l, p ∈ B l := ⟨k, hp⟩
    have hl : hh.choose = k := by_contra fun hne =>
      disjoint_left.1 (hd hne) (hBD _ hh.choose_spec) (hBD k hp)
    simp only [hYdef, dif_pos hh, hl]
  have hYO : ∀ p ∈ O, Y p = Y₀ p := fun p hp => dif_neg fun ⟨k, hk⟩ => (hO p).1 hp k hk
  have hYD : ∀ k, ∀ p ∈ D k, TransverseField.component Y (φ k) p = g k p := fun k p hp => by
    by_cases hb : p ∈ B k
    · rw [TransverseField.component, hYB k p hb]
      exact mul_div_cancel₀ _ (he k p (hDs k p hp))
    · have hle : ρ k ≤ ‖φ k p - φ k (c k)‖ := not_lt.1 fun hlt =>
        hb ⟨φ k p, by simpa [dist_eq_norm] using hlt, (φ k).left_inv (hDs k p hp)⟩
      have hEp := hEw k (φ k p) (le_antisymm (hDu k p hp) hle)
      rw [(φ k).left_inv (hDs k p hp)] at hEp
      rw [TransverseField.component, hYO p (hDO k p hp hle)]
      exact hEp.symm
  have hgc : ∀ k, ContinuousOn (g k) ((φ k).source \ {q k}) := fun k => by
    have hc : ContinuousOn (φ k) ((φ k).source \ {q k}) := (φ k).continuousOn.mono sdiff_subset
    exact ((hc.sub continuousOn_const).zpow₀ _ fun p hp => Or.inl (sub_ne_zero.2 fun h =>
      hp.2 ((φ k).injOn hp.1 (hDs k _ (hBD k (hqB k))) h))).mul ((hEc k).comp_continuousOn hc)
  refine ⟨Y, fun ψ hψ => ?_, fun p hp => ?_, hYO, fun k =>
    eventually_winds_component (hφ k) (hDs k _ (hBD k (hqB k)))
      ((hBo k).mem_nhds (hqB k)) (hEc k) (hE0 k) fun p hp => hYD k p (hBD k hp)⟩
  · -- continuity on each of the closed pieces
    let F : Option κ → Set S := fun o => o.elim O D
    have hFc : ∀ o, IsClosed (F o) := by
      rintro (_ | k)
      · exact (isOpen_iUnion hBo).isClosed_compl
      · exact ((isCompact_closedBall _ _).image_of_continuousOn
          ((φ k).continuousOn_symm.mono (hρt k))).isClosed
    have hX : ψ.source \ range q ⊆ ⋃ o, (ψ.source \ range q) ∩ F o := fun p hp => by
      by_cases h : p ∈ O
      · exact mem_iUnion.2 ⟨none, hp, h⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
        exact mem_iUnion.2 ⟨some k, hp, hBD k hk⟩
    have hon : ∀ o, ContinuousOn (TransverseField.component Y ψ) ((ψ.source \ range q) ∩ F o) := by
      rintro (_ | k)
      · refine ((hY₀c ψ hψ).mono fun p hp => ⟨hp.1.1, hp.2⟩).congr fun p hp => ?_
        simp only [TransverseField.component, hYO p hp.2]
      · have hsub : ∀ p ∈ (ψ.source \ range q) ∩ D k, p ∈ (φ k).source \ {q k} := fun p hp =>
          ⟨hDs k p hp.2, fun h => hp.1.2 ⟨k, (mem_singleton_iff.1 h).symm⟩⟩
        refine (((ChartChange.continuousOn_deriv (hφ k) hψ).mono fun p hp =>
          ⟨(hsub p hp).1, hp.1.1⟩).mul ((hgc k).mono hsub)).congr fun p hp => ?_
        rw [TransverseField.component_change (hφ k) hψ Y (hsub p hp).1 hp.1.1, hYD k p hp.2]
        rfl
    intro p hp
    refine ContinuousWithinAt.mono ?_ hX
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro o
    by_cases h : p ∈ F o
    · exact hon o p ⟨hp, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        h ((hFc o).closure_subset (closure_mono inter_subset_right hc))
  · by_cases h : p ∈ O
    · rw [hYO p h]
      exact hY₀ p h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
      have hps := hDs k p (hBD k hk)
      rw [hYB k p hk]
      exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 fun h' =>
        hp ⟨k, ((φ k).injOn hps (hDs k _ (hBD k (hqB k))) h').symm⟩)) (hE0 k _)) (he k p hps)

end FurtherProofs.FloerNaturality
