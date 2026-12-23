/-
The two sides of an arc on a surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SameSide

/-!
# The sides of an arc

A smooth immersed curve on a surface is the middle line of a small strip.  If an arc is open in a
closed set, a component of the rest that comes to a point of the arc comes to all its points.

## Main results

* `FurtherProofs.ContactClass.exists_stripAlong`: the strip.
* `FurtherProofs.ContactClass.image_subset_closure_of_arc`: the components beside an arc.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- An immersed curve on a surface is the middle line of a small strip. -/
theorem exists_stripAlong {c : ℝ → X} {t : ℝ} (hc : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c s)
    (h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t (1 : ℝ) ≠ 0) :
    ∃ S : ℝ × ℝ → X, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ S (1 / 2, 0) ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), S (1 / 2, u) = c (t + u) := by
  set φ := extChartAt (𝓡 2) (c t) with hφ
  have hct := hc.self_of_nhds
  have hφs : ∀ᶠ y in 𝓝 (c t), y ∈ φ.source ∧
      ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ y := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 2)) (c t)).open_source.mem_nhds
      (mem_chart_source _ (c t))] with y hy
    exact ⟨by rwa [hφ, extChartAt_source], contMDiffAt_extChartAt' hy⟩
  -- the curve in the chart
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => φ (c (t + u))
  have hadd : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hγ : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ u ∧ c (t + u) ∈ φ.source := by
    filter_upwards [hadd.eventually hc, hadd.eventually (hct.continuousAt.eventually hφs)]
      with u h1 h2
    exact ⟨((h2.2.comp (t + u) h1).comp u
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt).contDiffAt, h2.1⟩
  obtain ⟨e, he, he0⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), HasDerivAt γ e 0 ∧ e ≠ 0 := by
    have hφ' : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (c t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      have h1 := (hφs.self_of_nhds.2.mdifferentiableAt (by simp)).hasMFDerivAt
      rwa [hφ, mfderiv_extChartAt_self] at h1
    let l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t
    have h1 : HasFDerivAt (φ ∘ c) l t :=
      (hφ'.comp t (hct.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    refine ⟨l 1, HasDerivAt.comp_const_add (f := φ ∘ c) t 0 ?_, h0⟩
    rw [add_zero]
    exact h1.hasDerivAt
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ {e} := by
    by_contra! hs
    have h1 := finrank_span_singleton (K := ℝ) he0
    rw [(Submodule.eq_top_iff'.2 hs), finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  -- the strip in the chart
  let A : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => γ p.2 + (p.1 - 1 / 2) • v
  have hA0 : A (1 / 2, 0) = φ (c t) := by simp [A, γ]
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (1 / 2, 0)) (𝓝 0) := continuousAt_snd
  have hA : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContDiffAt ℝ ∞ A p := by
    filter_upwards [hsnd.eventually hγ] with p hp
    exact (hp.1.comp p contDiffAt_snd).add (by fun_prop)
  have hAφ : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), A p ∈ φ.target := by
    refine hA.self_of_nhds.continuousAt.eventually ?_
    rw [hA0]
    exact extChartAt_target_mem_nhds (c t)
  refine ⟨fun p => φ.symm (A p), ?_, ?_⟩
  · have hS : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p => φ.symm (A p)) p := by
      filter_upwards [hA, hAφ] with p h1 h2
      exact (contMDiffOn_extChartAt_symm (c t)).contMDiffAt
        ((isOpen_extChartAt_target (c t)).mem_nhds h2) |>.comp p h1.contMDiffAt
    have hd : HasFDerivAt A ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (1 / 2, 0) :=
      (he.hasFDerivAt.comp (f := Prod.snd) ((1 / 2 : ℝ), (0 : ℝ)) hasFDerivAt_snd).add
        ((hasFDerivAt_fst.sub_const (1 / 2)).smul_const v) |>.congr_fderiv (by ext <;> simp)
    have hl : φ ∘ (fun p => φ.symm (A p)) =ᶠ[𝓝 (1 / 2, 0)] A :=
      hAφ.mono fun p hp => φ.right_inv hp
    let B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => φ.symm (A p)) (1 / 2, 0)
    have hB : Injective B := by
      have h1 := (hφs.self_of_nhds.2).mdifferentiableAt (by simp)
      rw [← φ.left_inv hφs.self_of_nhds.1, ← hA0] at h1
      have h2 := mfderiv_comp (1 / 2, 0) h1 (hS.self_of_nhds.mdifferentiableAt (by simp))
      rw [hl.mfderiv_eq, mfderiv_eq_fderiv, hd.fderiv] at h2
      refine Injective.of_comp (f := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ
        (φ.symm (A (1 / 2, 0)))) fun p q hpq => ?_
      have h3 := (congrArg (fun l : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => l p) h2).trans
        (hpq.trans (congrArg (fun l : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => l q) h2).symm)
      have h4 : (p.2 - q.2) • e + (p.1 - q.1) • v = 0 := by
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] at h3
        rw [sub_smul, sub_smul, sub_add_sub_comm, h3, sub_self]
      have h5 : p.1 - q.1 = 0 := by
        by_contra h5
        refine hv (Submodule.mem_span_singleton.2 ⟨-((p.1 - q.1)⁻¹ * (p.2 - q.2)), ?_⟩)
        rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_left h4, smul_neg, neg_neg,
          inv_smul_smul₀ h5]
      rw [h5, zero_smul, add_zero, smul_eq_zero, or_iff_left he0] at h4
      exact Prod.ext (sub_eq_zero.1 h5) (sub_eq_zero.1 h4)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hS ⟨hB,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
          (by simp)).1 hB⟩
  · filter_upwards [hγ] with u hu
    simp [A, γ, φ.left_inv hu.2]

/-- **The components beside an arc.**  Let the closed set `Z` be, near the points of an open arc,
just this arc.  If a component of the open set `O` off `Z` comes to a point of the arc, then it
comes to all its points. -/
theorem image_subset_closure_of_arc {O Z : Set X} (hO : IsOpen O) {c : ℝ → X} {I : Set ℝ}
    (hI : IsPreconnected I) (hIo : IsOpen I)
    (hc : ∀ t ∈ I, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t (1 : ℝ) ≠ 0)
    (hcO : ∀ t ∈ I, c t ∈ O ∩ Z)
    (hloc : ∀ t ∈ I, ∀ V ∈ 𝓝 t, ∀ᶠ z in 𝓝 (c t), z ∈ Z → ∃ s ∈ V, z = c s) {x : X}
    (hx : (closure (connectedComponentIn (O \ Z) x) ∩ c '' I).Nonempty) :
    c '' I ⊆ closure (connectedComponentIn (O \ Z) x) := by
  set U := connectedComponentIn (O \ Z) x
  have key : ∀ t ∈ I, c t ∈ closure U → ∀ᶠ s in 𝓝 t, c s ∈ closure U := by
    intro t ht hct
    obtain ⟨S, ⟨Φ, hΦ, hSΦ⟩, hSc⟩ := exists_stripAlong (by
      filter_upwards [hIo.mem_nhds ht] with s hs using (hc s hs).1) (hc t ht).2
    have hS0 : Φ (1 / 2, 0) = c t := by
      rw [← hSΦ hΦ]
      simpa using hSc.self_of_nhds
    -- a square of the strip
    have hadd : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨r, hr, hrΦ, hrc⟩ : ∃ r > 0, ball ((1 / 2 : ℝ), (0 : ℝ)) r ⊆ Φ.source ∧
        ∀ u ∈ ball (0 : ℝ) r, S (1 / 2, u) = c (t + u) ∧ t + u ∈ I := by
      obtain ⟨r₁, h1, h2⟩ := Metric.mem_nhds_iff.1 (Φ.open_source.mem_nhds hΦ)
      obtain ⟨r₂, h3, h4⟩ := Metric.eventually_nhds_iff_ball.1
        (hSc.and (hadd.eventually (hIo.mem_nhds ht)))
      exact ⟨min r₁ r₂, lt_min h1 h3, (ball_subset_ball (min_le_left _ _)).trans h2,
        fun u hu => h4 u (ball_subset_ball (min_le_right _ _) hu)⟩
    -- a smaller one in which the closed set is its middle line
    obtain ⟨r', hr', hr'r, hr'Z⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ p ∈ ball ((1 / 2 : ℝ), (0 : ℝ)) r',
        Φ p ∈ O ∧ (Φ p ∈ Z → p.1 = 1 / 2) := by
      have h1 : ContinuousAt Φ ((1 / 2 : ℝ), (0 : ℝ)) :=
        (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hΦ)).continuousAt
      have h2 : ∀ᶠ z in 𝓝 (c t), z ∈ O ∧ (z ∈ Z → ∃ s ∈ ball t r, z = c s) :=
        (hO.eventually_mem (hcO t ht).1).and (hloc t ht _ (ball_mem_nhds t hr))
      rw [← hS0] at h2
      obtain ⟨r₁, h2, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually h2)
      refine ⟨min r r₁, lt_min hr h2, min_le_left _ _, fun p hp => ?_⟩
      obtain ⟨h4, h5⟩ := h3 p (ball_subset_ball (min_le_right _ _) hp)
      refine ⟨h4, fun hpZ => ?_⟩
      obtain ⟨s, hs, he⟩ := h5 hpZ
      have h6 : s - t ∈ ball (0 : ℝ) r := by
        rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
      have h7 : ((1 / 2 : ℝ), s - t) ∈ ball ((1 / 2 : ℝ), (0 : ℝ)) r := by
        rw [← ball_prod_same]
        exact ⟨mem_ball_self hr, h6⟩
      rw [← add_sub_cancel t s, ← (hrc _ h6).1, hSΦ (hrΦ h7)] at he
      exact congrArg Prod.fst (Φ.injOn (hrΦ (ball_subset_ball (min_le_left _ _) hp)) (hrΦ h7) he)
    have hsub : ball ((1 / 2 : ℝ), (0 : ℝ)) r' ⊆ Φ.source := (ball_subset_ball hr'r).trans hrΦ
    have hmid : ∀ u ∈ ball (0 : ℝ) r', Φ (1 / 2, u) = c (t + u) ∧ t + u ∈ I := fun u hu => by
      have h1 := hrc u (ball_subset_ball hr'r hu)
      rwa [hSΦ (hsub (by rw [← ball_prod_same]; exact ⟨mem_ball_self hr', hu⟩))] at h1
    -- one half of it belongs to the component
    obtain ⟨p, hp, hpU⟩ : ∃ p ∈ ball ((1 / 2 : ℝ), (0 : ℝ)) r', Φ p ∈ U := by
      have h1 : Φ '' ball ((1 / 2 : ℝ), (0 : ℝ)) r' ∈ 𝓝 (c t) := by
        rw [← hS0]
        exact Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ (ball_mem_nhds _ hr')
      obtain ⟨_, ⟨p, hp, rfl⟩, hpU⟩ := mem_closure_iff_nhds.1 hct _ h1
      exact ⟨p, hp, hpU⟩
    have hp1 : p.1 ≠ 1 / 2 := fun h1 => by
      rw [← ball_prod_same] at hp
      have h2 := hmid p.2 hp.2
      refine (connectedComponentIn_subset (O \ Z) x hpU).2 ?_
      rw [← Prod.mk.eta (p := p), h1, h2.1]
      exact (hcO _ h2.2).2
    obtain ⟨J, hJ, hpJ, hJr, hJ1, hJcl⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ p.1 ∈ J ∧
        J ⊆ ball (1 / 2) r' ∧ (1 / 2 : ℝ) ∉ J ∧ (1 / 2 : ℝ) ∈ closure J := by
      rw [← ball_prod_same, Real.ball_eq_Ioo] at hp
      rw [Real.ball_eq_Ioo]
      rcases lt_or_gt_of_ne hp1 with h1 | h1
      · refine ⟨Ioo (1 / 2 - r') (1 / 2), isPreconnected_Ioo, ⟨hp.1.1, h1⟩,
          Ioo_subset_Ioo_right (by linarith), fun h => lt_irrefl _ h.2, ?_⟩
        rw [closure_Ioo (by linarith)]
        exact ⟨by linarith, le_rfl⟩
      · refine ⟨Ioo (1 / 2) (1 / 2 + r'), isPreconnected_Ioo, ⟨h1, hp.1.2⟩,
          Ioo_subset_Ioo_left (by linarith), fun h => lt_irrefl _ h.1, ?_⟩
        rw [closure_Ioo (by linarith)]
        exact ⟨le_rfl, by linarith⟩
    have hJb : J ×ˢ ball (0 : ℝ) r' ⊆ ball ((1 / 2 : ℝ), (0 : ℝ)) r' := by
      rw [← ball_prod_same]
      exact prod_mono hJr subset_rfl
    have hHU : Φ '' (J ×ˢ ball (0 : ℝ) r') ⊆ U := by
      have h1 : IsPreconnected (Φ '' (J ×ˢ ball (0 : ℝ) r')) :=
        (hJ.prod (convex_ball _ _).isPreconnected).image _
          (Φ.contMDiffOn_toFun.continuousOn.mono (hJb.trans hsub))
      rw [← ball_prod_same] at hp
      have h2 := h1.subset_connectedComponentIn (mem_image_of_mem Φ (show p ∈ _ from ⟨hpJ, hp.2⟩))
        (F := O \ Z) (by
          rintro _ ⟨q, hq, rfl⟩
          have h3 := hr'Z q (hJb hq)
          exact ⟨h3.1, fun h4 => hJ1 (h3.2 h4 ▸ hq.1)⟩)
      rwa [← connectedComponentIn_eq hpU] at h2
    filter_upwards [ball_mem_nhds t hr'] with s hs
    have hs' : s - t ∈ ball (0 : ℝ) r' := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
    rw [← add_sub_cancel t s, ← (hmid _ hs').1]
    have h1 : ((1 / 2 : ℝ), s - t) ∈ closure (J ×ˢ ball (0 : ℝ) r') := by
      rw [closure_prod_eq]
      exact ⟨hJcl, subset_closure hs'⟩
    have h2 : ContinuousAt Φ (1 / 2, s - t) := (Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds (hsub (by
        rw [← ball_prod_same]
        exact ⟨mem_ball_self hr', hs'⟩)))).continuousAt
    exact closure_mono hHU (h2.continuousWithinAt.mem_closure_image h1)
  rintro _ ⟨t, ht, rfl⟩
  have h1 : I ⊆ {t | ∀ᶠ s in 𝓝 t, c s ∈ closure U} := by
    refine hI.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ?_ fun s hs => ?_
    · obtain ⟨_, hx, s, hs, rfl⟩ := hx
      exact ⟨s, hs, key s hs hx⟩
    · have h2 := (hc s hs.2).1.continuousAt.continuousWithinAt.mem_closure hs.1
        (t := closure U) fun r hr => hr.self_of_nhds
      exact key s hs.2 (closure_closure.le h2)
  exact (h1 ht).self_of_nhds

end FurtherProofs.ContactClass
