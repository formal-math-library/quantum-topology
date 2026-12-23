/-
A chart ball of a 3-manifold which meets a surface in a disc is replaced by one outside which the
surface is flat.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.Model
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A chart ball outside which a surface is flat

The closed unit ball of a chart of a 3-manifold meets a surface in a smooth disc, which may touch
the sphere and be tangent to it, and a second surface is equal to the first one outside the ball.
In another chart nearby the first surface meets the closed unit ball in the same disc, which crosses
the sphere in its rim only, and on and outside the sphere both surfaces are the plane at height
zero.

## Main results

* `FloerNaturality.FlatBall.exists_flat_chart`.
-/

open scoped ContDiff Topology Manifold
open Set Metric Module Function Filter

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))}

/-- A smooth function with regular zeros, read in a chart. -/
theorem fderiv_comp_symm_ne_zero (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X) {k : X → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ c.target)
    (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (c.symm y) ≠ 0) : fderiv ℝ (k ∘ c.symm) y ≠ 0 := by
  intro h1
  refine h0 ?_
  have hx := c.map_target hy
  have hc1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) c (c.symm y) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hc2 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (k ∘ c.symm) (c (c.symm y)) := by
    rw [c.right_inv hy]
    exact ((hk.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have e : k =ᶠ[𝓝 (c.symm y)] (k ∘ c.symm) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with x hx
    simp [c.left_inv hx]
  rw [e.mfderiv_eq, mfderiv_comp _ hc2 hc1, c.right_inv hy, mfderiv_eq_fderiv, h1]
  exact ContinuousLinearMap.zero_comp _

/-- An immersed disc, read in a chart. -/
theorem injective_fderiv_comp (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X) {d : ℂ → X} {z : ℂ}
    (hd : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ d z) (hz : d z ∈ c.source)
    (hi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) : Injective (fderiv ℝ (c ∘ d) z) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) (c ∘ d) z :=
    (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hz)).comp z
      hd).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) c.symm ((c ∘ d) z) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hz))).mdifferentiableAt (by simp)
  have e : d =ᶠ[𝓝 z] c.symm ∘ (c ∘ d) := by
    filter_upwards [hd.continuousAt.eventually_mem (c.open_source.mem_nhds hz)] with w hw
    simp [c.left_inv hw]
  rw [e.mfderiv_eq, mfderiv_comp z h2 h1, mfderiv_eq_fderiv] at hi
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, E3) (𝓡 3) c.symm ((c ∘ d) z)) hi

/-- **A chart ball outside which the surfaces are flat.** -/
theorem exists_flat_chart [IsManifold (𝓡 3) ∞ X] (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X)
    (hball : closedBall 0 1 ⊆ c.target) {k k' : X → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k')
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hreg' : ∀ x, k' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k' x ≠ 0)
    (hsign : ∀ x ∉ c.symm '' closedBall 0 1, SignType.sign (k x) = SignType.sign (k' x))
    {r : ℝ} (hr : 1 < r) {d : ℂ → X} (hd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d (ball 0 r))
    (hinj : InjOn d (ball 0 r))
    (himm : ∀ z ∈ ball (0 : ℂ) r, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z))
    (hkd : ∀ z ∈ ball (0 : ℂ) r, k (d z) = 0)
    (hdisc : c.symm '' closedBall 0 1 ∩ {x | k x = 0} = d '' closedBall 0 1)
    {O : Set X} (hO : IsOpen O) (hBO : c.symm '' closedBall 0 1 ⊆ O) :
    ∃ c₂ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, c₂.source ⊆ O ∧ closedBall 0 1 ⊆ c₂.target ∧
      (∀ y ∈ c₂.target, 1 ≤ ‖y‖ → SignType.sign (k (c₂.symm y)) = SignType.sign (y 2) ∧
        SignType.sign (k' (c₂.symm y)) = SignType.sign (y 2)) ∧
      (∀ x ∉ c₂.symm '' closedBall 0 1, SignType.sign (k x) = SignType.sign (k' x)) ∧
      c₂.symm '' closedBall 0 1 ∩ {x | k x = 0} = d '' closedBall 0 1 ∧
      ∀ z, ‖z‖ ≤ 1 → (‖c₂ (d z)‖ = 1 ↔ ‖z‖ = 1) := by
  have hdB : ∀ z, ‖z‖ ≤ 1 → d z ∈ c.symm '' closedBall 0 1 := fun z hz => by
    have : d z ∈ c.symm '' closedBall 0 1 ∩ {x | k x = 0} :=
      hdisc ▸ mem_image_of_mem d (mem_closedBall_zero_iff.2 hz)
    exact this.1
  have hBs : c.symm '' closedBall 0 1 ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hball hy)
  -- the disc is in the domain of the chart, with a smaller collar
  obtain ⟨r', hr', hrr, hds⟩ : ∃ r', 1 < r' ∧ r' ≤ r ∧ ∀ z ∈ ball (0 : ℂ) r', d z ∈ c.source := by
    obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      (hd.continuousOn.isOpen_inter_preimage isOpen_ball c.open_source) fun z hz =>
        ⟨closedBall_subset_ball hr hz, hBs (hdB z (mem_closedBall_zero_iff.1 hz))⟩
    rw [cthickening_closedBall hδ.le zero_le_one] at hδO
    refine ⟨min (1 + δ) r, lt_min (by linarith) hr, min_le_right _ _, fun z hz => (hδO ?_).2⟩
    rw [mem_ball_zero_iff] at hz
    exact mem_closedBall_zero_iff.2 (by linarith [hz.trans_le (min_le_left _ _)])
  have hb : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball hrr
  have hkc : ∀ f : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    fun f hf => (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)).contDiffOn
  have h : IsCutInDisc c.target (k ∘ c.symm) (k' ∘ c.symm) r' (c ∘ d) :=
    { isOpen := c.open_target
      closedBall_subset := hball
      contDiffOn_left := hkc k hk
      contDiffOn_right := hkc k' hk'
      regular_left := fun y hy h0 => fderiv_comp_symm_ne_zero hc hk hy (hreg _ h0)
      regular_right := fun y hy h0 => fderiv_comp_symm_ne_zero hc hk' hy (hreg' _ h0)
      sign_eq := fun y hy h1 => hsign _ (by
        rintro ⟨v, hv, hvy⟩
        rw [c.symm.injOn (hball hv) hy hvy] at hv
        exact (mem_closedBall_zero_iff.1 hv).not_gt h1)
      one_lt := hr'
      contDiffOn := ((contMDiffOn_of_mem_maximalAtlas hc).comp (hd.mono hb) hds).contDiffOn
      injOn := c.injOn.comp (hinj.mono hb) hds
      injective_fderiv := fun z hz => injective_fderiv_comp hc
        (hd.contMDiffAt (isOpen_ball.mem_nhds (hb hz))) (hds z hz) (himm z (hb hz))
      mapsTo := fun z hz => c.map_source (hds z hz)
      map_eq_zero := fun z hz => by
        rw [comp_apply, comp_apply, c.left_inv (hds z hz), hkd z (hb hz)]
      inter_eq := by
        ext y
        constructor
        · rintro ⟨hy, h0⟩
          obtain ⟨z, hz, hzy⟩ : c.symm y ∈ d '' closedBall 0 1 :=
            hdisc ▸ ⟨mem_image_of_mem _ hy, h0⟩
          exact ⟨z, hz, by rw [comp_apply, hzy, c.right_inv (hball hy)]⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨y, hy, hyz⟩ := hdB z (mem_closedBall_zero_iff.1 hz)
          have h1 : (c ∘ d) z = y := by rw [comp_apply, ← hyz, c.right_inv (hball hy)]
          rw [h1]
          exact ⟨hy, (congrArg k hyz).trans (hkd z (closedBall_subset_ball hr hz))⟩ }
  obtain ⟨G, ρ, hρ, hGO, hGs, hGs', hGd, hGr⟩ := h.exists_flat
    (c.isOpen_inter_preimage_symm hO) fun y hy => ⟨hball hy, hBO (mem_image_of_mem _ hy)⟩
  -- the new chart
  have hΓ : IsOpen {y | ‖G y‖ < ρ} := isOpen_lt G.continuous.norm continuous_const
  let Γ : OpenPartialHomeomorph E3 E3 :=
    G.toHomeomorph.toOpenPartialHomeomorph.restrOpen {y | ‖G y‖ < ρ} hΓ
  have hΓs : ∀ y, y ∈ Γ.source ↔ ‖G y‖ < ρ := fun y => by
    simp [Γ]
  have hΓt : ∀ y, y ∈ Γ.target ↔ ‖y‖ < ρ := fun y => by
    have h1 : Γ.symm y ∈ Γ.source ↔ ‖y‖ < ρ := by
      rw [hΓs]
      exact iff_of_eq (congrArg (fun v => ‖v‖ < ρ) (G.apply_symm_apply y))
    refine ⟨fun hy => h1.1 (Γ.map_target hy), fun hy => ?_⟩
    have h2 := Γ.map_source (h1.2 hy)
    rwa [show Γ (Γ.symm y) = y from G.apply_symm_apply y] at h2
  let c₂ := c.trans Γ
  have hc₂ : ∀ x, c₂ x = G (c x) := fun _ => rfl
  have hc₂' : ∀ y, c₂.symm y = c.symm (G.symm y) := fun _ => rfl
  have hs₂ : ∀ x, x ∈ c₂.source ↔ x ∈ c.source ∧ ‖G (c x)‖ < ρ := fun x => by
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hΓs]
  have ht₂ : ∀ y, y ∈ c₂.target ↔ ‖y‖ < ρ := fun y => by
    rw [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage, hΓt]
    refine ⟨And.left, fun hy => ⟨hy, (hGO _ ?_).2⟩⟩
    show ‖G (G.symm y)‖ ≤ ρ
    rw [G.apply_symm_apply]
    exact hy.le
  refine ⟨c₂, ?_, fun x hx => ?_, fun y hy => ?_, fun y hy h1 => ?_, fun x hx => ?_, ?_,
    fun z hz => hGr z hz⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact G.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hc).mono fun x hx => ((hs₂ x).1 hx).1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp G.symm.contMDiff.contMDiffOn
        fun y hy => (OpenPartialHomeomorph.trans_target c Γ ▸ hy).2
  · obtain ⟨h1, h2⟩ := (hs₂ x).1 hx
    have h3 := (hGO _ h2.le).1.2
    rwa [mem_preimage, c.left_inv h1] at h3
  · exact (ht₂ y).2 ((mem_closedBall_zero_iff.1 hy).trans_lt hρ)
  · have h2 := hGs (G.symm y)
    rw [G.apply_symm_apply] at h2
    exact h2 h1 ((ht₂ y).1 hy).le
  · by_cases hxc : x ∈ c.source
    · have h1 : 1 < ‖G (c x)‖ := not_le.1 fun h1 => hx ⟨G (c x), mem_closedBall_zero_iff.2 h1, by
        rw [hc₂', G.symm_apply_apply, c.left_inv hxc]⟩
      have h2 := hGs' (c x) (c.map_source hxc) h1
      rwa [comp_apply, comp_apply, c.left_inv hxc] at h2
    · exact hsign x fun h1 => hxc (hBs h1)
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h0⟩
      obtain ⟨z, hz, hzy⟩ := (hGd (G.symm y)).1 ⟨by
        rw [G.apply_symm_apply]
        exact mem_closedBall_zero_iff.1 hy, h0⟩
      refine ⟨z, hz, ?_⟩
      rw [hc₂', ← hzy, comp_apply, c.left_inv (hds z (closedBall_subset_ball hr' hz))]
    · rintro ⟨z, hz, rfl⟩
      have h1 := (hGd (c (d z))).2 ⟨z, hz, rfl⟩
      refine ⟨⟨G (c (d z)), mem_closedBall_zero_iff.2 h1.1, ?_⟩,
        hkd z (closedBall_subset_ball hr hz)⟩
      rw [hc₂', G.symm_apply_apply, c.left_inv (hds z (closedBall_subset_ball hr' hz))]

end FloerNaturality.FlatBall

end
