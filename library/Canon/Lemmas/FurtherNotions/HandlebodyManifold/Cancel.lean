/-
A 2-handle that cancels a 1-handle of a 4-manifold with boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CancelModel
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellGluing
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OneHandle

/-!
# Cancelling a 1-handle

Let `B'` arise from `B` by attaching a 1-handle whose feet are standard in a chart of `B`.  Then `B`
arises from `B'` by attaching a 2-handle along the standard half tube, which runs once through the
1-handle: the standard cancelling pair is transplanted into the chart.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_cancelModel_of_chart`: the standard cancelling pair in a
  chart.
* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.exists_cancel`: the 2-handle that cancels.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] {D : EuclideanHalfSpace 4 → B}

/-! ### Maps given in a chart -/

/-- A map of the half-space that is the identity far out is carried to a map of the manifold by a
chart, with the identity off the chart. -/
theorem exists_extend [T2Space B] {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    (hD : Continuous D) (hi : Injective D) {R : ℝ}
    (hf : ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → f x = x) :
    ∃ F : B → B, F ∘ D = D ∘ f ∧ ∀ x ∉ range D, id =ᶠ[𝓝 x] F := by
  refine ⟨extend D (D ∘ f) id, funext (hi.extend_apply _ _), fun x hx => ?_⟩
  have h1 : IsClosed (D '' {z | ‖z.1‖ ≤ R}) := ((isCompact_halfBall R).image hD).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
  by_cases h : y ∈ range D
  · obtain ⟨z, rfl⟩ := h
    rw [hi.extend_apply, comp_apply, hf z (le_of_not_ge fun h => hy ⟨z, h, rfl⟩), id]
  · exact (extend_apply' _ _ _ h).symm

variable [ChartedSpace (EuclideanHalfSpace 4) B]

/-- A map that preserves the orientations of the half-space in a chart preserves those of the
manifold. -/
theorem preservesAt_of_comp_eq [IsManifold (𝓡∂ 4) 1 B]
    {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4} {F : B → B}
    (hD : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ D) (hF : F ∘ D = D ∘ f) {z : EuclideanHalfSpace 4}
    (hf : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f z) (hFz : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) F (D z))
    (ho : ∀ o, (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 4) o) f z) (o : Manifold.Orientation (𝓡∂ 4) B) :
    o.PreservesAt o F (D z) := by
  have hp : PreconnectedSpace (EuclideanHalfSpace 4) := Subtype.preconnectedSpace
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).isLinear 0).isPreconnected
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) D x := fun x => (hD x).mdifferentiableAt (by simp)
  have key : ∀ (o₀ : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4))
      (o : Manifold.Orientation (𝓡∂ 4) B), o₀.PreservesAt o₀ f z →
      (∀ x ∈ univ, o₀.PreservesAt o D x) → o.PreservesAt o F (D z) := fun o₀ o h₀ h =>
    (h z trivial).of_comp_right (hF ▸ (h _ trivial).comp h₀ (hd _) hf) hFz (hd z)
  obtain h | h := Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.ofModel (𝓡∂ 4) (o.toFun (D z))) o (by simp) isPreconnected_univ
    fun x _ => hD x
  · exact key _ o (ho _) h
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (key _ (-o) (ho _) h)

/-- **The standard cancelling pair in a chart.** -/
theorem exists_cancelModel_of_chart [T2Space B] [IsManifold (𝓡∂ 4) 1 B]
    (hD : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ D) (hi : Injective D) :
    ∃ (F : B → B) (k : ℂ × Kirby.UnknotZeroTrace.Disc → B), (∀ x ∉ range D, F x = x) ∧
      (∀ x ∉ D '' dumbbell (1 / 2), IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ F x ∧
        ∀ o : Manifold.Orientation (𝓡∂ 4) B, o.PreservesAt o F x) ∧
      (∀ x ∉ D '' dumbbell (1 / 2), ∀ y ∉ D '' dumbbell (1 / 2), F x = F y ↔
        x = y ∨ ∃ z z', IsGlued z z' ∧ D z = x ∧ D z' = y) ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 4) ∞ k ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → ∀ v : Kirby.UnknotZeroTrace.Disc,
        k (r * Circle.exp (2 * Real.pi * s), v) = F (D (modelTube s (bowl r v.val)))) ∧
      (∀ v w, k (0, v) = k (0, w) → v = w) ∧
      (F '' (D '' dumbbell (1 / 2))ᶜ)ᶜ = {x | ∃ v, k (0, v) = x} := by
  obtain ⟨f, k, ⟨R, hR⟩, hf, hfe, hk, hkf, hk0, hkc⟩ := exists_cancelModel
  obtain ⟨F, hF, hFi⟩ := exists_extend hD.contMDiff.continuous hi hR
  have hFD : ∀ z, F (D z) = D (f z) := congrFun hF
  have hFx : ∀ x ∉ range D, F x = x := fun x hx => (hFi x hx).eq_of_nhds.symm
  have hr : ∀ {x}, x ∉ range D → ∀ z, D z ≠ x := fun hx z e => hx ⟨z, e⟩
  refine ⟨F, D ∘ k, hFx, fun x hx => ?_, fun x hx y hy => ?_, fun q => (hk q).comp _ _ (hD _),
    fun s hs r hr v => (congrArg D (hkf s hs r hr v)).trans (hFD _).symm,
    fun v w e => hk0 v w (hi e), ?_⟩
  · by_cases hx' : x ∈ range D
    · obtain ⟨z, rfl⟩ := hx'
      rw [hi.mem_set_image] at hx
      obtain ⟨h1, h2⟩ := hf z hx
      have h3 := Manifold.isLocalDiffeomorphAt_of_comp_right (ψ := F) (hD z)
        (hF ▸ h1.comp _ _ (hD _))
      exact ⟨h3, preservesAt_of_comp_eq hD hF (h1.mdifferentiableAt (by simp))
        (h3.mdifferentiableAt (by simp)) h2⟩
    · exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) B ∞).isLocalDiffeomorph x) (hFi x hx'),
        fun o => (o.preservesAt_id x).congr_of_eventuallyEq (hFi x hx')⟩
  · by_cases hx' : x ∈ range D <;> by_cases hy' : y ∈ range D
    · obtain ⟨z, rfl⟩ := hx'
      obtain ⟨z', rfl⟩ := hy'
      rw [hi.mem_set_image] at hx hy
      rw [hFD, hFD, hi.eq_iff, hfe z hx z' hy, hi.eq_iff]
      simp [hi.eq_iff, IsGlued]
    · obtain ⟨z, rfl⟩ := hx'
      simp [hFD, hFx _ hy', hr hy']
    · obtain ⟨z, rfl⟩ := hy'
      simp [hFD, hFx _ hx', hr hx', (hr hx' _).symm]
    · simp [hFx _ hx', hFx _ hy', hr hx']
  · ext x
    by_cases hx : x ∈ range D
    · obtain ⟨z, rfl⟩ := hx
      have h1 : D z ∈ F '' (D '' dumbbell (1 / 2))ᶜ ↔ z ∈ f '' (dumbbell (1 / 2))ᶜ := by
        constructor
        · rintro ⟨y, hy, e⟩
          by_cases hy' : y ∈ range D
          · obtain ⟨z', rfl⟩ := hy'
            exact ⟨z', fun h => hy ⟨z', h, rfl⟩, hi ((hFD _).symm.trans e)⟩
          · exact absurd ⟨z, e.symm.trans (hFx y hy')⟩ hy'
        · rintro ⟨z', hz', rfl⟩
          exact ⟨D z', by rwa [mem_compl_iff, hi.mem_set_image], hFD z'⟩
      rw [mem_compl_iff, h1, ← mem_compl_iff, hkc]
      exact exists_congr fun v => hi.eq_iff.symm
    · exact iff_of_false (fun h => h ⟨x, fun h1 => hx (image_subset_range _ _ h1), hFx x hx⟩)
        fun ⟨v, e⟩ => hx ⟨_, e⟩

/-! ### Representatives off larger half-balls -/

variable {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {β : Bool → EuclideanHalfSpace 4 → B} {g : B → B'} {r : ℝ}

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- A point off the image of the half-balls of radius `r` lies off the half-balls of radius `1 / 2`
in the feet. -/
theorem notMem_footCores_of_notMem (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hβ : ∀ b v, ‖v.1‖ ≤ r⁻¹ → D (modelFoot b v) = β b v) {x : B} (hx : x ∉ D '' modelFeet r) :
    x ∉ footCores β := by
  rintro ⟨b, v, hv, rfl⟩
  have h1 : 1 < r⁻¹ := (one_lt_inv₀ (by linarith)).2 hr'
  exact hx ⟨_, ⟨b, v, hv.trans hr, rfl⟩, hβ b v (by linarith)⟩

/-- The points off the half-balls of radius `r < 1` represent all points of `B'`. -/
theorem IsOneHandleAttachment.exists_notMem (h : IsOneHandleAttachment β g) (hr : 1 / 2 ≤ r)
    (hr' : r < 1) (hβ : ∀ b v, ‖v.1‖ ≤ r⁻¹ → D (modelFoot b v) = β b v) (y : B') :
    ∃ x ∉ D '' modelFeet r, g x = y := by
  have h1 : 1 < r⁻¹ := (one_lt_inv₀ (by linarith)).2 hr'
  obtain ⟨x, hx, rfl⟩ := h.exists_eq y
  by_cases hx' : x ∈ D '' modelFeet r
  · obtain ⟨_, ⟨b, v, hv, rfl⟩, e⟩ := hx'
    rw [hβ b v (by linarith)] at e
    subst e
    have hv' : v ∈ halfShell := ⟨not_le.1 fun h2 => hx ⟨b, v, h2, rfl⟩, by linarith⟩
    have h2 : β (!b) (halfInvert v) ∉ D '' modelFeet r := by
      rintro ⟨_, ⟨c, w, hw, rfl⟩, e⟩
      rw [hβ c w (by linarith)] at e
      obtain ⟨-, rfl⟩ := h.foot_injective _ _ _ _ (by linarith)
        (halfInvert_mem_halfShell hv').2.le e
      rw [norm_halfInvert] at hw
      linarith [inv_anti₀ (by linarith [hv'.1]) hv]
    exact ⟨_, h2, ((h.eq_iff _ hx _ (notMem_footCores_of_notMem hr hr' hβ h2)).2
      (Or.inr ⟨b, v, hv', rfl, rfl⟩)).symm⟩
  · exact ⟨x, hx', rfl⟩

/-- Off the half-balls of radius `r` the points that are identified are glued in the chart. -/
theorem IsOneHandleAttachment.eq_iff_isGlued (h : IsOneHandleAttachment β g) (hr : 1 / 2 ≤ r)
    (hr' : r < 1) (hβ : ∀ b v, ‖v.1‖ ≤ r⁻¹ → D (modelFoot b v) = β b v) {x y : B}
    (hx : x ∉ D '' modelFeet r) (hy : y ∉ D '' modelFeet r) :
    g x = g y ↔ x = y ∨ ∃ z z', IsGlued z z' ∧ D z = x ∧ D z' = y := by
  rw [h.eq_iff _ (notMem_footCores_of_notMem hr hr' hβ hx) _
    (notMem_footCores_of_notMem hr hr' hβ hy)]
  have h1 : 1 < r⁻¹ := (one_lt_inv₀ (by linarith)).2 hr'
  have key : ∀ v : EuclideanHalfSpace 4, 1 / 2 < ‖v.1‖ → r < ‖(halfInvert v).1‖ → ‖v.1‖ ≤ r⁻¹ := by
    intro v hv hv'
    rw [norm_halfInvert] at hv'
    exact ((lt_inv_comm₀ (by linarith) (by linarith)).1 hv').le
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, v, hv, rfl, rfl⟩
    have h2 : r < ‖v.1‖ := not_le.1 fun h2 => hx ⟨_, ⟨b, v, h2, rfl⟩, hβ _ _ (by linarith)⟩
    have h3 : r < ‖(halfInvert v).1‖ := not_le.1 fun h2 =>
      hy ⟨_, ⟨!b, _, h2, rfl⟩, hβ _ _ (by linarith)⟩
    exact ⟨_, _, ⟨b, v, hv, rfl, rfl⟩, hβ _ _ (key v hv.1 h3),
      hβ _ _ (key _ (halfInvert_mem_halfShell hv).1 (by rwa [halfInvert_halfInvert]))⟩
  · rintro ⟨_, _, ⟨b, v, hv, rfl, rfl⟩, rfl, rfl⟩
    have h2 : r < ‖v.1‖ := not_le.1 fun h2 => hx ⟨_, ⟨b, v, h2, rfl⟩, rfl⟩
    have h3 : r < ‖(halfInvert v).1‖ := not_le.1 fun h2 => hy ⟨_, ⟨!b, _, h2, rfl⟩, rfl⟩
    exact ⟨b, v, hv, hβ _ _ (key v hv.1 h3),
      hβ _ _ (key _ (halfInvert_mem_halfShell hv).1 (by rwa [halfInvert_halfInvert]))⟩

/-! ### The 2-handle -/

/-- **The 2-handle that cancels a 1-handle.**  When the feet of the 1-handle of `B'` are standard in
a chart `D` of `B`, the manifold `B` arises from `B'` by attaching a 2-handle along the standard
half tube in this chart. -/
theorem IsOneHandleAttachment.exists_cancel [T2Space B] [IsManifold (𝓡∂ 4) 1 B]
    [IsManifold (𝓡∂ 4) 1 B'] (h : IsOneHandleAttachment β g)
    (hD : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ D) (hi : Injective D)
    (hβ : ∃ ρ > 1, ∀ b v, ‖v.1‖ ≤ ρ → D (modelFoot b v) = β b v) :
    ∃ (T : Circle × EuclideanHalfSpace 3 → B') (f : B' → B)
      (k : ℂ × Kirby.UnknotZeroTrace.Disc → B), IsHalfTubeFamily (fun _ : Fin 1 => T) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w, T (Circle.exp (2 * Real.pi * s), w) = g (D (modelTube s w))) ∧
      IsTwoHandleAttachment (fun _ : Fin 1 => T) f (fun _ => k) ∧
      (∀ x ∉ range D, f (g x) = x) ∧
      ∀ (o : Manifold.Orientation (𝓡∂ 4) B) (o' : Manifold.Orientation (𝓡∂ 4) B'),
        (∀ x ∉ footCores β, o.PreservesAt o' g x) →
        ∀ y ∉ attachingCircles (fun _ : Fin 1 => T), o'.PreservesAt o f y := by
  obtain ⟨ρ, hρ, hβ⟩ := hβ
  obtain ⟨r, hr, hr', hβ⟩ : ∃ r : ℝ, 1 / 2 ≤ r ∧ r < 1 ∧
      ∀ b v, ‖v.1‖ ≤ r⁻¹ → D (modelFoot b v) = β b v :=
    ⟨max (1 / 2) ρ⁻¹, le_max_left _ _, max_lt (by norm_num) (inv_lt_one_of_one_lt₀ hρ),
      fun b v hv => hβ b v (hv.trans (inv_le_of_inv_le₀ (by linarith) (le_max_right _ _)))⟩
  obtain ⟨F, k, hFx, hF, hFe, hk, hkF, hk0, hkc⟩ := exists_cancelModel_of_chart hD hi
  have hoff : ∀ {z}, z ∉ modelFeet r → D z ∉ D '' modelFeet r := fun h => by rwa [hi.mem_set_image]
  have hcore : ∀ x ∉ D '' modelFeet r, x ∉ footCores β := fun x =>
    notMem_footCores_of_notMem hr hr' hβ
  obtain ⟨T, hT, hTs, hTc⟩ := exists_halfTube_of_isGlued (G := g ∘ D) hr hr'
    (fun z hz => (hD z).comp _ _ (h.isLocalDiffeomorphAt _ (hcore _ (hoff hz))))
    fun z hz z' hz' => by
      rw [comp_apply, comp_apply, h.eq_iff_isGlued hr hr' hβ (hoff hz) (hoff hz')]
      simp [hi.eq_iff]
  have hc : ∀ x ∉ D '' modelFeet r, g x ∈ attachingCircles (fun _ : Fin 1 => T) ↔
      x ∈ D '' dumbbell (1 / 2) := by
    intro x hx
    by_cases hx' : x ∈ range D
    · obtain ⟨z, rfl⟩ := hx'
      rw [hi.mem_set_image] at hx ⊢
      exact hTc z hx
    · refine iff_of_false ?_ fun h => hx' (image_subset_range _ _ h)
      rintro ⟨i, u, e⟩
      obtain ⟨s, hs, rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u
      obtain rfl | ⟨-, z, -, -, rfl⟩ := (h.eq_iff_isGlued hr hr' hβ
        (hoff (modelTube_notMem_modelFeet hr' hs _)) hx).1 ((hTs s hs _).symm.trans e) <;>
      exact hx' (mem_range_self _)
  choose p hp hgp using h.exists_notMem hr hr' hβ
  have hfg : ∀ x ∉ D '' modelFeet r, x ∉ D '' dumbbell (1 / 2) → F (p (g x)) = F x := by
    intro x hx hx'
    refine (hFe _ ?_ _ hx').2 ((h.eq_iff_isGlued hr hr' hβ (hp _) hx).1 (hgp _))
    rwa [← hc _ (hp _), hgp, hc _ hx]
  have hpc : ∀ y ∉ attachingCircles (fun _ : Fin 1 => T), p y ∉ D '' dumbbell (1 / 2) :=
    fun y hy => by rwa [← hc _ (hp y), hgp]
  have hev : ∀ y ∉ attachingCircles (fun _ : Fin 1 => T), ∀ᶠ x in 𝓝 (p y), F (p (g x)) = F x := by
    intro y hy
    have h1 := ((isCompact_modelFeet r).image hD.contMDiff.continuous).isClosed
    have h2 := ((isCompact_dumbbell (1 / 2)).image hD.contMDiff.continuous).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds (hp y), h2.isOpen_compl.mem_nhds (hpc y hy)] with x
    exact hfg x
  have hloc : ∀ y ∉ attachingCircles (fun _ : Fin 1 => T),
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (F ∘ p) y := fun y hy => by
    have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := F ∘ p)
      (h.isLocalDiffeomorphAt _ (hcore _ (hp y))) (hF _ (hpc y hy)).1 (hev y hy)
    rwa [hgp] at h1
  refine ⟨T, F ∘ p, k, hT, hTs, ⟨hloc, fun y hy y' hy' e => ?_, fun _ => hk,
    fun i u t v ht => ?_, fun i j v w e => ⟨Subsingleton.elim _ _, hk0 v w e⟩, ?_⟩, fun x hx => ?_,
    fun o o' ho y hy => ?_⟩
  · rw [← hgp y, ← hgp y']
    exact (h.eq_iff_isGlued hr hr' hβ (hp _) (hp _)).2 ((hFe _ (hpc y hy) _ (hpc y' hy')).1 e)
  · obtain ⟨s, hs, rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u
    have h1 := hoff (modelTube_notMem_modelFeet hr' hs (bowl t v.val))
    refine (hkF s hs t ht v).trans ((hfg _ h1 ?_).symm.trans (congrArg (F ∘ p) (hTs s hs _).symm))
    rw [← hc _ h1]
    intro h2
    have h3 := (hT.apply_mem_attachingCircles_iff (i := 0)).1 (by rwa [hTs s hs (bowl t v.val)])
    rw [← norm_eq_zero, norm_bowl, abs_eq_zero] at h3
    exact ht.ne' h3
  · have h1 : (F ∘ p) '' (attachingCircles fun _ : Fin 1 => T)ᶜ =
        F '' (D '' dumbbell (1 / 2))ᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨p y, hpc y hy, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨x', hx', hx'', e⟩ : ∃ x' ∉ D '' modelFeet r,
            x' ∉ D '' dumbbell (1 / 2) ∧ F x' = F x := by
          by_cases h1 : x ∈ D '' modelFeet r
          · obtain ⟨z, hz, rfl⟩ := h1
            obtain ⟨z', hz', hg⟩ := exists_isGlued_notMem hr' hz fun h => hx ⟨z, Or.inl h, rfl⟩
            have h2 : D z' ∉ D '' dumbbell (1 / 2) := by
              rw [hi.mem_set_image]
              exact fun h => hx ⟨z, hg.symm.mem_dumbbell h, rfl⟩
            exact ⟨D z', hoff hz', h2, ((hFe _ hx _ h2).2 (Or.inr ⟨z, z', hg, rfl, rfl⟩)).symm⟩
          · exact ⟨x, h1, hx, rfl⟩
        exact ⟨g x', (hc _ hx').not.2 hx'', (hfg _ hx' hx'').trans e⟩
    rw [h1, hkc]
    exact Set.ext fun x => ⟨fun ⟨v, e⟩ => ⟨0, v, e⟩, fun ⟨_, v, e⟩ => ⟨v, e⟩⟩
  · exact (hfg x (fun h => hx (image_subset_range _ _ h))
      fun h => hx (image_subset_range _ _ h)).trans (hFx x hx)
  · have h1 := h.isLocalDiffeomorphAt _ (hcore _ (hp y))
    have h2 := (ho _ (hcore _ (hp y))).of_comp_right (ψ := F ∘ p)
      (((hF _ (hpc y hy)).2 o).congr_of_eventuallyEq ((hev y hy).mono fun _ => Eq.symm))
      (by rw [hgp]; exact (hloc y hy).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
    rwa [hgp] at h2

end FurtherNotions.RelativeHandlebody

end
