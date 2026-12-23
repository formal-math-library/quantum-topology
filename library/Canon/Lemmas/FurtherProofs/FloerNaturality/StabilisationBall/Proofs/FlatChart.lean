/-
A chart in which the old surface is a plane and the new one is a plane outside a ball.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.CapSummand
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.ChartStretch
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.FlatPatch
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.FlatSurface

/-!
# A flat chart for two surfaces which agree outside a ball

Let two surfaces in a three-manifold be horizontal outside the unit ball of a chart, and let the
first one meet the ball in a disc.  Then there is a chart onto three-space in which the first
surface is the plane and the second one is the plane outside a ball.

## Main definitions and results

* `FurtherProofs.StabilisationBall.IsHorizontalOutside`: the signs of a function outside the ball.
* `FurtherProofs.StabilisationBall.exists_flatChart`: the chart.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]

/-- Outside the open unit ball of the chart `c` the function `k`, smooth without critical zeros, has
the signs of the third coordinate. -/
structure IsHorizontalOutside (c : OpenPartialHomeomorph M Space) (k : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  regular : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0
  pos_iff : ∀ x ∈ c.source, 1 ≤ ‖c x‖ → (0 < k x ↔ 0 < c x 2)
  eq_zero_iff : ∀ x ∈ c.source, 1 ≤ ‖c x‖ → (k x = 0 ↔ c x 2 = 0)

variable {c ψ : OpenPartialHomeomorph M Space} {k : M → ℝ}

/-- In a chart onto space the function has the signs of one which is the third coordinate outside a
ball. -/
theorem IsHorizontalOutside.exists_isFlatOutside (h : IsHorizontalOutside ψ k)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (ht : ψ.target = univ) :
    ∃ κ : Space → ℝ, IsFlatOutside κ 2 ∧
      ∀ x ∈ ψ.source, (0 < κ (ψ x) ↔ 0 < k x) ∧ (κ (ψ x) = 0 ↔ k x = 0) := by
  have hmem : ∀ y, y ∈ ψ.target := fun y => ht ▸ mem_univ y
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ.symm :=
    contMDiffOn_univ.1 (ht ▸ contMDiffOn_symm_of_mem_maximalAtlas hψ)
  have hf : ContDiff ℝ ∞ fun y => k (ψ.symm y) := (h.contMDiff.comp hs).contDiff
  have hreg : ∀ y, k (ψ.symm y) = 0 → fderiv ℝ (fun y => k (ψ.symm y)) y ≠ 0 := fun y hy h0 => by
    refine h.regular _ hy ?_
    have h1 := ψ.map_target (hmem y)
    have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (ψ.symm y) :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds h1)).mdifferentiableAt (by simp)
    -- near the point the function is its value in the chart
    have heq : k =ᶠ[𝓝 (ψ.symm y)] (fun y => k (ψ.symm y)) ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds h1] with x hx
      simp [ψ.left_inv hx]
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k (ψ.symm y)) (ψ (ψ.symm y)) :=
      (hf.differentiable (by simp) _).mdifferentiableAt
    rw [heq.mfderiv_eq, mfderiv_comp _ hfd hψd, ψ.right_inv (hmem y), mfderiv_eq_fderiv, h0]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨κ, hκ, hκs⟩ := StabilisationBall.exists_isFlatOutside hf hreg fun y hy => by
    have h1 := ψ.map_target (hmem y)
    have h2 := ψ.right_inv (hmem y)
    have h3 : 1 ≤ ‖ψ (ψ.symm y)‖ := by rwa [h2]
    have h4 := h.pos_iff _ h1 h3
    have h5 := h.eq_zero_iff _ h1 h3
    rw [h2] at h4 h5
    exact ⟨h4, h5⟩
  refine ⟨κ, hκ, fun x hx => ?_⟩
  have := hκs (ψ x)
  rwa [ψ.left_inv hx] at this

/-- The signs in the chart `c` are those in a positive multiple of it. -/
theorem IsHorizontalOutside.of_stretch (h : IsHorizontalOutside c k) (hsub : ψ.source ⊆ c.source)
    (hs : ∀ x ∈ ψ.source, (∃ t : ℝ, 0 < t ∧ c x = t • ψ x) ∧ (‖c x‖ ≤ 1 ↔ ‖ψ x‖ ≤ 1) ∧
      (‖c x‖ = 1 ↔ ‖ψ x‖ = 1)) : IsHorizontalOutside ψ k := by
  have hn : ∀ x ∈ ψ.source, 1 ≤ ‖ψ x‖ → 1 ≤ ‖c x‖ := fun x hx h1 => by
    by_contra! hlt
    have h2 := (hs x hx).2.1.1 hlt.le
    exact hlt.ne ((hs x hx).2.2.2 (le_antisymm h2 h1))
  refine ⟨h.contMDiff, h.regular, fun x hx h1 => ?_, fun x hx h1 => ?_⟩ <;>
    obtain ⟨t, ht, hct⟩ := (hs x hx).1
  · rw [h.pos_iff x (hsub hx) (hn x hx h1), hct, PiLp.smul_apply, smul_eq_mul,
      mul_pos_iff_of_pos_left ht]
  · rw [h.eq_zero_iff x (hsub hx) (hn x hx h1), hct, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right ht.ne']

/-- The plane is the closed disc with an end. -/
theorem isEnd_complex : IsEnd (closedBall (0 : ℂ) 1) {z | 1 ≤ ‖z‖} id id where
  isClosed_left := isClosed_closedBall
  isClosed_right := isClosed_le continuous_const continuous_norm
  union_eq := eq_univ_of_forall fun z => (le_total ‖z‖ 1).imp mem_closedBall_zero_iff.2 id
  continuousOn := continuousOn_id
  injOn := injOn_id _
  exists_eq z hz := ⟨z, hz, rfl⟩
  one_le _ hz := hz
  mem_iff z hz := by
    rw [mem_closedBall_zero_iff]
    exact ⟨fun h => le_antisymm h hz, fun h => h.le⟩
  continuousOn_circle := continuousOn_id
  mem_circle z hz := ⟨(mem_sphere_zero_iff_norm.1 hz).ge, rfl⟩

omit [ChartedSpace Space M] in
/-- The part in the ball of the zeros of a function, read in a chart onto space. -/
theorem image_eq_inter {A : Type*} {s : Set A} {e : A → M} {κ : Space → ℝ} (ht : ψ.target = univ)
    (hin : ∀ x ∈ c.source, ‖c x‖ ≤ 1 → x ∈ ψ.source) (hsub : ψ.source ⊆ c.source)
    (hs : ∀ x ∈ ψ.source, ‖c x‖ ≤ 1 ↔ ‖ψ x‖ ≤ 1) (hκ : ∀ x ∈ ψ.source, κ (ψ x) = 0 ↔ k x = 0)
    (him : e '' s = {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k x = 0}) :
    (fun a => ψ (e a)) '' s = {y | κ y = 0} ∩ closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2, h3⟩ : e a ∈ {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k x = 0} :=
      him ▸ mem_image_of_mem e ha
    have h4 := hin _ h1 h2
    exact ⟨(hκ _ h4).2 h3, mem_closedBall_zero_iff.2 ((hs _ h4).1 h2)⟩
  · rintro ⟨h1, h2⟩
    have hy : y ∈ ψ.target := ht ▸ mem_univ y
    have h3 := ψ.map_target hy
    have h4 := ψ.right_inv hy
    obtain ⟨a, ha, hae⟩ : ψ.symm y ∈ e '' s := by
      rw [him]
      refine ⟨hsub h3, (hs _ h3).2 ?_, (hκ _ h3).1 ?_⟩
      · rw [h4]
        exact mem_closedBall_zero_iff.1 h2
      · rw [h4]
        exact h1
    exact ⟨a, ha, by simp only [hae, h4]⟩

/-- **The flat chart.**  Two functions are horizontal outside the unit ball of a chart; the zeros of
the first in the ball are a disc, those of the second a closed surface `T` without an open disc.  In
a chart onto space the first function has the signs of the third coordinate and the second those of
a function which is the third coordinate outside a ball and has the cap `T`. -/
theorem exists_flatChart [IsManifold (𝓡 3) ∞ M] {k' : M → ℝ}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hb : closedBall 0 1 ⊆ c.target)
    (hk : IsHorizontalOutside c k) (hk' : IsHorizontalOutside c k') {d : ℂ → M}
    (hd : ContinuousOn d (closedBall 0 1)) (hdi : InjOn d (closedBall 0 1))
    (hdim : d '' closedBall 0 1 = {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k x = 0})
    (hdn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c (d z)‖ = 1 ↔ ‖z‖ = 1)
    {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] {w : OpenPartialHomeomorph T ℂ}
    (hw : closedBall 0 1 ⊆ w.target) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {e : T → M}
    (he : ContinuousOn e (w.symm '' ball 0 ε)ᶜ) (hei : InjOn e (w.symm '' ball 0 ε)ᶜ)
    (heim : e '' (w.symm '' ball 0 ε)ᶜ = {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k' x = 0})
    (hen : ∀ t ∉ w.symm '' ball 0 ε, ‖c (e t)‖ = 1 ↔ t ∈ w.symm '' closedBall 0 ε) :
    ∃ (ψ : OpenPartialHomeomorph M Space) (κ : Space → ℝ) (R : ℝ),
      ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ ψ.target = univ ∧ ψ.source ⊆ c.source ∧
      (∀ x ∈ c.source, ‖c x‖ ≤ 1 → x ∈ ψ.source) ∧ IsFlatOutside κ R ∧
      (∀ x ∈ ψ.source, ((0 < k x ↔ 0 < ψ x 2) ∧ (k x = 0 ↔ ψ x 2 = 0)) ∧
        (0 < k' x ↔ 0 < κ (ψ x)) ∧ (k' x = 0 ↔ κ (ψ x) = 0)) ∧
      Nonempty (T ≃ₜ {y : S3 // cap κ y = 0}) := by
  obtain ⟨ψ, hψ, ht, hsub, hin, hs⟩ := exists_chart_univ hc hb
  obtain ⟨κ, hκ, hκs⟩ := (hk.of_stretch hsub hs).exists_isFlatOutside hψ ht
  obtain ⟨κ', hκ', hκs'⟩ := (hk'.of_stretch hsub hs).exists_isFlatOutside hψ ht
  have hmem : ∀ y, y ∈ ψ.target := fun y => ht ▸ mem_univ y
  -- outside the ball both surfaces are the plane
  have hout : ∀ {k : M → ℝ} {κ : Space → ℝ}, IsHorizontalOutside ψ k →
      (∀ x ∈ ψ.source, (0 < κ (ψ x) ↔ 0 < k x) ∧ (κ (ψ x) = 0 ↔ k x = 0)) →
      ∀ y : Space, 1 ≤ ‖y‖ → (κ y = 0 ↔ y 2 = 0) := fun {k κ} h h' y hy => by
    have h2 := ψ.map_target (hmem y)
    have h3 := ψ.right_inv (hmem y)
    have h4 := (h' _ h2).2.trans (h.eq_zero_iff _ h2 (by rwa [h3]))
    rwa [h3] at h4
  -- the plane parametrises the first surface
  have hdψ : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ ψ.source := fun z hz => by
    have h2 : d z ∈ {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k x = 0} := hdim ▸ mem_image_of_mem d hz
    exact hin _ h2.1 h2.2.1
  obtain ⟨E, hE, hEi, hEr, -, hEn⟩ := exists_radial_extension isEnd_complex (e := fun z => ψ (d z))
    (Z := {y | κ y = 0}) (ψ.continuousOn.comp hd hdψ)
    (fun z hz z' hz' h => hdi hz hz' (ψ.injOn (hdψ z hz) (hdψ z' hz') h))
    (image_eq_inter ht hin hsub (fun x hx => (hs x hx).2.1) (fun x hx => (hκs x hx).2) hdim)
    (fun z hz => by
      rw [← (hs _ (hdψ z hz)).2.2, hdn z hz]
      exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.1 hz) h⟩)
    (hout (hk.of_stretch hsub hs) hκs)
  have hEl : Tendsto E (cocompact ℂ) (cocompact Space) := by
    rw [← cobounded_eq_cocompact, ← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_norm_cobounded_atTop.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
    exact (hEn z hz).symm
  obtain ⟨G, r, hG, hGs⟩ := hκ.exists_straightening hE hEi hEr hEl
  -- the second surface
  have heψ : ∀ t ∈ (w.symm '' ball 0 ε)ᶜ, e t ∈ ψ.source := fun t ht' => by
    have h2 : e t ∈ {x | x ∈ c.source ∧ ‖c x‖ ≤ 1 ∧ k' x = 0} := heim ▸ mem_image_of_mem e ht'
    exact hin _ h2.1 h2.2.1
  have hcap := nonempty_homeomorph_cap_of_disc hw h0 h1 (e := fun t => ψ (e t))
    (ψ.continuousOn.comp he heψ)
    (fun t ht' t' ht'' h => hei ht' ht'' (ψ.injOn (heψ t ht') (heψ t' ht'') h))
    (image_eq_inter ht hin hsub (fun x hx => (hs x hx).2.1) (fun x hx => (hκs' x hx).2) heim)
    (fun t ht' => by rw [← (hs _ (heψ t ht')).2.2, hen t ht'])
    (hout (hk'.of_stretch hsub hs) hκs') G.toHomeomorph
  have hGψ : ∀ x, G (ψ.transHomeomorph G.symm.toHomeomorph x) = ψ x := fun x =>
    G.apply_symm_apply (ψ x)
  refine ⟨ψ.transHomeomorph G.symm.toHomeomorph, fun y => κ' (G y), max r 2, ?_, ?_, ?_, ?_,
    hκ'.comp G hG, ?_, hcap⟩
  · exact (ψ.transHomeomorph G.symm.toHomeomorph).mem_maximalAtlas_of_contMDiffOn
      (G.symm.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hψ))
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp G.contMDiff.contMDiffOn fun _ _ => hmem _)
  · simp [ht]
  · simpa using hsub
  · simpa using hin
  · intro x hx
    have hx' : x ∈ ψ.source := by simpa using hx
    have h2 := hGs (ψ.transHomeomorph G.symm.toHomeomorph x)
    rw [hGψ] at h2
    simp only [hGψ]
    exact ⟨⟨(hκs x hx').1.symm.trans h2.1, (hκs x hx').2.symm.trans h2.2⟩, (hκs' x hx').1.symm,
      (hκs' x hx').2.symm⟩

end FurtherProofs.StabilisationBall

end
