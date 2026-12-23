/-
Residues at moving points of the fibres of a family.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ExpansionZero
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueLimit
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Embedding

/-!
# Residues in common coordinates

Let surfaces `X` and `Y a` in one space have a common coordinate near a point of `X`, and let maps
from `X` to the `Y a` tend to the inclusion.  Then the coordinates of the `Y a` follow that of `X`.
So if differentials converge, then so do their residues at points `y a` that tend to the given one,
with poles `(T - T (y a)) ^ (-k)` for a function `T` on the space.

## Main results

* `StableMappingClass.Moduli.IsCommonChart.exists_isCoordinateLimit`
* `StableMappingClass.Moduli.tendsto_residueAt`
* `StableMappingClass.Moduli.IsCommonChart.tendsto_taylorResidue`
-/

open Filter Set Topology Metric RiemannSurface
open GromovWitten (residueAt tendstoLocallyUniformlyOn_of_tendsto)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace IsCommonChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E} {h : ∀ a, X → Y a} {O : Set E} {u : E → ℂ}
  {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} {x : X}

/-- **Common coordinates follow each other** by maps that tend to the inclusion. -/
theorem exists_isCoordinateLimit (hc : IsCommonChart l i j O u z φ) (hx : x ∈ z.source)
    (hh : ∀ᶠ x' in 𝓝 x, TendsToInclusion l i j h x') : ∃ r, IsCoordinateLimit l h z (z x) r φ := by
  have hzs := (z.continuousAt_symm (z.map_source hx)).tendsto
  rw [z.left_inv hx] at hzs
  obtain ⟨pa, ha, V, hV, hO⟩ := eventually_prod_iff.1
    (hh.self_of_nhds.tendsto.eventually (hc.isOpen.mem_nhds (hc.mem_of_mem x hx)))
  obtain ⟨pb, hb, W, hW, ht⟩ := eventually_prod_iff.1 (hc.tendsto_symm x hx univ univ_mem)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.eventually_iff.1
    ((z.open_target.eventually_mem (z.map_source hx)).and (hW.and (hzs.eventually (hh.and hV))))
  have hT : ∀ w ∈ closedBall (z x) r, TendsToId l (fun a w => φ a (h a (z.symm w))) w :=
    fun w hw => by
      have h1 := (hrs hw).2.2.1.tendsToId hc (z.map_target (hrs hw).1)
      rwa [z.right_inv (hrs hw).1] at h1
  refine ⟨r, hc.mem_atlas, hr, fun w hw => (hrs hw).1, ?_, ?_⟩
  · have h1 : ∀ᶠ p in l ×ˢ 𝓝ˢ (closedBall (z x) (r / 2)),
        ∃ w ∈ ball (z x) r, φ p.1 (h p.1 (z.symm w)) = p.2 := by
      simp only [(isCompact_closedBall (z x) (r / 2)).prod_nhdsSet_eq_biSup, eventually_iSup]
      exact fun w hw => (hT w (closedBall_subset_closedBall (half_le_self hr.le) hw)
        ).eventually_exists_apply_eq (isOpen_ball.mem_nhds
          (closedBall_subset_ball (half_lt_self hr) hw))
    obtain ⟨pc, hc', W', hW', h2⟩ := eventually_prod_iff.1 h1
    filter_upwards [ha, hb, hc', hc.eventually_chart] with a ha hb hc' ⟨h3, h4, _⟩
    have hs : ∀ w ∈ ball (z x) r, h a (z.symm w) ∈ (φ a).source := fun w hw =>
      h4 ▸ hO ha (hrs (ball_subset_closedBall hw)).2.2.2
    have hb' : ball (z x) (r / 2) ⊆ closedBall (z x) r :=
      (ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall
    refine ⟨h3, hs, fun w hw => (ht hb (hrs (hb' hw)).2.1).1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hvw⟩ := h2 hc' (subset_of_mem_nhdsSet hW' (ball_subset_closedBall hw))
    exact ⟨_, mem_image_of_mem _ hv,
      ((φ a).left_inv (hs v hv)).symm.trans (congrArg (φ a).symm hvw)⟩
  · exact ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (z x) r)).1 (tendstoLocallyUniformlyOn_of_tendsto continuousOn_id
        fun w hw => (hT w hw).tendsto)).mono ball_subset_closedBall

end IsCommonChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {Y : ℕ → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] [∀ a, RiemannSurface (Y a)] {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E} {h : ∀ a, X → Y a} {x : X} {B : Set X}

/-- **Residues at moving points converge**: the points `y a` tend to `x` in the space `E`, and the
poles are given by a function on `E` that is a coordinate near `x`. -/
theorem tendsto_residueAt {θ : ∀ a, atlas ℂ (Y a) → ℂ → ℂ} {θ₀ : atlas ℂ X → ℂ → ℂ}
    (H : TendsToForm atTop h B θ θ₀) (hh : ∀ᶠ v in 𝓝 x, TendsToInclusion atTop i j h v)
    {U : ∀ a, Set (Y a)} {U₀ : Set X} (hθ : ∀ a, θ a ∈ formsOn (U a)) (hθ₀ : θ₀ ∈ formsOn U₀)
    (hU₀ : ∀ᶠ v in 𝓝 x, v ∈ U₀ \ B) (hU : ∀ᶠ p in atTop ×ˢ 𝓝 x, h p.1 p.2 ∈ U p.1) {T : E → ℂ}
    (hT₀ : ∀ᶠ v in 𝓝 x, ContinuousAt T (i v) ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v => T (i v)) v)
    (hd : deriv ((fun v => T (i v)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) {O : Set E}
    (hO : O ∈ 𝓝 (i x)) (hT : ∀ᶠ a in atTop, ∀ y, j a y ∈ O →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => T (j a y)) y) {y : ∀ a, Y a}
    (hy : Tendsto (fun a => j a (y a)) atTop (𝓝 (i x))) (k : ℕ) :
    Tendsto (fun a => residueAt
      (fun e w => θ a e w / (T (j a (e.1.symm w)) - T (j a (y a))) ^ (k + 1)) (y a)) atTop
      (𝓝 (residueAt (fun e w => θ₀ e w / (T (i (e.1.symm w)) - T (i x)) ^ (k + 1)) x)) := by
  obtain ⟨O', u, z, φ, hc, hx, -⟩ := hh.self_of_nhds.exists_chart
  obtain ⟨r, hr⟩ := hc.exists_isCoordinateLimit hx hh
  obtain ⟨pa, ha, W, hW, h1⟩ :=
    eventually_prod_iff.1 (hU.and (hh.self_of_nhds.tendsto.eventually hO))
  obtain ⟨V, hV, hVh⟩ := (hU₀.and (hh.and (hT₀.and hW))).exists_mem
  refine H.tendsto_residueAt hθ hθ₀ hV (fun v hv => (hVh v hv).1)
    (ha.mono fun a ha v hv => (h1 ha (hVh v hv).2.2.2).1) hx hr (T := fun a y => T (j a y))
    (T₀ := fun v => T (i v)) ?_ (fun v hv => (hVh v hv).2.2.1.2)
    (fun v hv => (hVh v hv).2.2.1.1.tendsto.comp (hVh v hv).2.1.tendsto) hd (fun N hN => ?_) k
  · filter_upwards [hT, ha] with a h3 h4 v hv using h3 _ (h1 h4 (hVh v hv).2.2.2).2
  · obtain ⟨P, hP, h2⟩ := hh.self_of_nhds.exists_nhds_image hN
    filter_upwards [h2, hy.eventually hP] with a h3 h4 using h3 _ h4

open GromovWitten.FixedMaps in
/-- **The expansions of converging differentials converge**, for differentials with values in the
pull back of a line bundle on the sphere, in a common coordinate `T`. -/
theorem IsCommonChart.tendsto_taylorResidue {κ : Type*} {κ' : ℕ → Type*} {node : κ → X × X}
    {node' : ∀ a, κ' a → Y a × Y a} {f : X → OnePoint ℂ} {F : ∀ a, Y a → OnePoint ℂ} {m : ℤ}
    {θ : ∀ a, Bool → atlas ℂ (Y a) → ℂ → ℂ} {θ₀ : Bool → atlas ℂ X → ℂ → ℂ} {b : Bool} {O : Set E}
    {T : E → ℂ} {z : OpenPartialHomeomorph X ℂ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ}
    (hc : IsCommonChart atTop i j O T z φ) (hx : x ∈ z.source)
    (hh : ∀ᶠ v in 𝓝 x, TendsToInclusion atTop i j h v)
    (H : TendsToForm atTop h B (fun a => θ a b) (θ₀ b))
    (hθ : ∀ a, θ a ∈ lineForms (node' a) (F a) m) (hθ₀ : θ₀ ∈ lineForms node f m)
    (hB : ∀ᶠ v in 𝓝 x, v ∉ B)
    (hf : ∀ᶠ v in 𝓝 x, v ∉ branches node ∧ f v ≠ framePole b)
    (hF : ∀ᶠ p in atTop ×ˢ 𝓝 x,
      h p.1 p.2 ∉ branches (node' p.1) ∧ F p.1 (h p.1 p.2) ≠ framePole b) {y : ∀ a, Y a}
    (hy : Tendsto (fun a => j a (y a)) atTop (𝓝 (i x))) (k : ℕ) :
    Tendsto (fun a => taylorResidue b (fun y => T (j a y)) k (y a) (θ a)) atTop
      (𝓝 (taylorResidue b (fun v => T (i v)) k x θ₀)) := by
  have hz (v) (hv : v ∈ z.source) : (fun v => T (i v)) =ᶠ[𝓝 v] z := by
    filter_upwards [z.open_source.mem_nhds hv] with v hv using (hc.apply_eq v hv).symm
  refine tendsto_residueAt H hh (fun a => (hθ a).1 b) (hθ₀.1 b) ?_ ?_ (T := T) ?_ ?_
    (hc.isOpen.mem_nhds (hc.mem_of_mem x hx)) ?_ hy k
  · filter_upwards [hB, hf] with v h1 h2
    exact ⟨by simpa [not_or] using h2, h1⟩
  · filter_upwards [hF] with p hp
    simpa [not_or] using hp
  · filter_upwards [z.open_source.mem_nhds hx] with v hv
    exact ⟨hc.continuousOn.continuousAt (hc.isOpen.mem_nhds (hc.mem_of_mem v hv)),
      ((contMDiffAt_of_mem_maximalAtlas hc.mem_atlas hv).mdifferentiableAt (by simp)
        ).congr_of_eventuallyEq (hz v hv)⟩
  · have h1 : (fun v => T (i v)) ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
        z ∘ (chartAt ℂ x).symm := by
      have h2 := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
      rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
      exact h2.eventually (hz x hx)
    rw [h1.deriv_eq]
    exact deriv_coordinate_ne_zero (IsManifold.chart_mem_maximalAtlas x) hc.mem_atlas
      (mem_chart_source ℂ x) hx
  · filter_upwards [hc.eventually_chart] with a ⟨h1, h2, h3⟩ y hy
    have hys : y ∈ (φ a).source := h2 ▸ hy
    refine ((contMDiffAt_of_mem_maximalAtlas h1 hys).mdifferentiableAt (by simp)
      ).congr_of_eventuallyEq ?_
    filter_upwards [(φ a).open_source.mem_nhds hys] with y hy using (h3 y hy).symm

end StableMappingClass.Moduli
