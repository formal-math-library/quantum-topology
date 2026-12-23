/-
Isotopies of curve diagrams under an embedding of marked surfaces.
-/
import Canon.Lemmas.Links2.MarkedSurface.Embedding
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedTools
import Canon.Lemmas.MarkedSurface.Moves.ConeAssembly
import Canon.Lemmas.MarkedSurface.Moves.ConeChart
import Canon.Lemmas.MarkedSurface.Moves.Fragmentation
import Canon.Lemmas.MarkedSurface.Moves.VertexCharts
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# Isotopies of curve diagrams under an embedding of marked surfaces

An isotopy of the compact surface `S` need not extend to a surface `T` in which `S` is embedded.
But it moves a curve diagram without crossings by crosscut moves, each of which happens in a disc,
and by a homeomorphism supported near the marked points, which is isotopic to the identity there by
the Alexander trick.  So the images in `T` of isotopic diagrams without crossings are isotopic.  By
resolving crossings, the images in `T` of any two isotopic diagrams have the same class in the skein
algebra, and the embedding carries all relations of the skein algebra of `S` to relations that hold
in the one of `T`.

## Main results

* `Published2.MarkedSurface.exists_isotopy_of_isConeModel`: the Alexander trick on a convex cone.
* `Published2.MarkedSurface.ambientIsotopic_image`: isotopy extension for simple diagrams.
* `Published2.MarkedSurface.mk_image_eq_of_ambientIsotopic`: the class of the image depends only on
  the isotopy class.
* `Published2.MarkedSurface.rename_mem_span_skeinRelators`: the relations of the skein algebra.
-/

open Set Topology Filter

namespace Published2.MarkedSurface

open _root_.MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {h : S → T} {M : Set S} {N : Set T}

/-- The image of a crosscut move is a crosscut move. -/
theorem isCrosscutMove_image [CompactSpace S] [T2Space T] (hh : IsMarkedEmbedding M N h)
    (hpl : ∀ e : OpenPartialHomeomorph S ℂ, IsOpen (h '' e.source)) {B C L L' : Set S}
    (hL : IsCrosscutMove M B C L L') : IsCrosscutMove N (h '' B) (h '' C) (h '' L) (h '' L') := by
  have hi := hh.isEmbedding.injective
  have hc := hh.isEmbedding.continuous
  obtain ⟨e, he⟩ := hL.chart
  obtain ⟨U, hU, hCU, hLU⟩ := hL.eqOn
  obtain ⟨a, b, hab, hLC, hσ, hσ'⟩ := hL.arcs
  have ha : a ∈ L ∩ C := hLC ▸ mem_insert a {b}
  obtain ⟨e', hs, -, -⟩ := exists_chart_image hh.isEmbedding e
    ⟨a, he (hL.isDisk.circle_subset_disc ha.2)⟩ (hpl e)
  refine ⟨isDisk_image hh.isEmbedding hL.isDisk, ⟨e', hs ▸ image_mono he⟩, ?_,
    ⟨(h '' Uᶜ)ᶜ, ((hU.isClosed_compl.isCompact.image hc).isClosed).isOpen_compl, ?_, ?_⟩,
    ⟨h a, h b, hi.ne hab, ?_, ?_, ?_⟩, transverse_image hh hpl hL.transverse⟩
  · rw [disjoint_iff_inter_eq_empty, image_inter_marked hh, hL.disjoint.inter_eq, image_empty]
  · rintro y (⟨x, hx, rfl⟩ | hy) ⟨z, hz, hzy⟩
    · exact hz (hi hzy ▸ hCU (Or.inl hx))
    · exact hz (hCU (Or.inr fun hzB => hy ⟨z, hzB, hzy⟩))
  · have key (X : Set S) : h '' X ∩ (h '' Uᶜ)ᶜ = h '' (X ∩ U) := by
      rw [← sdiff_eq, ← image_sdiff hi, sdiff_compl]
    rw [key, key, hLU]
  · rw [← image_inter hi, hLC, image_pair]
  · rw [← image_inter hi]
    exact hσ.image hc.continuousOn hi.injOn
  · rw [← image_inter hi]
    exact hσ'.image hc.continuousOn hi.injOn

/-- A crosscut move changes a set by an ambient isotopy. -/
theorem ambientIsotopic_of_isCrosscutMove [T2Space S] {B C L L' : Set S}
    (hL : IsCrosscutMove M B C L L') : AmbientIsotopic M L L' := by
  obtain ⟨e, he⟩ := hL.chart
  obtain ⟨u, hu, rfl⟩ := hL.exists_homeomorph
  exact hL.isDisk.ambientIsotopic_image (hL.isDisk.isOpen_diff_of_subset_source e he)
    (by rw [hL.disjoint.inter_eq]; exact empty_subset _) u hu L

/-! ### Near the marked points -/

/-- A homeomorphism of a cone that fixes every point off the open unit disc maps the closed unit
disc into itself. -/
theorem norm_apply_le_one {Y : Type*} {ι : Y → ℂ} {H : Y → Y} (hi : Function.Injective H)
    (hH : ∀ y, 1 ≤ ‖ι y‖ → H y = y) {y : Y} (hy : ‖ι y‖ ≤ 1) : ‖ι (H y)‖ ≤ 1 := by
  by_contra h
  rw [hi (hH _ (not_le.1 h).le)] at h
  exact h hy

/-- **The Alexander trick on a cone.**  A homeomorphism of a convex cone in the plane that fixes
every point off the open unit disc is isotopic to the identity, through homeomorphisms with this
property that fix the apex if the given one does. -/
theorem exists_isotopy_of_isConeModel {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}
    (hι : IsConeModel ι) (H : Y ≃ₜ Y) (hH : ∀ y, 1 ≤ ‖ι y‖ → H y = y) :
    ∃ G G' : unitInterval → Y → Y, Continuous (fun x : unitInterval × Y => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t z, G' t (G t z) = z) ∧ (∀ t z, G t (G' t z) = z) ∧
      (∀ t z, 1 ≤ ‖ι z‖ → G t z = z) ∧ (∀ z, G 0 z = z) ∧ (∀ z, G 1 z = H z) ∧
      ∀ z, ι z = 0 → H z = z → ∀ t, G t z = z := by
  classical
  have hinj := hι.isClosedEmbedding.injective
  have hind := hι.isClosedEmbedding.isInducing
  choose σ hσ using fun (c : ℝ) (hc : 0 < c) => hι.exists_homeomorph_smul hc
  have hσ' {c : ℝ} (hc : 0 < c) (y : Y) : ι ((σ c hc).symm y) = c⁻¹ • ι y := by
    rw [eq_inv_smul_iff₀ hc.ne', ← hσ c hc, Homeomorph.apply_symm_apply]
  let F (H : Y ≃ₜ Y) (t : unitInterval) (y : Y) : Y :=
    if ht : 0 < (t : ℝ) then σ t ht (H ((σ t ht).symm y)) else y
  have hpos {t : unitInterval} (ht : 0 < (t : ℝ)) (H : Y ≃ₜ Y) (y : Y) :
      F H t y = σ t ht (H ((σ t ht).symm y)) := dif_pos ht
  have hzero {t : unitInterval} (ht : ¬ 0 < (t : ℝ)) (H : Y ≃ₜ Y) (y : Y) : F H t y = y :=
    dif_neg ht
  have hoff (H : Y ≃ₜ Y) (hH : ∀ y, 1 ≤ ‖ι y‖ → H y = y) {t : unitInterval} {y : Y}
      (hy : (t : ℝ) ≤ ‖ι y‖) : F H t y = y := by
    by_cases ht : 0 < (t : ℝ)
    · rw [hpos ht, hH, Homeomorph.apply_symm_apply]
      rw [hσ' ht, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
      exact (one_le_inv_mul₀ ht).2 hy
    · exact hzero ht H y
  have hdist (H : Y ≃ₜ Y) (hH : ∀ y, 1 ≤ ‖ι y‖ → H y = y) (t : unitInterval) (y : Y) :
      dist (ι (F H t y)) (ι y) ≤ 2 * t := by
    by_cases hy : (t : ℝ) ≤ ‖ι y‖
    · rw [hoff H hH hy, dist_self]
      exact mul_nonneg zero_le_two t.2.1
    · have ht : 0 < (t : ℝ) := (norm_nonneg _).trans_lt (not_le.1 hy)
      have h1 : ‖ι (H ((σ t ht).symm y))‖ ≤ 1 := by
        refine norm_apply_le_one H.injective hH ?_
        rw [hσ' ht, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
        exact (inv_mul_le_one₀ ht).2 (not_le.1 hy).le
      rw [hpos ht, hσ, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht.le, two_mul]
      exact add_le_add (mul_le_of_le_one_right ht.le h1) (not_le.1 hy).le
  have hcont (H : Y ≃ₜ Y) (hH : ∀ y, 1 ≤ ‖ι y‖ → H y = y) :
      Continuous fun x : unitInterval × Y => F H x.1 x.2 := by
    refine hind.continuous_iff.2 (continuous_iff_continuousAt.2 fun ⟨t₀, y₀⟩ => ?_)
    have hval : ContinuousAt (fun x : unitInterval × Y => (x.1 : ℝ)) (t₀, y₀) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    by_cases ht₀ : 0 < (t₀ : ℝ)
    · have hU : {x : unitInterval × Y | 0 < (x.1 : ℝ)} ∈ 𝓝 (t₀, y₀) :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).mem_nhds ht₀
      let s (x : unitInterval × Y) : Y := if hx : 0 < (x.1 : ℝ) then (σ x.1 hx).symm x.2 else x.2
      have hs : ContinuousAt s (t₀, y₀) := by
        refine hind.continuousAt_iff.2 (ContinuousAt.congr (f := fun x : unitInterval × Y =>
          (x.1 : ℝ)⁻¹ • ι x.2) ?_ ?_)
        · exact (hval.inv₀ ht₀.ne').smul (hind.continuous.comp continuous_snd).continuousAt
        · filter_upwards [hU] with x hx
          simp only [Function.comp_apply, s]
          rw [dif_pos hx, hσ' hx]
      refine ContinuousAt.congr (f := fun x : unitInterval × Y => (x.1 : ℝ) • ι (H (s x))) ?_ ?_
      · exact hval.smul ((hind.continuous.comp H.continuous).continuousAt.comp hs)
      · filter_upwards [hU] with x hx
        simp only [Function.comp_apply, s]
        rw [hpos hx, dif_pos hx, hσ]
    · have ht₀' : (t₀ : ℝ) = 0 := le_antisymm (not_lt.1 ht₀) t₀.2.1
      change Tendsto _ _ (𝓝 (ι (F H t₀ y₀)))
      rw [hzero ht₀]
      have h1 : Tendsto (fun x : unitInterval × Y => ι x.2) (𝓝 (t₀, y₀)) (𝓝 (ι y₀)) :=
        (hind.continuous.comp continuous_snd).tendsto _
      have h2 : Tendsto (fun x : unitInterval × Y => 2 * (x.1 : ℝ)) (𝓝 (t₀, y₀)) (𝓝 0) := by
        simpa only [ht₀', mul_zero] using hval.tendsto.const_mul 2
      refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) h2)
      rw [dist_comm]
      exact hdist H hH x.1 x.2
  have hH' (y : Y) (hy : 1 ≤ ‖ι y‖) : H.symm y = y := by rw [H.symm_apply_eq, hH y hy]
  have hinv (H : Y ≃ₜ Y) (t : unitInterval) (y : Y) : F H.symm t (F H t y) = y := by
    by_cases ht : 0 < (t : ℝ)
    · simp only [hpos ht, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
    · simp only [hzero ht]
  refine ⟨F H, F H.symm, hcont H hH, fun t => (hcont H.symm hH').comp (Continuous.prodMk_right t),
    hinv H, hinv H.symm, fun t z hz => hoff H hH (t.2.2.trans hz), hzero (lt_irrefl _) H, ?_, ?_⟩
  · intro z
    have h1 : (0 : ℝ) < ((1 : unitInterval) : ℝ) := zero_lt_one
    have h2 (y : Y) : σ _ h1 y = y := hinj (by rw [hσ]; exact one_smul ℝ _)
    rw [hpos h1, h2, (σ _ h1).symm_apply_eq.2 (h2 z).symm]
  · intro z hz hHz t
    by_cases ht : 0 < (t : ℝ)
    · have h2 : σ _ ht z = z := hinj (by rw [hσ, hz, smul_zero])
      rw [hpos ht, (σ _ ht).symm_apply_eq.2 h2.symm, hHz, h2]
    · exact hzero ht H z

/-- A partial homeomorphism from an open set to itself that fixes every point off a closed subset
extends by the identity. -/
theorem exists_homeomorph_glue {Y : Type*} [TopologicalSpace Y] {U B : Set Y} (hU : IsOpen U)
    (hB : IsClosed B) (hBU : B ⊆ U) {φ ψ : Y → Y} (hφ : ContinuousOn φ U) (hψ : ContinuousOn ψ U)
    (hφU : MapsTo φ U U) (hψU : MapsTo ψ U U) (hψφ : ∀ y ∈ U, ψ (φ y) = y)
    (hφψ : ∀ y ∈ U, φ (ψ y) = y) (hφB : ∀ y ∈ U, y ∉ B → φ y = y) :
    ∃ u : Y ≃ₜ Y, (∀ y ∈ U, u y = φ y) ∧ ∀ y, y ∉ U → u y = y := by
  classical
  have hψB (y : Y) (hy : y ∈ U) (hyB : y ∉ B) : ψ y = y := by
    rw [← hφB y hy hyB, hψφ y hy, hφB y hy hyB]
  have hc {φ : Y → Y} (hφ : ContinuousOn φ U) (hφB : ∀ y ∈ U, y ∉ B → φ y = y) :
      Continuous fun y => if y ∈ U then φ y else y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · refine (hφ.continuousAt (hU.mem_nhds hy)).congr ?_
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (if_pos hz).symm
    · refine continuousAt_id.congr ?_
      filter_upwards [hB.isOpen_compl.mem_nhds fun h => hy (hBU h)] with z hz
      by_cases hzU : z ∈ U
      · exact ((if_pos hzU).trans (hφB z hzU hz)).symm
      · exact (if_neg hzU).symm
  refine ⟨{ toFun := fun y => if y ∈ U then φ y else y
            invFun := fun y => if y ∈ U then ψ y else y
            left_inv := fun y => ?_
            right_inv := fun y => ?_
            continuous_toFun := hc hφ hφB
            continuous_invFun := hc hψ hψB }, fun y hy => if_pos hy, fun y hy => if_neg hy⟩
  · by_cases hy : y ∈ U
    · simp only [if_pos hy, if_pos (hφU hy), hψφ y hy]
    · simp only [if_neg hy]
  · by_cases hy : y ∈ U
    · simp only [if_pos hy, if_pos (hψU hy), hφψ y hy]
    · simp only [if_neg hy]

/-- **One disc.**  Let `D` be the open unit disc of a chart at `v` in a cone, and `G` a
homeomorphism that maps `D` onto itself, fixes `v` and is the identity on `D` off a compact subset.
Then there is an isotopy of `T` that ends, on the image of `D`, with the homeomorphism that
corresponds to `G`, and with the identity elsewhere. -/
theorem exists_homeomorph_disc [T2Space T] {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}
    (hι : IsConeModel ι) (hh : IsEmbedding h) {e : OpenPartialHomeomorph S Y}
    (he : ι ⁻¹' Metric.closedBall 0 1 ⊆ e.target) (ho : IsOpen (h '' e.source)) {v : S}
    (hv : v ∈ e.source) (hv0 : ι (e v) = 0) (hN : ∀ x ∈ e.source, h x ∈ N → x = v) {D : Set S}
    (hD : D = {x | x ∈ e.source ∧ ‖ι (e x)‖ < 1}) {G : S ≃ₜ S} (hGv : G v = v) (hGD : G '' D = D)
    {B : Set S} (hB : IsCompact B) (hBD : B ⊆ D) (hGB : ∀ x ∈ D, x ∉ B → G x = x) :
    ∃ u : T ≃ₜ T, (∀ A : Set T, AmbientIsotopic N A (u '' A)) ∧ (∀ x ∈ D, u (h x) = h (G x)) ∧
      ∀ y, y ∉ h '' D → u y = y := by
  have hιc := hι.isClosedEmbedding.continuous
  have : T2Space Y := hι.isClosedEmbedding.isEmbedding.t2Space
  have hGD₁ {x : S} (hx : x ∈ D) : G x ∈ D := hGD ▸ mem_image_of_mem G hx
  have hGD₂ {x : S} (hx : x ∈ D) : G.symm x ∈ D := by
    rw [← hGD] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [G.symm_apply_apply]
  have hDe : D ⊆ e.source := fun x hx => by
    rw [hD] at hx
    exact hx.1
  -- the disc in the chart
  let U : Set Y := ι ⁻¹' Metric.ball 0 1
  have hUe {y : Y} (hy : y ∈ U) : y ∈ e.target := he (Metric.ball_subset_closedBall hy)
  have hUD {y : Y} (hy : y ∈ U) : e.symm y ∈ D := by
    rw [hD]
    refine ⟨e.map_target (hUe hy), ?_⟩
    rw [e.right_inv (hUe hy)]
    exact mem_ball_zero_iff.1 hy
  have hDU {x : S} (hx : x ∈ D) : e x ∈ U := by
    rw [hD] at hx
    exact mem_ball_zero_iff.2 hx.2
  have hc (G : S ≃ₜ S) (hG : ∀ x ∈ D, G x ∈ D) : ContinuousOn (fun y => e (G (e.symm y))) U :=
    e.continuousOn.comp (G.continuous.comp_continuousOn (e.continuousOn_symm.mono fun _ => hUe))
      fun y hy => hDe (hG _ (hUD hy))
  obtain ⟨H, hHU, hH⟩ := exists_homeomorph_glue (U := U) (B := e '' B)
    (φ := fun y => e (G (e.symm y))) (ψ := fun y => e (G.symm (e.symm y)))
    (Metric.isOpen_ball.preimage hιc)
    (hB.image_of_continuousOn (e.continuousOn.mono (hBD.trans hDe))).isClosed
    (by rintro _ ⟨x, hx, rfl⟩; exact hDU (hBD hx)) (hc G fun _ => hGD₁) (hc G.symm fun _ => hGD₂)
    (fun y hy => hDU (hGD₁ (hUD hy))) (fun y hy => hDU (hGD₂ (hUD hy)))
    (fun y hy => by
      simp only [e.left_inv (hDe (hGD₁ (hUD hy))), G.symm_apply_apply, e.right_inv (hUe hy)])
    (fun y hy => by
      simp only [e.left_inv (hDe (hGD₂ (hUD hy))), G.apply_symm_apply, e.right_inv (hUe hy)])
    fun y hy hyB => by
      simp only [hGB _ (hUD hy) fun h => hyB ⟨_, h, e.right_inv (hUe hy)⟩, e.right_inv (hUe hy)]
  have hHoff (y : Y) (hy : 1 ≤ ‖ι y‖) : H y = y := hH y fun h => hy.not_gt (mem_ball_zero_iff.1 h)
  have hHD {x : S} (hx : x ∈ D) : H (e x) = e (G x) := by rw [hHU _ (hDU hx), e.left_inv (hDe hx)]
  -- the isotopy, implanted in `T`
  obtain ⟨K, K', hK, hK', hl, hr, hoff, h0, h1, hfix⟩ := exists_isotopy_of_isConeModel hι H hHoff
  obtain ⟨e', hs, ht, he'⟩ := exists_chart_image hh e ⟨v, hv⟩ ho
  have hvD : v ∈ D := by
    rw [hD]
    exact ⟨hv, by rw [hv0, norm_zero]; exact one_pos⟩
  obtain ⟨u, hu, huoff, huon⟩ := exists_homeomorph_of_chart_isotopy e' (M := N)
    (hι.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1)) (ht ▸ he) K K' hK hK' hl hr
    (fun t z hz => hoff t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le) h0 (by
      rintro y ⟨hy, hyN⟩ t
      rw [hs] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [he' x hx, hN x hx hyN]
      exact hfix _ hv0 ((hHD hvD).trans (congrArg e hGv)) t)
  refine ⟨u, hu, fun x hx => ?_, fun y hy => ?_⟩
  · have hGx := hDe (hGD₁ hx)
    rw [huon _ (hs ▸ mem_image_of_mem h (hDe hx)), he' x (hDe hx), h1, hHD hx, ← he' _ hGx]
    exact e'.left_inv (hs ▸ mem_image_of_mem h hGx)
  · by_cases hy' : y ∈ e'.source
    · rw [huon y hy']
      rw [hs] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      rw [he' x hx, h1, hHoff, ← he' x hx]
      · exact e'.left_inv (hs ▸ mem_image_of_mem h hx)
      · by_contra h'
        exact hy ⟨x, by rw [hD]; exact ⟨hx, not_le.1 h'⟩, rfl⟩
    · refine huoff y ?_
      rintro ⟨z, hz, rfl⟩
      exact hy' (e'.map_target (ht ▸ he hz))

/-- **Near the marked points.**  A homeomorphism of `S` that fixes the marked points and is
supported near them changes the image of a simple diagram in `T` by an ambient isotopy. -/
theorem exists_isOpen_forall_ambientIsotopic [T2Space S] [T2Space T] (hh : IsMarkedEmbedding M N h)
    (hM : M.Finite) {L : Set S} (hL : IsSimpleDiagram M L) :
    ∃ W : Set S, IsOpen W ∧ M ⊆ W ∧ ∀ G : S ≃ₜ S, (∀ x ∈ M, G x = x) →
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) →
        AmbientIsotopic N (h '' L) (h '' (G '' L)) := by
  classical
  have hW₀ : IsOpen (h ⁻¹' interior (range h)) :=
    isOpen_interior.preimage hh.isEmbedding.continuous
  have hMW₀ : M ⊆ h ⁻¹' interior (range h) := image_subset_iff.1 hh.image_subset_interior
  let V : Finset S := (hM.inter_of_left L).toFinset
  have hV {v : S} : v ∈ V ↔ v ∈ M ∧ v ∈ L := (Set.Finite.mem_toFinset _).trans Iff.rfl
  obtain ⟨Ω, c, dirs, hdis, hΩ⟩ := hL.exists_vertexCharts hM hW₀ hMW₀ V fun v hv => (hV.1 hv).2
  -- the charts, with values in a cone
  have hchart {v : S} (hv : v ∈ V) : ∃ (Y : Type) (_ : TopologicalSpace Y) (ι : Y → ℂ)
      (e : OpenPartialHomeomorph S Y), IsConeModel ι ∧ e.source = Ω v ∧
        (∀ x ∈ Ω v, ι (e x) = c v x) ∧ ι ⁻¹' Metric.closedBall 0 1 ⊆ e.target := by
    have h13 : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.closedBall 0 3 :=
      Metric.closedBall_subset_closedBall (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, ⟨e, hs, he, ht⟩ | ⟨-, -, e, hs, he, ht⟩⟩ := hΩ v hv
    · exact ⟨ℂ, inferInstance, id, e, isConeModel_id, hs, he, h13.trans ht⟩
    · exact ⟨halfPlane, inferInstance, _, e, isConeModel_val, hs, he, fun z hz =>
        ht (mem_closedBall_zero_iff.1 (h13 hz))⟩
  let D (v : S) : Set S := {x | x ∈ Ω v ∧ ‖c v x‖ < 1}
  let D' (v : S) : Set S := {x | x ∈ Ω v ∧ ‖c v x‖ ≤ 1}
  have hDD' (v : S) : D v ⊆ D' v := fun x hx => ⟨hx.1, hx.2.le⟩
  have hvD {v : S} (hv : v ∈ V) : v ∈ D v :=
    ⟨(hΩ v hv).1, by rw [(hΩ v hv).2.1, norm_zero]; exact one_pos⟩
  have hdisD {v w : S} (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w) : Disjoint (D v) (D w) :=
    (hdis v hv w hw hvw).mono (fun _ hx => hx.1) fun _ hx => hx.1
  have hD'c {v : S} (hv : v ∈ V) : IsCompact (D' v) := by
    obtain ⟨Y, _, ι, e, hι, hs, he, ht⟩ := hchart hv
    convert (hι.isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall 0 1)).image_of_continuousOn (e.continuousOn_symm.mono ht) using 1
    ext x
    constructor
    · rintro ⟨hx, hx1⟩
      exact ⟨e x, mem_closedBall_zero_iff.2 ((he x hx).symm ▸ hx1), e.left_inv (hs ▸ hx)⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' := hs ▸ e.map_target (ht hy)
      exact ⟨hy', by rw [← he _ hy', e.right_inv (ht hy)]; exact mem_closedBall_zero_iff.1 hy⟩
  have hDo {v : S} (hv : v ∈ V) : IsOpen (D v) := by
    obtain ⟨Y, _, ι, e, hι, hs, he, ht⟩ := hchart hv
    convert e.isOpen_inter_preimage
      (Metric.isOpen_ball.preimage hι.isClosedEmbedding.continuous) using 1
    ext x
    constructor
    · rintro ⟨hx, hx1⟩
      exact ⟨hs ▸ hx, mem_ball_zero_iff.2 ((he x hx).symm ▸ hx1)⟩
    · rintro ⟨hx, hx1⟩
      rw [hs] at hx
      exact ⟨hx, (he x hx) ▸ mem_ball_zero_iff.1 hx1⟩
  have hDp {v : S} (hv : v ∈ V) : IsPreconnected (D v) := by
    obtain ⟨Y, _, ι, e, hι, hs, he, ht⟩ := hchart hv
    have ht' := (preimage_mono (f := ι) Metric.ball_subset_closedBall).trans ht
    convert (hι.isPreconnected_preimage (convex_ball 0 1)).image _
      (e.continuousOn_symm.mono ht') using 1
    ext x
    constructor
    · rintro ⟨hx, hx1⟩
      exact ⟨e x, mem_ball_zero_iff.2 ((he x hx).symm ▸ hx1), e.left_inv (hs ▸ hx)⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' := hs ▸ e.map_target (ht' hy)
      exact ⟨hy', by rw [← he _ hy', e.right_inv (ht' hy)]; exact mem_ball_zero_iff.1 hy⟩
  -- the open set round the marked points
  let W' : Set S := (L ∪ ⋃ v ∈ V, D' v)ᶜ
  have hW' : IsOpen W' := (hL.1.isCompact.isClosed.union
    (V.finite_toSet.isClosed_biUnion fun v hv => (hD'c hv).isClosed)).isOpen_compl
  refine ⟨(⋃ v ∈ V, D v) ∪ W', (isOpen_biUnion fun v hv => hDo hv).union hW', fun x hx => ?_, ?_⟩
  · by_cases hxL : x ∈ L
    · exact Or.inl (mem_iUnion₂.2 ⟨x, hV.2 ⟨hx, hxL⟩, hvD (hV.2 ⟨hx, hxL⟩)⟩)
    · refine Or.inr (not_or.2 ⟨hxL, fun h' => ?_⟩)
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 h'
      exact hxL ((hΩ v hv).2.2.1 ⟨hxv.1, hx⟩ ▸ (hV.1 hv).2)
  rintro G hGM ⟨A, hA, hAW, hGA⟩
  -- the homeomorphism maps each disc onto itself
  have hGD {v : S} (hv : v ∈ V) : G '' D v = D v := by
    let E : Option S → Set S := fun i => i.elim W' D
    refine image_eq_of_isPreconnected (ι := Option S) (I := insert none (some '' (V : Set S)))
      (D := E) hGA ?_ ?_ (fun x hx => ?_) (i := some v) (Or.inr ⟨v, hv, rfl⟩) (hDp hv) (hvD hv)
      (hGM v (hV.1 hv).1)
    · rintro _ (rfl | ⟨w, hw, rfl⟩)
      · exact hW'
      · exact hDo hw
    · have hWD {w : S} (hw : w ∈ V) : Disjoint W' (D w) := disjoint_left.2 fun x hx hxw =>
        hx (Or.inr (mem_iUnion₂.2 ⟨w, hw, hDD' w hxw⟩))
      rintro _ (rfl | ⟨w, hw, rfl⟩) _ (rfl | ⟨w', hw', rfl⟩) hne
      · exact absurd rfl hne
      · exact hWD hw'
      · exact (hWD hw).symm
      · exact hdisD hw hw' fun h' => hne (congrArg some h')
    · obtain hx | hx := hAW hx
      · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
        exact mem_iUnion₂.2 ⟨some w, Or.inr ⟨w, hw, rfl⟩, hxw⟩
      · exact mem_iUnion₂.2 ⟨none, Or.inl rfl, hx⟩
  have hAD {v : S} (hv : v ∈ V) : A ∩ D' v ⊆ D v := fun x hx => by
    obtain h' | h' := hAW hx.1
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 h'
      by_cases hvw : v = w
      · exact hvw ▸ hxw
      · exact absurd hxw.1 (disjoint_left.1 (hdis v hv w hw hvw) hx.2.1)
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨v, hv, hx.2⟩)) h'
  -- one disc after the other
  have key (F : Finset S) : F ⊆ V → ∃ u : T ≃ₜ T, (∀ X : Set T, AmbientIsotopic N X (u '' X)) ∧
      (∀ v ∈ F, ∀ x ∈ D v, u (h x) = h (G x)) ∧ ∀ y, (∀ v ∈ F, y ∉ h '' D v) → u y = y := by
    induction F using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨Homeomorph.refl T, fun X => ?_, by simp, fun _ _ => rfl⟩
      change AmbientIsotopic N X (id '' X)
      rw [image_id]
      exact exists_isotopy_refl N X
    | insert v F hvF ih =>
      intro hF
      obtain ⟨hv, hF⟩ := Finset.insert_subset_iff.1 hF
      obtain ⟨u, hu, huF, huoff⟩ := ih hF
      obtain ⟨Y, _, ι, e, hι, hs, he, ht⟩ := hchart hv
      obtain ⟨u', hu', hu'D, hu'off⟩ := exists_homeomorph_disc (N := N) hι hh.isEmbedding ht
        (isOpen_image_of_subset_interior hh.isEmbedding e.open_source (by
          rw [hs]
          exact image_subset_iff.2 ((hΩ v hv).2.2.2.1 (hV.1 hv).1))) (v := v) (hs ▸ (hΩ v hv).1)
        ((he v (hΩ v hv).1).trans (hΩ v hv).2.1)
        (fun x hx hxN => (hΩ v hv).2.2.1 ⟨hs ▸ hx, hh.mem_iff.1 hxN⟩) (D := D v) (by
          rw [hs]
          ext x
          exact and_congr_right fun hx => by rw [he x hx]) (hGM v (hV.1 hv).1) (hGD hv)
        (hA.inter_right (hD'c hv).isClosed) (hAD hv) fun x hx hxA =>
          hGA x fun h' => hxA ⟨h', hDD' v hx⟩
      have hdisj {w x : S} (hw : w ∈ F) (hx : x ∈ D v) : h x ∉ h '' D w := by
        rintro ⟨x', hx', hxx'⟩
        exact disjoint_left.1 (hdisD hv (hF hw) fun h' => hvF (h' ▸ hw)) hx
          (hh.isEmbedding.injective hxx' ▸ hx')
      refine ⟨u.trans u', fun X => ?_, fun w hw x hx => ?_, fun y hy => ?_⟩
      · have := exists_isotopy_trans (hu X) (hu' (u '' X))
        rwa [image_image] at this
      · rw [Homeomorph.trans_apply]
        obtain rfl | hw := Finset.mem_insert.1 hw
        · rw [huoff _ fun w hw => hdisj hw hx, hu'D x hx]
        · rw [huF w hw x hx]
          refine hu'off _ ?_
          rintro ⟨x', hx', hxx'⟩
          have hGx : G x ∈ D w := hGD (hF hw) ▸ mem_image_of_mem G hx
          exact hdisj hw hx' ⟨G x, hGx, hxx'.symm⟩
      · rw [Homeomorph.trans_apply, huoff y fun w hw => hy w (Finset.mem_insert_of_mem hw),
          hu'off y (hy v (Finset.mem_insert_self v F))]
  obtain ⟨u, hu, huD, huoff⟩ := key V subset_rfl
  convert hu (h '' L) using 1
  rw [image_image, image_image]
  refine image_congr fun x hx => ?_
  by_cases hxD : ∃ v ∈ V, x ∈ D v
  · obtain ⟨v, hv, hxv⟩ := hxD
    exact (huD v hv x hxv).symm
  · push Not at hxD
    rw [huoff (h x) fun v hv ⟨x', hx', hxx'⟩ =>
      hxD v hv (hh.isEmbedding.injective hxx' ▸ hx'), hGA x fun hxA => ?_]
    obtain h' | h' := hAW hxA
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 h'
      exact hxD w hw hxw
    · exact h' (Or.inl hx)

/-! ### Isotopies -/

section

variable [T2Space S] [CompactSpace S] [T2Space T] (hh : IsMarkedEmbedding M N h)
  (hpl : ∀ e : OpenPartialHomeomorph S ℂ, IsOpen (h '' e.source)) (hM : M.Finite)
include hh hpl hM

/-- **Isotopy extension for simple diagrams.**  The images in `T` of two ambient isotopic simple
diagrams on the compact marked surface `(S, M)` are ambient isotopic. -/
theorem ambientIsotopic_image {L L' : Set S} (hL : IsSimpleDiagram M L)
    (hLL' : AmbientIsotopic M L L') : AmbientIsotopic N (h '' L) (h '' L') := by
  obtain ⟨f, hf, hf0, hfM, rfl⟩ := hLL'
  obtain ⟨W, hW, hMW, hWG⟩ := exists_isOpen_forall_ambientIsotopic hh hM hL
  obtain ⟨G, n, Λ, hGM, hGA, hΛ0, hΛn, hΛ⟩ :=
    exists_chain_isCrosscutMove hM hL f hf hf0 hfM hW hMW
  have key (i : ℕ) : i ≤ n → AmbientIsotopic N (h '' L) (h '' Λ i) := by
    induction i with
    | zero => exact fun _ => hΛ0 ▸ hWG G hGM hGA
    | succ i ih =>
      intro hi
      obtain ⟨B, C, hBC⟩ := hΛ i hi
      exact exists_isotopy_trans (ih (Nat.le_of_succ_le hi))
        (ambientIsotopic_of_isCrosscutMove (isCrosscutMove_image hh hpl hBC))
  exact hΛn ▸ key n le_rfl

/-- The images in `T` of two ambient isotopic curve diagrams on the compact marked surface `(S, M)`
have the same class in the skein algebra. -/
theorem mk_image_eq_of_ambientIsotopic {K K' : Set S} (hK : IsCurveDiagram M K)
    (hKK' : AmbientIsotopic M K K') : SkeinAlgebra.mk N (h '' K) = SkeinAlgebra.mk N (h '' K') := by
  obtain ⟨f, hf, hf0, hfM, rfl⟩ := hKK'
  have hd {K : Set S} (hK : IsCurveDiagram M K) : IsCurveDiagram N (h '' K) :=
    isCurveDiagram_image hh hpl hK
  have hg {K : Set S} (hK : IsCurveDiagram M K) : IsCurveDiagram M (f 1 '' K) := by
    have := hK.image (f 1)
    rwa [image_marked_eq_of_fixed (f 1) (hfM 1)] at this
  induction hn : {p | IsCrossing M K p}.ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    subst hn
    by_cases hs : ∃ p, IsCrossing M K p
    · obtain ⟨p, hp⟩ := hs
      obtain ⟨K₁, K₂, hres, hK₁, hK₂, h₁, h₂⟩ := hK.exists_resolution hM.isClosed hp
      rw [SkeinAlgebra.mk_eq_add_of_isResolution (hd hK) (hd hK₁) (hd hK₂)
          (isResolution_image hh hpl hres),
        SkeinAlgebra.mk_eq_add_of_isResolution (hd (hg hK)) (hd (hg hK₁)) (hd (hg hK₂))
          (isResolution_image hh hpl (hres.image_of_forall_eq (f 1) (hfM 1))),
        ih _ (ncard_setOf_isCrossing_lt hK hp h₁) hK₁ rfl,
        ih _ (ncard_setOf_isCrossing_lt hK hp h₂) hK₂ rfl]
    · exact SkeinAlgebra.mk_eq_of_ambientIsotopic (hd hK) (hd (hg hK))
        (ambientIsotopic_image hh hpl hM ⟨hK, not_exists.1 hs⟩ ⟨f, hf, hf0, hfM, rfl⟩)

open MvPolynomial in
/-- The embedding carries the defining relations of the skein algebra of `(S, M)` to relations that
hold in the skein algebra of `(T, N)`. -/
theorem rename_mem_span_skeinRelators {f : MvPolynomial (Diagram M) ℤ} (hf : f ∈ skeinRelators M) :
    rename (fun K : Diagram M => (⟨h '' K, isCurveDiagram_image hh hpl K.2⟩ : Diagram N)) f ∈
      Ideal.span (skeinRelators N) := by
  let φ (K : Diagram M) : Diagram N := ⟨h '' K, isCurveDiagram_image hh hpl K.2⟩
  change rename φ f ∈ _
  rcases hf with (((((⟨K, K', hK, rfl⟩ | ⟨K, K₁, K₂, p, hK, rfl⟩) | ⟨K, K', hK, rfl⟩) |
    ⟨K, K', p, hK, rfl⟩) | ⟨K, hK, rfl⟩) | ⟨K, K₁, K₂, hK, hu, rfl⟩) | ⟨K, hK, rfl⟩
  · have h1 := mk_image_eq_of_ambientIsotopic hh hpl hM K.2 hK
    rw [SkeinAlgebra.mk_of_isCurveDiagram (φ K).2, SkeinAlgebra.mk_of_isCurveDiagram (φ K').2] at h1
    rw [map_sub, rename_X, rename_X]
    exact Ideal.Quotient.eq.1 h1
  all_goals refine Ideal.subset_span ?_
  · exact .inl (.inl (.inl (.inl (.inl (.inr
      ⟨φ K, φ K₁, φ K₂, h p, isResolution_image hh hpl hK, by simp [φ]⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨φ K, φ K',
      image_empty h ▸ isLoopRemoval_image hh hK, by simp [φ, map_ofNat]⟩))))
  · exact .inl (.inl (.inl (.inr ⟨φ K, φ K', h p,
      image_singleton ▸ isLoopRemoval_image hh hK, by simp [φ, map_ofNat]⟩)))
  · exact .inl (.inl (.inr ⟨φ K, hasMonogon_image hh hK, by simp [φ]⟩))
  · exact .inl (.inr ⟨φ K, φ K₁, φ K₂, transverse_image hh hpl hK,
      (congrArg (h '' ·) hu).trans (image_union ..), by simp [φ]⟩)
  · exact .inr ⟨φ K, (congrArg (h '' ·) hK).trans (image_empty h), by simp [φ]⟩

end

end Published2.MarkedSurface
