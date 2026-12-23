/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcStep
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Isotopy

/-!
# Uniqueness of thickenings

Two ribbon graphs with the same strata, ends, bases and framing are isotopic near their strata, by
an isotopy of the manifold that keeps the strata.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_matching`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- An isotopy of the manifold that keeps the strata carries the thickening of `Γ'` to that of
`Γ`. -/
theorem exists_carrying (h : SameStrata Γ Γ') {B : Set W.W} (hB : IsClosed B)
    (hBΓ : Disjoint B Γ'.support) :
    ∃ G : I → W.W → W.W, Continuous (fun p : I × W.W => G p.1 p.2) ∧ (∀ u, IsHomeomorph (G u)) ∧
      (∀ w, G 0 w = w) ∧ (∀ u, ∀ w ∈ B, G u w = w) ∧
      (∃ ε > 0, (∀ c, ∀ p ∈ box, |p.2.2| ≤ ε → G 1 (Γ'.coupon (h.coupon c) p) = Γ.coupon c p) ∧
        (∀ r, ∀ p ∈ tube ε, G 1 (Γ'.arc (h.arc r) p) = Γ.arc r p) ∧
        ∀ r, ∀ e ∈ freeEnds Γ r ∩ h.evenEnds r, ∀ p ∈ tube ε, p.2.1 = level e →
          ∀ u, G u (Γ'.arc (h.arc r) p) = Γ'.arc (h.arc r) p) ∧
      (∀ u c, G u '' (Γ'.coupon c '' (sheet '' unitSquare)) =
        Γ'.coupon c '' (sheet '' unitSquare)) ∧
      (∀ u r, G u '' (Γ'.arc r '' midline) = Γ'.arc r '' midline) ∧
      (∀ c, ∀ x ∈ openSquare, ∀ d > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        G u (Γ'.coupon c (x.1, x.2, z)) ∈ Γ'.coupon c '' {p ∈ box | p.2.2 ∈ Ioo 0 d}) ∧
      ∀ r, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ d > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        G u (Γ'.arc r (1 / 2, t, z)) ∈ Γ'.arc r '' {p ∈ box | girth p < d ∧ 0 < p.2.2} := by
  obtain ⟨G, hGc, hGi, hG₀, hGB, ⟨ε, hε, hGε⟩, hGs, hGo, hGa⟩ := exists_couponStep h hB hBΓ
  have hG : ∀ u, IsHomeomorph (G u) :=
    isHomeomorph_of_isotopy hGc hGi hG₀ fun u w hw => by rwa [hGB u w (.inr hw)]
  have key : ∀ r, ∃ ψ τ, IsArcChange (h.evenEnds (h.arc.symm r)) ψ τ ∧
      ∀ᶠ p in 𝓝ˢ midline, p ∈ layer → G 1 (Γ'.arc r (ψ p)) = Γ.arc (h.arc.symm r) p := by
    intro r
    obtain ⟨r, rfl⟩ := h.arc.surjective r
    rw [h.arc.symm_apply_apply]
    refine exists_arcChange h (hG 1) (fun w hw => hGB 1 w (.inr hw)) hε hGε r fun t ht => ?_
    obtain ⟨γ, hγ, hγt, hγd⟩ := hGa (h.arc r) t ht
    exact ⟨γ 1, fun N hN => (hγ N hN).mono fun p hp hpl => ⟨(hp hpl 1).1, (hp hpl 1).2.1⟩,
      hγt 1, hγd⟩
  choose ψ τ hψ hψG using key
  obtain ⟨H, δ, g, hHc, hHi, hH₀, hHB, hHb, hHp, hδ, hgc, hHg, hgm, hgo, hgz, hg₁, hge⟩ :=
    exists_arcStep Γ' hB hBΓ (A := fun r => h.evenEnds (h.arc.symm r))
      (fun r e he he' => absurd (by simpa using he') he) hψ
  have hH : ∀ u, IsHomeomorph (H u) := isHomeomorph_of_isotopy hHc hHi hH₀ hHb
  have hmid : midline ⊆ tube δ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht, (girth_mid t).trans_le hδ.le⟩
  have hGm : ∀ u r, ∀ p ∈ midline, G u (Γ'.arc r p) = Γ'.arc r p := by
    rintro u r _ ⟨t, ht, rfl⟩
    obtain ⟨γ, hγ, hγt, -⟩ := hGa r t ht
    rw [← ((hγ univ univ_mem).self_of_nhds ht u).2.1, hγt]
  refine ⟨fun u w => G u (H u w), hGc.comp (continuous_fst.prodMk hHc), fun u => (hG u).comp (hH u),
    fun w => by simp only [hH₀, hG₀], fun u w hw => by simp only [hHB u w hw, hGB u w (.inl hw)],
    ?_, fun u c => ?_, fun u r => ?_, fun c x hx d hd => ?_, fun r t ht d hd => ?_⟩
  · have h₁ : ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ r, ∀ p ∈ tube ε',
        G 1 (H 1 (Γ'.arc (h.arc r) p)) = Γ.arc r p := by
      refine eventually_all.2 fun r => ?_
      obtain ⟨ρ, hρ, hρr⟩ := exists_girth (((hg₁ (h.arc r)).and (hψG (h.arc r))).mono
        fun p hp hpl => And.intro (hp.1 hpl) (hp.2 hpl))
      filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hδ)] with ε' hε' p hp
      have hε'' := lt_min_iff.1 hε'.2
      obtain ⟨h₂, h₃⟩ := hρr p hp.1 (hp.2.trans_lt hε''.1)
      rw [(hHg (h.arc r) 1 p ⟨hp.1, hp.2.trans hε''.2.le⟩).2, h₂, h₃, h.arc.symm_apply_apply]
    obtain ⟨ε', h₁, hε', h₂⟩ :=
      (h₁.and (Ioo_mem_nhdsGT (lt_min hε (lt_min hδ one_half_pos)))).exists
    obtain ⟨h₂, h₃, h₄⟩ : ε' < ε ∧ ε' < δ ∧ ε' < 1 / 2 := by simpa only [lt_min_iff] using h₂
    refine ⟨ε', hε', fun c p hp hz => by
      simp only [hHp 1 _ p hp, hGε c p hp (hz.trans h₂.le)], h₁, fun r e he p hp hpe u => ?_⟩
    have χ := (nonempty_thickChart (Γ'.isThick_arc (h.arc r))).some
    have hb := (χ.mem_boundary p ⟨χ.box_subset (tube_subset_box h₄.le hp),
      layer_subset_within _ hp.1⟩).2 ⟨e, (h.freeEnds_eq r).ge he.1, hpe⟩
    simp only [(hHg (h.arc r) u p ⟨hp.1, hp.2.trans h₃.le⟩).2,
      hge (h.arc r) u e (by simpa using he.2) p hpe, hGB u _ (.inr hb)]
  · rw [← image_image (G u) (H u), image_image (H u) (Γ'.coupon c),
      image_congr fun p hp => hHp u c p (square_subset_box hp), hGs]
  · rw [← image_image (G u) (H u), image_image (H u) (Γ'.arc r),
      image_congr fun p hp => (hHg r u p (hmid hp)).2, ← image_image (Γ'.arc r) (g r u), hgm,
      image_image (G u) (Γ'.arc r), image_congr (hGm u r)]
  · filter_upwards [hGo c x hx d hd, Ioo_mem_nhdsGT one_pos] with z hz hz₁ u
    rw [hHp u c _ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2, by linarith [hz₁.1],
      hz₁.2.le⟩]
    exact hz u
  · have hti := Ioo_subset_Icc_self ht
    have h₁ : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ u ∈ (univ : Set I), 0 < z →
        G u (H u (Γ'.arc r (1 / 2, t, z))) ∈ Γ'.arc r '' {p ∈ box | girth p < d ∧ 0 < p.2.2} := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
      obtain ⟨s, hs, hst⟩ := hgo r u t ht
      obtain ⟨γ, hγ, -⟩ := hGa r s (Ioo_subset_Icc_self hs)
      have hc : Continuous fun q : ℝ × I => g r q.2 (1 / 2, t, q.1) :=
        (hgc r).comp_continuous (f := fun q : ℝ × I => (q.2, ((1 / 2 : ℝ), t, q.1))) (by fun_prop)
          fun q => ⟨mem_univ _, hti⟩
      have h₂ : Tendsto (fun q : ℝ × I => g r q.2 (1 / 2, t, q.1)) (𝓝 (0, u)) (𝓝 (mid s)) := by
        rw [← hst]
        exact hc.tendsto (0, u)
      have h₃ : ∀ᶠ q : ℝ × I in 𝓝 (0, u), |q.1| < δ :=
        (isOpen_lt (f := fun q : ℝ × I => |q.1|) (by fun_prop) continuous_const).mem_nhds
          (by simpa using hδ)
      have h₄ : Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Ioo (-1) 1 ∩ {p | girth p < d} ∈ 𝓝 (mid s) :=
        ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter
          (isOpen_lt continuous_girth continuous_const)).mem_nhds
            ⟨⟨by norm_num [mid], hs, by norm_num [mid]⟩, (girth_mid s).trans_lt hd⟩
      filter_upwards [h₂.eventually (hγ _ h₄), h₃] with ⟨z, v⟩ hq hz hz₀
      obtain ⟨h₄, h₅⟩ := hHg r v (1 / 2, t, z) ⟨hti, by simpa [girth] using hz.le⟩
      obtain ⟨⟨⟨h₆, h₆'⟩, -⟩, h₇, h₈⟩ := hq h₄.1 v
      rw [h₅, ← h₇]
      exact mem_image_of_mem _ ⟨⟨Ioo_subset_Icc_self h₆.1, Ioo_subset_Icc_self h₆.2.1,
        Ioo_subset_Icc_self h₆.2.2⟩, h₆', h₈ (hgz r v t hti z hz₀)⟩
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with z hz hz₀ u
    exact hz u (mem_univ u) hz₀

/-- **Uniqueness of thickenings.**  If two ribbon graphs have the same strata, then an isotopy of
the manifold that keeps the strata, and a given closed set off the graph, carries the first to the
second near the strata.  Points close above the interior of a stratum stay above it. -/
theorem exists_matching (h : SameStrata Γ Γ') {B : Set W.W} (hB : IsClosed B)
    (hBΓ : Disjoint B Γ'.support) :
    ∃ J : I → W.W → W.W, Continuous (fun p : I × W.W => J p.1 p.2) ∧ (∀ u, IsHomeomorph (J u)) ∧
      (∀ w, J 0 w = w) ∧ (∀ u, ∀ w ∈ B, J u w = w) ∧
      (∃ ε > 0, (∀ c, ∀ p ∈ box, |p.2.2| ≤ ε → J 1 (Γ.coupon c p) = Γ'.coupon (h.coupon c) p) ∧
        (∀ r, ∀ p ∈ tube ε, J 1 (Γ.arc r p) = Γ'.arc (h.arc r) p) ∧
        ∀ r, ∀ e ∈ freeEnds Γ r ∩ h.evenEnds r, ∀ p ∈ tube ε, p.2.1 = level e →
          ∀ u, J u (Γ.arc r p) = Γ.arc r p) ∧
      (∀ u c, J u '' (Γ.coupon c '' (sheet '' unitSquare)) = Γ.coupon c '' (sheet '' unitSquare)) ∧
      (∀ u r, J u '' (Γ.arc r '' midline) = Γ.arc r '' midline) ∧
      (∀ c, ∀ x ∈ openSquare, ∀ d > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        J u (Γ.coupon c (x.1, x.2, z)) ∈ Γ'.coupon (h.coupon c) '' {p ∈ box | p.2.2 ∈ Ioo 0 d}) ∧
      ∀ r, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ d > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        J u (Γ.arc r (1 / 2, t, z)) ∈ Γ'.arc (h.arc r) '' {p ∈ box | girth p < d ∧ 0 < p.2.2} := by
  obtain ⟨G, hGc, hG, hG₀, hGB, ⟨ε, hε, hGp, hGa, hGe⟩, hGs, hGm, hGo, hGt⟩ :=
    exists_carrying h hB hBΓ
  obtain ⟨K, hKc, hK, hKG, hGK⟩ : ∃ K : W.W → W.W, Continuous K ∧ IsHomeomorph K ∧
      (∀ w, K (G 1 w) = w) ∧ ∀ w, G 1 (K w) = w :=
    ⟨_, (hG 1).homeomorph.symm.continuous, (hG 1).homeomorph.symm.isHomeomorph,
      (hG 1).homeomorph.symm_apply_apply, (hG 1).homeomorph.apply_symm_apply⟩
  have hKS : ∀ S : Set W.W, (∀ u, G u '' S = S) → ∀ u, (fun w => G u (K w)) '' S = S := by
    intro S hS u
    have h₁ : K '' S = S := by
      conv_lhs => rw [← hS 1]
      rw [image_image]
      simp [hKG]
    rw [← image_image (G u) K, h₁, hS]
  refine ⟨fun u w => G (unitInterval.symm u) (K w),
    hGc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk (hKc.comp continuous_snd)),
    fun u => (hG _).comp hK, fun w => by simp only [unitInterval.symm_zero, hGK], fun u w hw => ?_,
    ⟨ε, hε, fun c p hp hz => ?_, fun r p hp => ?_, fun r e he p hp hpe u => ?_⟩,
    fun u c => ?_, fun u r => ?_,
    fun c x hx d hd => ?_, fun r t ht d hd => ?_⟩
  · have h₁ : K w = w := (congrArg K (hGB 1 w hw)).symm.trans (hKG w)
    simp only [h₁, hGB _ w hw]
  · simp only [unitInterval.symm_one, ← hGp c p hp hz, hKG, hG₀]
  · simp only [unitInterval.symm_one, ← hGa r p hp, hKG, hG₀]
  · beta_reduce
    rw [← hGa r p hp, hKG, hGe r e he p hp hpe, hGe r e he p hp hpe]
  · rw [h.image_coupon]
    exact hKS _ (fun v => hGs v _) _
  · rw [h.image_arc]
    exact hKS _ (fun v => hGm v _) _
  · filter_upwards [hGo (h.coupon c) x hx d hd, Ioo_mem_nhdsGT (lt_min hε one_pos)] with z hz hz₁ u
    have h₁ := lt_min_iff.1 hz₁.2
    rw [← hGp c _ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2, by linarith [hz₁.1], h₁.2.le⟩
      ((abs_of_pos hz₁.1).trans_le h₁.1.le), hKG]
    exact hz _
  · filter_upwards [hGt (h.arc r) t ht d hd, Ioo_mem_nhdsGT hε] with z hz hz₁ u
    rw [← hGa r _ ⟨Ioo_subset_Icc_self ht,
      by simpa [girth, abs_of_pos hz₁.1, hε.le] using hz₁.2.le⟩, hKG]
    exact hz _

end FurtherTheorems.GraphHQFT.Thickening

end
