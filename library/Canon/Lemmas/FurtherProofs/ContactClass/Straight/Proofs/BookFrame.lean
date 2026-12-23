/-
Frames followed by a contact diagram and by those of smooth thin strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.BookFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.NearStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.ThinFrame
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook

/-!
# The frame of a contact diagram

For every contact diagram there are strips, smooth and straight in the tubes about the binding, such
that the circles of the diagram and those of all diagrams with these strips at small heights follow
one frame on the Heegaard surface, with the distinguished generators in its windows.  The frame
shrinks to the basepoint.

## Main results

* `FurtherProofs.ContactClass.IsContactBook.exists_isFramed`: the strips and the frame.
-/

open Set Function Metric FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}

/-- **The strips and the frame** of a contact diagram.  The frame shrinks to the basepoint. -/
theorem IsContactBook.exists_isFramed (h : IsContactBook L π H D F) (hg : 0 < D.genus)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : D.Generator}
    (hx : SymmetricProductSpace.mk (fun i => stripMap D.inclusion (F i) (1 / 2)) = x.1)
    {U : Set M} (hU : IsOpen U) (hFU : ∀ i, arc (F i) ⊆ U) :
    ∃ (δ : ℝ) (E : Fin (D.genus + 1 - 1) → ℝ × ℝ → M) (η : ℝ) (Z : Set D.Surface)
      (Ψ : Fin (D.genus + 1 - 1) → OpenPartialHomeomorph D.Surface ℂ),
      IsStripSystem π T δ E ∧ (∀ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) ∧
      Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, arc (E i)) ≃ₜ
        Metric.ball (0 : ℂ) 1) ∧
      0 < η ∧ IsFrame Z Ψ ∧ (∀ j, BP.IsDisc (Ψ j).symm (ball 0 1)) ∧ D.basepoint ∈ Z ∧
      ShrinksTo Z {D.basepoint} ∧
      (∀ j, Z ∩ square (Ψ j) ⊆ {corner (Ψ j) 1, corner (Ψ j) (-1)}) ∧
      (Pairwise fun j k => Disjoint (square (Ψ j)) (square (Ψ k))) ∧ IsFramed D Z Ψ D x ∧
      ∀ c : ℝ, |c| < η → ∀ (H' : ℝ → M ≃ₜ M) (D' : AnalyticDiagram (-o)) (x' : D'.Generator),
        IsPageTurn L π H' → IsBookGenerator T π δ E H' c D' x' → IsFramed D Z Ψ D' x' := by
  obtain ⟨δ, E, hE, hEU, hdisc, hnear⟩ := h.exists_nearStrips hT hπ hU hFU
  obtain ⟨hP, hι⟩ := h.isPage
  have hS := D.isDiagram.complexStructure
  have hinj := hS.isEmbedding.injective
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  set i₀ : Fin (D.genus + 1 - 1) := ⟨0, by omega⟩ with hi₀
  have hi₀s : (⟨0, 3 / 4⟩ : ℂ) ∈ closedStrip := ⟨by norm_num, by norm_num⟩
  set q := stripMap D.inclusion (F i₀) ⟨0, 3 / 4⟩ with hq
  have hqι : D.inclusion q = F i₀ (0, 3 / 4) := hι i₀ _ hi₀s
  have hqB : D.inclusion q ∈ ⋃ j, range (L j) := by
    by_contra h2
    have h3 := hqι ▸ strip_mem h.isArcBasis i₀ hi₀s
    exact lt_irrefl _ ((hP.mem_iff i₀ (mem_univ i₀) _ hi₀s).1 ⟨h3.resolve_right h2, h2⟩).1
  have hhalf := halfTurn_mem_openPage_iff h.isPageTurn
  have hfix := h.isPageTurn.2.2.1 Real.pi
  have hfix' : ∀ y ∈ ⋃ j, range (L j), (H Real.pi).symm y = y := fun y hy => by
    rw [Homeomorph.symm_apply_eq, hfix y hy]
  have hgraph : ∀ i (g : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) →
      (fun s => F i (s, g s)) '' Icc 0 1 ⊆ openPage L π ∪ ⋃ j, range (L j) := by
    rintro i g hg _ ⟨s, hs, rfl⟩
    by_cases hB : F i (s, g s) ∈ ⋃ j, range (L j)
    · exact Or.inr hB
    · exact Or.inl ⟨(strip_mem h.isArcBasis i (w := ⟨s, g s⟩) ⟨hs, hg s hs⟩).resolve_right hB, hB⟩
  -- the point of the binding is on no circle
  have hqc : q ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) := by
    have h1 : ∀ k (g : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) → g 0 ≠ 3 / 4 →
        D.inclusion q ∉ (fun s => F k (s, g s)) '' Icc 0 1 := by
      rintro k g hg hg0 ⟨s, hs, he⟩
      have hmem : (s, g s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, hg s hs⟩
      have hmem₀ : ((0 : ℝ), (3 / 4 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by norm_num
      rw [hqι] at he
      obtain rfl : k = i₀ := by
        by_contra hne
        exact Set.disjoint_left.1 (h.isArcBasis.2.1 hne) ⟨_, hmem, rfl⟩ ⟨_, hmem₀, he.symm⟩
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 ((h.isArcBasis.1 i₀).2.1 hmem hmem₀ he)
      exact hg0 h2
    have h2 : D.inclusion q ∉ openPage L (-π) := fun h2 => h2.2 hqB
    rintro (hc | hc) <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 hc
    · have h3 := (h.range_lower k).le ⟨u, congrArg D.inclusion hu⟩
      exact h1 k (fun s => 2 * s - 1) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (by norm_num) ((mem_union_image_iff (fun q => (hhalf q).1) hfix (hgraph k _
          fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) h2).1 h3)
    · have h3 := (h.range_upper k).le ⟨u, congrArg D.inclusion hu⟩
      rw [← Homeomorph.image_symm] at h3
      exact h1 k (fun _ => 0) (fun _ _ => by norm_num) (by norm_num)
        ((mem_union_image_iff (fun q => (hhalf q).2) hfix' (hgraph k _ fun _ _ => by norm_num)
          h2).1 h3)
  obtain ⟨τ, hτ, Z, Ψ, η, hη, hfr, hΨd, hzZ, hZs, hZC, hZe, hcor, hsq, hΨs, hla, hub, hAB⟩ :=
    hnear.exists_thinFrame hP ha hb
      (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
        hS.isEmbedding hS.contMDiff hS.injective_mfderiv (fun _ => rfl)
        (D.isDiagram.lower_isSmoothEmbedding k)).1)
      (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
        hS.isEmbedding hS.contMDiff hS.injective_mfderiv (fun _ => rfl)
        (D.isDiagram.upper_isSmoothEmbedding k)).1) hab hqc
      (C := (D.inclusion ⁻¹' openPage L (-π))ᶜ) h.isOpen_preimage_openPage.isClosed_compl
      (fun x hx hx' => Set.disjoint_left.1 disjoint_openPage_neg hx' hx) ⟨fun hx => hx.2 hqB, by
        rw [compl_compl]
        exact h.preimage_subset_closure hqB⟩
  rw [compl_compl] at hZe
  have hΨP : ∀ j, (Ψ j).source ⊆ D.inclusion ⁻¹' openPage L π := fun j x hx => by
    obtain ⟨⟨w, hw, rfl⟩, -⟩ := hΨs j hx
    exact (hP.mem_iff j (mem_univ j) w (openStrip_subset_closedStrip hw)).2 hw.1
  have hpre : ∀ c : Circle → D.Surface, D.inclusion ⁻¹' range (D.inclusion ∘ c) = range c :=
    fun c => by rw [range_comp, preimage_image_eq _ hinj]
  have hthin : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      (p.1, τ * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hp =>
    ⟨hp.1, by nlinarith [hp.2.1, hp.2.2, hτ.1, hτ.2], by nlinarith [hp.2.1, hp.2.2, hτ.1, hτ.2]⟩
  refine ⟨δ, fun i z => E i (z.1, τ * z.2), η, Z, Ψ, hE.thin_all hτ.1 hτ.2, ?_, ?_, hη, hfr, hΨd,
    hzZ, hZs, hcor, hsq, h.isFramed h hfr.isWindow hΨP hZC hZe (by simpa only [hpre] using hla)
      (by simpa only [hpre] using hub) (Equiv.refl _) (fun i k hk => ?_) hx,
    fun c hc H' D' x' hH' hx' => ?_⟩
  · rintro i _ ⟨p, hp, rfl⟩
    exact hEU i ⟨_, hthin hp, rfl⟩
  · rwa [iUnion_congr fun i => show arc (fun z : ℝ × ℝ => E i (z.1, τ * z.2)) = arc (E i) by
      simp only [arc, mul_zero]]
  · obtain ⟨x, hx, he⟩ := hk
    obtain ⟨⟨w, hw, rfl⟩, -⟩ := hΨs i hx
    exact hP.disjoint.elim_set (mem_univ k) (mem_univ i) _ ⟨1 / 2, by norm_num [closedStrip], rfl⟩
      ⟨w, openStrip_subset_closedStrip hw, hinj he⟩
  · -- the diagrams with the thin strips
    obtain ⟨e, p, hD, hpx, hp⟩ := hx'
    have h' := hD.isContactBook h.isOpenBook hH'
    have hc4 := hD.abs_lt
    have hinj' := D'.isDiagram.complexStructure.isEmbedding.injective
    have hmid : ∀ i, D'.inclusion (stripMap D'.inclusion (contactStrip c (((fun i (z : ℝ × ℝ) =>
        E i (z.1, τ * z.2)) ∘ e) i)) (1 / 2)) = E (e i) (crossTime c, τ * stripHeight c) :=
      fun i => by
        rw [h'.isPage.2 i _ (by norm_num [closedStrip]), contactStrip]
        norm_num only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
        rw [crossShift_half, climb_crossTime hc4]
        rfl
    have hhalf' := halfTurn_mem_openPage_iff hH'
    have hfix₁ := hH'.2.2.1 Real.pi
    have hfix₂ : ∀ y ∈ ⋃ j, range (L j), (H' Real.pi).symm y = y := fun y hy => by
      rw [Homeomorph.symm_apply_eq, hfix₁ y hy]
    have hbox : ∀ (g : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) → ∀ s ∈ Icc (0 : ℝ) 1,
        (s, τ * g s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun g hg s hs =>
      hthin (p := (s, g s)) ⟨hs, hg s hs⟩
    have hthinp : ∀ i (g : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) →
        (fun s => E i (s, τ * g s)) '' Icc 0 1 ⊆ openPage L π ∪ ⋃ j, range (L j) := by
      rintro i g hg _ ⟨s, hs, rfl⟩
      by_cases hB : E i (s, τ * g s) ∈ ⋃ j, range (L j)
      · exact Or.inr hB
      · have h1 := (strip_mem_binding_iff hE i (hbox g hg s hs)).not.1 hB
        rw [not_or] at h1
        exact Or.inl (hE.mem_page i _ ⟨⟨hs.1.lt_of_ne (Ne.symm h1.1), hs.2.lt_of_ne h1.2⟩,
          (hbox g hg s hs).2⟩)
    have hmem : ∀ i (g : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) → ∀ x : D.Surface,
        D.inclusion x ∈ (fun s => E i (s, τ * g s)) '' Icc 0 1 ↔
          ∃ s ∈ Icc (0 : ℝ) 1, stripMap D.inclusion (E i) ⟨s, τ * g s⟩ = x := fun i g hg x =>
      exists_congr fun s => and_congr_right fun hs => by
        rw [← hinj.eq_iff, (h.comp_stripMap hE i).2 _ ⟨hs, (hbox g hg s hs).2⟩]
    have hclimb : ∀ s ∈ Icc (0 : ℝ) 1, climb s ∈ Icc (-1 : ℝ) 1 := fun s _ =>
      abs_le.1 ((abs_climb_lt s).le.trans (by norm_num))
    have hlevel : ∀ s ∈ Icc (0 : ℝ) 1, stripHeight c ∈ Icc (-1 : ℝ) 1 := fun s _ =>
      abs_le.1 ((abs_stripHeight_lt_half (hc4.trans (by norm_num))).le.trans (by norm_num))
    obtain ⟨hA, hB⟩ := hAB c hc (⋃ i, D.inclusion ⁻¹' range (D'.inclusion ∘ D'.lower i))
      (⋃ i, D.inclusion ⁻¹' range (D'.inclusion ∘ D'.upper i)) (fun x hx => by
        rw [mem_iUnion, ← e.exists_congr_right]
        refine exists_congr fun i => ?_
        rw [mem_preimage, hD.range_lower i, ← hmem _ climb hclimb]
        exact mem_union_image_iff (fun q => (hhalf' q).1) hfix₁ (hthinp _ climb hclimb) hx)
      fun x hx => by
        rw [mem_iUnion, ← e.exists_congr_right]
        refine exists_congr fun i => ?_
        rw [mem_preimage, hD.range_upper i, ← hmem _ (fun _ => stripHeight c) hlevel,
          ← Homeomorph.image_symm]
        exact mem_union_image_iff (fun q => (hhalf' q).2) hfix₂ (hthinp _ _ hlevel) hx
    have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
      rw [← crossShift_half]
      exact (crossShift_spec hc4).2.1.le (mem_image_of_mem _ (by norm_num))
    refine h.isFramed h' hfr.isWindow hΨP hZC hZe hA hB e (fun i k hk => ?_) ?_
    · rw [hmid k] at hk
      obtain ⟨x, hx, he⟩ := hk
      obtain ⟨-, w, hw, rfl⟩ := hΨs (e i) hx
      have hw' := openStrip_subset_closedStrip hw
      rw [(h.comp_stripMap hE (e i)).2 w hw'] at he
      exact e.injective (hE.eq_of_apply_eq (p := (w.re, w.im)) ⟨hw'.1, hw'.2⟩ (hbox _ hlevel _ hct)
        he).1.symm
    · rw [← hpx]
      exact congrArg _ (funext fun i => hinj' ((hmid i).trans (hp i).symm))

end FurtherProofs.ContactClass
