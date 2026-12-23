/-
The diagram of an open book with upper circles at small heights.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Bands

/-!
# Diagrams with upper circles at given heights

On the double of a page the lower circles are the climbing arcs of the strips with their half turns,
and the upper circles are arcs at small heights, functions of the cosine of the angle, with theirs.
If they are transverse, they form a smooth diagram of the manifold with the opposite orientation.

## Main results

* `FurtherProofs.ContactClass.isSmoothDiagram_of_heights`
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis.Surgery (graphCircle)
open IsContactDiagram (IsPageTurn)

variable {S X : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {δ : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}

/-- **Diagrams with upper circles at given heights.** -/
theorem isSmoothDiagram_of_heights (hL : L.carrier.Nonempty)
    (h : IsTurnedBook o T ρ H) (hC : IsPageSurface o L ρ oX C) (hX : Surface.IsOfType X d 0 0)
    (hF : IsStripSystem ρ T δ F) {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut L.carrier ρ Q a fun i σ => F i ((σ + 1) / 2, 0)) {G₁ G₂ : Fin d → ℝ × ℝ → S}
    (hG₁ : IsPageBands C Φ F (H π) G₁) (hG₂ : IsPageBands C Φ F (H (-π)) G₂) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη1 : ∀ x, |x| ≤ 1 → |η x| < 1)
    (hcross : CurveFamily.Crosses (fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2)
      fun i => graphCircle (G₂ i) fun t => η (Real.cos t)) {w : S}
    (hw : Diag.level C (Φ w) ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    Diag.IsSmoothDiagram (-o) d 1 oX C {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}
      (fun i : Fin d => Φ ∘ graphCircle (G₁ i) fun t => -Real.cos t / 2)
      (fun i : Fin d => Φ ∘ graphCircle (G₂ i) fun t => η (Real.cos t)) (fun _ => Φ w) ∧
    Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, cosArc (F i) η) ≃ₜ
      Metric.ball (0 : ℂ) 1) := by
  set B := ⋃ i, range (L i) with hB
  have hS : Surface.IsOfType S d 0 0 := hX.of_homeomorph Φ.toHomeomorph.symm
  have := hS.compactSpace
  set θ : S → M := Diag.level C ∘ Φ with hθd
  have hθ : IsEmbedding θ := hC.isEmbedding_level.comp Φ.toHomeomorph.isEmbedding
  have hθr : range θ = {q | q ∈ B ∨ ρ q = 1 ∨ ρ q = -1} := by
    rw [← hC.range_level]
    exact Φ.surjective.range_comp _
  have hH := h.isPageTurn
  have hK₁ : IsHalfTurn ρ T (H π) :=
    isHalfTurn_of_isPageTurn hH h.turn_tube (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) :=
    isHalfTurn_of_isPageTurn hH h.turn_tube (by simp [Circle.coe_exp])
  have hη' : ContDiff ℝ ∞ fun x : ℝ => -x / 2 := contDiff_neg.div_const 2
  have hη1' : ∀ x : ℝ, |x| ≤ 1 → |-x / 2| < 1 := fun x hx => by
    rw [abs_div, abs_neg, abs_two]
    linarith
  have hθs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ θ := hC.contMDiff_level.comp Φ.contMDiff
  have hθl : ∀ f : ℝ × ℝ → S, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ ∘ f) →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f := fun f hf => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Φ ∘ f) := hC.contMDiff_of_comp (g := Φ ∘ f) hf
    have h2 := Φ.symm.contMDiff.comp h1
    rwa [show Φ.symm ∘ Φ ∘ f = f from funext fun p => Φ.symm_apply_apply _] at h2
  have hO : ∀ i, ∃ O, IsOpen O ∧ O ∩ (B ∪ {q | ρ q = -1}) = F i '' (Icc 0 1 ×ˢ Ioo (-1) 1) := by
    obtain ⟨G, -, hG, hGF⟩ := exists_isBand hF hK₂ hθs hθ.injective hθr hθl
    exact fun i => exists_isOpen_strip hF hK₂ hθ hθr (hG i) (hGF i)
  -- the circles
  have hemb : ∀ {G : ℝ × ℝ → S}, Isotopy.IsBand G → ∀ {ζ : ℝ → ℝ}, ContDiff ℝ ∞ ζ →
      (∀ x, |x| ≤ 1 → |ζ x| < 1) →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G fun t => ζ (Real.cos t)) :=
    fun hG ζ hζ hζ1 => (isSmoothEmbedding_graph hG (hζ.comp Real.contDiff_cos) (fun t => by simp)
      fun t => hζ1 _ (Real.abs_cos_le_one t)).1
  set l : Fin d → Circle → S := fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2 with hl
  set u : Fin d → Circle → S := fun i => graphCircle (G₂ i) fun t => η (Real.cos t) with hu
  have hlow : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i) := fun i =>
    hemb (hG₁.isBand i) hη' hη1'
  have hup : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (u i) := fun i =>
    hemb (hG₂.isBand i) hη hη1
  have hlr : ∀ i, range (θ ∘ l i) = climbingArc (F i) ∪ H π '' climbingArc (F i) := fun i =>
    hG₁.range_graphCircle hF hK₁ i fun x => -x / 2
  have hur' : ∀ i, range (θ ∘ u i) = cosArc (F i) η ∪ H (-π) '' cosArc (F i) η := fun i =>
    hG₂.range_graphCircle hF hK₂ i η
  have hur : ∀ i, range (θ ∘ u i) = cosArc (F i) η ∪ H π ⁻¹' cosArc (F i) η := fun i =>
    (hur' i).trans (congrArg (cosArc (F i) η ∪ ·) (h.image_turn_neg_pi _))
  -- the two balls
  have hBc : IsClosed B := L.isClosed_carrier
  set k : ℝ → ℝ := fun s => stripHeight (η (Real.cos (π * s))) with hk
  have hkc : Continuous k := contDiff_stripHeight.continuous.comp
    (hη.continuous.comp (by fun_prop))
  have hk2 : ∀ s, |k s| < 1 / 2 := fun s =>
    abs_stripHeight_lt_half (hη1 _ (Real.abs_cos_le_one _))
  have harc : ∀ (k : ℝ → ℝ) i, (fun σ => F i ((σ + 1) / 2, k ((σ + 1) / 2))) '' Icc (-1) 1 =
      (fun s => F i (s, k s)) '' Icc 0 1 := fun k i => by
    rw [← image_image (fun s => F i (s, k s)) fun σ : ℝ => (σ + 1) / 2]
    refine congrArg _ (Subset.antisymm (image_subset_iff.2 fun σ hσ => ?_) fun s hs => ?_)
    · exact ⟨div_nonneg (neg_le_iff_add_nonneg.1 hσ.1) zero_le_two, (div_le_one₀ zero_lt_two).2
        (le_sub_iff_add_le.1 (hσ.2.trans (by norm_num)))⟩
    · exact ⟨2 * s - 1, ⟨by linarith [hs.1], sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add hs.2 hs.2))⟩, by ring⟩
  obtain ⟨Q₁, hQ₁⟩ := exists_graphCut hF hQ hO (g := fun _ => climb) (fun _ => continuous_climb)
    fun _ => abs_climb_lt
  obtain ⟨Q₂, hQ₂⟩ := exists_graphCut hF hQ hO (g := fun _ => k) (fun _ => hkc) fun _ => hk2
  obtain ⟨E₁, d₁, hE₁⟩ := exists_isBallCut_lower hH h.norm_angle hBc hL hQ₁
  obtain ⟨E₂, d₂, hE₂⟩ := exists_isBallCut_upper hH h.norm_angle hBc hL hQ₂
  have hE₁' : BorderedFloer.Gluing.IsBallCut {q | q ∈ B ∨ (ρ q).im ≤ 0} (range θ)
      (fun i => range (θ ∘ l i)) E₁ d₁ := by
    rw [hθr, funext hlr]
    simp only [harc climb] at hE₁
    exact hE₁
  have hE₂' : BorderedFloer.Gluing.IsBallCut {q | q ∈ B ∨ 0 ≤ (ρ q).im} (range θ)
      (fun i => range (θ ∘ u i)) E₂ d₂ := by
    rw [hθr, funext hur]
    simp only [harc k] at hE₂
    exact hE₂
  have hdis : ∀ {v : Fin d → Circle → S}, (∀ ⦃i j⦄, i ≠ j →
      Disjoint (range (θ ∘ v i)) (range (θ ∘ v j))) → Pairwise fun i j =>
        Disjoint (range (v i)) (range (v j)) := fun h i j hij => by
    have := h hij
    simp only [range_comp] at this
    exact this.of_image
  have hl1 := hdis fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hE₁' hij
  have hu1 := hdis fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hE₂' hij
  have hfl := Diag.isCurveFamily_of_isSmoothEmbedding hlow hl1
  have hfu := Diag.isCurveFamily_of_isSmoothEmbedding hup hu1
  -- the basepoint
  have hoff : ∀ {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}, IsHalfTurn ρ T K → ∀ {k : ℝ → ℝ}, (∀ s, |k s| < 1 / 2) →
      ∀ i, θ w ∉ (fun s => F i (s, k s)) '' Icc 0 1 ∪
        K '' ((fun s => F i (s, k s)) '' Icc 0 1) := by
    rintro K hK k hk i (⟨s, hs, he⟩ | ⟨_, ⟨s, hs, rfl⟩, he⟩)
    · exact hw.2 (mem_iUnion.2 ⟨i, _, ⟨hs, le_trans (by norm_num) (abs_lt.1 (hk s)).1.le,
        (abs_lt.1 (hk s)).2.le⟩, he⟩)
    · obtain ⟨O, -, hO⟩ := hO i
      have hmem := (hO.ge (mem_image_of_mem (F i) (x := (s, k s)) ⟨hs,
        lt_of_le_of_lt (by norm_num) (abs_lt.1 (hk s)).1, (abs_lt.1 (hk s)).2.trans_le
            (by norm_num)⟩)).2
      have hwB : K (F i (s, k s)) ∉ B := he ▸ hw.1.2
      have hB' : F i (s, k s) ∉ B := fun h => hwB (by rwa [hK.apply_of_mem h])
      have h1 : ρ (K (F i (s, k s))) = -1 := he ▸ hw.1.1
      rw [hK.angle _ hB' (hmem.resolve_left hB')] at h1
      norm_num [Complex.ext_iff] at h1
  have hw₀ : w ∉ Manifold3.circleSet l ∪ Manifold3.circleSet u := by
    rintro (h | h) <;> obtain ⟨i, s, he⟩ := mem_iUnion.1 h
    · exact hoff hK₁ abs_climb_lt i ((hlr i).le ⟨s, congrArg θ he⟩)
    · exact hoff hK₂ hk2 i ((hur' i).le ⟨s, congrArg θ he⟩)
  have hsurf : range θ = {q | q ∈ B ∨ (ρ q).im ≤ 0} ∩ {q | q ∈ B ∨ 0 ≤ (ρ q).im} :=
    hθr.trans (halfBook_inter h.norm_angle).symm
  have hun : {q | q ∈ B ∨ (ρ q).im ≤ 0} ∪ {q | q ∈ B ∨ 0 ≤ (ρ q).im} = univ :=
    eq_univ_of_forall fun q => (le_total (ρ q).im 0).imp Or.inr Or.inr
  refine ⟨⟨hX, hC.isLocalDiffeomorph, hC.injective, hC.preserves, hC.mem_lower_iff,
    hC.mem_upper_iff, ?_, fun i => Surgery.isSmoothEmbedding_symm_comp Φ (hlow i),
    fun i => Surgery.isSmoothEmbedding_symm_comp Φ (hup i), ?_, ?_⟩, ?_⟩
  · rw [hC.range_level, ← hθr, hsurf]
  · intro i j s t hst
    refine Surgery.exists_axesChart_of_velocity Φ (Surgery.isSmoothEmbedding_symm_comp Φ (hlow i))
      (Surgery.isSmoothEmbedding_symm_comp Φ (hup j)) hst ?_
    have hΦ : ⇑Φ.symm ∘ ⇑Φ = id := funext Φ.symm_apply_apply
    rw [← comp_assoc, ← comp_assoc, hΦ]
    exact hcross i j s t (Φ.injective hst)
  · exact isPointedHeegaardDiagram_of_cuts hS hθ hsurf hun (fun i => (hlow i).isEmbedding)
      (fun i => (hup i).isEmbedding) hE₁' hE₂'
      (fun p hp => MOV.exists_isCrossingChart_of_crosses hfl hfu hcross hp) hw₀
  · have hball := nonempty_homeomorph_ball hQ₂
    rwa [iUnion_congr fun i => harc k i] at hball

end FurtherProofs.ContactClass
