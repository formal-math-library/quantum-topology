import Canon.Lemmas.Links2.Proofs.Sutured.LevelSurface
import Canon.Lemmas.Links2.Proofs.Sutured.Piece
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim
import Canon.Published2.SuturedManifold.ProductSurface

/-!
# Product sheets are product discs and product annuli

A sheet of a piece is cut out by a map to the circle. In an official sutured manifold that is a copy
of the piece it is an official product disc or product annulus exactly when it is a disc that meets
the sutures twice, or an annulus off the sutures from one part of the edge to the other. The product
sheets of the proofs are those of them whose rims are essential and normal and whose class is not
zero.

## Main results

* `Published2.Links.Sutured.isProductDisc_iff`, `Published2.Links.Sutured.isProductAnnulus_iff`
* `Published2.Links.Sutured.isProductAnnulus_iff_official`
* `Published2.Links.Sutured.isProductSheet_iff_official`
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric

noncomputable section

namespace Published2.Links.Sutured

open Published2.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {P : Canon.Sutured.Piece N}
  {φ : N → ℂ} {e : M → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A sheet is a level surface, of the imaginary part where the real part is positive. -/
theorem isLevelOn_sheet (hφ : P.IsSheet φ) :
    IsLevelOn P.height (fun y => (φ y).im) {y | 0 < (φ y).re} (P.sheet φ) where
  contMDiff := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  isClosed := (isClosed_le continuous_const P.isCompactSide.contMDiff.continuous).inter
    (isClosed_singleton.preimage hφ.contMDiff.continuous)
  isOpen := isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  mem_iff y hy := by
    refine ⟨fun h => by simp [h.2], fun h => ⟨hy, ?_⟩⟩
    have h1 := Complex.sq_norm (φ y)
    rw [hφ.norm_eq_one y hy, Complex.normSq_apply, h.2, mul_zero, add_zero] at h1
    exact Complex.ext ((mul_self_eq_one_iff.1 (by linarith)).resolve_right fun h2 => by
      linarith [show 0 < (φ y).re from h.1]) h.2
  regular y hy h := hφ.regular y h hy.2
  transverse y hy h := hφ.transverse y h hy.2

/-- The part of the copy over a set in the side is homeomorphic to it. -/
theorem exists_homeomorph_preimage (hc : γ.IsSideCopy o₀ P.height P.sign e) {S : Set N}
    (hS : S ⊆ P.side) : ∃ k : ↥(e ⁻¹' S) ≃ₜ ↥S, ∀ x, (k x : N) = e x :=
  have h : e '' (e ⁻¹' S) = S := image_preimage_eq_of_subset (hS.trans hc.range_eq.superset)
  ⟨(hc.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h), fun _ => rfl⟩

/-- The official sutures are the points that go to the sutures. -/
theorem mem_sutures_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (x : M) :
    x ∈ sutures γ ↔ e x ∈ P.sutures := by
  rw [← hc.isEmbedding.injective.mem_set_image, image_sutures hc]; rfl

/-- The sheet and the sutures have the same points in common in the copy. -/
theorem image_inter_sutures (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    e '' (e ⁻¹' P.sheet φ ∩ sutures γ) = P.rim φ ∩ P.sutures := by
  rw [image_preimage_inter, image_sutures hc]
  exact ext fun y => ⟨fun h => ⟨⟨h.2.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.1.ge, h.1.2⟩, h.2⟩⟩

/-- **Product discs.** A sheet is an official product disc exactly when it is a disc that meets the
sutures in two points. -/
theorem isProductDisc_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (hφ : P.IsSheet φ) :
    IsProductDisc γ (e ⁻¹' P.sheet φ) ↔
      Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1) ∧ (P.rim φ ∩ P.sutures).ncard = 2 := by
  obtain ⟨k, -⟩ := exists_homeomorph_preimage hc (S := P.sheet φ) fun y hy => hy.1
  have hcard : (e ⁻¹' P.sheet φ ∩ sutures γ).encard = (P.rim φ ∩ P.sutures).encard := by
    rw [← image_inter_sutures hc, hc.isEmbedding.injective.encard_image]
  have htwo : (P.rim φ ∩ P.sutures).encard = 2 ↔ (P.rim φ ∩ P.sutures).ncard = 2 := by
    rw [ncard_def, ENat.toNat_eq_iff two_ne_zero]; rfl
  refine ⟨fun h => ⟨h.2.1.map k.symm.trans, htwo.1 (hcard.symm.trans h.2.2.1)⟩, fun h =>
    ⟨(isLevelOn_sheet hφ).isProperSubmanifold hc P.isCompactSide, h.1.map k.trans,
      hcard.trans (htwo.2 h.2), fun x hx => ?_⟩⟩
  obtain ⟨hy, hs⟩ : e x ∈ P.rim φ ∩ P.sutures :=
    (image_inter_sutures hc).subset (mem_image_of_mem e hx)
  -- near the point the height, the sign and the imaginary part take all small values
  let F : N → ℝ × ℝ × ℝ := fun y => (P.height y, P.sign y, (φ y).im)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := P.isCompactSide.contMDiff.prodMk_space
    (P.contMDiff_sign.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff))
  have hopen : Filter.map F (𝓝 (e x)) = 𝓝 (F (e x)) :=
    Manifold.map_nhds_eq_of_surjective_mfderiv ((hF.of_le (by simp)) (e x))
      (hφ.transverse_sutures _ hy.1 hs.2 hy.2) BoundarylessManifold.isInteriorPoint
  have hF0 : F (e x) = (0, 0, 0) := by simp [F, hy.1, hs.2, hy.2]
  have key : ∀ p : ℝ → Prop, (∃ᶠ t in 𝓝 (0 : ℝ), p t) → ∀ S : Set M,
      (∀ z ∈ (𝓡∂ 3).boundary M, p (P.sign (e z)) → z ∈ S) →
      x ∈ closure (e ⁻¹' P.sheet φ ∩ S) := by
    intro p hp S hS
    rw [mem_closure_iff_nhds]
    intro V hV
    rw [hc.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    have hre : {y | 0 < (φ y).re} ∈ 𝓝 (e x) :=
      (isLevelOn_sheet hφ).isOpen.mem_nhds (by simp [hy.2])
    have himg : F '' (W ∩ {y | 0 < (φ y).re}) ∈ 𝓝 ((0, 0, 0) : ℝ × ℝ × ℝ) := by
      rw [← hF0, ← hopen]
      exact image_mem_map (inter_mem hW hre)
    have hline : Tendsto (fun t : ℝ => ((0, t, 0) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0, 0)) :=
      Continuous.tendsto (by fun_prop) 0
    obtain ⟨t, ht, y, ⟨hyW, hyr⟩, hyt⟩ := (hp.and_eventually (hline himg)).exists
    obtain ⟨h0, hst, hi⟩ : P.height y = 0 ∧ P.sign y = t ∧ (φ y).im = 0 := by
      simpa [F] using hyt
    obtain ⟨z, hz, rfl⟩ := hc.image_boundary.superset (show P.height y = 0 from h0)
    exact ⟨z, hWV hyW, ((isLevelOn_sheet hφ).mem_iff _ h0.ge).2 ⟨hyr, hi⟩, hS z hz (hst ▸ ht)⟩
  have hsut : ∀ z, P.sign (e z) ≠ 0 → z ∉ sutures γ := fun z hz h =>
    hz ((mem_sutures_iff hc z).1 h).2
  constructor
  · refine key (fun t => 0 < t) (frequently_gt_nhds 0) _ fun z hz hp =>
      ⟨hc.isEmbedding.injective.mem_set_image.1 ?_, hsut z hp.ne'⟩
    rw [image_positivePart hc]
    exact ⟨(mem_boundary_iff hc z).1 hz, hp.le⟩
  · refine key (fun t => t < 0) (frequently_lt_nhds 0) _ fun z hz hp =>
      ⟨hc.isEmbedding.injective.mem_set_image.1 ?_, hsut z hp.ne⟩
    rw [image_negativePart hc]
    exact ⟨(mem_boundary_iff hc z).1 hz, hp.le⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- **Product annuli.** A sheet is an official product annulus exactly when it is an annulus off the
sutures with boundary circles in both parts of the edge. -/
theorem isProductAnnulus_iff (hc : γ.IsSideCopy o₀ P.height P.sign e) (hφ : P.IsSheet φ) :
    IsProductAnnulus γ (e ⁻¹' P.sheet φ) ↔
      Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1) ∧ Disjoint (P.rim φ) P.sutures ∧
        (P.rim φ ∩ P.rPlus).Nonempty ∧ (P.rim φ ∩ P.rMinus).Nonempty := by
  obtain ⟨k, hk⟩ := exists_homeomorph_preimage hc (S := P.sheet φ) fun y hy => hy.1
  have hdis : Disjoint (e ⁻¹' P.sheet φ) (sutures γ) ↔ Disjoint (P.rim φ) P.sutures := by
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← image_inter_sutures hc,
      image_eq_empty]
  constructor
  · rintro ⟨-, hd, h, hm, hp⟩
    have hp1 := (image_positivePart hc).subset (mem_image_of_mem e (hp 1))
    have hm1 := (image_negativePart hc).subset (mem_image_of_mem e (hm 1))
    exact ⟨⟨k.symm.trans h.symm⟩, hdis.1 hd, ⟨_, ⟨hp1.1, (h (1, 1)).2.2⟩, hp1⟩,
      ⟨_, ⟨hm1.1, (h (1, 0)).2.2⟩, hm1⟩⟩
  · rintro ⟨hA, hd, hp, hm⟩
    obtain ⟨a, ha, har, hrim, hs, -⟩ := hφ.exists_annulus_ends hA hd hp hm
    let h : Circle × I ≃ₜ ↥(e ⁻¹' P.sheet φ) :=
      ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans
        (ha.toHomeomorph.trans ((Homeomorph.setCongr har).trans k.symm))
    have hh : ∀ z t, e (h (z, t)) = a (z, unitInterval.symm t) := fun z t => by
      rw [← hk]; simp only [h, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
    refine ⟨(isLevelOn_sheet hφ).isProperSubmanifold hc P.isCompactSide, hdis.2 hd, h,
      fun z => hc.isEmbedding.injective.mem_set_image.1 ?_,
      fun z => hc.isEmbedding.injective.mem_set_image.1 ?_⟩
    · rw [image_negativePart hc, hh, unitInterval.symm_zero]
      exact ⟨(hrim.ge (Or.inr ⟨z, rfl⟩)).1, (hs z).2.le⟩
    · rw [image_positivePart hc, hh, unitInterval.symm_one]
      exact ⟨(hrim.ge (Or.inl ⟨z, rfl⟩)).1, (hs z).1.le⟩

/-- The product annuli of the proofs are the sheets that are official product annuli with essential
boundary circles and a class that is not zero. -/
theorem isProductAnnulus_iff_official (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    Canon.Sutured.IsProductAnnulus P φ ↔
      P.IsSheet φ ∧ IsProductAnnulus γ (e ⁻¹' P.sheet φ) ∧ ¬ Canon.Sutured.IsNullSheet P φ ∧
        ∀ x ∈ P.rim φ, ¬ ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧
          MapsTo f (closedBall 0 1) P.side ∧ InjOn f (sphere 0 1) ∧
          f '' sphere 0 1 = connectedComponentIn (P.rim φ) x := by
  constructor
  · rintro ⟨hφ, -, hn, hA, hd, hp, hm, hess⟩
    exact ⟨hφ, (isProductAnnulus_iff hc hφ).2 ⟨hA, hd, hp, hm⟩, hn, hess⟩
  · rintro ⟨hφ, h, hn, hess⟩
    obtain ⟨⟨k⟩, hd, hp, hm⟩ := (isProductAnnulus_iff hc hφ).1 h
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (P.sheet φ) := k.symm.surjective.connectedSpace k.symm.continuous
    exact ⟨hφ, isConnected_iff_connectedSpace.2 this, hn, ⟨k⟩, hd, hp, hm, hess⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- The product sheets of the proofs are their product annuli and the sheets that are official
product discs with a class that is not zero, as far as their rims are normal. -/
theorem isProductSheet_iff_official (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    Canon.Sutured.IsProductSheet P φ ↔
      P.HasNormalRim φ ∧ (Canon.Sutured.IsProductAnnulus P φ ∨
        P.IsSheet φ ∧ IsProductDisc γ (e ⁻¹' P.sheet φ) ∧ ¬ Canon.Sutured.IsNullSheet P φ) := by
  refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hφ, -, hn, hD, h2⟩
    exact ⟨hφ, (isProductDisc_iff hc hφ).2 ⟨hD, h2⟩, hn⟩
  · rintro ⟨hφ, h, hn⟩
    obtain ⟨⟨k⟩, h2⟩ := (isProductDisc_iff hc hφ).1 h
    have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
    have : ConnectedSpace (P.sheet φ) := k.symm.surjective.connectedSpace k.symm.continuous
    exact ⟨hφ, isConnected_iff_connectedSpace.2 this, hn, ⟨k⟩, h2⟩

end Published2.Links.Sutured

end
