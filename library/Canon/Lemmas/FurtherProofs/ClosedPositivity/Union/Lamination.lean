/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.MarkedSurface.Lamination

/-!
# Laminations of an open and closed part of a surface

Let `j : S₁ → S` be the inclusion of an open and closed part of a space, with a continuous
retraction. A diagram of the part is irreducible exactly when its image is, and two diagrams of the
part are isotopic exactly when their images are: discs and isotopies are connected, so they stay in
the part. So the laminations of a space with two complementary parts are the pairs of laminations of
the parts.

## Main results

* `FurtherProofs.MullerBracelet.isIrreducible_image_iff`: irreducible diagrams.
* `FurtherProofs.MullerBracelet.ambientIsotopic_image_iff`: isotopic diagrams.
* `FurtherProofs.MullerBracelet.isIntegerLamination_comapDomain`: the lamination of a part.
* `FurtherProofs.MullerBracelet.isIntegerLamination_of_comapDomain`: the lamination of the whole
  space.
-/

open Set Function Topology

noncomputable section

namespace FurtherProofs.MullerBracelet

open _root_.MarkedSurface

variable {S S₁ S₂ : Type*} [TopologicalSpace S] [TopologicalSpace S₁] [TopologicalSpace S₂]
  {j : S₁ → S} {r : S → S₁} {M : Set S} {K K' : Set S₁}

/-! ### Diagrams -/

/-- Near a point of an open part, a set of the part and its image have the same charts. -/
theorem exists_chart_image_iff (hj : IsOpenEmbedding j) {T : Type*} [TopologicalSpace T] {p : S₁}
    {q : T → Prop} {A : Set T} :
    (∃ e : OpenPartialHomeomorph S T, j p ∈ e.source ∧ q (e (j p)) ∧
        e '' (j '' K ∩ e.source) = A ∩ e.target) ↔
      ∃ e : OpenPartialHomeomorph S₁ T, p ∈ e.source ∧ q (e p) ∧
        e '' (K ∩ e.source) = A ∩ e.target := by
  have : Nonempty S₁ := ⟨p⟩
  constructor
  · rintro ⟨e, hp, hq, he⟩
    rw [image_inter_source_eq_iff] at he
    refine ⟨(hj.toOpenPartialHomeomorph j).trans e, by simpa using hp, by simpa using hq, ?_⟩
    rw [image_inter_source_eq_iff]
    intro x hx
    rw [← hj.injective.mem_set_image (s := K)]
    exact he _ (by simpa using hx)
  · rintro ⟨e, hp, hq, he⟩
    rw [image_inter_source_eq_iff] at he
    have hs : ∀ x, (hj.toOpenPartialHomeomorph j).symm (j x) = x := fun x =>
      (hj.toOpenPartialHomeomorph j).left_inv (mem_univ x)
    refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans e,
      ⟨(hj.toOpenPartialHomeomorph j).map_source (mem_univ p), ?_⟩, ?_, ?_⟩
    · show (hj.toOpenPartialHomeomorph j).symm (j p) ∈ e.source
      rwa [hs]
    · show q (e ((hj.toOpenPartialHomeomorph j).symm (j p)))
      rwa [hs]
    · rw [image_inter_source_eq_iff]
      rintro _ ⟨⟨x, -, rfl⟩, hx⟩
      change (hj.toOpenPartialHomeomorph j).symm (j x) ∈ e.source at hx
      show j x ∈ j '' K ↔ e ((hj.toOpenPartialHomeomorph j).symm (j x)) ∈ A
      rw [hs] at hx ⊢
      rw [hj.injective.mem_set_image, he x hx]

/-- A set of an open part is a curve diagram exactly when its image is. -/
theorem isCurveDiagram_image_iff (hj : IsOpenEmbedding j) :
    IsCurveDiagram M (j '' K) ↔ IsCurveDiagram (j ⁻¹' M) K := by
  have hpl : ∀ p A, PlanarAt (j '' K) (j p) A ↔ PlanarAt K p A := fun p A =>
    exists_chart_image_iff hj (q := fun z => z = 0)
  have hhp : ∀ p A, HalfPlanarAt (j '' K) (j p) A ↔ HalfPlanarAt K p A := fun p A =>
    exists_chart_image_iff hj (q := fun z : halfPlane => (z : ℂ) = 0)
  have hfin : (j '' K ∩ M).Finite ↔ (K ∩ j ⁻¹' M).Finite := by
    rw [← image_inter_preimage, finite_image_iff hj.injective.injOn]
  constructor
  · refine fun h => ⟨hj.isInducing.isCompact_iff.2 h.1, fun p hp hpM => ?_, fun p hp hpM => ?_,
      hfin.1 h.4⟩
    · simpa only [hpl] using h.2 (j p) (mem_image_of_mem j hp) hpM
    · simpa only [hpl, hhp] using h.3 (j p) (mem_image_of_mem j hp) hpM
  · refine fun h => ⟨hj.isInducing.isCompact_iff.1 h.1, ?_, ?_, hfin.2 h.4⟩
    · rintro _ ⟨p, hp, rfl⟩ hpM
      simpa only [hpl] using h.2 p hp hpM
    · rintro _ ⟨p, hp, rfl⟩ hpM
      simpa only [hpl, hhp] using h.3 p hp hpM

section Retraction

variable (hj : Continuous j) (hr : Continuous r) (hrj : LeftInverse r j) (hcl : IsClopen (range j))

include hj hr hrj hcl

/-- The inclusion of an open and closed part is an open embedding. -/
theorem isOpenEmbedding_of_leftInverse : IsOpenEmbedding j :=
  ⟨hrj.isEmbedding hr hj, hcl.isOpen⟩

/-- A disc whose boundary lies in an open and closed part is a disc of the part. -/
theorem isDisk_preimage {B C : Set S} (hB : IsDisk B C) (hC : C ⊆ range j) :
    B ⊆ range j ∧ IsDisk (j ⁻¹' B) (j ⁻¹' C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  have hj' := isOpenEmbedding_of_leftInverse hj hr hrj hcl
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hsub : range f ⊆ range j :=
    (isPreconnected_range hf.continuous).subset_isClopen hcl
      ⟨f ⟨1, by simp⟩, mem_range_self _, hC ⟨⟨1, by simp⟩, by simp, rfl⟩⟩
  have hjr : ∀ z, j (r (f z)) = f z := fun z => by
    obtain ⟨x, hx⟩ := hsub ⟨z, rfl⟩
    rw [← hx, hrj]
  refine ⟨hsub, r ∘ f, ?_, ?_, ?_⟩
  · refine IsEmbedding.of_comp (hr.comp hf.continuous) hj ?_
    convert hf using 1
    exact funext hjr
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hjr z).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [comp_apply, hz, hrj]⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hjr z).symm⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, by rw [comp_apply, hx, hrj]⟩

omit hj hr hrj hcl in
/-- The image of a disc of a part. -/
theorem isDisk_image (hj' : IsOpenEmbedding j) {B C : Set S₁} (hB : IsDisk B C) :
    IsDisk (j '' B) (j '' C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  exact ⟨j ∘ f, hj'.isEmbedding.comp hf, range_comp _ _, image_comp _ _ _⟩

/-- A diagram of an open and closed part is irreducible exactly when its image is. -/
theorem isIrreducible_image_iff : IsIrreducible M (j '' K) ↔ IsIrreducible (j ⁻¹' M) K := by
  have hj' := isOpenEmbedding_of_leftInverse hj hr hrj hcl
  have hK : j ⁻¹' (j '' K) = K := preimage_image_eq K hj'.injective
  have hinter : ∀ B : Set S₁, j '' B ∩ M = j '' (B ∩ j ⁻¹' M) := fun B =>
    (image_inter_preimage j B M).symm
  have hloop : ∀ {L P}, IsLoopRemoval M (j '' K) L P →
      P ⊆ range j ∧ IsLoopRemoval (j ⁻¹' M) K (j ⁻¹' L) (j ⁻¹' P) := by
    rintro L P ⟨B, C, hB, h, hd, rfl, hPC⟩
    obtain ⟨hBj, hB'⟩ := isDisk_preimage hj hr hrj hcl hB
      ((subset_union_right.trans h.ge).trans (image_subset_range j K))
    exact ⟨inter_subset_left.trans hBj, j ⁻¹' B, j ⁻¹' C, hB',
      by rw [← preimage_union, ← h, hK], by rw [← preimage_inter, hd, preimage_empty],
      preimage_inter.symm, by rw [← preimage_inter, hPC, preimage_empty]⟩
  have hloop' : ∀ {L P}, IsLoopRemoval (j ⁻¹' M) K L P →
      IsLoopRemoval M (j '' K) (j '' L) (j '' P) := by
    rintro L P ⟨B, C, hB, rfl, hd, rfl, hPC⟩
    exact ⟨j '' B, j '' C, isDisk_image hj' hB, image_union _ _ _,
      by rw [← image_inter hj'.injective, hd, image_empty], hinter B,
      by rw [← image_inter hj'.injective, hPC, image_empty]⟩
  have hmono : HasMonogon M (j '' K) ↔ HasMonogon (j ⁻¹' M) K := by
    constructor
    · rintro ⟨B, C, L, p, hB, hL, h, hd, hp, hpC⟩
      obtain ⟨hBj, hB'⟩ := isDisk_preimage hj hr hrj hcl hB
        ((subset_union_right.trans h.ge).trans (image_subset_range j K))
      obtain ⟨p, rfl⟩ := hBj (hp.ge rfl).1
      have hpre : j ⁻¹' {j p} = {p} := by
        rw [← image_singleton, preimage_image_eq _ hj'.injective]
      exact ⟨j ⁻¹' B, j ⁻¹' C, j ⁻¹' L, p, hB', hL.preimage hj, by rw [← preimage_union, ← h, hK],
        by rw [← preimage_inter, ← hpre]; exact preimage_mono hd,
        by rw [← preimage_inter, hp, hpre], hpC⟩
    · rintro ⟨B, C, L, p, hB, hL, rfl, hd, hp, hpC⟩
      exact ⟨j '' B, j '' C, j '' L, j p, isDisk_image hj' hB,
        (IsClosedEmbedding.mk hj'.isEmbedding hcl.isClosed).isClosedMap _ hL, image_union _ _ _,
        by rw [← image_inter hj'.injective, ← image_singleton]; exact image_mono hd,
        by rw [hinter, hp, image_singleton], mem_image_of_mem j hpC⟩
  have hpl : ∀ p A, PlanarAt (j '' K) (j p) A ↔ PlanarAt K p A := fun p A =>
    exists_chart_image_iff hj' (q := fun z => z = 0)
  refine and_congr (isCurveDiagram_image_iff hj') (and_congr ?_ (and_congr ?_ (and_congr ?_
    (not_congr hmono))))
  · rw [forall_mem_image]
    exact forall₂_congr fun p _ => by rw [hpl]; rfl
  · exact ⟨fun h L hL => h _ (image_empty j ▸ hloop' hL), fun h L hL => h _ (hloop hL).2⟩
  · refine ⟨fun h L p hL => h _ (j p) (image_singleton ▸ hloop' hL), fun h L p hL => ?_⟩
    obtain ⟨hp, hL'⟩ := hloop hL
    obtain ⟨p, rfl⟩ := hp rfl
    rw [← image_singleton, preimage_image_eq _ hj'.injective] at hL'
    exact h _ p hL'

/-! ### Isotopies -/

omit hj hr hrj [TopologicalSpace S₁] in
/-- An isotopy keeps an open and closed part. -/
theorem isotopy_mem_iff {g : unitInterval → S ≃ₜ S}
    (hg : Continuous fun x : unitInterval × S => g x.1 x.2) (hg0 : g 0 = Homeomorph.refl S)
    (t : unitInterval) (x : S) : g t x ∈ range j ↔ x ∈ range j := by
  have h : IsClopen ((fun t => g t x) ⁻¹' range j) :=
    hcl.preimage (hg.comp (continuous_id.prodMk continuous_const))
  have h0 : g 0 x = x := by rw [hg0]; rfl
  rcases isClopen_iff.1 h with h | h
  · exact iff_of_false (fun ht => h.le ht) fun hx =>
      h.le (show g 0 x ∈ range j by rwa [h0])
  · refine iff_of_true (h.ge (mem_univ t)) ?_
    have h1 : g 0 x ∈ range j := h.ge (mem_univ 0)
    rwa [h0] at h1

/-- Two sets of an open and closed part are isotopic exactly when their images are. -/
theorem ambientIsotopic_image_iff :
    AmbientIsotopic M (j '' K) (j '' K') ↔ AmbientIsotopic (j ⁻¹' M) K K' := by
  classical
  constructor
  · rintro ⟨g, hg, hg0, hM, himg⟩
    have hjr : ∀ t x, j (r (g t (j x))) = g t (j x) := fun t x => by
      obtain ⟨y, hy⟩ := (isotopy_mem_iff hcl hg hg0 t (j x)).2 (mem_range_self x)
      rw [← hy, hrj]
    have hjr' : ∀ t x, j (r ((g t).symm (j x))) = (g t).symm (j x) := fun t x => by
      obtain ⟨y, hy⟩ := (isotopy_mem_iff hcl hg hg0 t ((g t).symm (j x))).1
        (by rw [Homeomorph.apply_symm_apply]; exact mem_range_self x)
      rw [← hy, hrj]
    refine ⟨fun t =>
      { toFun := fun x => r (g t (j x))
        invFun := fun x => r ((g t).symm (j x))
        left_inv := fun x => by dsimp only; rw [hjr, Homeomorph.symm_apply_apply, hrj]
        right_inv := fun x => by dsimp only; rw [hjr', Homeomorph.apply_symm_apply, hrj]
        continuous_toFun := hr.comp ((g t).continuous.comp hj)
        continuous_invFun := hr.comp ((g t).symm.continuous.comp hj) },
      hr.comp (hg.comp (continuous_fst.prodMk (hj.comp continuous_snd))), ?_, fun t x hx => ?_, ?_⟩
    · ext x
      show r (g 0 (j x)) = x
      rw [hg0]
      exact hrj x
    · show r (g t (j x)) = x
      rw [hM t _ hx, hrj]
    · show (fun x => r (g 1 (j x))) '' K = K'
      rw [← image_image r (fun x => g 1 (j x)), ← image_image (g 1) j, himg, image_image]
      simp only [hrj _, image_id']
  · rintro ⟨g, hg, hg0, hM, rfl⟩
    have key : ∀ f : S₁ → S₁, ∀ x, (range j).piecewise (fun x => j (f (r x))) id (j x) = j (f x) :=
      fun f x => by rw [piecewise_eq_of_mem _ _ _ (mem_range_self x), hrj]
    have key' : ∀ f : S₁ → S₁, ∀ x ∉ range j, (range j).piecewise (fun x => j (f (r x))) id x = x :=
      fun f x hx => piecewise_eq_of_notMem _ _ _ hx
    have hinv : ∀ f f' : S₁ → S₁, (∀ x, f' (f x) = x) → ∀ x,
        (range j).piecewise (fun x => j (f' (r x))) id
          ((range j).piecewise (fun x => j (f (r x))) id x) = x := by
      intro f f' hf x
      by_cases hx : x ∈ range j
      · obtain ⟨x, rfl⟩ := hx
        rw [key, key, hf]
      · rw [key' _ _ hx, key' _ _ hx]
    have hcont : ∀ f : S₁ → S₁, Continuous f →
        Continuous ((range j).piecewise (fun x => j (f (r x))) id) := fun f hf =>
      (hj.comp (hf.comp hr)).piecewise (by simp [hcl.frontier_eq]) continuous_id
    refine ⟨fun t =>
      { toFun := (range j).piecewise (fun x => j (g t (r x))) id
        invFun := (range j).piecewise (fun x => j ((g t).symm (r x))) id
        left_inv := hinv _ _ (g t).symm_apply_apply
        right_inv := hinv _ _ (g t).apply_symm_apply
        continuous_toFun := hcont _ (g t).continuous
        continuous_invFun := hcont _ (g t).symm.continuous }, ?_, ?_, fun t x hx => ?_, ?_⟩
    · have h : Continuous ((Prod.snd ⁻¹' range j : Set (unitInterval × S)).piecewise
          (fun x => j (g x.1 (r x.2))) Prod.snd) :=
        (hj.comp (hg.comp (continuous_fst.prodMk (hr.comp continuous_snd)))).piecewise
          (by simp [(hcl.preimage continuous_snd).frontier_eq]) continuous_snd
      exact h
    · ext x
      show (range j).piecewise (fun x => j (g 0 (r x))) id x = x
      by_cases hx : x ∈ range j
      · obtain ⟨x, rfl⟩ := hx
        rw [key, hg0]
        rfl
      · exact key' _ _ hx
    · show (range j).piecewise (fun x => j (g t (r x))) id x = x
      by_cases hxj : x ∈ range j
      · obtain ⟨x, rfl⟩ := hxj
        rw [key, hM t x hx]
      · exact key' _ _ hxj
    · show (range j).piecewise (fun x => j (g 1 (r x))) id '' (j '' K) = j '' (g 1 '' K)
      rw [image_image, image_image]
      exact image_congr fun x _ => key _ x

/-! ### Laminations -/

/-- A set of an open and closed part is a connected irreducible diagram exactly when its image
is. -/
theorem isIrreducible_and_isConnected_image_iff :
    IsIrreducible M (j '' K) ∧ IsConnected (j '' K \ M) ↔
      IsIrreducible (j ⁻¹' M) K ∧ IsConnected (K \ j ⁻¹' M) := by
  have hj' := isOpenEmbedding_of_leftInverse hj hr hrj hcl
  have hdiff : j '' K \ M = j '' (K \ j ⁻¹' M) := by
    rw [image_sdiff hj'.injective, image_preimage_eq_inter_range, sdiff_inter,
      sdiff_eq_empty.2 (image_subset_range j K), union_empty]
  rw [isIrreducible_image_iff hj hr hrj hcl, hdiff]
  exact and_congr_right fun _ =>
    ⟨fun h => ⟨h.1.of_image, hj'.isInducing.isPreconnected_image.1 h.2⟩,
      fun h => ⟨h.1.image j, hj'.isInducing.isPreconnected_image.2 h.2⟩⟩

/-- The curves of a lamination which lie in an open and closed part form a lamination of the
part. -/
theorem isIntegerLamination_comapDomain {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (hinj : InjOn (image j) (image j ⁻¹' μ.support)) :
    IsIntegerLamination (j ⁻¹' M) (μ.comapDomain (image j) hinj) := by
  have hmem : ∀ C ∈ (μ.comapDomain (image j) hinj).support, j '' C ∈ μ.support := fun C hC => by
    simpa using hC
  refine ⟨fun C hC => (isIrreducible_and_isConnected_image_iff hj hr hrj hcl).1
    (hμ.1 _ (hmem C hC)), fun C hC C' hC' hne => ?_⟩
  obtain ⟨h1, h2⟩ := hμ.2 _ (hmem C hC) _ (hmem C' hC') (hrj.injective.image_injective.ne hne)
  exact ⟨fun x hx => h1 ⟨mem_image_of_mem j hx.1, mem_image_of_mem j hx.2⟩,
    fun h => h2 ((ambientIsotopic_image_iff hj hr hrj hcl).2 h)⟩

omit hj hr hrj hcl [TopologicalSpace S] [TopologicalSpace S₁] [TopologicalSpace S₂] in
/-- The weights of the union of two collections of curves in disjoint parts. -/
theorem mapDomain_image_add_apply {j₂ : S₂ → S} (hj₁ : Injective j) (hj₂ : Injective j₂)
    (hd : Disjoint (range j) (range j₂)) (μ₁ : Set S₁ →₀ ℕ) {μ₂ : Set S₂ →₀ ℕ} (h0 : μ₂ ∅ = 0)
    (C : Set S₁) : (μ₁.mapDomain (image j) + μ₂.mapDomain (image j₂)) (j '' C) = μ₁ C := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply hj₁.image_injective, Nat.add_eq_left]
  by_cases h : j '' C ∈ range (image j₂)
  · obtain ⟨C', hC'⟩ := h
    have hC : C' = ∅ := image_eq_empty.1 <| disjoint_self.1 <|
      hd.mono (hC'.le.trans (image_subset_range _ _)) (image_subset_range _ _)
    rw [← hC', Finsupp.mapDomain_apply hj₂.image_injective, hC, h0]
  · exact Finsupp.mapDomain_of_notMem_range _ _ h

/-- A collection of curves in two disjoint open and closed parts is a lamination when the curves in
each part are. -/
theorem isIntegerLamination_of_comapDomain {j₂ : S₂ → S} {r₂ : S → S₂} (hj₂ : Continuous j₂)
    (hr₂ : Continuous r₂) (hrj₂ : LeftInverse r₂ j₂) (hcl₂ : IsClopen (range j₂))
    (hd : Disjoint (range j) (range j₂)) {μ : Set S →₀ ℕ}
    (hsub : ∀ C ∈ μ.support, C ⊆ range j ∨ C ⊆ range j₂)
    (hinj : InjOn (image j) (image j ⁻¹' μ.support))
    (hinj₂ : InjOn (image j₂) (image j₂ ⁻¹' μ.support))
    (h₁ : IsIntegerLamination (j ⁻¹' M) (μ.comapDomain (image j) hinj))
    (h₂ : IsIntegerLamination (j₂ ⁻¹' M) (μ.comapDomain (image j₂) hinj₂)) :
    IsIntegerLamination M μ := by
  have hmem : ∀ C, j '' C ∈ μ.support → C ∈ (μ.comapDomain (image j) hinj).support :=
    fun C hC => by simpa using hC
  have hmem₂ : ∀ C, j₂ '' C ∈ μ.support → C ∈ (μ.comapDomain (image j₂) hinj₂).support :=
    fun C hC => by simpa using hC
  have h1 : ∀ C ∈ μ.support, IsIrreducible M C ∧ IsConnected (C \ M) := by
    intro C hC
    rcases hsub C hC with h | h
    · obtain ⟨C, rfl⟩ := subset_range_iff_exists_image_eq.1 h
      exact (isIrreducible_and_isConnected_image_iff hj hr hrj hcl).2 (h₁.1 C (hmem C hC))
    · obtain ⟨C, rfl⟩ := subset_range_iff_exists_image_eq.1 h
      exact (isIrreducible_and_isConnected_image_iff hj₂ hr₂ hrj₂ hcl₂).2 (h₂.1 C (hmem₂ C hC))
  have hiso : ∀ C ∈ μ.support, ∀ C', AmbientIsotopic M C C' → (C ⊆ range j ↔ C' ⊆ range j) := by
    rintro C - _ ⟨g, hg, hg0, -, rfl⟩
    rw [image_subset_iff]
    exact forall₂_congr fun x _ => (isotopy_mem_iff hcl hg hg0 1 x).symm
  refine ⟨h1, fun C hC C' hC' hne => ?_⟩
  have hne₂ : ∀ C ∈ μ.support, C ⊆ range j₂ → ¬ C ⊆ range j := fun C hC h₂ h₁ => by
    obtain ⟨x, hx, -⟩ := (h1 C hC).2.1
    exact disjoint_left.1 hd (h₁ hx) (h₂ hx)
  rcases hsub C hC with h | h <;> rcases hsub C' hC' with h' | h'
  · obtain ⟨C, rfl⟩ := subset_range_iff_exists_image_eq.1 h
    obtain ⟨C', rfl⟩ := subset_range_iff_exists_image_eq.1 h'
    obtain ⟨h3, h4⟩ := h₁.2 C (hmem C hC) C' (hmem C' hC') fun e => hne (e ▸ rfl)
    rw [← image_inter hrj.injective, image_subset_iff]
    exact ⟨h3, fun e => h4 ((ambientIsotopic_image_iff hj hr hrj hcl).1 e)⟩
  · exact ⟨fun x hx => (disjoint_left.1 hd (h hx.1) (h' hx.2)).elim,
      fun e => hne₂ C' hC' h' ((hiso C hC C' e).1 h)⟩
  · exact ⟨fun x hx => (disjoint_left.1 hd (h' hx.2) (h hx.1)).elim,
      fun e => hne₂ C hC h ((hiso C hC C' e).2 h')⟩
  · obtain ⟨C, rfl⟩ := subset_range_iff_exists_image_eq.1 h
    obtain ⟨C', rfl⟩ := subset_range_iff_exists_image_eq.1 h'
    obtain ⟨h3, h4⟩ := h₂.2 C (hmem₂ C hC) C' (hmem₂ C' hC') fun e => hne (e ▸ rfl)
    rw [← image_inter hrj₂.injective, image_subset_iff]
    exact ⟨h3, fun e => h4 ((ambientIsotopic_image_iff hj₂ hr₂ hrj₂ hcl₂).1 e)⟩

end Retraction

end FurtherProofs.MullerBracelet
