/-
Strip surfaces with split caps are determined by the knot and the strip.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.SplitCaps
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Cone
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.StripSurface
import Canon.Lemmas.Topology.InteriorInvariance

/-!
# Uniqueness of strip surfaces with split caps

A strip determines what it makes out of a set: its free sides are the closure of the part of its
boundary off the set.  As split caps with the same boundary are isotopic, a homeomorphism of the
sphere that carries one set with a strip to another one extends to the strip surfaces.

## Main results

* `FurtherProofs.HaydenSundberg.IsStripSurgery.eq`: the result of a strip surgery.
* `FurtherProofs.HaydenSundberg.carries_strip_of_isSplitCap`: strip surfaces with split caps.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The square. -/
private abbrev square : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- Two parametrisations of a strip have the same points inside. -/
private theorem mem_interior_iff_of_eq {b c : ℝ × ℝ → E4} (hb : ContinuousOn b square)
    (hb' : InjOn b square) (hc : ContinuousOn c square) (hc' : InjOn c square)
    (h : b '' square = c '' square) {p q : ℝ × ℝ} (hp : p ∈ square) (hq : q ∈ square)
    (hpq : b p = c q) : q ∈ interior square ↔ p ∈ interior square := by
  have : CompactSpace square := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have eb := ((continuousOn_iff_continuous_domRestrict.1 hb).isClosedEmbedding
    (injOn_iff_injective.1 hb')).isEmbedding
  have ec := ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
    (injOn_iff_injective.1 hc')).isEmbedding
  have hr : range (square.domRestrict b) = range (square.domRestrict c) := by
    rw [range_domRestrict, range_domRestrict, h]
  let e : square ≃ₜ square :=
    eb.toHomeomorph.trans ((Homeomorph.setCongr hr).trans ec.toHomeomorph.symm)
  have he : e ⟨p, hp⟩ = ⟨q, hq⟩ := by
    refine ec.toHomeomorph.injective ((ec.toHomeomorph.apply_symm_apply _).trans (Subtype.ext ?_))
    exact hpq
  have hx : ∀ x : ℝ × ℝ, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source := fun x =>
    ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩
  have := Brouwer.mem_interior_iff_of_homeomorph rfl hx hx e ⟨p, hp⟩
  rwa [he] at this

/-- The free sides of a strip do not depend on its parametrisation. -/
private theorem IsStripSurgery.subset {J s L L' : Set E4} (h : IsStripSurgery J s L)
    (h' : IsStripSurgery J s L') : L ⊆ L' := by
  obtain ⟨b, hb, hb', rfl, hbJ, rfl⟩ := h
  obtain ⟨c, hc, hc', hs, hcJ, rfl⟩ := h'
  refine union_subset_union_right _ ?_
  have hcl : IsClosed (c '' Icc (-1) 1 ×ˢ {-1, 1}) :=
    ((isCompact_Icc.prod (toFinite _).isCompact).image_of_continuousOn (hc.mono (prod_mono_right
      (by rintro x (rfl | rfl) <;> norm_num)))).isClosed
  -- the points of the free sides off `J`
  have key : ∀ y ∈ ({-1, 1} : Set ℝ), ∀ x ∈ Ioo (-1 : ℝ) 1,
      b (x, y) ∈ c '' Icc (-1) 1 ×ˢ {-1, 1} := fun y hy x hx => by
    have hp : (x, y) ∈ square := ⟨Ioo_subset_Icc_self hx, by rcases hy with rfl | rfl <;> norm_num⟩
    obtain ⟨q, hq, hqp⟩ := hs.ge (mem_image_of_mem b hp)
    have h1 : ¬ |q.1| = 1 := fun h => by
      have := (hbJ _ hp).1 (hqp ▸ (hcJ q hq).2 h)
      exact (abs_lt.2 hx).ne this
    have h2 := (mem_interior_iff_of_eq hb hb' hc hc' hs.symm hp hq hqp.symm).not.2 fun h => by
      rw [interior_prod_eq, interior_Icc] at h
      rcases hy with rfl | rfl
      exacts [lt_irrefl _ h.2.1, lt_irrefl _ h.2.2]
    refine ⟨q, ⟨hq.1, ?_⟩, hqp⟩
    rw [interior_prod_eq, interior_Icc] at h2
    by_contra hn
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hn
    refine h2 ⟨abs_lt.1 ((abs_le.2 hq.1).lt_of_ne h1), hq.2.1.lt_of_ne' hn.1, hq.2.2.lt_of_ne hn.2⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hy' : y ∈ Icc (-1 : ℝ) 1 := by rcases hy with rfl | rfl <;> norm_num
  have h1 : ContinuousOn (fun x => b (x, y)) (Icc (-1) 1) :=
    hb.comp (by fun_prop) fun x hx => ⟨hx, hy'⟩
  have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc hcl
  have h3 := h2.closure_subset_iff.2 (show Ioo (-1 : ℝ) 1 ⊆ _ from fun x hx =>
    ⟨Ioo_subset_Icc_self hx, key y hy x hx⟩)
  rw [closure_Ioo (by norm_num)] at h3
  exact (h3 hx).2

/-- **The result of a strip surgery** is determined by the set and the strip. -/
theorem IsStripSurgery.eq {J s L L' : Set E4} (h : IsStripSurgery J s L)
    (h' : IsStripSurgery J s L') : L = L' :=
  (h.subset h').antisymm (h'.subset h)

/-- A homeomorphism of the sphere carries a strip along. -/
private theorem IsStripSurgery.image (β : S3 ≃ₜ S3) {K s L : Set S3}
    (h : IsStripSurgery (Subtype.val '' K) (Subtype.val '' s) (Subtype.val '' L)) :
    IsStripSurgery (Subtype.val '' (β '' K)) (Subtype.val '' (β '' s))
      (Subtype.val '' (β '' L)) := by
  obtain ⟨b, hb, hb', hs, hbJ, hL⟩ := h
  let B : E4 → E4 := extend (Subtype.val : S3 → E4) (fun u => (β u : E4)) 0
  have hB : ∀ u : S3, B u = β u := Subtype.val_injective.extend_apply _ _
  have hBi : ∀ A : Set S3, B '' (Subtype.val '' A) = Subtype.val '' (β '' A) := fun A => by
    rw [image_image, image_image]
    exact image_congr fun u _ => hB u
  have hmaps : MapsTo b square (sphere 0 1) := fun p hp => by
    obtain ⟨u, -, hu⟩ := hs.le (mem_image_of_mem b hp)
    exact hu ▸ u.2
  have hBc : ContinuousOn B (sphere 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp β.continuous).congr fun u => (hB u).symm)
  have hBinj : InjOn B (sphere 0 1) := fun x hx y hy hxy => by
    lift x to S3 using hx
    lift y to S3 using hy
    rw [hB, hB] at hxy
    exact congrArg Subtype.val (β.injective (Subtype.ext hxy))
  have hK : ∀ A : Set S3, Subtype.val '' A ⊆ sphere (0 : E4) 1 := fun A => by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  refine ⟨B ∘ b, hBc.comp hb hmaps, hBinj.comp hb' hmaps, ?_, fun p hp => ?_, ?_⟩
  · rw [image_comp, hs, hBi]
  · rw [← hbJ p hp, ← hBi]
    exact hBinj.mem_image_iff (hK K) (hmaps hp)
  · rw [← hBi, hL, image_union, image_comp, ← image_sdiff Subtype.val_injective, hBi,
      image_sdiff β.injective, image_sdiff Subtype.val_injective]

/-- Isotopy relative to the boundary means that a homeomorphism of the ball that fixes the sphere
carries one set to the other. -/
theorem topologicallyIsotopicRelBoundary_iff_carries {T T' : Set B4} :
    TopologicallyIsotopicRelBoundary (Subtype.val '' T) (Subtype.val '' T') ↔
      Carries (Homeomorph.refl S3) T T' := by
  rw [FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph,
    preimage_image_eq _ Subtype.val_injective]
  have hsub : ∀ A : Set B4, Subtype.val '' A ⊆ closedBall (0 : E4) 1 := fun A => by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  rw [and_iff_right (hsub T), and_iff_right (hsub T')]
  refine exists_congr fun f => and_congr ⟨fun h u => ?_, fun h x hx => ?_⟩ ?_
  · exact h _ (mem_sphere_zero_iff_norm.1 u.2)
  · exact h ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  · rw [← image_image Subtype.val f, (Subtype.val_injective.image_injective).eq_iff]
    constructor
    · rintro rfl x
      exact f.injective.mem_set_image.symm
    · intro h
      ext y
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [f.injective.mem_set_image, h]

/-- **Strip surfaces with split caps** are determined by the set and the strip. -/
theorem carries_strip_of_isSplitCap (β : S3 ≃ₜ S3) {K s : Set S3} {T T' : Set B4}
    (hT : IsSplitCap (Subtype.val '' T)) (hT' : IsSplitCap (Subtype.val '' T'))
    (h : IsStripSurgery (Subtype.val '' K) (Subtype.val '' s) (Subtype.val '' T ∩ sphere 0 1))
    (h' : IsStripSurgery (Subtype.val '' (β '' K)) (Subtype.val '' (β '' s))
      (Subtype.val '' T' ∩ sphere 0 1)) :
    Carries β (attach (K ×ˢ univ) (spherePoint '' s ∪ T))
      (attach ((β '' K) ×ˢ univ) (spherePoint '' (β '' s) ∪ T')) := by
  have hsph : ∀ A : Set B4, Subtype.val '' A ∩ sphere (0 : E4) 1 =
      Subtype.val '' {u : S3 | spherePoint u ∈ A} := fun A => by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩
      exact ⟨⟨x, h1⟩, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨_, hu, rfl⟩, u.2⟩
  obtain ⟨T₁, hT₁⟩ := exists_carries β T
  have h1 : Subtype.val '' T₁ ∩ sphere (0 : E4) 1 = Subtype.val '' T' ∩ sphere 0 1 := by
    rw [hsph] at h
    refine IsStripSurgery.eq ?_ h'
    convert h.image β using 1
    rw [hsph]
    congr 1
    obtain ⟨H, hH, hHT⟩ := hT₁
    ext v
    obtain ⟨u, rfl⟩ := β.surjective v
    rw [β.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, hHT, hH]
  have h2 := hT₁.trans (topologicallyIsotopicRelBoundary_iff_carries.1
    (topologicallyIsotopicRelBoundary_of_isSplitCap (isSplitCap_of_carries hT₁ hT) hT' h1))
  exact ((h2.congr fun _ => rfl).union s).attach (β.prodCongr (Homeomorph.refl _)) (fun _ => rfl)
    (fun _ => rfl) fun p => and_congr_left' β.injective.mem_set_image.symm

end FurtherProofs.HaydenSundberg

end
