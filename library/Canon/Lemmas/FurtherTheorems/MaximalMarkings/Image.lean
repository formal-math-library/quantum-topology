/-
Homeomorphisms of a surface carry elementary moves between markings to elementary moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.MoveRelation

/-!
# Elementary moves and homeomorphisms

A homeomorphism of an e-surface which fixes the boundary carries each elementary move between
markings by stars to one of the same kind, so it keeps being joined.

## Main results

* `FurtherTheorems.MaximalMarkings.image`: the image of a marking.
* `FurtherTheorems.MaximalMarkings.edges_image_of_fixing`: the edges when only a part is moved.
* `FurtherTheorems.MaximalMarkings.IsJoined.image`: images of joined markings are joined.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation
open BordismPresentation.Markings hiding IsJoined
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} (h : homeoGroup X.orientation (∅ : Set S))

/-- The image of a marking under a homeomorphism which fixes the boundary. -/
def image (M : Marking X) : Marking X :=
  (Marking.exists_isImage h M).choose

/-- It is the image. -/
theorem isImage_image (M : Marking X) : Marking.IsImage (h : S ≃ₜ S) M (image h M) :=
  (Marking.exists_isImage h M).choose_spec

/-- Images are unique. -/
theorem eq_image (hM : Marking.IsImage (h : S ≃ₜ S) M N) : N = image h M := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hM
  obtain ⟨k₁, k₂, k₃, k₄⟩ := isImage_image h M
  exact Marking.ext (h₁.trans k₁.symm) (h₂.trans k₂.symm) (h₃.trans k₃.symm) (h₄.trans k₄.symm)

theorem curves_image (M : Marking X) :
    (image h M).curves = (fun c => (h : S ≃ₜ S) '' c) '' M.curves :=
  (isImage_image h M).1

theorem points_image (M : Marking X) : (image h M).points = (h : S ≃ₜ S) '' M.points :=
  (isImage_image h M).2.1

theorem edges_image (M : Marking X) : (image h M).edges = (fun c => (h : S ≃ₜ S) '' c) '' M.edges :=
  (isImage_image h M).2.2.1

theorem distinguished_image (M : Marking X) :
    (image h M).distinguished = (fun c => (h : S ≃ₜ S) '' c) '' M.distinguished :=
  (isImage_image h M).2.2.2

/-- A chart of a piece of a marking goes to a chart of the image. -/
theorem isPieceChart_image {D : Set (Set S)} {P : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}
    (hφ : IsPieceChart X D (P ∪ X.markedPoints) R a φ) :
    IsPieceChart X ((fun c => (h : S ≃ₜ S) '' c) '' D) ((h : S ≃ₜ S) '' P ∪ X.markedPoints) R a
      ((h : S ≃ₜ S) ∘ φ) :=
  image_points_union h P ▸ isPieceChart_comp h hφ

/-- The star of a piece goes to the star of its image. -/
theorem IsStar.image {C : Set (Set S)} {P U : Set S} {G D : Set (Set S)}
    (hs : IsStar X C P U G D) :
    IsStar X ((fun c => (h : S ≃ₜ S) '' c) '' C) ((h : S ≃ₜ S) '' P) ((h : S ≃ₜ S) '' U)
      ((fun c => (h : S ≃ₜ S) '' c) '' G) ((fun c => (h : S ≃ₜ S) '' c) '' D) := by
  rcases hs with ⟨R, a, G₀, D₀, φ, ha, hG, hφ, rfl, rfl, rfl⟩ | ⟨hT, rfl, rfl⟩
  · refine Or.inl ⟨R, a, G₀, D₀, (h : S ≃ₜ S) ∘ φ, ha, hG, isPieceChart_image h hφ, ?_, ?_, ?_⟩
    · rw [image_comp]
    · rw [image_image]
      simp only [image_comp]
    · rw [image_image]
      simp only [image_comp]
  · exact Or.inr ⟨hT.of_homeomorph ((h : S ≃ₜ S).image _), image_empty _, image_empty _⟩

/-- A homeomorphism after its inverse. -/
theorem image_inv_image (A : Set S) :
    (h : S ≃ₜ S) '' (((h⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' A) = A := by
  rw [← image_comp]
  exact (image_congr fun x _ => (h : S ≃ₜ S).apply_symm_apply x).trans (image_id A)

/-- The pieces of the image curves are the images of the pieces. -/
theorem exists_piece_of_image {D : Set (Set S)} {U : Set S}
    (hU : IsCutComponent I ((fun c => (h : S ≃ₜ S) '' c) '' D) U) :
    ∃ V, IsCutComponent I D V ∧ (h : S ≃ₜ S) '' V = U := by
  refine ⟨_, ?_, image_inv_image h U⟩
  have := isCutComponent_image h⁻¹ hU
  rw [image_image] at this
  convert this
  refine ((image_congr fun c _ => ?_).trans (image_id D)).symm
  have := image_inv_image h⁻¹ c
  rwa [inv_inv] at this

/-- The image of a maximal marking is maximal. -/
theorem IsMaximal.image (hM : IsMaximal M) : IsMaximal (image h M) := by
  intro U hU
  rw [curves_image] at hU
  obtain ⟨V, hV, rfl⟩ := exists_piece_of_image h hU
  rw [curves_image, points_image, edges_image, distinguished_image, seamsIn_image, seamsIn_image]
  exact (hM V hV).image h

/-- Markings which agree off a set have images which agree off its image. -/
theorem edgesAgreeOff_image {U : Set S} (hMN : M.EdgesAgreeOff U N) :
    (image h M).EdgesAgreeOff ((h : S ≃ₜ S) '' U) (image h N) := by
  have hi : Function.Injective fun A : Set S => (h : S ≃ₜ S) '' A :=
    (h : S ≃ₜ S).injective.image_injective
  refine ⟨?_, ?_⟩
  · rw [edges_image, edges_image, seamsIn_image, seamsIn_image, ← image_sdiff hi, ← image_sdiff hi,
      hMN.1]
  · rw [distinguished_image, distinguished_image, seamsIn_image, seamsIn_image, ← image_sdiff hi,
      ← image_sdiff hi, hMN.2]

/-- A chart of a pair of pants of a marking goes to one of the image. -/
theorem isPantsChart_image {G D : Set (Set ℂ)} {φ : ℂ → S} (hφ : M.IsPantsChart G D φ) :
    (image h M).IsPantsChart G D ((h : S ≃ₜ S) ∘ φ) := by
  obtain ⟨hG, hc, he, hd⟩ := hφ
  refine ⟨hG, ?_, ?_, ?_⟩
  · rw [curves_image, points_image]
    exact isPieceChart_image h hc
  · rw [edges_image, image_comp, seamsIn_image, he, image_image]
    simp only [image_comp]
  · rw [distinguished_image, image_comp, seamsIn_image, hd, image_image]
    simp only [image_comp]

/-- A braiding goes to a braiding. -/
theorem isBraidingMove_image (hMN : M.IsBraidingMove N) :
    (image h M).IsBraidingMove (image h N) := by
  obtain ⟨hc, hp, G, D, φ, hN, hM, he⟩ := hMN
  refine ⟨by rw [curves_image, curves_image, hc], by rw [points_image, points_image, hp], G, D,
    (h : S ≃ₜ S) ∘ φ, isPantsChart_image h hN, isPantsChart_image h hM, ?_⟩
  rw [image_comp]
  exact edgesAgreeOff_image h he

/-- The cuts of the image inside or outside the image of a subsurface. -/
theorem sep_curves_image (M : Marking X) (p : Prop → Prop) (U : Set S) :
    {c ∈ (image h M).curves | p (c ⊆ (h : S ≃ₜ S) '' U)} =
      (fun c => (h : S ≃ₜ S) '' c) '' {c ∈ M.curves | p (c ⊆ U)} := by
  rw [curves_image]
  ext c
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hcU⟩
    exact ⟨c, ⟨hc, by rwa [image_subset_image_iff (h : S ≃ₜ S).injective] at hcU⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcU⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, by rwa [image_subset_image_iff (h : S ≃ₜ S).injective]⟩

/-- Markings which agree outside a subsurface have images which agree outside its image. -/
theorem agreeOutside_image {U : Set S} (hMN : Marking.AgreeOutside U M N) :
    Marking.AgreeOutside ((h : S ≃ₜ S) '' U) (image h M) (image h N) := by
  have ha : ∀ {M : Marking X}, M.IsAdapted U → (image h M).IsAdapted ((h : S ≃ₜ S) '' U) := by
    rintro M ⟨D, hD, hDU⟩
    exact ⟨_, curves_image h M ▸ image_mono hD, isCutComponent_image h hDU⟩
  refine ⟨ha hMN.1, ha hMN.2.1, ?_, ?_, edgesAgreeOff_image h hMN.2.2.2.2⟩
  · rw [sep_curves_image h M Not, sep_curves_image h N Not, hMN.2.2.1]
  · rw [points_image, points_image, ← image_sdiff (h : S ≃ₜ S).injective,
      ← image_sdiff (h : S ≃ₜ S).injective, hMN.2.2.2.1]

/-- A marking drawn on a standard sphere has an image drawn there. -/
theorem isDrawnBelow_image {R : ℝ} {a : Finset ℂ} {C D : Set (Set ℂ)} {φ : ℂ → S}
    (hφ : IsDrawnBelow M R a C D φ) : IsDrawnBelow (image h M) R a C D ((h : S ≃ₜ S) ∘ φ) := by
  obtain ⟨hG, hφ', hC, hCc, he⟩ := hφ
  refine ⟨hG, ?_, hC, ?_, fun A hA => ?_⟩
  · rw [image_comp, sep_curves_image h M Not, points_image]
    exact isPieceChart_image h hφ'
  · rw [image_comp]
    refine (sep_curves_image h M id _).trans ((congrArg _ hCc).trans ?_)
    simp only [image_image, image_comp]
  · rw [edges_image, image_comp, seamsIn_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨s, hs, hsc, rfl, hsD⟩ := he B hB
    refine ⟨s, hs, hsc, image_comp _ _ _, Iff.trans ?_ hsD⟩
    rw [distinguished_image]
    exact (h : S ≃ₜ S).injective.image_injective.mem_set_image

/-- The removal of a cut goes to the removal of a cut. -/
theorem isFMove_image (hMN : IsFMove M N) : IsFMove (image h M) (image h N) := by
  rcases hMN with ⟨R, a, b, r, φ, hab, hU, hM, hN⟩ | ⟨U, c, hT, hU, hM, hN⟩
  · exact Or.inl ⟨R, a, b, r, (h : S ≃ₜ S) ∘ φ, hab, image_comp (h : S ≃ₜ S) φ _ ▸
      agreeOutside_image h hU, isDrawnBelow_image h hM, isDrawnBelow_image h hN⟩
  · refine Or.inr ⟨(h : S ≃ₜ S) '' U, (h : S ≃ₜ S) '' c, hT.of_homeomorph ((h : S ≃ₜ S).image _),
      agreeOutside_image h hU, ?_, ?_⟩
    · exact (sep_curves_image h M id U).trans ((congrArg _ hM).trans image_singleton)
    · exact (sep_curves_image h N id U).trans ((congrArg _ hN).trans (image_empty _))

/-- A fusion goes to a fusion. -/
theorem isAMove_image (hMN : IsAMove M N) : IsAMove (image h M) (image h N) := by
  obtain ⟨φ, hU, hM, hN⟩ := hMN
  exact ⟨(h : S ≃ₜ S) ∘ φ, image_comp (h : S ≃ₜ S) φ _ ▸ agreeOutside_image h hU,
    isDrawnBelow_image h hM, isDrawnBelow_image h hN⟩

/-- Isotopic markings have isotopic images. -/
theorem equiv_image (hMN : M ≈ N) : image h M ≈ image h N := by
  obtain ⟨k, hk, hi⟩ := hMN
  let h' : Homeomorph.fixing (I.boundary S) := ⟨h, homeoGroup_le_fixing h.2⟩
  refine ⟨h' * k * h'⁻¹, Subgroup.Normal.conj_mem inferInstance k hk h', ?_⟩
  have h2 := ((isImage_image h M).symm.trans hi).trans (isImage_image h N)
  simpa [mul_assoc, h'] using h2

/-- A homeomorphism which moves only points of a set keeps the edges outside. -/
theorem edges_image_of_fixing {U : Set S} (ho : ∀ x ∉ U, (h : S ≃ₜ S) x = x) :
    (image h M).EdgesAgreeOff U M ∧
      seamsIn (image h M).edges U = (fun A => (h : S ≃ₜ S) '' A) '' seamsIn M.edges U ∧
      seamsIn (image h M).distinguished U =
        (fun A => (h : S ≃ₜ S) '' A) '' seamsIn M.distinguished U := by
  have hfix : ∀ B : Set S, Disjoint B U → (h : S ≃ₜ S) '' B = B := fun B hB =>
    (image_congr fun x hx => ho x (disjoint_left.1 hB hx)).trans (image_id' B)
  have hU : (h : S ≃ₜ S) '' U = U := by
    rw [← compl_inj_iff, ← (h : S ≃ₜ S).image_compl]
    exact hfix _ disjoint_compl_left
  have hs : ∀ F : Set (Set S), seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' F) U =
      (fun A => (h : S ≃ₜ S) '' A) '' seamsIn F U := fun F => by
    nth_rw 1 [← hU]
    exact seamsIn_image _ F U
  have hoff : ∀ F : Set (Set S), (fun A => (h : S ≃ₜ S) '' A) '' F \
      seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' F) U = F \ seamsIn F U := fun F => by
    rw [hs, ← image_sdiff (h : S ≃ₜ S).injective.image_injective]
    exact (image_congr fun B hB => hfix B (disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 fun hne => hB.2 ⟨hB.1, hne⟩))).trans (image_id _)
  exact ⟨⟨edges_image h M ▸ hoff _, distinguished_image h M ▸ hoff _⟩, edges_image h M ▸ hs _,
    distinguished_image h M ▸ hs _⟩

/-- A homeomorphism which moves only points of one piece keeps the cuts and their points. -/
theorem curves_image_of_piece {U : Set S} (hU : IsCutComponent I M.curves U)
    (ho : ∀ x ∉ U, (h : S ≃ₜ S) x = x) :
    (image h M).curves = M.curves ∧ (image h M).points = M.points := by
  have hfix : ∀ B : Set S, Disjoint B U → (h : S ≃ₜ S) '' B = B := fun B hB =>
    (image_congr fun x hx => ho x (disjoint_left.1 hB hx)).trans (image_id' B)
  have hc : ∀ c ∈ M.curves, Disjoint c U := fun c hc => disjoint_right.2 fun _ hx =>
    (mem_region.1 (subset_region hU hx)).2 c hc
  rw [curves_image, points_image]
  exact ⟨(image_congr fun c h => hfix c (hc c h)).trans (image_id' _),
    hfix _ ((disjoint_sUnion_left.2 hc).mono_left M.points_subset)⟩

variable [T2Space S]

/-- An S-move goes to an S-move. -/
theorem isSMove_image (hMN : M.IsSMove N) : (image h M).IsSMove (image h N) := by
  obtain ⟨c, hc, G, D, φ, hφ, h₁, h₂, tc, tb, htc, htb, hi⟩ := hMN
  refine ⟨(h : S ≃ₜ S) '' c, curves_image h M ▸ mem_image_of_mem _ hc, G, D, (h : S ≃ₜ S) ∘ φ,
    isPantsChart_image h hφ, by rw [image_comp, h₁], by rw [image_comp, h₂], h * tc * h⁻¹,
    h * tb * h⁻¹, isLeftDehnTwist_conj h htc, ?_, ?_⟩
  · rw [image_comp]
    exact isLeftDehnTwist_conj h htb
  · have := ((isImage_image h N).symm.trans hi).trans (isImage_image h M)
    simpa [mul_assoc] using this

/-- **Homeomorphisms keep being joined.** -/
theorem IsJoined.image (hMN : IsJoined M N) : IsJoined (image h M) (image h N) := fun r hr =>
  hMN (fun M N => r (MaximalMarkings.image h M) (MaximalMarkings.image h N))
    { symm := hr.symm
      trans := hr.trans
      isotopy := fun hM hMN => hr.isotopy (hM.image h) (equiv_image h hMN)
      distinguished := fun {M N} hM hN hc hp he => hr.distinguished (hM.image h) (hN.image h)
        (by rw [curves_image, curves_image, hc]) (by rw [points_image, points_image, hp])
        (by rw [edges_image, edges_image, he])
      removal := fun hM hN hMN => hr.removal (hM.image h) (hN.image h) (isFMove_image h hMN)
      braiding := fun hM hN hMN =>
        hr.braiding (hM.image h) (hN.image h) (isBraidingMove_image h hMN)
      fusion := fun hM hN hMN => hr.fusion (hM.image h) (hN.image h) (isAMove_image h hMN)
      sMove := fun hM hN hMN => hr.sMove (hM.image h) (hN.image h) (isSMove_image h hMN) }

/-- A maximal marking is joined to its image under an isotopy. -/
theorem IsMaximal.isJoined_image (hM : IsMaximal M) {h : homeoGroup X.orientation (∅ : Set S)}
    (hh : IsIsotopy h) : IsJoined M (MaximalMarkings.image h M) :=
  isMoveRelation_isJoined.isotopy hM ⟨⟨h, homeoGroup_le_fixing h.2⟩,
    Homeomorph.mem_isotopicToOne.2 hh, isImage_image h M⟩

end FurtherTheorems.MaximalMarkings
