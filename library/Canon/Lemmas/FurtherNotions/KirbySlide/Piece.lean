/-
Pieces of vector spaces embedded in a manifold beside a framed link.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves

/-!
# Embedded pieces beside a framed link

An open subset of a vector space, embedded in a manifold off a framed link, carries isotopies of
framed links to the manifold: they take place beside the given link.

## Main definitions and results

* `FurtherNotions.KirbySlide.IsPiece p V C`: the map `p` embeds the open set `V` off the framed link
  `C`.
* `FurtherNotions.KirbySlide.IsIsotopicIn W S S'`: the sets `S` and `S'` are isotopic framed links of
  the open set `W`.
* `FurtherNotions.KirbySlide.IsPiece.exists_isotopicB`: such isotopies in a manifold.
-/

open Set Function Filter Topology TopologicalSpace Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The subsets `S` and `S'` of a vector space are isotopic framed links of the open set `W`. -/
def IsIsotopicIn (W : Opens F) (S S' : Set F) : Prop :=
  ∃ K K' : FramedLink 𝓘(ℝ, F) W, K.IsotopicB K' ∧ Subtype.val '' (K : Set W) = S ∧
    Subtype.val '' (K' : Set W) = S'

variable {W : Opens F} {S S' S'' : Set F}

/-- To be isotopic framed links of an open set is a transitive relation. -/
theorem IsIsotopicIn.trans (h : IsIsotopicIn W S S') (h' : IsIsotopicIn W S' S'') :
    IsIsotopicIn W S S'' := by
  obtain ⟨K, K₁, hK, rfl, rfl⟩ := h
  obtain ⟨K₂, K', hK', e, rfl⟩ := h'
  obtain rfl : K₂ = K₁ := FramedLink.ext (Subtype.val_injective.image_injective e)
  exact ⟨K, K', hK.trans _ _ _ hK', rfl, rfl⟩

/-- To be isotopic framed links of an open set is a symmetric relation. -/
theorem IsIsotopicIn.symm (h : IsIsotopicIn W S S') : IsIsotopicIn W S' S := by
  obtain ⟨K, K', hK, rfl, rfl⟩ := h
  exact ⟨K', K, hK.symm, rfl, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The points where the differential of a smooth map of an open set is injective form an open
set. -/
theorem isOpen_setOf_injective_mfderiv [IsManifold I ∞ M] [FiniteDimensional ℝ F] {p : F → M}
    {U : Set F} (hU : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, F) I ∞ p U) :
    IsOpen {z ∈ U | Injective (mfderiv 𝓘(ℝ, F) I p z)} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hinj⟩
  let W : Set F := U ∩ p ⁻¹' (extChartAt I (p z)).source
  have hW : IsOpen W := hp.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hg : ContDiffOn ℝ ∞ (extChartAt I (p z) ∘ p) W := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (x := p z)).comp (hp.mono inter_subset_left) fun w hw => ?_
    rw [← extChartAt_source (I := I)]
    exact hw.2
  have key : ∀ w ∈ W, Injective (mfderiv 𝓘(ℝ, F) I p w) ↔
      Injective (fderiv ℝ (extChartAt I (p z) ∘ p) w) := fun w hw => by
    have h1 : MDifferentiableAt 𝓘(ℝ, F) I p w :=
      (hp.contMDiffAt (hU.mem_nhds hw.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (p z)) (p w) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact hw.2)
    have h3 := mfderiv_comp w h2 h1
    rw [mfderiv_eq_fderiv] at h3
    rw [h3]
    exact ⟨fun h => (isInvertible_mfderiv_extChartAt hw.2).injective.comp h, fun h =>
      Injective.of_comp h⟩
  have hopen := (hg.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearMap.isOpen_injective
  have hzW : z ∈ W := ⟨hz, mem_extChartAt_source (I := I) (p z)⟩
  filter_upwards [hopen.mem_nhds ⟨hzW, (key z hzW).1 hinj⟩] with w hw
  exact ⟨hw.1.1, (key w hw.1).2 hw.2⟩

/-- The map `p` embeds the open subset `V` of a vector space in a manifold, off the framed link
`C`. -/
structure IsPiece (p : F → M) (V : Opens F) (C : FramedLink I M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, F) I ∞ p V
  injective_mfderiv : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, F) I p z)
  injOn : InjOn p V
  disjoint : Disjoint (C : Set M) (p '' V)

variable {p : F → M} {V : Opens F} {C : FramedLink I M}

namespace IsPiece

/-- A map that embeds an open set embeds every smaller open set. -/
theorem mono (h : IsPiece p V C) (hW : W ≤ V) : IsPiece p W C where
  contMDiffOn := h.contMDiffOn.mono hW
  injective_mfderiv z hz := h.injective_mfderiv z (hW hz)
  injOn := h.injOn.mono hW
  disjoint := h.disjoint.mono_right (image_mono hW)

/-- A piece may be described in other coordinates. -/
theorem comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {q : F' → F} {V' : Opens F'}
    (h : IsPiece p V C) (hq : ContDiffOn ℝ ∞ q V') (hd : ∀ x ∈ V', Injective (fderiv ℝ q x))
    (hi : InjOn q V') (hm : MapsTo q V' V) : IsPiece (p ∘ q) V' C where
  contMDiffOn := h.contMDiffOn.comp hq.contMDiffOn hm
  injective_mfderiv x hx := by
    have h1 : MDifferentiableAt 𝓘(ℝ, F) I p (q x) :=
      (h.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds (hm hx))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, F') 𝓘(ℝ, F) q x :=
      ((hq.contDiffAt (V'.isOpen.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
    rw [mfderiv_comp x h1 h2, mfderiv_eq_fderiv]
    exact (h.injective_mfderiv _ (hm hx)).comp (hd x hx)
  injOn := h.injOn.comp hi hm
  disjoint := h.disjoint.mono_right (by
    rw [image_comp]
    exact image_mono hm.image_subset)

/-- The embedding of a piece is smooth as a map of the open set. -/
theorem contMDiff (h : IsPiece p V C) : ContMDiff 𝓘(ℝ, F) I ∞ fun z : V => p z :=
  h.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z => z.2

/-- The embedding of a piece is injective as a map of the open set. -/
theorem injective (h : IsPiece p V C) : Injective fun z : V => p z := fun z w e =>
  Subtype.ext (h.injOn z.2 w.2 e)

/-- The embedding of a piece is an immersion of the open set. -/
theorem injective_mfderiv_val (h : IsPiece p V C) (z : V) :
    Injective (mfderiv 𝓘(ℝ, F) I (fun z : V => p z) z) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) I p z :=
    (h.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds z.2)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → F) z :=
    contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  have h3 := mfderiv_comp (g := p) (f := (Subtype.val : V → F)) z h1 h2
  rw [Manifold.mfderiv_opens_subtype_val] at h3
  exact (congrArg (fun L : F →L[ℝ] E => Injective L) h3).mpr (h.injective_mfderiv z z.2)

/-- The image of a piece does not meet the framed link. -/
theorem disjoint_range (h : IsPiece p V C) : Disjoint (range fun z : V => p z) C := by
  refine h.disjoint.symm.mono_left ?_
  rintro _ ⟨z, rfl⟩
  exact mem_image_of_mem p z.2

variable [BoundarylessManifold I M]

/-- A piece carries an isotopy in the vector space to the manifold. -/
theorem exists_isotopicB (h : IsPiece p W C) (hS : IsIsotopicIn W S S') {L : FramedLink I M}
    (hL : (L : Set M) = (C : Set M) ∪ p '' S) :
    ∃ L' : FramedLink I M, (L' : Set M) = (C : Set M) ∪ p '' S' ∧ L.IsotopicB L' := by
  obtain ⟨K, K', hK, rfl, rfl⟩ := hS
  have e : ∀ K : FramedLink 𝓘(ℝ, F) W, (fun z : W => p z) '' (K : Set W) =
      p '' (Subtype.val '' (K : Set W)) := fun K => image_comp p Subtype.val _
  obtain ⟨L', hL'⟩ := exists_coe_eq_image_union h.contMDiff h.injective h.injective_mfderiv_val
    h.disjoint_range K'
  exact ⟨L', by rw [hL', e, union_comm], isotopicB_image_union h.contMDiff h.injective
    h.injective_mfderiv_val h.disjoint_range hK (by rw [hL, e, union_comm]) hL'⟩

/-- Two isotopies in disjoint open sets take place at the same time. -/
theorem exists_isotopicB_union (h : IsPiece p V C) {W' : Opens F} {T T' : Set F} (hW : W ≤ V)
    (hW' : W' ≤ V) (hd : Disjoint (W : Set F) W') (hS : IsIsotopicIn W S S')
    (hT : IsIsotopicIn W' T T') {L : FramedLink I M}
    (hL : (L : Set M) = (C : Set M) ∪ p '' (S ∪ T)) :
    ∃ L' : FramedLink I M, (L' : Set M) = (C : Set M) ∪ p '' (S' ∪ T') ∧ L.IsotopicB L' := by
  have key : ∀ {W W' : Opens F} {T T' : Set F}, W ≤ V → W' ≤ V → Disjoint (W : Set F) W' →
      IsIsotopicIn W' T T' → ∃ C' : FramedLink I M, (C' : Set M) = (C : Set M) ∪ p '' T ∧
        IsPiece p W C' := fun {W W' T T'} hW hW' hd hT => by
    have h' := h.mono hW'
    obtain ⟨K, K', -, rfl, -⟩ := hT
    obtain ⟨C', hC'⟩ := exists_coe_eq_image_union h'.contMDiff h'.injective
      h'.injective_mfderiv_val h'.disjoint_range K
    have e : (C' : Set M) = (C : Set M) ∪ p '' (Subtype.val '' (K : Set W')) := by
      rw [hC', ← image_comp, union_comm]
      rfl
    refine ⟨C', e, { h.mono hW with disjoint := ?_ }⟩
    rw [e]
    refine (h.mono hW).disjoint.union_left (disjoint_left.2 ?_)
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩ ⟨w, hw, e'⟩
    exact disjoint_left.1 hd hw (h.injOn (hW hw) (hW' z.2) e' ▸ z.2)
  obtain ⟨C₁, hC₁, h₁⟩ := key hW hW' hd hT
  obtain ⟨L₁, hL₁, hLL₁⟩ := h₁.exists_isotopicB hS
    (L := L) (by rw [hL, hC₁, image_union, union_right_comm, union_assoc])
  obtain ⟨C₂, hC₂, h₂⟩ := key hW' hW hd.symm hS.symm
  obtain ⟨L₂, hL₂, hL₁L₂⟩ := h₂.exists_isotopicB hT
    (L := L₁) (by rw [hL₁, hC₁, hC₂, union_right_comm])
  exact ⟨L₂, by rw [hL₂, hC₂, image_union, union_assoc], hLL₁.trans _ _ _ hL₁L₂⟩

end IsPiece

end FurtherNotions.KirbySlide

end
