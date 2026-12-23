/-
Classes of sets of framed points of space.
-/
import Canon.Bridge.Proofs.FigureEightSkein.PlatSpan

/-!
# Classes of sets of framed points of space

A link beside a knot in space is given by the set of its framed points, so that unions need no proof
of disjointness. Its class in the skein module of the knot complement depends on the set alone.

## Main definitions

* `Canon.PlatModel.spaceClass`: the class of a set of framed points of space in the skein module of
  a knot complement.
* `Canon.PlatModel.IsLinkIn`: a set of framed points is that of a link in a part of space.

## Main results

* `Canon.PlatModel.spaceClass_union_eq_of_family`: a framed circle may move off the knot and off the
  rest of the link.
* `Canon.PlatModel.IsLinkIn.exists_union`: a link in two disjoint open parts of space splits.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {A : Rˣ} {K : Canon.Knot}
  {S T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
  {Y Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- The class in the skein module of a knot complement of a set of framed points of space: that of
a link with these framed points, and zero if there is none. -/
def spaceClass (K : Canon.Knot) (R : Type*) [CommRing R] (A : Rˣ)
    (S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    SkeinModule K.complementOrientation R A :=
  open Classical in
  if h : ∃ F : FramedLink (𝓡 3) K.sphereComplement,
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' F.support =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S then
    SkeinModule.mk _ R A h.choose
  else 0

/-- The class of a set of framed points is that of every link with these framed points. -/
theorem spaceClass_eq {F : FramedLink (𝓡 3) K.sphereComplement}
    (h : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' F.support =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S) :
    spaceClass K R A S = SkeinModule.mk _ R A F := by
  have h' : ∃ F : FramedLink (𝓡 3) K.sphereComplement,
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' F.support =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S := ⟨F, h⟩
  rw [spaceClass, dif_pos h']
  exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    (K.injective_tangentMap_val.image_injective (h'.choose_spec.trans h.symm)))

/-- The set `S` of framed points is that of a framed link in the part `Y` of space. -/
def IsLinkIn (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∃ X : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), X.support = S ∧ X.image ⊆ Y

theorem IsLinkIn.mono (h : IsLinkIn Y S) (hYZ : Y ⊆ Z) : IsLinkIn Z S := by
  obtain ⟨X, hX, hXY⟩ := h
  exact ⟨X, hX, hXY.trans hYZ⟩

theorem IsLinkIn.proj_mem (h : IsLinkIn Y S) {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ S) :
    v.proj ∈ Y := by
  obtain ⟨X, rfl, hXY⟩ := h
  exact hXY (mem_image_of_mem _ hv)

theorem isLinkIn_empty : IsLinkIn Y ∅ := by
  have h : (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).support = ∅ :=
    iUnion_of_empty (ι := Fin 0) _
  exact ⟨_, h, by rw [FramedLink.image, h, image_empty]; exact empty_subset _⟩

/-- Links in disjoint parts of space have a union. -/
theorem IsLinkIn.union (hS : IsLinkIn Y S) (hT : IsLinkIn Z T) (hd : Disjoint Y Z) :
    IsLinkIn (Y ∪ Z) (S ∪ T) := by
  obtain ⟨X, rfl, hX⟩ := hS
  obtain ⟨X', rfl, hX'⟩ := hT
  exact ⟨X.union X' (hd.mono hX hX'), by rw [FramedLink.support_union],
    by rw [FramedLink.image_union]; exact union_subset_union hX hX'⟩

/-- A link in an open part of space is a link of that part. -/
theorem IsLinkIn.exists_opens {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (h : IsLinkIn U S) :
    ∃ V : FramedLink (𝓡 3) U, tangentMap (𝓡 3) (𝓡 3) Subtype.val '' V.support = S := by
  obtain ⟨X, rfl, hX⟩ := h
  obtain ⟨V, hV⟩ := FramedLink.exists_map_eq (contMDiff_subtype_val (U := U)) Subtype.val_injective
    (fun x => by rw [mfderiv_opens_val]; exact bijective_id) X (by rwa [Subtype.range_coe])
  exact ⟨V, by rw [← hV, FramedLink.support_map]⟩

/-- A link in space off a knot is a link of the complement. -/
theorem IsLinkIn.exists_complementLink (h : IsLinkIn K.1.imageᶜ S) :
    ∃ F : FramedLink (𝓡 3) K.sphereComplement, tangentMap (𝓡 3) (𝓡 3) Subtype.val '' F.support =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S := by
  obtain ⟨X, rfl, hX⟩ := h
  obtain ⟨F, hF⟩ := FramedLink.exists_map_eq (contMDiff_subtype_val (U := K.sphereComplement))
    Subtype.val_injective (fun x => ⟨K.injective_mfderiv_val x, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 3) (𝓡 3) Subtype.val x).toLinearMap)).1 (K.injective_mfderiv_val x)⟩)
    (X.map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective) (by
      rw [Subtype.range_coe, FramedLink.image_map]
      rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
      exact hX hq (toSphereThree_injective e ▸ hp))
  exact ⟨F, by rw [← FramedLink.support_map F contMDiff_subtype_val Subtype.val_injective
    K.injective_mfderiv_val, hF, FramedLink.support_map]⟩

theorem IsLinkIn.isCompact (h : IsLinkIn Y S) : IsCompact (Bundle.TotalSpace.proj '' S) := by
  obtain ⟨X, rfl, -⟩ := h
  exact X.isCompact_image

/-- **A framed circle may move off the knot and off a link.** -/
theorem spaceClass_union_eq_of_family (hS : IsLinkIn K.1.imageᶜ S)
    {P W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∉ K.1.image)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v ∈ S, v.proj ≠ P (u, t)) :
    spaceClass K R A (S ∪ range fun t => spaceFramedPoint (P (0, t)) (W (0, t))) =
      spaceClass K R A (S ∪ range fun t => spaceFramedPoint (P (1, t)) (W (1, t))) := by
  obtain ⟨L, hL⟩ := hS.exists_complementLink
  have hU : IsOpen (K.1.image ∪ Bundle.TotalSpace.proj '' S)ᶜ :=
    (K.1.isCompact_image.isClosed.union hS.isCompact.isClosed).isOpen_compl
  have hUK : Disjoint (K.1.image ∪ Bundle.TotalSpace.proj '' S)ᶜ K.1.image :=
    disjoint_left.2 fun q h h' => h (.inl h')
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ (K.1.image ∪ Bundle.TotalSpace.proj '' S)ᶜ := by
    rintro u hu t (h | ⟨v, hv, h⟩)
    · exact hK u hu t h
    · exact hd u hu t v hv h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨μ, hμ⟩ := Knot.exists_complementLink hU hUK (hknot 0 h0) (hmem 0 h0)
  obtain ⟨μ', hμ'⟩ := Knot.exists_complementLink hU hUK (hknot 1 h1) (hmem 1 h1)
  have hUL : ∀ p ∈ L.image, ∀ q ∈ (K.1.image ∪ Bundle.TotalSpace.proj '' S)ᶜ,
      toSphereThree q ≠ p.1 := by
    rintro _ ⟨w, hw, rfl⟩ q hq e
    obtain ⟨v, hv, e'⟩ : tangentMap (𝓡 3) (𝓡 3) Subtype.val w ∈
      tangentMap (𝓡 3) (𝓡 3) toSphereThree '' S := hL ▸ mem_image_of_mem _ hw
    have e'' : toSphereThree v.proj = w.proj.1 := congrArg Bundle.TotalSpace.proj e'
    exact hq (.inr ⟨v, hv, toSphereThree_injective (e''.trans e.symm)⟩)
  have hdisj : ∀ {u : ℝ} {μ : FramedLink (𝓡 3) K.sphereComplement}, u ∈ Icc (0 : ℝ) 1 →
      (tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support = range fun t =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (u, t)) (W (u, t)))) →
      Disjoint L.image μ.image := by
    intro u μ hu hμ
    refine disjoint_left.2 fun p hp => ?_
    rintro ⟨w, hw, rfl⟩
    obtain ⟨t, e⟩ : tangentMap (𝓡 3) (𝓡 3) Subtype.val w ∈ range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (u, t)) (W (u, t))) :=
        hμ ▸ mem_image_of_mem _ hw
    exact hUL _ hp (P (u, t)) (hmem u hu t) (congrArg Bundle.TotalSpace.proj e)
  have key : ∀ {u : ℝ} {μ : FramedLink (𝓡 3) K.sphereComplement} (hu : u ∈ Icc (0 : ℝ) 1)
      (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support = range fun t =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (u, t)) (W (u, t)))),
      spaceClass K R A (S ∪ range fun t => spaceFramedPoint (P (u, t)) (W (u, t))) =
        SkeinModule.mk _ R A (L.union μ (hdisj hu hμ)) := by
    intro u μ hu hμ
    refine spaceClass_eq ?_
    rw [FramedLink.support_union, image_union, image_union, hL, hμ, ← range_comp]
    rfl
  rw [key h0 hμ, key h1 hμ']
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (Knot.isIsotopic_union_of_spaceFamily hU hUK hUL P W hP hW
    hknot hmem hμ hμ' (hdisj h0 hμ) (hdisj h1 hμ'))

/-- A link in two disjoint open parts of space is the union of links in the parts. -/
theorem IsLinkIn.exists_union (hY : IsOpen Y) (hZ : IsOpen Z) (hd : Disjoint Y Z)
    (hS : IsLinkIn (Y ∪ Z) S) : ∃ S₁ S₂, IsLinkIn Y S₁ ∧ IsLinkIn Z S₂ ∧ S = S₁ ∪ S₂ := by
  classical
  obtain ⟨X, rfl, hX⟩ := hS
  have hmem : ∀ i t, (X.band i t).proj ∈ Y ∪ Z := fun i t =>
    hX (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  have hpart : ∀ i, (∀ t, (X.band i t).proj ∈ Y) ∨ ∀ t, (X.band i t).proj ∈ Z := by
    intro i
    have hc : IsPreconnected (range fun t => (X.band i t).proj) :=
      isPreconnected_range ((FiberBundle.continuous_proj _ _).comp
        (X.isFramedLinkBand.smooth i).continuous)
    rcases hc.subset_or_subset hY hZ hd (range_subset_iff.2 (hmem i)) with h | h
    · exact .inl fun t => h ⟨t, rfl⟩
    · exact .inr fun t => h ⟨t, rfl⟩
  have hsub : ∀ (p : Fin X.numComponents → Prop) (U : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, p i → ∀ t, (X.band i t).proj ∈ U) → IsLinkIn U (⋃ i ∈ {i | p i}, range (X.band i)) := by
    intro p U h
    let e : Fin (Fintype.card {i // p i}) ≃ {i // p i} := (Fintype.equivFin _).symm
    have hs : (X.sublink (e.toEmbedding.trans (Embedding.subtype _))).support =
        ⋃ i ∈ {i | p i}, range (X.band i) := by
      ext v
      simp only [FramedLink.support, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e i, (e i).2, hi⟩
      · rintro ⟨i, hi, hv⟩
        refine ⟨e.symm ⟨i, hi⟩, ?_⟩
        show v ∈ range (X.band (e (e.symm ⟨i, hi⟩)).1)
        rwa [e.apply_symm_apply]
    refine ⟨_, hs, ?_⟩
    rw [FramedLink.image, hs]
    rintro _ ⟨v, hv, rfl⟩
    simp only [mem_iUnion] at hv
    obtain ⟨i, hi, t, rfl⟩ := hv
    exact h i hi t
  refine ⟨_, _, hsub (fun i => ∀ t, (X.band i t).proj ∈ Y) Y fun i h => h,
    hsub (fun i => ∀ t, (X.band i t).proj ∈ Z) Z fun i h => h, ?_⟩
  ext v
  simp only [FramedLink.support, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    exact (hpart i).imp (fun h => ⟨i, h, hi⟩) fun h => ⟨i, h, hi⟩
  · rintro (⟨i, -, hi⟩ | ⟨i, -, hi⟩) <;> exact ⟨i, hi⟩

end Canon.PlatModel

end
