/-
The operators of framed links of the boundary surface on the state space, in the two parts of the library.
-/
import Canon.Lemmas.Links2.BHMV.LinkOperator
import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links2.Proofs.Collar.BoundaryCollar
import Canon.Lemmas.Links2.Proofs.FramedLink.Operations
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ComponentPairing

/-!
# The operators of framed links of the boundary surface

A framed link of the thickened boundary surface acts on the state space of the standard handlebodies
by being put into a collar, above the links of the handlebodies.  An endomorphism is the operator of
the link in the sense of the proofs exactly when it is the official one, under the isomorphism of
the state spaces.

## Main results

* `Published2.Links.BHMV.isTQFTOperator_iff`
-/

open Set Function Canon
open scoped Manifold ContDiff
open Skein.OtherBridge (toThickening fromThickening unitHeight lineHeight)

noncomputable section

namespace Published2.Links.BHMV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {oF : Manifold.Orientation I F} {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {e : F × ℝ → Export.standardHandlebodies genera} {R : Type*} [CommRing R] {A : Rˣ}

/-- A collar of the proofs is an official collar, with the heights on the line. -/
private theorem isBoundaryCollar_comp_toThickening
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation genera) c) :
    Published2.Collar.IsBoundaryCollar oF
      ((Manifold.Orientation.euclidean 3).restrictOpens (standardHandlebodyUnion genera))
      (c ∘ toThickening) := by
  refine Collar.isBoundaryCollar_iff.1 ?_
  rw [Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.toOther_euclidean]
  exact hc

/-- The same collar, seen in the official handlebodies. -/
private theorem isBoundaryCollar_of_coe_eq
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation genera) c)
    (he : ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) = c (toThickening p)) :
    Published2.Collar.IsBoundaryCollar oF (Export.standardHandlebodiesOrientation genera) e := by
  suffices ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), standardHandlebodyUnion
      genera = U → ∀ e : F × ℝ → U,
        (∀ p, (e p : EuclideanSpace ℝ (Fin 3)) = c (toThickening p)) →
          Published2.Collar.IsBoundaryCollar oF
            ((Manifold.Orientation.euclidean 3).restrictOpens U) e from
    this _ (Export.standardHandlebodyUnion_eq genera) e he
  rintro _ rfl e he
  obtain rfl : e = c ∘ toThickening := funext fun p => Subtype.ext (he p)
  exact isBoundaryCollar_comp_toThickening hc

variable (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
    (standardHandlebodyOrientation genera) c)
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  (hL' : FramedLink.Thickens L' (L.map Skein.OtherBridge.contMDiff_fromThickening
    Skein.OtherBridge.fromThickening_injective
    (Skein.OtherBridge.isOrientationPreserving_fromThickening oF).injective_mfderiv))

omit [I.Boundaryless] in
include hL' in
/-- The vector of a link in the collar together with a link below it. -/
private theorem stateSpaceEquiv_vector_union
    (he : ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) = c (toThickening p))
    {K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    {V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)} (hV : FramedLink.Thickens V K)
    {K' W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)}
    (hK' : Subtype.val '' (K' : Set (Export.standardHandlebodies genera)) =
      Subtype.val '' (V : Set (standardHandlebodyUnion genera)))
    (hd : Disjoint (e '' (L' : Set (F × ℝ))) (K' : Set (Export.standardHandlebodies genera)))
    (hW : (W : Set (Export.standardHandlebodies genera)) = e '' (L' : Set (F × ℝ)) ∪ K')
    (h : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image) :
    stateSpaceEquiv genera R A (bhmvStateSpace.vector R A
        ((L.map hc.contMDiff hc.injective hc.injective_mfderiv).union K h)) =
      Export.StandardStateSpace.ofLink R A W := by
  have hto : Canon.IsOrientationPreserving (Skein.thickenedOrientation oF).toOther
      (standardHandlebodyOrientation genera) (c ∘ toThickening) :=
    hc.isOrientationPreserving.comp (Skein.OtherBridge.isOrientationPreserving_toThickening oF)
      (hc.contMDiff.mdifferentiable (by simp))
      (Skein.OtherBridge.contMDiff_toThickening.mdifferentiable (by simp))
  have hmap := hL'.map (hc.contMDiff.comp Skein.OtherBridge.contMDiff_toThickening)
    (hc.injective.comp Skein.OtherBridge.toThickening_injective) hto.injective_mfderiv
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hL : (L.map Skein.OtherBridge.contMDiff_fromThickening
      Skein.OtherBridge.fromThickening_injective
      (Skein.OtherBridge.isOrientationPreserving_fromThickening oF).injective_mfderiv).map
        (hc.contMDiff.comp Skein.OtherBridge.contMDiff_toThickening)
        (hc.injective.comp Skein.OtherBridge.toThickening_injective) hto.injective_mfderiv =
      L.map hc.contMDiff hc.injective hc.injective_mfderiv :=
    (FramedLink.map_map_comp ..).trans (L.map_congr (funext fun p => congrArg c
      (Skein.OtherBridge.toThickening_fromThickening p)))
  rw [hL] at hmap
  have hval : Subtype.val '' (e '' (L' : Set (F × ℝ))) =
      Subtype.val '' ((c ∘ toThickening) '' (L' : Set (F × ℝ))) := by
    rw [image_image, image_image]
    exact image_congr fun p _ => he p
  have hd' : Disjoint ((c ∘ toThickening) '' (L' : Set (F × ℝ)))
      (V : Set (standardHandlebodyUnion genera)) := by
    rwa [← disjoint_image_iff Subtype.val_injective, ← hval, ← hK',
      disjoint_image_iff Subtype.val_injective]
  refine stateSpaceEquiv_vector R A (hmap.union hV hd' h) ?_
  rw [hW, image_union, hval, hK', ← image_union]
  rfl

/-- A link of the official handlebodies is a link of those of the proofs. -/
private theorem exists_link_standardHandlebodyUnion
    (K' : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera)) :
    ∃ V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      Subtype.val '' (K' : Set (Export.standardHandlebodies genera)) =
        Subtype.val '' (V : Set (standardHandlebodyUnion genera)) := by
  suffices ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), standardHandlebodyUnion
      genera = U → ∀ K' : Skein.FramedLink (𝓡 3) U,
        ∃ V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera),
          Subtype.val '' (K' : Set U) =
            Subtype.val '' (V : Set (standardHandlebodyUnion genera)) from
    this _ (Export.standardHandlebodyUnion_eq genera) K'
  rintro _ rfl K'
  exact ⟨K', rfl⟩

/-- The heights in the interval and on the line have the same order. -/
private theorem unitHeight_le_iff {t : ℝ} {s : openUnitInterval} :
    unitHeight t ≤ s ↔ t ≤ lineHeight s := by
  rw [← Skein.OtherBridge.unitHeight_lineHeight s, Skein.OtherBridge.lineHeight_unitHeight]
  exact Real.sigmoid_le_iff

private theorem le_unitHeight_iff {t : ℝ} {s : openUnitInterval} :
    s ≤ unitHeight t ↔ lineHeight s ≤ t := by
  rw [← Skein.OtherBridge.unitHeight_lineHeight s, Skein.OtherBridge.lineHeight_unitHeight]
  exact Real.sigmoid_le_iff

private theorem unitHeight_lt_iff {t : ℝ} {s : openUnitInterval} :
    unitHeight t < s ↔ t < lineHeight s := by
  rw [← Skein.OtherBridge.unitHeight_lineHeight s, Skein.OtherBridge.lineHeight_unitHeight]
  exact Real.sigmoid_lt_iff

include hL' in
/-- **The operators of a framed link agree.**  Let `c` be a collar of the handlebodies in the sense
of the proofs, `e` the same collar with the heights on the line, and let the annuli `L'` thicken the
framed link `L` of the thickened surface, with the same change of heights.  An endomorphism of the
state space is the operator of `L` in the sense of the proofs exactly when it is the official
operator of `L'`. -/
theorem isTQFTOperator_iff (he : ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) = c (toThickening p))
    {T : Module.End R (bhmvStateSpace R A genera)} :
    IsTQFTOperator hc L T ↔
      Published2.BHMV.IsLinkOperator oF e L' ((stateSpaceEquiv genera R A).conj T) := by
  have hcollar := isBoundaryCollar_of_coe_eq hc he
  have : T2Space F := Published2.BHMV.t2Space_of_isBoundaryCollar hcollar
  have hval : ∀ p : F × openUnitInterval,
      (e (fromThickening p) : EuclideanSpace ℝ (Fin 3)) = c p := fun p => by
    rw [he, Skein.OtherBridge.toThickening_fromThickening]
  constructor
  · intro hT
    refine ⟨hcollar, fun a K' W ha hd hW => ?_⟩
    obtain ⟨V, hV⟩ := exists_link_standardHandlebodyUnion K'
    obtain ⟨K, hK⟩ := FramedLink.exists_thickened V
    have hLa : L.image ⊆ univ ×ˢ Ioi (unitHeight a) := fun p hp => by
      have h : fromThickening p ∈ (L' : Set (F × ℝ)) := hL'.image_subset (by
        rw [FramedLink.image_map]
        exact mem_image_of_mem fromThickening hp)
      exact ⟨mem_univ _, unitHeight_lt_iff.2 (ha h)⟩
    have hKa : Disjoint K.image (c '' (univ ×ˢ Ici (unitHeight a))) := by
      refine disjoint_left.2 ?_
      rintro _ hp ⟨p, hpa, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hV.symm.subset (mem_image_of_mem Subtype.val (hK.image_subset hp))
      refine disjoint_left.1 hd ⟨fromThickening p, unitHeight_le_iff.1 hpa.2, ?_⟩ hq
      exact Subtype.ext ((hval p).trans hqp.symm)
    have h : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
      rw [FramedLink.image_map]
      exact (hKa.mono_right
        (image_mono (hLa.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
    rw [← stateSpaceEquiv_vector R A hK hV, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, hT _ K hLa hKa h]
    exact stateSpaceEquiv_vector_union hc hL' he hK hV
      (hd.mono_left (image_mono fun q hq => (show a < q.2 from ha hq).le)) hW h
  · intro hT a K hLa hKa h
    have : LocallyCompactSpace (standardHandlebodyUnion genera) :=
      (standardHandlebodyUnion genera).isOpen.locallyCompactSpace
    have hclosed : IsClosed (c '' (univ ×ˢ Ici a)) := by
      refine (congrArg IsClosed ?_).mp
        ((isBoundaryCollar_comp_toThickening hc).shift (lineHeight a)).1.2.2.2
      refine (Published2.Collar.image_shift (c ∘ toThickening) (lineHeight a) (Ici 0)).trans ?_
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨toThickening p, ⟨mem_univ _, le_unitHeight_iff.2 (sub_nonneg.1 hp)⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨fromThickening p, sub_nonneg.2 (unitHeight_le_iff.1 ?_),
          congrArg c (Skein.OtherBridge.toThickening_fromThickening p)⟩
        rw [Skein.OtherBridge.unitHeight_lineHeight]
        exact hp.2
    obtain ⟨V, hV, hVa⟩ := FramedLink.exists_thickens_subset
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hclosed.isOpen_compl
      (disjoint_left.1 hKa : K.image ⊆ (c '' (univ ×ˢ Ici a))ᶜ)
    obtain ⟨K', hK'⟩ := Export.exists_link_standardHandlebodies V
    obtain ⟨L'', hL'', hL''a⟩ := FramedLink.exists_thickens_subset
      (L := L.map Skein.OtherBridge.contMDiff_fromThickening
        Skein.OtherBridge.fromThickening_injective
        (Skein.OtherBridge.isOrientationPreserving_fromThickening oF).injective_mfderiv)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (isOpen_lt continuous_const continuous_snd : IsOpen {q : F × ℝ | lineHeight a < q.2})
      (by
        rw [FramedLink.image_map]
        rintro _ ⟨p, hp, rfl⟩
        refine unitHeight_lt_iff.1 ?_
        rw [Skein.OtherBridge.unitHeight_lineHeight]
        exact (hLa hp).2)
    have hmk : Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L' =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L'' :=
      Skein.SkeinModule.mk_eq_of_isotopic _ R A
        (Quotient.exact (hL'.linkClass_eq.symm.trans hL''.linkClass_eq))
    have hT' := (Published2.BHMV.isLinkOperator_iff hcollar).1 hT
    rw [hmk] at hT'
    have hd : Disjoint (e '' {q | lineHeight a ≤ q.2})
        (K' : Set (Export.standardHandlebodies genera)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ hqK
      obtain ⟨v, hv, hvq⟩ := hK'.subset (mem_image_of_mem Subtype.val hqK)
      exact hVa hv ⟨toThickening q, ⟨mem_univ _, le_unitHeight_iff.2 hq⟩,
        Subtype.ext ((he q).symm.trans hvq.symm)⟩
    have hW : ((L''.map e).union K' : Set (Export.standardHandlebodies genera)) =
        e '' (L'' : Set (F × ℝ)) ∪ K' := by
      have hLe := Skein.FramedLink.coe_map hcollar.1.1.contMDiff hcollar.1.2.1 hcollar.1.2.2.1 L''
      rw [Skein.FramedLink.coe_union, hLe]
      rw [hLe]
      exact hd.mono_left (image_mono fun q hq => (show lineHeight a < q.2 from hL''a hq).le)
    refine (stateSpaceEquiv genera R A).injective ?_
    rw [stateSpaceEquiv_vector_union hc hL'' he hV hK'
      (hd.mono_left (image_mono fun q hq => (show lineHeight a < q.2 from hL''a hq).le)) hW h,
      ← ((Published2.BHMV.isLinkOperator_iff hcollar).2 hT').2 (lineHeight a) K' _ hL''a hd hW,
      LinearEquiv.conj_apply_apply, ← stateSpaceEquiv_vector R A hV hK',
      LinearEquiv.symm_apply_apply]

end Published2.Links.BHMV

end
