/-
Every official bordism is a part of an open cobordism.
-/
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.Links2.Proofs.OpenCobordism.Part
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.HalfLineShrink

/-!
# Interiors of bordisms as open cobordisms

The interior of an official bordism is an open cobordism, whose ends are the collars; squeezed into
its interior, the bordism is the part between the heights `0`.

## Main results

* `Published2.Links.OpenCobordism.exists_isPart_zero`: every official bordism is a part of an open
  cobordism.
-/

open BordismB BordismPresentation.Signature Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.OpenCobordism

variable {Y Y' : ClosedOrientedManifold 3}

/-- The collar coordinate of the points at height `t` of an end. -/
def level (t : ℝ) : ℝ := 1 - SmoothReparam.shrink 1 (-t)

/-- The coordinate is a smooth function of the height. -/
theorem contDiff_level : ContDiff ℝ ∞ level :=
  contDiff_const.sub ((SmoothReparam.contDiff_shrink 1).comp contDiff_neg)

/-- The coordinate has a positive derivative. -/
theorem deriv_level_pos (t : ℝ) : 0 < deriv level t := by
  have h1 := ((SmoothReparam.contDiff_shrink 1).differentiable (by simp) (-t)).hasDerivAt
  have h2 : HasDerivAt level (-(deriv (SmoothReparam.shrink 1) (-t) * -1)) t :=
    (h1.comp t (hasDerivAt_neg t)).const_sub 1
  rw [h2.deriv]
  linarith [SmoothReparam.deriv_shrink_pos one_pos (-t)]

/-- The derivative of the coordinate. -/
theorem hasDerivAt_level (t : ℝ) : HasDerivAt level (deriv level t) t :=
  (contDiff_level.differentiable (by simp) t).hasDerivAt

/-- The coordinate increases with the height. -/
theorem strictMono_level : StrictMono level := strictMono_of_deriv_pos deriv_level_pos

/-- The coordinate is positive. -/
theorem level_pos (t : ℝ) : 0 < level t := sub_pos.2 (SmoothReparam.shrink_lt one_pos (-t))

/-- From a little below the height `0` on, the coordinate is a translation. -/
theorem level_of_ge {t : ℝ} (ht : -(1 / 4) ≤ t) : level t = 1 + t := by
  rw [level, SmoothReparam.shrink_of_le one_pos (by linarith), sub_neg_eq_add]

/-- Every positive number is the coordinate of a height. -/
theorem exists_level_eq {s : ℝ} (hs : 0 < s) : ∃ t, level t = s := by
  refine mem_range_of_exists_le_of_exists_ge contDiff_level.continuous
    ⟨min (-(1 / 2)) (Real.log s), ?_⟩ ⟨s, ?_⟩
  · have h1 := min_le_left (-(1 / 2)) (Real.log s)
    have h2 := Real.exp_le_exp.2 (min_le_right (-(1 / 2)) (Real.log s))
    rw [Real.exp_log hs] at h2
    rw [level, SmoothReparam.shrink_of_ge one_pos (by linarith), neg_neg]
    linarith [Real.exp_pos (min (-(1 / 2)) (Real.log s))]
  · rw [level_of_ge (by linarith)]
    linarith

/-- The incoming end of the interior of an official bordism, by its collar. -/
def endMap (W : BordismB Y Y') (p : ℝ × Y.carrier) : W.carrier :=
  W.inCollar (halfLineMk (level p.1), p.2)

variable (W : BordismB Y Y')

/-- The coordinate of the point of the half line over a height. -/
theorem coord_level (t : ℝ) : halfLineCoord (halfLineMk (level t)) = level t :=
  halfLineCoord_mk_of_nonneg (level_pos t).le

/-- The end is injective. -/
theorem injective_endMap : Injective (endMap W) := fun p q h => by
  have h' := Prod.ext_iff.1 (W.injective_inCollar h)
  refine Prod.ext (strictMono_level.injective ?_) h'.2
  exact (coord_level _).symm.trans ((congrArg halfLineCoord h'.1).trans (coord_level _))

/-- Heights and coordinates are exchanged by a local diffeomorphism. -/
theorem isLocalDiffeomorph_prod_level :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞
      fun p : ℝ × Y.carrier => (halfLineMk (level p.1), p.2) := fun p => by
  obtain ⟨hopen, ψ, hψ, hψl⟩ := SmoothReparam.exists_contDiffOn_leftInverse contDiff_level
    deriv_level_pos
  exact isRealCoord_real.isLocalDiffeomorphAt_prod isRealCoord_halfLine (U := univ)
    (V := range level) isOpen_univ hopen (φ := level) (ψ := ψ) contDiff_level.contDiffOn hψ
    (fun t _ _ => ⟨mem_range_self t, (level_pos t).le⟩) (fun s _ _ => ⟨trivial, trivial⟩)
    (fun t _ _ => hψl t) (fun s ⟨t, ht⟩ _ => by rw [← ht, hψl]) (p := p) trivial

/-- The end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ (endMap W) := fun p =>
  (isLocalDiffeomorph_prod_level p).comp _ _ (W.isLocalDiffeomorph_inCollar _)

/-- The end preserves orientation. -/
theorem preserves_endMap :
    (lineOrientation.prod Y.orientation).Preserves W.orientation (endMap W) := fun p =>
  (W.preserves_inCollar _).comp (Orientation.Preserves.prodMap
    (fun t => (FusionFieldTheory.preservesAt_halfLineMk (level_pos t)).comp
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_level t) (deriv_level_pos t) _)
      (hasMFDerivAt_halfLineMk (level_pos t)).mdifferentiableAt
      (hasDerivAt_level t).differentiableAt.mdifferentiableAt)
    (fun y => Y.orientation.preservesAt_id y)
    (fun t => (hasMFDerivAt_halfLineMk (level_pos t)).mdifferentiableAt.comp t
      (hasDerivAt_level t).differentiableAt.mdifferentiableAt)
    mdifferentiable_id p) ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_prod_level p).mdifferentiableAt (by simp))

/-- A collar point lies on the boundary exactly at the coordinate `0`. -/
theorem inCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × Y.carrier) :
    W.inCollar q ∈ (𝓡∂ (3 + 1)).boundary W.carrier ↔ halfLineCoord q.1 = 0 :=
  W.doubleCollar_mem_boundary_iff (q.1, .inl q.2)

/-- The part of the end over a set of collar coordinates. -/
theorem image_endMap (B : Set ℝ) : endMap W '' {p | level p.1 ∈ B} =
    W.inCollar '' {q | halfLineCoord q.1 ∈ B} \ (𝓡∂ (3 + 1)).boundary W.carrier := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨_, ?_, rfl⟩, fun hb => (level_pos p.1).ne' ?_⟩
    · show halfLineCoord (halfLineMk (level p.1)) ∈ B
      rwa [coord_level]
    exact (coord_level p.1).symm.trans ((inCollar_mem_boundary_iff W _).1 hb)
  · rintro ⟨⟨q, hq, rfl⟩, hb⟩
    obtain ⟨t, ht⟩ := exists_level_eq ((halfLineCoord_nonneg q.1).lt_of_ne fun h =>
      hb ((inCollar_mem_boundary_iff W q).2 h.symm))
    exact ⟨(t, q.2), show level t ∈ B from ht ▸ hq, by rw [endMap, ht, halfLineMk_coord]⟩

/-- The end lies in the interior. -/
theorem endMap_mem (p : ℝ × Y.carrier) : endMap W p ∈ ((𝓡∂ (3 + 1)).boundary W.carrier)ᶜ :=
  ((image_endMap W univ).le ⟨p, trivial, rfl⟩).2

/-- The interior of an official bordism, as a manifold without boundary. -/
theorem exists_interior : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M) (_ : IsManifold (𝓡 4) ∞ M)
    (o : Orientation (𝓡 4) M) (ι : M → W.carrier), IsLocalDiffeomorph (𝓡 4) (𝓡∂ (3 + 1)) ∞ ι ∧
      Injective ι ∧ o.Preserves W.orientation ι ∧
      range ι = ((𝓡∂ (3 + 1)).boundary W.carrier)ᶜ := by
  have : BoundarylessManifold (𝓡∂ (3 + 1)) W.interiorOpens := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨M, _, _, _, o, Φ, hΦ⟩ := exists_euclidean_oriented (𝓡∂ (3 + 1))
    finrank_euclideanSpace_fin W.interiorOpens (W.orientation.restrictOpens W.interiorOpens)
  refine ⟨M, inferInstance, Φ.symm.toHomeomorph.isEmbedding.t2Space, inferInstance, inferInstance,
    o, fun x => (Φ.symm x).1, fun x => (Φ.symm.isLocalDiffeomorph x).comp _ _
      (isLocalDiffeomorph_subtype_val _ _), Subtype.val_injective.comp Φ.symm.injective,
    fun x => (W.orientation.restrictOpens_preserves _ _).comp (hΦ.diffeomorph_symm x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (Φ.symm.mdifferentiable (by simp) _),
    (Φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe⟩

/-- An official bordism, squeezed into its interior along the two collars. -/
theorem exists_squeeze : ∃ T : W.carrier → W.carrier, Injective T ∧
    range T = (W.inCollar '' {q | halfLineCoord q.1 < 1} ∪
      W.outCollar '' {q | halfLineCoord q.1 < 1})ᶜ ∧
    (∀ w ∈ (𝓡∂ (3 + 1)).interior W.carrier, IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ T w ∧
      W.orientation.PreservesAt W.orientation T w) ∧
    (∀ p, halfLineCoord p.1 < 1 → T (W.inCollar p) = endMap W (halfLineCoord p.1, p.2)) ∧
    ∀ p, halfLineCoord p.1 < 1 → T (W.outCollar p) = endMap W.reverse (halfLineCoord p.1, p.2) := by
  obtain ⟨θ, hθ, h0, h1⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hθ0 : θ 0 = 1 := (h0 0 zero_le_one).trans (zero_add 1)
  have hθ0' : 0 ≤ θ 0 := hθ0 ▸ zero_le_one
  have hnn (t) (ht : 0 ≤ t) : 0 ≤ θ t := hθ0'.trans (hθ.monotone ht)
  let R := collarTwist W.inCollar θ
  let S := collarTwist W.outCollar θ
  have hR : Injective R := injective_collarTwist W.injective_inCollar hnn hθ.injective.injOn
  have hS : Injective S := injective_collarTwist W.injective_outCollar hnn hθ.injective.injOn
  have hRo (q) : R (W.outCollar q) = W.outCollar q := collarTwist_of_notMem_range
    (fun ⟨p, hp⟩ => W.inCollar_ne_outCollar p q hp) _
  have hSi (p) : S (W.inCollar p) = W.inCollar p := collarTwist_of_notMem_range
    (fun ⟨q, hq⟩ => W.inCollar_ne_outCollar p q hq.symm) _
  have hl (p : EuclideanHalfSpace 1) : level (halfLineCoord p) = halfLineCoord p + 1 :=
    (level_of_ge (by linarith [halfLineCoord_nonneg p])).trans (add_comm _ _)
  refine ⟨R ∘ S, hR.comp hS, ?_, fun w hw => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [range_comp, range_collarTwist_of_strictMono W.injective_outCollar θ hθ hθ0',
      image_compl_eq_range_sdiff_image hR,
      range_collarTwist_of_strictMono W.injective_inCollar θ hθ hθ0', hθ0, ← image_comp,
      compl_union, sdiff_eq]
    exact congrArg (fun s => _ ∩ sᶜ) (image_congr fun q _ => hRo q)
  · have hb : w ∉ (𝓡∂ (3 + 1)).boundary W.carrier :=
      disjoint_left.1 (𝓡∂ (3 + 1)).disjoint_interior_boundary hw
    have h2 : w ∉ W.outCollar '' {q | halfLineCoord q.1 = 0} := fun h =>
      hb (W.boundary_eq.ge (.inr h))
    have h3 : S w ∉ W.inCollar '' {q | halfLineCoord q.1 = 0} := fun ⟨q, hq, h⟩ =>
      hb (W.boundary_eq.ge (.inl ⟨q, hq, hS ((hSi q).trans h)⟩))
    have h4 := isLocalDiffeomorphAt_collarTwist_of_notMem_zero W.isLocalDiffeomorph_outCollar
      W.injective_outCollar θ hθ hθ0' h1 h2
    have h5 := isLocalDiffeomorphAt_collarTwist_of_notMem_zero W.isLocalDiffeomorph_inCollar
      W.injective_inCollar θ hθ hθ0' h1 h3
    exact ⟨h4.comp _ _ h5, (W.orientation.preservesAt_collarTwist_of_notMem_zero
      W.isLocalDiffeomorph_inCollar W.injective_inCollar θ hθ hθ0' h1 h3).comp
      (W.orientation.preservesAt_collarTwist_of_notMem_zero W.isLocalDiffeomorph_outCollar
        W.injective_outCollar θ hθ hθ0' h1 h2) (h5.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (by simp))⟩
  · rw [comp_apply, hSi]
    refine (collarTwist_apply W.injective_inCollar θ p).trans ?_
    rw [endMap, hl, halfLineMap, h0 _ hp.le]
  · refine (congrArg R (collarTwist_apply W.injective_outCollar θ p)).trans ((hRo _).trans ?_)
    rw [endMap, hl, halfLineMap, h0 _ hp.le]
    rfl

/-- The end as a map into the interior, given as a manifold `M` over Euclidean space. -/
theorem exists_lift {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] {o : Orientation (𝓡 4) M} {ι : M → W.carrier}
    (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ (3 + 1)) ∞ ι) (hιi : Injective ι)
    (hιo : o.Preserves W.orientation ι) (hιr : range ι = ((𝓡∂ (3 + 1)).boundary W.carrier)ᶜ) :
    ∃ c : ℝ × Y.carrier → M, (∀ p, ι (c p) = endMap W p) ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ c ∧ Injective c ∧
      (lineOrientation.prod Y.orientation).Preserves o c ∧
      ∀ B : Set ℝ, c '' {p | level p.1 ∈ B} =
        ι ⁻¹' (W.inCollar '' {q | halfLineCoord q.1 ∈ B}) := by
  have hex (p : ℝ × Y.carrier) : ∃ x, ι x = endMap W p := hιr.ge (endMap_mem W p)
  choose c hc using hex
  have hcomp : ι ∘ c = endMap W := funext hc
  have hcl (p) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ c p :=
    isLocalDiffeomorphAt_of_comp_left hιi (hι _) (hcomp ▸ isLocalDiffeomorph_endMap W p)
  refine ⟨c, hc, hcl, .of_comp (hcomp ▸ injective_endMap W), fun p => (hιo _).of_comp_left
    (hcomp ▸ preserves_endMap W p) ((hι _).mdifferentiableAt (by simp))
    ((hcl p).mdifferentiableAt (by simp)), fun B => ?_⟩
  rw [← hιi.preimage_image (c '' _), ← image_comp, hcomp, image_endMap, sdiff_eq, ← hιr,
    preimage_inter_range]

/-- **Every official bordism is a part of an open cobordism.** -/
theorem exists_isPart_zero :
    ∃ (H : EndCobordism Y Y') (j : W.carrier → H.carrier), IsPart H 0 0 W j := by
  obtain ⟨M, _, _, _, _, o, ι, hι, hιi, hιo, hιr⟩ := exists_interior W
  obtain ⟨c, hc, hcl, hci, hco, hcB⟩ := exists_lift W hι hιi hιo hιr
  obtain ⟨c', hc', hcl', hci', hco', hcB'⟩ := exists_lift W.reverse hι hιi
    (Orientation.preserves_neg_neg_iff.2 hιo) hιr
  have hcB' : ∀ B : Set ℝ, c' '' {p | level p.1 ∈ B} =
    ι ⁻¹' (W.outCollar '' {q | halfLineCoord q.1 ∈ B}) := hcB'
  have hle (a : ℝ) : {p : ℝ × Y.carrier | p.1 ≤ a} = {p | level p.1 ∈ Iic (level a)} :=
    ext fun p => strictMono_level.le_iff_le.symm
  have hlt (a : ℝ) : {p : ℝ × Y.carrier | p.1 < a} = {p | level p.1 ∈ Iio (level a)} :=
    ext fun p => strictMono_level.lt_iff_lt.symm
  have hge (a : ℝ) : (c' ∘ Filling.flip) '' {p | a ≤ p.1} =
      c' '' {p | level p.1 ∈ Iic (level (-a))} :=
    (EndCobordism.image_comp_flip c' (Ici a)).trans (congrArg _ (ext fun p =>
      le_neg.trans strictMono_level.le_iff_le.symm))
  have hgt (a : ℝ) : (c' ∘ Filling.flip) '' {p | a < p.1} =
      c' '' {p | level p.1 ∈ Iio (level (-a))} :=
    (EndCobordism.image_comp_flip c' (Ioi a)).trans (congrArg _ (ext fun p =>
      lt_neg.trans strictMono_level.lt_iff_lt.symm))
  have hdis (S S') : Disjoint (c '' S) ((c' ∘ Filling.flip) '' S') := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
    exact W.inCollar_ne_outCollar _ _ ((hc p).symm.trans ((congrArg ι he.symm).trans (hc' _)))
  have hemb : Topology.IsEmbedding ι := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hι.contMDiff.continuous hιi hι.isLocalHomeomorph.isOpenMap).isEmbedding
  have hbd {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (𝓡∂ (3 + 1)).boundary W.carrier ⊆
      W.inCollar '' {q | halfLineCoord q.1 ∈ Iio s} ∪
        W.outCollar '' {q | halfLineCoord q.1 ∈ Iio t} :=
    W.boundary_eq.trans_subset (union_subset_union
      (image_mono fun q (hq : halfLineCoord q.1 = 0) => hq.trans_lt hs)
      (image_mono fun q (hq : halfLineCoord q.1 = 0) => hq.trans_lt ht))
  let H : EndCobordism Y Y' :=
    { carrier := M
      orientation := o
      inMap := c
      outMap := c' ∘ Filling.flip
      isLocalDiffeomorph_inMap := hcl
      isLocalDiffeomorph_outMap := fun p => (Filling.isLocalDiffeomorph_flip p).comp _ _ (hcl' _)
      injective_inMap := hci
      injective_outMap := hci'.comp fun p q h => by simpa [Filling.flip, Prod.ext_iff] using h
      preserves_inMap := hco
      preserves_outMap := fun p => by
        have h := (Orientation.preserves_neg_neg_iff.2 hco' _).comp (Filling.reverses_flip p)
          ((hcl' _).mdifferentiableAt (by simp))
          ((Filling.isLocalDiffeomorph_flip p).mdifferentiableAt (by simp))
        rwa [Orientation.neg_neg] at h
      isClosed_image_le := fun a => by
        rw [hle, hcB]
        exact (isClosed_image_halfLineCoord_le W.continuous_inCollar _).preimage
          hι.contMDiff.continuous
      isClosed_image_ge := fun a => by
        rw [hge, hcB']
        exact (isClosed_image_halfLineCoord_le W.continuous_outCollar _).preimage
          hι.contMDiff.continuous
      exists_disjoint := ⟨0, hdis _ _⟩
      isCompact_compl := fun a b => by
        rw [hlt, hcB, hgt, hcB', ← preimage_union, ← preimage_compl, hemb.isCompact_iff,
          image_preimage_eq_inter_range, hιr,
          inter_eq_left.2 (compl_subset_compl.2 (hbd (level_pos a) (level_pos (-b))))]
        exact ((W.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_lt
          (continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
          (W.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_lt
            (continuous_halfLineCoord.comp continuous_fst)
              continuous_const))).isClosed_compl.isCompact }
  obtain ⟨T, hT, hTr, hTl, hTi, hTo⟩ := exists_squeeze W
  have hex (w : W.carrier) : ∃ x, ι x = T w :=
    hιr.ge fun hb => hTr.le (mem_range_self w) (hbd one_pos one_pos hb)
  choose j hj using hex
  have hcomp : ι ∘ j = T := funext hj
  have hjl (w) (hw : w ∈ (𝓡∂ (3 + 1)).interior W.carrier) :
      IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡 4) ∞ j w :=
    isLocalDiffeomorphAt_of_comp_left hιi (hι _) (hcomp ▸ (hTl w hw).1)
  refine ⟨H, j, hdis _ _, .of_comp (hcomp ▸ hT), ?_, hjl, fun w hw => (hιo _).of_comp_left
    (hcomp ▸ (hTl w hw).2) ((hι _).mdifferentiableAt (by simp))
    ((hjl w hw).mdifferentiableAt (by simp)), ⟨1 / 4, by norm_num, fun p hp => ?_⟩,
    ⟨1 / 4, by norm_num, fun p hp => ?_⟩⟩
  · have h0 : level 0 = 1 := (level_of_ge (by norm_num)).trans (add_zero 1)
    refine (hιi.preimage_image (range j)).symm.trans ?_
    rw [← range_comp, hcomp, hTr, preimage_compl, preimage_union, between]
    refine congrArg compl (congrArg₂ _ ((hcB (Iio 1)).symm.trans ?_)
      ((hcB' (Iio 1)).symm.trans ?_))
    · rw [hlt, h0]
    · exact (by rw [hgt, neg_zero, h0] : _ = (c' ∘ Filling.flip) '' {p | 0 < p.1})
  · refine hιi ((hj _).trans ((hTi p (hp.trans (by norm_num))).trans ?_))
    exact ((hc _).trans (by rw [zero_add]; rfl)).symm
  · refine hιi ((hj _).trans ((hTo p (hp.trans (by norm_num))).trans ?_))
    exact ((hc' _).trans (by simp [Filling.flip]; rfl)).symm

end Published2.Links.OpenCobordism
