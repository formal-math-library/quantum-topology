/-
Surgery inside a bordism of surfaces along open tubes and along closed solid tori.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Bridge.Proofs.Export.TQFT.SurgeryRelBoundary

/-!
# Surgery inside a bordism

Surgery on a framed link in the interior of a bordism of surfaces is described twice.
`Canon.Bordism.IsSurgeryAlong` takes tubes `S¹ × ℂ` about the components and new tubes of the same
kind; the map of the complements exchanges the two circles on the whole of every punctured tube.
`Export.IsSurgeryRelBoundary` takes closed solid tori, read on `ℝ × ℂ` with an angle of period
`2π`, and exchanges the circles on the punctured open solid tori, the new ones being run backwards.

## Main results

* `Published.Links.BordismSurgery.isSurgeryAlong_iff`: tubes, new tubes and a map present a surgery
  in the first sense exactly when they do so in the second sense and the gluing holds on the whole
  of the tubes.
* `Published.Links.BordismSurgery.exists_isSurgeryAlong_iff`: for a framed link given by tubes, the
  maps that present a surgery are the same.

Every surgery in the second sense is one in the first sense by the same map, along open tubes inside
the solid tori: this is `Export.IsSurgeryRelBoundary.isSurgeryAlong_openTube`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Published.Links.BordismSurgery

section Explicit

variable {X Y : BordismB.ClosedOrientedManifold 2} {W W' : BordismB X Y} {ι : Type*}

open Export in
/-- Surgery along tubes in the copies of two bordisms is surgery along the solid tori read from
the tubes, with the same map. -/
theorem isSurgeryRelBoundary_of_toOther {τ : ι → Circle × ℂ → W.toOther.carrier}
    {σ : ι → Circle × ℂ → W'.toOther.carrier} {ψ : W.toOther.carrier → W'.toOther.carrier}
    (h : W.toOther.IsSurgeryAlong W'.toOther τ σ ψ) :
    IsSurgeryRelBoundary W W' (fun i => W.toOtherDiffeomorph.symm ∘ Canon.solidTorusCover (τ i))
      (W'.toOtherDiffeomorph.symm ∘ ψ ∘ W.toOtherDiffeomorph)
      fun i => W'.toOtherDiffeomorph.symm ∘ Manifold3.reversedCover (σ i) := by
  let Φ := W.toOtherDiffeomorph
  let Φ' := W'.toOtherDiffeomorph
  have hg := h.gluing
  have hloc : ∀ (V : BordismB X Y) (χ : Circle × ℂ → V.toOther.carrier),
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.collarModel 2) ∞ χ → ∀ q : ℝ × ℂ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (Canon.collarModel 2) ∞
        (fun y : ℝ × ℂ => χ (Circle.exp y.1, y.2)) q := fun V χ hχ q => by
    have h' := ((Knot.isLocalDiffeomorphAt_circleExp q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q.2)).comp (Canon.collarModel 2)
        V.toOther.carrier (f := Prod.map Circle.exp id) (hχ _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  have hori : ∀ (V : BordismB X Y) (χ : Circle × ℂ → V.toOther.carrier) (K : Set V.toOther.carrier),
      Canon.IsOrientedTube V.toOther.orientation K χ → ∀ q : ℝ × ℂ,
      coverOrientation.PreservesAt V.orientation
        (fun y : ℝ × ℂ => V.toOtherDiffeomorph.symm (χ (Circle.exp y.1, y.2))) q :=
    fun V χ K hχ q => by
    have h1 : coverOrientation.PreservesAt
        (BordismB.OverCollarModel.orientation V.carrier V.orientation)
        (fun y : ℝ × ℂ => χ (Circle.exp y.1, y.2)) q := by
      refine preservesAt_comp_cover (P := V.toOther.carrier) hχ.isLocalDiffeomorph (fun v => ?_) q
      have h2 := hχ.preservesOrientationAt_coord v
      rw [← Manifold.Orientation.toOther_euclidean] at h2
      exact (Manifold.Orientation.preservesAt_iff_other _ _ _ v).2 h2
    refine (Manifold.ModelChange.preservesAt_equiv_comp_iff (M := V.carrier)
      (BordismB.contMDiffOn_collarHomeomorph_symm 1)
      (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1)
      (h := BordismB.chartAt_mem_collarHomeomorph_source V.carrier) ?_).1 ?_
    · exact ((V.toOtherDiffeomorph.symm.mdifferentiable (by simp) _).comp q
        ((hloc V χ hχ.isLocalDiffeomorph q).mdifferentiableAt (by simp)))
    · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        (V.toOtherDiffeomorph.apply_symm_apply _))
  have hC : ∀ p, p ∈ (Clasper.GraphClasper.tubeCores
      fun i (q : ℝ × ℂ) => Φ.symm (τ i (Circle.exp q.1, q.2)))ᶜ ↔
      Φ p ∈ (⋃ i, Canon.coreCircle (τ i))ᶜ := fun p => by
    simp only [mem_compl_iff, Clasper.GraphClasper.tubeCores, mem_iUnion, Canon.coreCircle,
      mem_range]
    refine not_congr (exists_congr fun i => ⟨fun ⟨t, ht⟩ => ⟨Circle.exp t, ?_⟩,
      fun ⟨z, hz⟩ => ⟨Complex.arg (z : ℂ), ?_⟩⟩)
    · rw [← ht, Φ.apply_symm_apply]
    · rw [Circle.exp_arg, hz, Φ.symm_apply_apply]
  have := hg.link.finite
  show IsSurgeryRelBoundary W W' (fun i q => Φ.symm (τ i (Circle.exp q.1, q.2)))
    (Φ'.symm ∘ ψ ∘ Φ) fun i q => Φ'.symm (σ i (Circle.exp (-q.1), q.2))
  refine ⟨⟨?_, ?_⟩, fun i t => ?_, ?_, ?_⟩
  · refine ⟨inferInstance, fun i q _ => ?_, fun i q _ => hori W (τ i) _ (hg.link.tube i) q,
      fun i j q _ q' _ => ?_⟩
    · exact (Φ.symm.contMDiff.contMDiffAt.comp q
        (hloc W (τ i) (hg.link.tube i).isLocalDiffeomorph q).contMDiffAt).contMDiffWithinAt
    · constructor
      · intro hq
        have hq' := Φ.symm.injective hq
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.1 (hg.link.disjoint hne) ⟨_, rfl⟩ ⟨_, hq'.symm⟩
        subst hij
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg.link.tube i).isOpenEmbedding.injective hq')
        exact ⟨rfl, h2, cexp_eq_of_circleExp_eq h1⟩
      · rintro ⟨rfl, h2, h3⟩
        exact congrArg (fun p => Φ.symm (τ i p))
          (Prod.ext ((Canon.circleExp_eq_iff_cexp _ _).2 h3) h2)
  · have hσ := h.isFramedLinkTubes_newTube
    have hν : ∀ i (q : ℝ × ℂ),
        Φ'.symm (σ i (Circle.exp (-q.1), q.2)) =
          Φ'.symm ((σ i ∘ Canon.discConj) (Circle.exp (cylinderFlip q).1, (cylinderFlip q).2)) :=
      fun i q => congrArg Φ'.symm (congrArg (σ i)
        (Prod.ext rfl (Complex.conj_conj q.2).symm))
    refine ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun p hp => ?_, fun i q _ => ?_,
      fun i q _ => ?_, fun i j q _ q' _ => ?_, fun i s => ?_, ?_, fun i t φ r hr => ?_⟩
    · exact (Φ'.symm.contMDiff.contMDiffAt.comp_contMDiffWithinAt p
        ((hg.contMDiffOn _ ((hC p).1 hp)).comp p Φ.contMDiff.contMDiffAt.contMDiffWithinAt
          fun w hw => (hC w).1 hw))
    · exact Φ.injective (hg.injOn ((hC p).1 hp) ((hC p').1 hp') (Φ'.symm.injective e))
    · have hp' := (hC p).1 hp
      have hd : MDifferentiableAt (Canon.collarModel 2) (Canon.collarModel 2) ψ (Φ p) :=
        (h.isLocalDiffeomorphAt hp').mdifferentiableAt (by simp)
      have h1 : (BordismB.OverCollarModel.orientation W.carrier W.orientation).PreservesAt
          (BordismB.OverCollarModel.orientation W'.carrier W'.orientation) ψ (Φ p) :=
        (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2
          (hg.orientation _ fun i hi => hp' (mem_iUnion.2 ⟨i, hi⟩))
      have hd' : MDifferentiableAt (𝓡∂ (2 + 1)) (Canon.collarModel 2) (ψ ∘ Φ) p :=
        hd.comp p (Φ.mdifferentiable (by simp) p)
      refine (Manifold.ModelChange.preservesAt_equiv_comp_iff (M := W'.carrier)
        (BordismB.contMDiffOn_collarHomeomorph_symm 1)
        (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1)
        (h := BordismB.chartAt_mem_collarHomeomorph_source W'.carrier)
        ((Φ'.symm.mdifferentiable (by simp) _).comp p hd')).1 ?_
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := ψ ∘ Φ) ?_
        (Eventually.of_forall fun w => Φ'.apply_symm_apply _)
      exact Manifold.Orientation.PreservesAt.comp (g := ψ) (f := Φ) h1
        (Manifold.ModelChange.preserves_equiv _ _ _ p) hd (Φ.mdifferentiable (by simp) p)
    · exact (((Φ'.symm.contMDiff.contMDiffAt.comp _
        ((hloc W' (σ i) (hg.newTube_isLocalDiffeomorph i) (-q.1, q.2)).contMDiffAt)).comp q
        ((contDiff_fst.neg.prodMk contDiff_snd).contMDiff (x := q)))).contMDiffWithinAt
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (f := cylinderFlip)
          (hori W' (σ i ∘ Canon.discConj) _ (hσ.tube i) (cylinderFlip q))
          (preservesAt_cylinderFlip q)
          (((Φ'.symm.mdifferentiable (by simp) _).comp _
            ((hloc W' _ (hσ.tube i).isLocalDiffeomorph (cylinderFlip q)).mdifferentiableAt
              (by simp))))
          cylinderFlip.differentiableAt.mdifferentiableAt)
        (Eventually.of_forall fun y => (hν i y).symm)
    · constructor
      · intro hq
        have hq' := Φ'.symm.injective hq
        have hij : i = j := by
          by_contra hne
          refine disjoint_left.1 (hσ.disjoint hne)
            ⟨Canon.discConj (Circle.exp (-q.1), q.2), rfl⟩
            ⟨Canon.discConj (Circle.exp (-q'.1), q'.2), ?_⟩
          simp only [comp_apply]
          rw [show ∀ y, Canon.discConj (Canon.discConj y) = y from fun y =>
            Prod.ext rfl (Complex.conj_conj y.2),
            show ∀ y, Canon.discConj (Canon.discConj y) = y from fun y =>
            Prod.ext rfl (Complex.conj_conj y.2)]
          exact hq'.symm
        subst hij
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg.newTube_isOpenEmbedding i).injective hq')
        refine ⟨rfl, h2, cexp_eq_of_circleExp_eq ?_⟩
        simpa [Circle.exp_neg] using h1
      · rintro ⟨rfl, h2, h3⟩
        refine congrArg (fun p => Φ'.symm (σ i p)) (Prod.ext ?_ h2)
        rw [Circle.exp_neg, Circle.exp_neg, (Canon.circleExp_eq_iff_cexp _ _).2 h3]
    · rintro ⟨p, hp, e⟩
      exact (hg.image_compl.subset ⟨Φ p, (hC p).1 hp, Φ'.symm.injective e⟩)
        (mem_iUnion.2 ⟨i, Circle.exp (-s), rfl⟩)
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : Φ' y ∈ ⋃ i, Canon.coreCircle (σ i)
      · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
        refine Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0),
          ⟨trivial, Metric.mem_ball_self one_pos⟩, ?_⟩)
        simp only [neg_neg, Circle.exp_arg]
        exact (congrArg Φ'.symm hz).trans (Φ'.symm_apply_apply y)
      · obtain ⟨p, hp, hp'⟩ := hg.image_compl.superset hy
        refine Or.inl ⟨Φ.symm p, (hC _).2 (by rwa [Φ.apply_symm_apply]), ?_⟩
        simp only [comp_apply, Φ.apply_symm_apply, hp', Φ'.symm_apply_apply]
    · simp only [comp_apply, Φ.apply_symm_apply, neg_neg]
      rw [hg.gluing i _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)),
        Canon.exchangeCircles_exp t φ r hr.1]
  · have hi : (Canon.collarModel 2).IsInteriorPoint (τ i (Circle.exp t, 0)) :=
      h.range_subset i (mem_range_self _)
    exact ((Φ.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 hi
  · refine exists_pos_forall_lt fun x => ?_
    filter_upwards [(continuous_swap.tendsto ((0 : EuclideanHalfSpace 1), x)).eventually
      (h.comp_inCollar x)] with q hq
    exact (congrArg Φ'.symm hq).trans (Φ'.symm_apply_apply _)
  · refine exists_pos_forall_lt fun x => ?_
    filter_upwards [(continuous_swap.tendsto ((0 : EuclideanHalfSpace 1), x)).eventually
      (h.comp_outCollar x)] with q hq
    exact (congrArg Φ'.symm hq).trans (Φ'.symm_apply_apply _)

open Canon in
/-- Surgery along the solid tori read from tubes in the copies of two bordisms is surgery along the
tubes, if the map exchanges the two circles on the whole of the tubes. -/
theorem isSurgeryAlong_toOther {ι : Type} {τ : ι → Circle × ℂ → W.toOther.carrier}
    {σ : ι → Circle × ℂ → W'.toOther.carrier} {ψ : W.toOther.carrier → W'.toOther.carrier}
    (hτ : IsFramedLinkTubes W.toOther.orientation τ)
    (hg : ∀ (i : ι) (z : Circle) (x : ℂ), x ≠ 0 → ψ (τ i (z, x)) = σ i (exchangeCircles (z, x)))
    (h : Export.IsSurgeryRelBoundary W W'
      (fun i => W.toOtherDiffeomorph.symm ∘ solidTorusCover (τ i))
      (W'.toOtherDiffeomorph.symm ∘ ψ ∘ W.toOtherDiffeomorph)
      fun i => W'.toOtherDiffeomorph.symm ∘ Manifold3.reversedCover (σ i)) :
    W.toOther.IsSurgeryAlong W'.toOther τ σ ψ := by
  have := hτ.finite
  let k : Circle × ℂ → Circle × ℂ := fun p => (p.1, BorromeanTubes.squeeze (1 / 2) p.2)
  have hk : ∀ z : Circle, k (z, 0) = (z, 0) := fun z =>
    Prod.ext rfl (BorromeanTubes.squeeze_zero _)
  have h' : W.toOther.IsSurgeryAlong W'.toOther (fun i => τ i ∘ k) (fun i => σ i ∘ k) ψ := by
    have h' := h.isSurgeryAlong_openTube
    have e₁ : ∀ i, W.toOtherDiffeomorph ∘ Export.openTube
        (W.toOtherDiffeomorph.symm ∘ solidTorusCover (τ i)) = τ i ∘ k := fun i => funext fun p =>
      (W.toOtherDiffeomorph.apply_symm_apply _).trans
        (congrArg (τ i) (Prod.ext (Circle.exp_arg _) rfl))
    have e₂ : ∀ i, W'.toOtherDiffeomorph ∘ Export.openTube (fun q : ℝ × ℂ =>
        (W'.toOtherDiffeomorph.symm ∘ Manifold3.reversedCover (σ i)) (-q.1, q.2)) = σ i ∘ k :=
      fun i => funext fun p => (W'.toOtherDiffeomorph.apply_symm_apply _).trans
        (congrArg (σ i) (Prod.ext (by simp [k, Circle.exp_arg]) rfl))
    have e₃ : W'.toOtherDiffeomorph ∘ (W'.toOtherDiffeomorph.symm ∘ ψ ∘ W.toOtherDiffeomorph) ∘
        W.toOtherDiffeomorph.symm = ψ := funext fun p =>
      (W'.toOtherDiffeomorph.apply_symm_apply _).trans
        (congrArg ψ (W.toOtherDiffeomorph.apply_symm_apply p))
    simpa only [e₁, e₂, e₃] using h'
  have hcore : ∀ {M : Type} (f : Circle × ℂ → M), coreCircle (f ∘ k) = coreCircle f := fun f =>
    congrArg range (funext fun z => congrArg f (hk z))
  have hcτ : ⋃ i, coreCircle (τ i ∘ k) = ⋃ i, coreCircle (τ i) := iUnion_congr fun i => hcore _
  have hcσ : ⋃ i, coreCircle (σ i ∘ k) = ⋃ i, coreCircle (σ i) := iUnion_congr fun i => hcore _
  have hnot : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → τ i q ∈ (⋃ j, coreCircle (τ j))ᶜ :=
    fun i q hq hm => by
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
      by_cases hij : i = j
      · subst hij
        exact hq (congrArg Prod.snd ((hτ.tube i).isOpenEmbedding.injective hz)).symm
      · exact disjoint_left.1 (hτ.disjoint hij) (mem_range_self q) ⟨_, hz⟩
  have heq : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → σ i q = ψ (τ i (exchangeCircles q)) :=
    fun i q hq => by
      rw [hg i (exchangeCircles q).1 _ (exchangeCircles_snd_ne_zero hq), Prod.mk.eta,
        exchangeCircles_exchangeCircles hq]
  have hmem : ∀ i {q : Circle × ℂ}, q.2 = 0 → σ i q ∈ ⋃ j, coreCircle (σ j) := fun i q hq =>
    mem_iUnion.2 ⟨i, q.1, congrArg (σ i) (Prod.ext rfl hq.symm)⟩
  have hmem' : ∀ i {q : Circle × ℂ}, q.2 ≠ 0 → σ i q ∉ ⋃ j, coreCircle (σ j) := fun i q hq => by
    rw [heq i hq]
    exact (hcσ ▸ hcτ ▸ h'.gluing.image_compl).subset
      (mem_image_of_mem ψ (hnot i (exchangeCircles_snd_ne_zero hq)))
  have hσd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (σ i) := by
    rintro i ⟨z, x⟩
    by_cases hx : x = 0
    · subst hx
      have hkd : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ k (z, 0) :=
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z).prodMap
          (BorromeanTubes.isLocalDiffeomorph_squeeze one_half_pos.ne' 0)
      exact hk z ▸ hkd.of_comp_right (h'.gluing.newTube_isLocalDiffeomorph i (z, 0))
    · have hq : ((z, x) : Circle × ℂ).2 ≠ 0 := hx
      refine (((isLocalDiffeomorphAt_exchangeCircles hq).comp _ _
        ((hτ.tube i).isLocalDiffeomorph _)).comp _ _ (h'.isLocalDiffeomorphAt
          (hcτ ▸ hnot i (exchangeCircles_snd_ne_zero hq)))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with y hy
        using heq i hy
  have hσi : ∀ i, Injective (σ i) := by
    intro i q q' e
    by_cases hq : q.2 = 0
    · by_cases hq' : q'.2 = 0
      · refine (h'.gluing.newTube_isOpenEmbedding i).injective ?_
        obtain ⟨z, x⟩ := q
        obtain ⟨z', x'⟩ := q'
        obtain rfl : x = 0 := hq
        obtain rfl : x' = 0 := hq'
        simpa only [comp_apply, hk] using e
      · exact (hmem' i hq' (e ▸ hmem i hq)).elim
    · by_cases hq' : q'.2 = 0
      · exact (hmem' i hq (e ▸ hmem i hq')).elim
      · rw [heq i hq, heq i hq'] at e
        have e' := (hτ.tube i).isOpenEmbedding.injective ((hcτ ▸ h'.gluing.injOn)
          (hnot i (exchangeCircles_snd_ne_zero hq)) (hnot i (exchangeCircles_snd_ne_zero hq')) e)
        rw [← exchangeCircles_exchangeCircles hq, e', exchangeCircles_exchangeCircles hq']
  have hmemc : ∀ {p : W.toOther.carrier}, (∀ i, p ∉ coreCircle (τ i)) →
      ∀ i, p ∉ coreCircle (τ i ∘ k) := fun hp i => (hcore (τ i)).symm ▸ hp i
  exact ⟨⟨hτ, fun i => (hσd i).isLocalHomeomorph.isOpenEmbedding_of_injective (hσi i), hσd,
    by simpa only [hcore] using h'.gluing.newTube_disjoint,
    hcτ ▸ h'.gluing.contMDiffOn, hcτ ▸ h'.gluing.injOn, hcσ ▸ hcτ ▸ h'.gluing.image_compl,
    fun p hp => h'.gluing.orientation p (hmemc hp), hg,
    fun p hp => h'.gluing.nhds_le_map p (hmemc hp)⟩,
    fun i => range_subset_iff.2 fun q => (((hτ.tube i).isLocalDiffeomorph q).isInteriorPoint_iff
      (by simp)).1 BoundarylessManifold.isInteriorPoint,
    fun i => range_subset_iff.2 fun q => ((hσd i q).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint, h'.comp_inCollar, h'.comp_outCollar⟩

/-- Surgery relative to the boundary sees the new solid tori only through their interiors. -/
theorem isSurgeryRelBoundary_congr {κ : ι → ℝ × ℂ → W.carrier} {f : W.carrier → W'.carrier}
    {ν ν' : ι → ℝ × ℂ → W'.carrier} (h : Export.IsSurgeryRelBoundary W W' κ f ν)
    (hν : ∀ i, EqOn (ν i) (ν' i) (univ ×ˢ Metric.ball 0 1)) :
    Export.IsSurgeryRelBoundary W W' κ f ν' := by
  obtain ⟨⟨hκ, hf, hinj, hor, hνs, hνo, hνi, hcore, hcov, hswap⟩, hint, hin, hout⟩ := h
  refine ⟨⟨hκ, hf, hinj, hor, fun i => (hνs i).congr fun q hq => (hν i hq).symm,
    fun i q hq => (hνo i q hq).congr_of_eventuallyEq ?_, fun i j q hq q' hq' => ?_,
    fun i s => ?_, ?_, fun i t φ r hr => (hswap i t φ r hr).trans (hν i ⟨trivial, ?_⟩)⟩,
    hint, hin, hout⟩
  · filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq] with y hy
      using hν i hy
  · rw [← hν i hq, ← hν j hq']
    exact hνi i j q hq q' hq'
  · rw [← hν i ⟨trivial, Metric.mem_ball_self one_pos⟩]
    exact hcore i s
  · rw [← hcov]
    exact congrArg _ (iUnion_congr fun i => (hν i).image_eq.symm)
  · simpa [abs_of_pos hr.1] using hr.2

end Explicit

variable {X Y : Canon.ClosedOrientedManifold 2} {V V' : Canon.Bordism X Y}

/-- A bordism charted over `ℝ² × [0, ∞)`, charted over the half-space of dimension three. -/
abbrev overHalfSpace (V : Canon.Bordism X Y) : BordismB (.ofOther X) (.ofOther Y) :=
  BordismB.ofOther (S := .ofOther X) (T := .ofOther Y) V

/-- The identity of the points of a bordism, as a diffeomorphism between the two atlases. -/
abbrev toHalfSpace (V : Canon.Bordism X Y) :
    V.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡∂ (2 + 1)⟯ (overHalfSpace V).carrier :=
  BordismB.ofOtherDiffeomorph (S := .ofOther X) (T := .ofOther Y) V

open Canon in
/-- **`Canon.Bordism.IsSurgeryAlong` is `Export.IsSurgeryRelBoundary`**, for all bordisms, tubes,
new tubes and maps.  The maps present a surgery along the tubes `τ` exactly when the tubes are a
framed link, the circles are exchanged on the whole of the punctured tubes, and the same map `ψ`
presents a surgery relative to the boundary along the closed solid tori in the tubes, with the new
open solid tori in the tubes `σ`, run backwards. -/
theorem isSurgeryAlong_iff {ι : Type} {τ : ι → Circle × ℂ → V.carrier}
    {σ : ι → Circle × ℂ → V'.carrier} {ψ : V.carrier → V'.carrier} :
    V.IsSurgeryAlong V' τ σ ψ ↔ IsFramedLinkTubes V.orientation τ ∧
      (∀ i z x, x ≠ 0 → ψ (τ i (z, x)) = σ i (exchangeCircles (z, x))) ∧
      Export.IsSurgeryRelBoundary (overHalfSpace V) (overHalfSpace V')
        (fun i => toHalfSpace V ∘ solidTorusCover (τ i)) (toHalfSpace V' ∘ ψ ∘ (toHalfSpace V).symm)
        fun i => toHalfSpace V' ∘ Manifold3.reversedCover (σ i) := by
  let R := BordismB.roundTrip (S := .ofOther X) (T := .ofOther Y) V
  let R' := BordismB.roundTrip (S := .ofOther X) (T := .ofOther Y) V'
  have hR := BordismB.isOrientationPreserving_roundTrip (S := .ofOther X) (T := .ofOther Y) V
  have hR' := BordismB.isOrientationPreserving_roundTrip (S := .ofOther X) (T := .ofOther Y) V'
  constructor
  · intro h
    refine ⟨h.gluing.link, h.gluing.gluing, ?_⟩
    exact isSurgeryRelBoundary_of_toOther (h.map (B := (overHalfSpace V).toOther)
      (B' := (overHalfSpace V').toOther) R R' hR hR' (fun _ => .rfl) (fun _ => .rfl)
      (fun _ => .rfl) fun _ => .rfl)
  · rintro ⟨hτ, hg, h⟩
    have h1 : (overHalfSpace V).toOther.IsSurgeryAlong (overHalfSpace V').toOther
        (fun i => R ∘ τ i) (fun i => R' ∘ σ i) (R' ∘ ψ ∘ R.symm) :=
      isSurgeryAlong_toOther
        ⟨fun i => (hτ.tube i).comp_of_range_subset (subset_univ _) R.injective.injOn
          (fun p _ => R.isLocalDiffeomorph p) fun p _ => hR p, fun i j hij =>
          disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hτ.disjoint hij)
            ⟨_, rfl⟩ ⟨_, R.injective (hq.trans hp.symm)⟩, hτ.finite⟩
        (fun i z x hx => congrArg R' ((congrArg ψ (R.symm_apply_apply _)).trans (hg i z x hx))) h
    exact h1.map (B := V) (B' := V') R.symm R'.symm (.symm_diffeomorph hR) (.symm_diffeomorph hR')
      (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl) fun _ => .rfl

open Canon in
/-- **The maps that present surgery on a framed link are the same for
`Canon.Bordism.IsSurgeryAlong` and `Export.IsSurgeryRelBoundary`.** -/
theorem exists_isSurgeryAlong_iff {ι : Type} {τ : ι → Circle × ℂ → V.carrier}
    (hτ : IsFramedLinkTubes V.orientation τ) (ψ : V.carrier → V'.carrier) :
    (∃ σ, V.IsSurgeryAlong V' τ σ ψ) ↔
      ∃ ν, Export.IsSurgeryRelBoundary (overHalfSpace V) (overHalfSpace V')
        (fun i => toHalfSpace V ∘ solidTorusCover (τ i))
        (toHalfSpace V' ∘ ψ ∘ (toHalfSpace V).symm) ν := by
  refine ⟨fun ⟨σ, h⟩ => ⟨_, (isSurgeryAlong_iff.1 h).2.2⟩, fun ⟨ν, h⟩ => ?_⟩
  have hν := h.isFramedSurgery.2.2.2.2.2.2.1
  have hswap := h.isFramedSurgery.2.2.2.2.2.2.2.2.2
  refine ⟨fun i p => if p.2 = 0 then (toHalfSpace V').symm (ν i (-Complex.arg (p.1 : ℂ), 0)) else
    ψ (τ i (exchangeCircles p)), isSurgeryAlong_iff.2 ⟨hτ, fun i z x hx => ?_,
      isSurgeryRelBoundary_congr h fun i q hq => ?_⟩⟩
  · rw [if_neg (exchangeCircles_snd_ne_zero (p := (z, x)) hx),
      exchangeCircles_exchangeCircles (p := (z, x)) hx]
  · obtain ⟨s, v⟩ := q
    by_cases hv : v = 0
    · subst hv
      show ν i (s, 0) = toHalfSpace V' (if (0 : ℂ) = 0 then _ else _)
      rw [if_pos rfl, Diffeomorph.apply_symm_apply]
      refine (hν i i _ hq (-Complex.arg (Circle.exp (-s) : ℂ), 0) ⟨trivial, hq.2⟩).2
        ⟨rfl, rfl, (circleExp_eq_iff_cexp _ _).1 ?_⟩
      rw [Circle.exp_neg, Circle.exp_arg, Circle.exp_neg, inv_inv]
    · show ν i (s, v) = toHalfSpace V' (if v = 0 then _ else _)
      rw [if_neg hv]
      obtain ⟨r, t, hr, hrn, -, rfl⟩ := Export.exists_eq_mul_exp hv
      have h1 := hswap i t (-s) r ⟨hr, hrn ▸ mem_ball_zero_iff.1 hq.2⟩
      rw [neg_neg] at h1
      rw [← h1, exchangeCircles_exp _ _ _ hr]
      exact congrArg (toHalfSpace V' ∘ ψ) ((toHalfSpace V).symm_apply_apply _)

end Published.Links.BordismSurgery
