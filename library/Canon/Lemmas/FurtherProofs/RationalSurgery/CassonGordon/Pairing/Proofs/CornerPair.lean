/-
The signature defects at paired fixed points cancel.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.CornerGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.FixedPart
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.Proofs.FreeCover

/-!
# Paired fixed points

Let a finite cyclic group `G` act smoothly on two closed oriented 4-manifolds, keeping the
orientations, free away from finitely many fixed points which are paired so that at paired points
the representations and the orientations agree.  Then `|G|` times the signature on the invariant
classes less the whole signature is the same on both sides: gluing the two along the paired points
gives a free action, for which this difference is zero.

## Main results

* `CassonGordon.classesIn_core_eq_top`.
* `CassonGordon.signatureOn_classesIn_eq_of_opens`.
* `CassonGordon.card_mul_signatureOn_fixedPart_sub_eq_of_pair`.
-/

open Set Function Topology Metric Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology Pointwise LinearMap.BilinForm
  FurtherProofs.RationalSurgery.LinearMap.BilinForm
open MonoidAlgebra FurtherProofs.RationalSurgery.MonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open _root_.CassonGordon
open FurtherProofs.RationalSurgery

/-- **Every class of degree two is supported away from the marked points.** -/
theorem classesIn_core_eq_top {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [MulAction Γ P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [Finite ι]
    (C : CornerData Γ P ι) : classesIn C.core 2 = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq z
  let s : ι → Set P := fun q => (C.chart q).symm '' ball 0 C.radius
  have ht : ∀ q, ball 0 C.radius ⊆ (C.chart q).target := fun q =>
    ball_subset_closedBall.trans (C.closedBall_subset q)
  have hso : ∀ q, IsOpen (s q) := fun q =>
    (C.chart q).isOpen_image_symm_of_subset_target isOpen_ball (ht q)
  have hsd : Pairwise (onFun Disjoint s) := fun q q' hne => (C.disjoint hne).mono
    (by rintro _ ⟨w, hw, rfl⟩; exact (C.chart q).map_target (ht q hw))
    (by rintro _ ⟨w, hw, rfl⟩; exact (C.chart q').map_target (ht q' hw))
  have h0 := mem_singularCocycles_iff.1 hφ
  obtain ⟨c, hc⟩ := exists_primitive_iUnion (s := s) hso hsd
    (by rw [h0]; exact isVanishingOn_zero _ _) fun q => by
    have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 4)) C.radius) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self C.radius_pos⟩
    have : ContractibleSpace (s q) :=
      ((C.chart q).symm.homeomorphOfImageSubsetSource (ht q)
        (t := s q) rfl).symm.contractibleSpace
    obtain ⟨x₀, hx₀⟩ := id_nullhomotopic (s q)
    let i : C(PUnit, s q) := ContinuousMap.const _ x₀
    have hz : singularCochainMap ℚ ℚ 2 ((subsetInclusion (s q)).comp i) φ ∈
        singularCocyclesB ℚ PUnit ℚ 2 := by
      rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, h0, map_zero]
    obtain ⟨a, ha⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      ((subsingleton_singularCohomology_of_subsingleton (R := ℚ) (X := PUnit) (A := ℚ)
        two_ne_zero).elim (Submodule.Quotient.mk ⟨_, hz⟩) 0))
    exact exists_primitive_of_homotopy i (ContinuousMap.const _ PUnit.unit) hx₀.symm
      (by rw [h0]; exact isVanishingOn_zero _ _) ha.symm
  have hsupp : φ - singularCoboundary ℚ P ℚ 1 c ∈ compactSupportCocycles C.core 2 := by
    refine ⟨⟨(⋃ q, s q)ᶜ, (isOpen_iUnion hso).isClosed_compl.isCompact, fun p hp hpc => ?_,
      by rwa [compl_compl]⟩, ?_⟩
    · obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.1 hpc
      exact hp (mem_iUnion.2 ⟨q, w,
        closedBall_subset_ball (radiusAt_mem_Ioo C.radius_pos 0).2 hw, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, singularCoboundary_sq_apply, h0, sub_zero]
  convert mk_mem_classesIn hsupp using 1
  refine (Submodule.Quotient.eq _).2 ?_
  change φ - (φ - singularCoboundary ℚ P ℚ 1 c) ∈ singularCoboundariesB ℚ P ℚ 2
  rw [sub_sub_cancel]
  exact mem_singularCoboundaries_succ_iff.2 ⟨c, rfl⟩

/-- The range of a map carried into itself by a group is invariant. -/
theorem smul_range_of_forall {H α β : Type} [Group H] [MulAction H α] {f : β → α} (g : H)
    (hf : ∀ (g : H) (x : β), ∃ y, f y = g • f x) : g • range f = range f := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hf g x
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hf g⁻¹ x
    exact ⟨f y, ⟨y, rfl⟩, by rw [hy]; exact smul_inv_smul g _⟩

variable {G : Type} [CommGroup G] [Fintype G]
  {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [IsManifold (𝓡 4) 1 P]
  [MulAction G P] [ContinuousConstSMul G P]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X]
  [MulAction G X] [ContinuousConstSMul G X]

omit [Fintype G] [T2Space P] [CompactSpace P] [MulAction G P] [ContinuousConstSMul G P] in
/-- The chains of a reversed orientation. -/
theorem isLocalCycleAt_neg (o : Manifold.Orientation (𝓡 4) P) :
    (fun (z : singularChain P 4) x => IsLocalCycleAt (-o) z x) =
      fun z x => IsLocalCycleAt o (-z) x := by
  funext z x
  refine propext ⟨fun h => h.neg_of_toFun_eq_neg (o' := o) ?_, fun h => ?_⟩
  · rw [Orientation.neg_toFun]
    exact (_root_.Orientation.neg_neg_eq _).symm
  · rw [← neg_neg z]
    exact h.neg_of_toFun_eq_neg (o' := -o) (Orientation.neg_toFun o x)

/-- **The signatures of an invariant open part** of a manifold embedded in another, equivariantly
and keeping the orientation. -/
theorem signatureOn_classesIn_eq_of_opens {oP : Manifold.Orientation (𝓡 4) P}
    {oX : Manifold.Orientation (𝓡 4) X}
    (hP : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt oP z x)
    (hX : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt oX z x)
    (U : TopologicalSpace.Opens P) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) {f : U → X}
    (hf : IsOpenEmbedding f) (hfd : ContMDiff (𝓡 4) (𝓡 4) 1 f)
    (hfo : (oP.restrictOpens U).Preserves oX f)
    (hfs : ∀ (g : G) (x : U), f ⟨g • (x : P), hU g _ x.2⟩ = g • f x) (w : MonoidAlgebra ℚ G) :
    ((Oriented.selfPairing hX (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
        (classesIn (range f) 2) =
      ((Oriented.selfPairing hP (k := 2) rfl).weighted (cohomologyRep G P 2) w).signatureOn
        (classesIn (U : Set P) 2) := by
  let ι : C(U, X) := ⟨f, hf.continuous⟩
  let ι' : C(U, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let oY := oP.restrictOpens U
  have hOY : IsOrientation fun (z : singularChain U 4) y => IsLocalCycleAt oY z y :=
    Manifold.isOrientation_isLocalCycleAt oY (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hor' : MapsOrientation ι' (fun (z : singularChain U 4) y => IsLocalCycleAt oY z y)
      fun (z : singularChain P 4) x => IsLocalCycleAt oP z x := fun z q hz =>
    hz.push (by simp) ι' (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := q))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (oP.restrictOpens_preserves U q) fun _ h => Subtype.ext h
  have hor : MapsOrientation ι (fun (z : singularChain U 4) y => IsLocalCycleAt oY z y)
      fun (z : singularChain X 4) x => IsLocalCycleAt oX z x := fun z q hz =>
    hz.push (by simp) ι (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := q))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      (hfd.mdifferentiableAt one_ne_zero) (hfo q) fun _ h => hf.injective h
  have hinv : ∀ g : G, g • range ι = range ι := fun g => by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    refine ⟨fun ⟨y, hy⟩ => ⟨⟨g • (y : P), hU g _ y.2⟩, ?_⟩,
      fun ⟨y, hy⟩ => ⟨⟨g⁻¹ • (y : P), hU g⁻¹ _ y.2⟩, ?_⟩⟩
    · show f _ = x
      rw [hfs, show f y = g⁻¹ • x from hy, smul_inv_smul]
    · show f _ = g⁻¹ • x
      rw [hfs, show f y = x from hy]
  have hr' : range ι' = (U : Set P) := Subtype.range_coe
  have hinv' : ∀ g : G, g • range ι' = range ι' := fun g => by
    rw [hr']
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa using hU g _ h, fun h => hU g⁻¹ _ h⟩
  have e := Oriented.signatureOn_classesIn_eq_of_isOpenEmbedding (by norm_num) (k := 2) rfl
    even_two hOY hX hP (ι := ι) hf hor (ι' := ι') U.isOpen.isOpenEmbedding_subtypeVal hor'
    hinv hinv' (fun g x _ x' _ h => ?_) w
  · rwa [hr'] at e
  let σ : C(U, U) := ⟨fun q => ⟨g⁻¹ • (q : P), hU g⁻¹ _ q.2⟩,
    ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  have hs : ((Homeomorph.smul g⁻¹ : X ≃ₜ X) : C(X, X)).comp ι = ι.comp σ :=
    ContinuousMap.ext fun q => (hfs g⁻¹ q).symm
  have hs' : ((Homeomorph.smul g⁻¹ : P ≃ₜ P) : C(P, P)).comp ι' = ι'.comp σ := rfl
  show singularCohomologyB.map ℚ ℚ 2 ι (singularCohomologyB.map ℚ ℚ 2 _ x) =
    singularCohomologyB.map ℚ ℚ 2 ι' (singularCohomologyB.map ℚ ℚ 2 _ x')
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f := singularCohomologyB.map ℚ ℚ 2 ι'),
    ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp, hs, hs',
    singularCohomologyB.map_comp, singularCohomologyB.map_comp]
  exact congrArg (singularCohomologyB.map ℚ ℚ 2 σ) h

omit [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X] [MulAction G X]
  [ContinuousConstSMul G X] in
omit [Fintype G] [T2Space P] [CompactSpace P] in
/-- A smooth map keeping the orientation keeps the local classes. -/
theorem mapsOrientation_smul_of_preserves {oP : Manifold.Orientation (𝓡 4) P} (g : G)
    (hd : ContMDiff (𝓡 4) (𝓡 4) 1 (g • · : P → P)) (ho : oP.Preserves oP (g • · : P → P)) :
    MapsOrientation ((Homeomorph.smul g : P ≃ₜ P) : C(P, P))
      (fun (z : singularChain P 4) x => IsLocalCycleAt oP z x)
      fun z x => IsLocalCycleAt oP z x := fun z q hz =>
  hz.push (by simp) _ (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := q))
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4)) (hd.mdifferentiableAt one_ne_zero) (ho q)
    fun _ h => (Homeomorph.smul g).injective h

variable {P₂ : Type} [TopologicalSpace P₂] [T2Space P₂] [CompactSpace P₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P₂] [IsManifold (𝓡 4) ∞ P₂] [IsManifold (𝓡 4) 1 P₂]
  [MulAction G P₂] [ContinuousConstSMul G P₂] [IsManifold (𝓡 4) ∞ P]

omit [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X] [MulAction G X]
  [ContinuousConstSMul G X] in
/-- **Paired fixed points.**  The defects on the invariant classes agree. -/
theorem card_mul_signatureOn_fixedPart_sub_eq_of_pair {χ : G →* Circle} (hχ : Injective χ)
    [Fintype (⊤ : Subgroup G)]
    {Γ₁ Γ₂ ι : Type} [CommGroup Γ₁] [CommGroup Γ₂] [MulAction Γ₁ P] [MulAction Γ₂ P₂]
    [Finite ι] [Nonempty ι] {C₁ : CornerData Γ₁ P ι} {C₂ : CornerData Γ₂ P₂ ι}
    (hr : C₂.radius = C₁.radius)
    {R : ι → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    (h₁ : C₁.IsCornerAction R) (h₂ : C₂.IsCornerAction R)
    (hsm₁ : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : P → P))
    (hsm₂ : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : P₂ → P₂))
    {o₁ : Manifold.Orientation (𝓡 4) P} {o₂ : Manifold.Orientation (𝓡 4) P₂}
    (ho₁ : ∀ g : G, o₁.Preserves o₁ (g • · : P → P))
    (ho₂ : ∀ g : G, o₂.Preserves o₂ (g • · : P₂ → P₂))
    (hor : ∀ q, ∃ oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      o₁.PreservesAt (Orientation.ofModel (𝓡 4) oE) (C₁.chart q) (C₁.centre q) ∧
      o₂.PreservesAt (Orientation.ofModel (𝓡 4) oE) (C₂.chart q) (C₂.centre q))
    (hO₁ : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt o₁ z x)
    (hO₂ : IsOrientation fun (z : singularChain P₂ 4) x => IsLocalCycleAt o₂ z x) :
    (Fintype.card G : ℤ) * (Oriented.selfPairing hO₁ (k := 2) rfl).signatureOn
          (fixedPart ⊤ (cohomologyRep G P 2)) -
        (Oriented.selfPairing hO₁ (k := 2) rfl).signatureOn ⊤ =
      (Fintype.card G : ℤ) * (Oriented.selfPairing hO₂ (k := 2) rfl).signatureOn
          (fixedPart ⊤ (cohomologyRep G P₂ 2)) -
        (Oriented.selfPairing hO₂ (k := 2) rfl).signatureOn ⊤ := by
  classical
  let _ : MulAction G C₁.Punctured := h₁.action
  let _ : MulAction G C₂.Punctured := h₂.action
  have _ : ContinuousConstSMul G C₁.Punctured :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have _ : ContinuousConstSMul G C₂.Punctured :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  set D := pairGluing C₁ C₂
  have hD : D.IsSmooth (𝓡 4) ∞ := isSmooth_pairGluing hr
  have hD1 : D.IsSmooth (𝓡 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have heq : IsEquivariantGluing G D := isEquivariantGluing_pairGluing hr h₁ h₂
  have hE₁ := C₁.isCylinderEnd_sphereEnd
  have hE₂ := C₂.isCylinderEnd_sphereEnd
  have _ : T2Space D.Space :=
    t2Space_glueEnds hE₁.isOpenEmbedding hE₂.isOpenEmbedding (hE₁.isClosed_tail 0)
      (hE₂.isClosed_tail 0)
  have _ : CompactSpace D.Space := compactSpace_glueEnds hE₁ hE₂
  have _ : IsManifold (𝓡 4) ∞ D.Space := OpenGluing.isManifold hD
  have _ : IsManifold (𝓡 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  let _ : MulAction G D.Space := gluedAction heq
  have _ : ContinuousConstSMul G D.Space := ⟨fun g => continuous_gluedSMul heq g⟩
  have hY₁ : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : C₁.Punctured → C₁.Punctured) := fun g =>
    (ContMDiff.subtypeVal_comp_iff _ _).1 ((hsm₁ g).comp contMDiff_subtype_val)
  have hY₂ : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : C₂.Punctured → C₂.Punctured) := fun g =>
    (ContMDiff.subtypeVal_comp_iff _ _).1 ((hsm₂ g).comp contMDiff_subtype_val)
  have hagree : ∀ (g : G), ∀ x ∈ D.U, D.inl (g • x) = D.inr (g • D.σ x) := fun g x hx =>
    D.inl_eq_inr_iff.2 ⟨heq.smul_mem g x hx, heq.σ_smul g x hx⟩
  have hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : D.Space → D.Space) := fun g =>
    OpenGluing.contMDiff_desc hD (f := fun x => D.inl (g • x)) (g := fun y => D.inr (g • y))
      (hagree g) ((OpenGluing.contMDiff_inl hD).comp (hY₁ g))
      ((OpenGluing.contMDiff_inr hD).comp (hY₂ g))
  have hfree : ∀ (g : G) (x : D.Space), g • x = x → g = 1 := fun g x hx => by
    by_contra hg
    exact gluedSMul_ne heq (fun a ha => hg (h₁.free g a a.2 (congrArg Subtype.val ha)))
      (fun b hb => hg (h₂.free g b b.2 (congrArg Subtype.val hb))) x hx
  -- the orientation
  obtain ⟨oX, hl, hr'⟩ := OpenGluing.exists_orientation hD1 (o₁.restrictOpens C₁.puncture)
    ((-o₂).restrictOpens C₂.puncture) (preservesAt_σ_pairGluing hr hor)
  have hkeep : ∀ g : G, oX.Preserves oX (g • · : D.Space → D.Space) := by
    intro g
    have hk : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
        [IsManifold (𝓡 4) 1 M] {U : TopologicalSpace.Opens M} (o : Manifold.Orientation (𝓡 4) M)
        {f : M → M} (_ : ContMDiff (𝓡 4) (𝓡 4) 1 f) (_ : o.Preserves o f) {f' : U → U}
        (_ : ContMDiff (𝓡 4) (𝓡 4) 1 f') (_ : ∀ x, (f' x : M) = f x),
        (o.restrictOpens U).Preserves (o.restrictOpens U) f' := by
      intro M _ _ _ U o f hf ho f' hf' hff x
      refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U → M))
        (o.restrictOpens_preserves U _) ?_
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (hf'.mdifferentiableAt one_ne_zero)
      rw [show (Subtype.val : U → M) ∘ f' = f ∘ Subtype.val from funext hff]
      exact Orientation.PreservesAt.comp (f := (Subtype.val : U → M)) (ho _)
        (o.restrictOpens_preserves U x) (hf.mdifferentiableAt one_ne_zero)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have hneg : (-o₂).Preserves (-o₂) (g • · : P₂ → P₂) := fun x => (ho₂ g x).neg
    refine OpenGluing.preserves_desc hD1 hl hr' (f := fun x => D.inl (g • x))
      (g := fun y => D.inr (g • y)) (hagree g)
      ((OpenGluing.contMDiff_inl hD1).comp ((hY₁ g).of_le (by simp)))
      ((OpenGluing.contMDiff_inr hD1).comp ((hY₂ g).of_le (by simp))) (fun x => ?_) fun y => ?_
    · exact Orientation.PreservesAt.comp (g := D.inl) (hl _)
        (hk o₁ ((hsm₁ g).of_le (by simp)) (ho₁ g) ((hY₁ g).of_le (by simp)) (fun _ => rfl) x)
        ((OpenGluing.contMDiff_inl hD1).mdifferentiableAt one_ne_zero)
        (((hY₁ g).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableAt one_ne_zero)
    · exact Orientation.PreservesAt.comp (g := D.inr) (hr' _)
        (hk (-o₂) ((hsm₂ g).of_le (by simp)) hneg ((hY₂ g).of_le (by simp)) (fun _ => rfl) y)
        ((OpenGluing.contMDiff_inr hD1).mdifferentiableAt one_ne_zero)
        (((hY₂ g).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mdifferentiableAt one_ne_zero)
  have hOX : IsOrientation fun (z : singularChain D.Space 4) x => IsLocalCycleAt oX z x :=
    Manifold.isOrientation_isLocalCycleAt oX (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hgX := fun g : G => mapsOrientation_smul_of_preserves g ((hsm g).of_le (by simp)) (hkeep g)
  -- the free action sees one signature
  have := Oriented.finiteDimensional_middle hOX (k := 2) (by norm_num) rfl
  have hX0 := card_mul_signatureOn_fixed (⊤ : Subgroup G)
    (Oriented.selfPairing_isSymm hOX (k := 2) rfl even_two)
    (Oriented.selfPairing_cohomologyRep hOX hgX rfl) (fun w hu hw =>
      Oriented.card_mul_signatureOn_weighted_of_smooth_free hχ hOX hgX hfree hsm hu hw)
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at hX0
  -- the reversed second manifold
  have hO₂' : IsOrientation fun (z : singularChain P₂ 4) x => IsLocalCycleAt o₂ (-z) x :=
    hO₂.reverse (by norm_num)
  have hO₂'' : IsOrientation fun (z : singularChain P₂ 4) x => IsLocalCycleAt (-o₂) z x :=
    (isLocalCycleAt_neg o₂).symm ▸ hO₂'
  have hneg : Oriented.selfPairing hO₂'' (k := 2) rfl = -Oriented.selfPairing hO₂ (k := 2) rfl := by
    have e : ∀ {O O' : singularChain P₂ 4 → P₂ → Prop} (hO : IsOrientation O)
        (hO' : IsOrientation O'), O = O' →
        Oriented.selfPairing hO (k := 2) rfl = Oriented.selfPairing hO' (k := 2) rfl := by
      rintro O _ hO hO' rfl
      rfl
    exact (e hO₂'' hO₂' (isLocalCycleAt_neg o₂)).trans (Oriented.selfPairing_reverse hO₂ hO₂' rfl)
  have hg₁ := fun g : G => mapsOrientation_smul_of_preserves g ((hsm₁ g).of_le (by simp)) (ho₁ g)
  have hg₂ := fun g : G => mapsOrientation_smul_of_preserves g ((hsm₂ g).of_le (by simp)) (ho₂ g)
  -- the cut
  have hcore₁ : firstCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd =
      D.inl '' (Subtype.val ⁻¹' C₁.core) := by
    rw [firstCore, C₁.compl_sphereEnd_eq_core]
    rfl
  have hcore₂ : secondCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd univ =
      D.inr '' (Subtype.val ⁻¹' C₂.core) := by
    rw [secondCore, ← compl_eq_univ_sdiff, C₂.compl_sphereEnd_eq_core]
    rfl
  let U₁ : TopologicalSpace.Opens P := ⟨C₁.core, C₁.isOpen_core⟩
  let U₂ : TopologicalSpace.Opens P₂ := ⟨C₂.core, C₂.isOpen_core⟩
  let i₁ : U₁ → C₁.Punctured := fun x => ⟨x.1, C₁.not_mem_range_centre x.2⟩
  let i₂ : U₂ → C₂.Punctured := fun x => ⟨x.1, C₂.not_mem_range_centre x.2⟩
  have hi₁ : IsOpenEmbedding i₁ := IsOpenEmbedding.of_comp i₁
    C₁.puncture.isOpen.isOpenEmbedding_subtypeVal U₁.isOpen.isOpenEmbedding_subtypeVal
  have hi₂ : IsOpenEmbedding i₂ := IsOpenEmbedding.of_comp i₂
    C₂.puncture.isOpen.isOpenEmbedding_subtypeVal U₂.isOpen.isOpenEmbedding_subtypeVal
  have hid₁ : ContMDiff (𝓡 4) (𝓡 4) 1 i₁ :=
    ((ContMDiff.subtypeVal_comp_iff C₁.puncture i₁).1 contMDiff_subtype_val).of_le (by simp)
  have hid₂ : ContMDiff (𝓡 4) (𝓡 4) 1 i₂ :=
    ((ContMDiff.subtypeVal_comp_iff C₂.puncture i₂).1 contMDiff_subtype_val).of_le (by simp)
  have hr₁ : range (D.inl ∘ i₁) =
      firstCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd := by
    rw [hcore₁, range_comp]
    exact congrArg _ (Set.ext fun a => ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a.1, h⟩, rfl⟩⟩)
  have hr₂ : range (D.inr ∘ i₂) =
      secondCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd univ := by
    rw [hcore₂, range_comp]
    exact congrArg _ (Set.ext fun a => ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a.1, h⟩, rfl⟩⟩)
  have key : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing hOX (k := 2) rfl).weighted (cohomologyRep G D.Space 2) w).signatureOn ⊤
        = ((Oriented.selfPairing hO₁ (k := 2) rfl).weighted (cohomologyRep G P 2) w).signatureOn ⊤ -
          ((Oriented.selfPairing hO₂ (k := 2) rfl).weighted
            (cohomologyRep G P₂ 2) w).signatureOn ⊤ := by
    intro w hu hw
    have hs₁ : ∀ (g : G) (x : U₁), D.inl (i₁ ⟨g • (x : P), h₁.smul_mem_core g x.2⟩) =
        g • D.inl (i₁ x) := fun g x => (gluedSMul_inl (D := D) g (i₁ x)).symm
    have hs₂ : ∀ (g : G) (x : U₂), D.inr (i₂ ⟨g • (x : P₂), h₂.smul_mem_core g x.2⟩) =
        g • D.inr (i₂ x) := fun g x => (gluedSMul_inr heq g (i₂ x)).symm
    have e₁ := signatureOn_classesIn_eq_of_opens hO₁ hOX U₁ (fun g _ hx => h₁.smul_mem_core g hx)
      (f := D.inl ∘ i₁) (D.isOpenEmbedding_inl.comp hi₁)
      ((OpenGluing.contMDiff_inl hD1).comp hid₁) (fun x =>
        Orientation.PreservesAt.comp (f := i₁) (hl _)
          (Orientation.PreservesAt.of_comp_left (g := (Subtype.val : C₁.Punctured → P))
            (o₁.restrictOpens_preserves _ _) (o₁.restrictOpens_preserves U₁ x)
            ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
            (hid₁.mdifferentiableAt one_ne_zero))
          ((OpenGluing.contMDiff_inl hD1).mdifferentiableAt one_ne_zero)
          (hid₁.mdifferentiableAt one_ne_zero)) hs₁ w
    have e₂ := signatureOn_classesIn_eq_of_opens hO₂'' hOX U₂
      (fun g _ hx => h₂.smul_mem_core g hx)
      (f := D.inr ∘ i₂) (D.isOpenEmbedding_inr.comp hi₂)
      ((OpenGluing.contMDiff_inr hD1).comp hid₂) (fun x =>
        Orientation.PreservesAt.comp (f := i₂) (hr' _)
          (Orientation.PreservesAt.of_comp_left (g := (Subtype.val : C₂.Punctured → P₂))
            ((-o₂).restrictOpens_preserves _ _) ((-o₂).restrictOpens_preserves U₂ x)
            ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
            (hid₂.mdifferentiableAt one_ne_zero))
          ((OpenGluing.contMDiff_inr hD1).mdifferentiableAt one_ne_zero)
          (hid₂.mdifferentiableAt one_ne_zero)) hs₂ w
    rw [hr₁] at e₁
    rw [hr₂] at e₂
    rw [show (U₁ : Set P) = C₁.core from rfl, classesIn_core_eq_top] at e₁
    rw [show (U₂ : Set P₂) = C₂.core from rfl, classesIn_core_eq_top, hneg] at e₂
    have hn : ((-Oriented.selfPairing hO₂ (k := 2) rfl).weighted (cohomologyRep G P₂ 2) w) =
        -((Oriented.selfPairing hO₂ (k := 2) rfl).weighted (cohomologyRep G P₂ 2) w) := rfl
    rw [hn, LinearMap.BilinForm.signatureOn_neg] at e₂
    have hcov := firstCore_union_secondCore_union_seam
      (ha := C₁.isOpenEmbedding_sphereEnd) (hb := C₂.isOpenEmbedding_sphereEnd)
      (S := fun _ : Unit => (univ : Set C₂.Punctured)) (iUnion_const _)
    rw [iUnion_const] at hcov
    rw [Oriented.signatureOn_weighted_of_cut hOX hgX (by norm_num) rfl even_two hu hw
      (U := firstCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd)
      (U' := secondCore C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd univ)
      (N := seam C₁.isOpenEmbedding_sphereEnd C₂.isOpenEmbedding_sphereEnd)
      (hr₁ ▸ (D.isOpenEmbedding_inl.comp hi₁).isOpen_range)
      (hr₂ ▸ (D.isOpenEmbedding_inr.comp hi₂).isOpen_range) isOpen_seam
      hcov
      (disjoint_firstCore_secondCore _) (fun g => ?_) (fun g => ?_)
      (fun b hb hbU _ => coboundariesOn_seam hb hbU), e₁, e₂, sub_eq_add_neg]
    · rw [← hr₁]
      exact smul_range_of_forall g fun h x => ⟨_, hs₁ h x⟩
    · rw [← hr₂]
      exact smul_range_of_forall g fun h x => ⟨_, hs₂ h x⟩
  have hk1 := key 1 isUnit_one (by simp [MonoidAlgebra.one_def])
  simp only [weighted_one] at hk1
  have hk2 := key _ (isUnit_subgroupReflection (⊤ : Subgroup G))
    (mapDomain_inv_subgroupReflection (⊤ : Subgroup G))
  have := Oriented.finiteDimensional_middle hO₁ (k := 2) (by norm_num) rfl
  have := Oriented.finiteDimensional_middle hO₂ (k := 2) (by norm_num) rfl
  rw [signatureOn_weighted_reflection _ (Oriented.selfPairing_isSymm hOX rfl even_two)
      (Oriented.selfPairing_cohomologyRep hOX hgX rfl),
    signatureOn_weighted_reflection _ (Oriented.selfPairing_isSymm hO₁ rfl even_two)
      (Oriented.selfPairing_cohomologyRep hO₁ hg₁ rfl),
    signatureOn_weighted_reflection _ (Oriented.selfPairing_isSymm hO₂ rfl even_two)
      (Oriented.selfPairing_cohomologyRep hO₂ hg₂ rfl)] at hk2
  have hfix : (Oriented.selfPairing hOX (k := 2) rfl).signatureOn
        (fixedPart ⊤ (cohomologyRep G D.Space 2)) =
      (Oriented.selfPairing hO₁ (k := 2) rfl).signatureOn (fixedPart ⊤ (cohomologyRep G P 2)) -
        (Oriented.selfPairing hO₂ (k := 2) rfl).signatureOn
          (fixedPart ⊤ (cohomologyRep G P₂ 2)) := by linarith
  rw [hfix, hk1] at hX0
  linear_combination hX0

end FurtherProofs.RationalSurgery.CassonGordon
