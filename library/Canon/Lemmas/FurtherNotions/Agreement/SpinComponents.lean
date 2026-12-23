/-
Spin structures on manifolds with several components.
-/
import Canon.Lemmas.FurtherNotions.Agreement.SpinStructure
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenSpin

/-!
# Spin structures on manifolds with several components

The spin structures of an oriented manifold `M` in cohomological form are homomorphisms from the
fundamental group of its bundle of positive frames, so they are defined for connected `M`.  The spin
structures of Davis and Kirk, principal `Spin(n)`-bundles with an isomorphism of the associated
vector bundle with the tangent bundle, restrict to open subsets and can be glued from the parts of a
disjoint open cover.  So for every `M` they are families of a spin structure in cohomological form
on each connected component.

## Main definitions

* `FurtherNotions.SpinReduction.Reduction.restrict ξ U`: the part over an open subset `U` of an
  equivariant map `ξ` from a principal `Spin(n)`-bundle to the frames.
* `FurtherNotions.SpinReduction.Reduction.glue`: such a map over the manifold, from its parts.

## Main results

* `FurtherNotions.SpinReduction.Reduction.bijective_restrict`: these maps are families of such maps over
  the parts.
* `FurtherNotions.VectorBundleSpinStructure.exists_equiv_pi_spinStructureB`: the spin structures on the
  tangent bundle of a manifold with any number of components.
-/

open scoped Manifold ContDiff
open Module MulOpposite Manifold Topology Set InnerProductSpace

noncomputable section

universe u v w

namespace FurtherNotions.SpinReduction

open OrientedFrameBundle SpinSurface

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {U : TopologicalSpace.Opens M}

/-- The frames of an open subset have the topology of a subset of the frames of the manifold. -/
theorem isEmbedding_openFrames : IsEmbedding (openFrames o U) := by
  cases isEmpty_or_nonempty (OrientedFrameBundle (o.restrictOpens U)) with
  | inl h => exact ⟨⟨Subsingleton.elim _ _⟩, Function.injective_of_subsingleton _⟩
  | inr h =>
    obtain ⟨q⟩ := h
    obtain ⟨b, -⟩ := q.2
    have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    exact isEmbedding_push _ _ .subtypeVal

variable (o U) in
/-- The frames of an open subset are the frames of the manifold that lie over it. -/
def frameHomeomorph : OrientedFrameBundle (o.restrictOpens U) ≃ₜ
    {q : OrientedFrameBundle o // proj q ∈ U} :=
  (isEmbedding_openFrames.codRestrict {q | proj q ∈ U}
    fun q => q.1.1.2).toHomeomorphOfSurjective fun q => by
      obtain ⟨q', h⟩ := mem_range_push (o.restrictOpens_preserves U) contMDiff_subtype_val q.1
        ⟨⟨_, q.2⟩, rfl⟩
      exact ⟨q', Subtype.ext h⟩

/-- A frame of the manifold over an open subset is a frame of the open subset. -/
theorem openFrames_symm (q : OrientedFrameBundle o) (h : proj q ∈ U) :
    openFrames o U ((frameHomeomorph o U).symm ⟨q, h⟩) = q :=
  congrArg Subtype.val ((frameHomeomorph o U).apply_symm_apply ⟨q, h⟩)

/-- The vectors of a frame of an open subset, as a frame of the manifold. -/
theorem vec_openFrames (q : OrientedFrameBundle (o.restrictOpens U)) (i : Fin (finrank ℝ E)) :
    (vec (openFrames o U q) i : E) = vec q i := by
  refine (vec_pushMap q i).trans ?_
  rw [mfderiv_opens_subtype_val]
  rfl

/-- Turning a frame by a matrix is the same in the open subset and in the manifold. -/
theorem openFrames_frameOfMatrix (q : OrientedFrameBundle (o.restrictOpens U))
    (A : Matrix.DetPos (Fin (finrank ℝ E))) :
    openFrames o U (frameOfMatrix q A) = frameOfMatrix (openFrames o U q) A :=
  eq_of_forall_vec_eq _ _ rfl fun i => by
    refine (vec_openFrames _ i).trans ((vec_frameOfMatrix q A i).trans
      ((Finset.sum_congr rfl fun j _ => ?_).trans (vec_frameOfMatrix (openFrames o U q) A i).symm))
    exact congrArg (fun v : E => A.1 j i • v) (vec_openFrames q j).symm

end Frames

section Principal

variable {P M S : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace S] [Group S]
  [MulAction Sᵐᵒᵖ P] {q : P → M}

/-- A principal `S`-bundle has near each point of the base a section whose translates form an open
embedding onto the part over that neighbourhood. -/
theorem exists_isOpenEmbedding_of_isRightPrincipalBundle (h : IsRightPrincipalBundle S q) (b : M) :
    ∃ (U : Set M) (s : U → P), IsOpen U ∧ b ∈ U ∧ (∀ (y : U) (g : S), q (op g • s y) = y) ∧
      (∀ p, q p ∈ U → ∃ z : U × S, op z.2 • s z.1 = p) ∧
      IsOpenEmbedding fun z : U × S => op z.2 • s z.1 := by
  obtain ⟨e, hb, he⟩ := h b
  have ht : ∀ (y : e.baseSet) (g : S), ((y : M), g) ∈ e.target := fun y g => by
    rw [e.target_eq]
    exact ⟨y.2, mem_univ _⟩
  have hsymm : ∀ (y : e.baseSet) (g : S), op g • e.toOpenPartialHomeomorph.symm ((y : M), (1 : S)) =
      e.toOpenPartialHomeomorph.symm ((y : M), g) := fun y g => by
    have h1 := he _ (e.map_target (ht y 1)) g
    have h2 : e (e.toOpenPartialHomeomorph.symm ((y : M), (1 : S))) = ((y : M), 1) :=
      e.right_inv (ht y 1)
    refine e.injOn h1.1 (e.map_target (ht y g)) ((h1.2.trans ?_).trans (e.right_inv (ht y g)).symm)
    rw [h2, one_mul]
  refine ⟨e.baseSet, fun y => e.toOpenPartialHomeomorph.symm (y, 1), e.open_baseSet, hb,
    fun y g => ?_, fun p hp => ⟨(⟨q p, hp⟩, (e p).2), ?_⟩, ?_⟩
  · rw [hsymm]
    exact e.proj_symm_apply (ht y g)
  · rw [hsymm, e.mk_proj_snd (e.mem_source.2 hp)]
    exact e.left_inv (e.mem_source.2 hp)
  · simp only [hsymm]
    refine e.toOpenPartialHomeomorph.symm.isOpenEmbedding_restrict.comp
      (f := fun z : e.baseSet × S => ⟨((z.1 : M), z.2), ht z.1 z.2⟩)
      ⟨(e.open_baseSet.isOpenEmbedding_subtypeVal.prodMap .id).isEmbedding.codRestrict _ _, ?_⟩
    convert isOpen_univ
    refine eq_univ_of_forall fun z => ⟨(⟨z.1.1, (e.mem_target.1 z.2)⟩, z.1.2), rfl⟩

end Principal

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

namespace Reduction

/-- The projection of a reduction is invariant under the spin group. -/
theorem proj_toFrame_smul (ξ : Reduction.{u} o)
    (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace) :
    proj (ξ.toFrame (op g • p)) = proj (ξ.toFrame p) :=
  (congrArg _ (ξ.toFrame_smul g p)).trans (proj_frameOfMatrix _ _)

/-- The action of the spin group on the part of a reduction over an open subset. -/
instance (ξ : Reduction.{u} o) (U : TopologicalSpace.Opens M) :
    MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ
      {p : ξ.TotalSpace // proj (ξ.toFrame p) ∈ U} where
  smul g p := ⟨op g.unop • p.1, (ξ.proj_toFrame_smul _ _).symm ▸ p.2⟩
  one_smul p := Subtype.ext (one_smul _ p.1)
  mul_smul g h p := Subtype.ext (mul_smul g h p.1)

/-- The restriction of a reduction to an open subset. -/
def restrict (ξ : Reduction.{u} o) (U : TopologicalSpace.Opens M) :
    Reduction.{u} (o.restrictOpens U) where
  TotalSpace := {p : ξ.TotalSpace // proj (ξ.toFrame p) ∈ U}
  toFrame := ⟨fun p => (frameHomeomorph o U).symm ⟨ξ.toFrame p.1, p.2⟩,
    (frameHomeomorph o U).symm.continuous.comp
      (((map_continuous ξ.toFrame).comp continuous_subtype_val).subtype_mk _)⟩
  isRightPrincipalBundle := by
    have hq (p : {p : ξ.TotalSpace // proj (ξ.toFrame p) ∈ U}) :
        (proj ((frameHomeomorph o U).symm ⟨ξ.toFrame p.1, p.2⟩) : U).1 = proj (ξ.toFrame p.1) :=
      congrArg proj (openFrames_symm (ξ.toFrame p.1) p.2)
    refine isRightPrincipalBundle_of_isOpenEmbedding fun b => ?_
    obtain ⟨W, s, hW, hb, hs, hsurj, hopen⟩ :=
      exists_isOpenEmbedding_of_isRightPrincipalBundle ξ.isRightPrincipalBundle (b : M)
    have hs1 (y : W) : proj (ξ.toFrame (s y)) = y := by
      simpa using hs y 1
    let i (y : (Subtype.val ⁻¹' W : Set U)) : W := ⟨y.1.1, y.2⟩
    refine ⟨Subtype.val ⁻¹' W, fun y => ⟨s (i y), (hs1 (i y)).symm ▸ y.1.2⟩,
      hW.preimage continuous_subtype_val, hb, fun y g => Subtype.ext ((hq _).trans (hs (i y) g)),
      fun p hp => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hsurj p.1 ((hq p) ▸ hp)
      have hz' : (z.1 : M) ∈ U := by
        rw [← hs z.1 z.2, hz]
        exact p.2
      exact ⟨(⟨⟨z.1.1, hz'⟩, z.1.2⟩, z.2), Subtype.ext hz⟩
    · have hval : IsOpenEmbedding (Subtype.val :
          {p : ξ.TotalSpace // proj (ξ.toFrame p) ∈ U} → ξ.TotalSpace) :=
        (U.isOpen.preimage
          ((map_continuous _).comp (map_continuous ξ.toFrame))).isOpenEmbedding_subtypeVal
      have hi : IsOpenEmbedding i := (IsOpenEmbedding.of_comp_iff i hW.isOpenEmbedding_subtypeVal).1
        (U.isOpen.isOpenEmbedding_subtypeVal.comp
          (hW.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal)
      exact (IsOpenEmbedding.of_comp_iff _ hval).1 (hopen.comp (hi.prodMap .id))
  toFrame_smul g p := by
    refine isEmbedding_openFrames.injective ?_
    rw [openFrames_frameOfMatrix]
    change openFrames o U ((frameHomeomorph o U).symm ⟨ξ.toFrame (op g • p.1), _⟩) =
      frameOfMatrix (openFrames o U ((frameHomeomorph o U).symm ⟨ξ.toFrame p.1, p.2⟩)) _
    rw [openFrames_symm, openFrames_symm]
    exact ξ.toFrame_smul g p.1

/-- An equivariant homeomorphism that carries one map to the frames to the other is an
equivalence. -/
theorem Equivalent.of_homeomorph {ξ ξ' : Reduction.{u} o} (ψ : ξ.TotalSpace ≃ₜ ξ'.TotalSpace)
    (hψ : ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ.TotalSpace),
      ψ (op g • p) = op g • ψ p) (h : ∀ p, ξ'.toFrame (ψ p) = ξ.toFrame p) : ξ.Equivalent ξ' :=
  ⟨ψ, hψ, (ContinuousMap.Homotopy.refl ξ.toFrame).cast
    (ContinuousMap.ext fun p => (h p).symm) rfl, fun _ _ => rfl,
    fun _ g p => ξ.toFrame_smul g p⟩

/-- The frames of a restriction. -/
theorem openFrames_restrict (ξ : Reduction.{u} o) (U : TopologicalSpace.Opens M)
    (p : (ξ.restrict U).TotalSpace) :
    openFrames o U ((ξ.restrict U).toFrame p) = ξ.toFrame p.1 := openFrames_symm _ p.2

/-- Equivalent reductions have equivalent restrictions. -/
theorem Equivalent.restrict {ξ ξ' : Reduction.{u} o} (h : ξ.Equivalent ξ')
    (U : TopologicalSpace.Opens M) : (ξ.restrict U).Equivalent (ξ'.restrict U) := by
  obtain ⟨ψ, hψ, F, hF, hFS⟩ := h
  have hp (p) : proj (ξ'.toFrame (ψ p)) = proj (ξ.toFrame p) :=
    (congrArg _ (F.apply_zero p)).symm.trans (hF 0 p)
  have hU (a : unitInterval × (ξ.restrict U).TotalSpace) :
      proj (F (a.1, a.2.1)) ∈ U := (hF a.1 a.2.1).symm ▸ a.2.2
  let G (a : unitInterval × (ξ.restrict U).TotalSpace) : OrientedFrameBundle (o.restrictOpens U) :=
    (frameHomeomorph o U).symm ⟨F (a.1, a.2.1), hU a⟩
  have hG (a) : openFrames o U (G a) = F (a.1, a.2.1) := openFrames_symm _ (hU a)
  have hGc : Continuous G := (frameHomeomorph o U).symm.continuous.comp
    (Continuous.subtype_mk (p := fun q => proj q ∈ U) (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) hU)
  have hinj := (isEmbedding_openFrames (o := o) (U := U)).injective
  let ψ' : (ξ.restrict U).TotalSpace ≃ₜ (ξ'.restrict U).TotalSpace := ψ.subtype fun p => by rw [hp]
  refine ⟨ψ', fun g p => Subtype.ext (hψ g p.1), ⟨⟨G, hGc⟩, fun p => hinj ?_, fun p => hinj ?_⟩,
    fun t p => Subtype.ext ?_, fun t g p => hinj ?_⟩
  · exact (hG _).trans ((F.apply_zero _).trans (ξ'.openFrames_restrict U (ψ' p)).symm)
  · exact (hG _).trans ((F.apply_one _).trans (ξ.openFrames_restrict U p).symm)
  · refine (congrArg proj (hG (t, p))).trans ((hF t p.1).trans ?_)
    exact (congrArg proj (ξ.openFrames_restrict U p)).symm
  · refine (hG (t, op g • p)).trans ((hFS t g p.1).trans ?_)
    rw [openFrames_frameOfMatrix]
    exact congrArg (fun q => frameOfMatrix q _) (hG (t, p)).symm

/-- A loop of frames of an open and closed subset can be deformed to the frames of a loop of the
restriction exactly when, in the manifold, it can be deformed to the frames of a loop of the
reduction. -/
theorem exists_homotopic_restrict_iff (ξ : Reduction.{u} o) {U : TopologicalSpace.Opens M}
    (hU : IsClosed (U : Set M)) (ℓ : C(Circle, OrientedFrameBundle (o.restrictOpens U))) :
    (∃ m : C(Circle, (ξ.restrict U).TotalSpace), ((ξ.restrict U).toFrame.comp m).Homotopic ℓ) ↔
      ∃ m : C(Circle, ξ.TotalSpace), (ξ.toFrame.comp m).Homotopic ((openFrames o U).comp ℓ) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(ContinuousMap.mk Subtype.val continuous_subtype_val).comp m, ?_⟩
    convert (ContinuousMap.Homotopic.refl (openFrames o U)).comp hm using 1
    exact ContinuousMap.ext fun z => (openFrames_restrict ξ U (m z)).symm
  · rintro ⟨m, ⟨F⟩⟩
    have hF (a : unitInterval × Circle) : proj (F a) ∈ U := by
      let f (t : unitInterval) : M := proj (F (t, a.2))
      have hf : Continuous f := (map_continuous _).comp (F.continuous.comp (by fun_prop))
      have h : f ⁻¹' U = univ := (IsClopen.preimage ⟨hU, U.isOpen⟩ hf).eq_univ ⟨1, by
        change proj (F (1, a.2)) ∈ U
        rw [F.apply_one]
        exact (proj (ℓ a.2)).2⟩
      exact eq_univ_iff_forall.1 h a.1
    have hm (z : Circle) : proj (ξ.toFrame (m z)) ∈ U :=
      (F.apply_zero z) ▸ hF (0, z)
    have hinj := (isEmbedding_openFrames (o := o) (U := U)).injective
    refine ⟨⟨fun z => ⟨m z, hm z⟩, (map_continuous m).subtype_mk _⟩,
      ⟨⟨⟨fun a => (frameHomeomorph o U).symm ⟨F a, hF a⟩, ?_⟩, fun z => hinj ?_, fun z => hinj ?_⟩⟩⟩
    · exact (frameHomeomorph o U).symm.continuous.comp (Continuous.subtype_mk
        (p := fun q => proj q ∈ U) F.continuous hF)
    · exact (openFrames_symm _ (hF _)).trans ((F.apply_zero z).trans
        (openFrames_restrict ξ U ⟨m z, hm z⟩).symm)
    · exact (openFrames_symm _ (hF _)).trans (F.apply_one z)

section Glue

variable {ι : Type v} {U : ι → TopologicalSpace.Opens M}

/-- Reductions over disjoint open sets that cover the manifold give a reduction over the
manifold. -/
def glue (hU : ∀ x, ∃ i, x ∈ U i) (hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (ξ : ∀ i, Reduction.{max v w} (o.restrictOpens (U i))) : Reduction.{max v w} o where
  TotalSpace := Σ i, (ξ i).TotalSpace
  toFrame := ⟨fun p => openFrames o (U p.1) ((ξ p.1).toFrame p.2), continuous_sigma fun i =>
    isEmbedding_openFrames.continuous.comp (map_continuous (ξ i).toFrame)⟩
  isRightPrincipalBundle := isRightPrincipalBundle_of_isOpenEmbedding fun b => by
    obtain ⟨i, hi⟩ := hU b
    obtain ⟨W, s, hW, hb, hs, hsurj, hopen⟩ :=
      exists_isOpenEmbedding_of_isRightPrincipalBundle (ξ i).isRightPrincipalBundle ⟨b, hi⟩
    have hW' (y : (Subtype.val '' W : Set M)) : ∃ h : (y : M) ∈ U i, (⟨y, h⟩ : U i) ∈ W := by
      obtain ⟨-, x, hx, rfl⟩ := y
      exact ⟨x.2, hx⟩
    let k (y : (Subtype.val '' W : Set M)) : W := ⟨⟨y, (hW' y).choose⟩, (hW' y).choose_spec⟩
    have hWo : IsOpen (Subtype.val '' W : Set M) := (U i).isOpen.isOpenMap_subtype_val _ hW
    have hk : IsOpenEmbedding k := (IsOpenEmbedding.of_comp_iff k
      ((U i).isOpen.isOpenEmbedding_subtypeVal.comp hW.isOpenEmbedding_subtypeVal)).1
        hWo.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' W, fun y => ⟨i, s (k y)⟩, hWo, ⟨⟨b, hi⟩, hb, rfl⟩,
      fun y g => congrArg Subtype.val (hs (k y) g), ?_,
      IsOpenEmbedding.sigmaMk.comp (hopen.comp (hk.prodMap .id))⟩
    rintro ⟨j, p⟩ ⟨x, hx, hxp⟩
    obtain rfl : j = i := hd j i x.1 (hxp.symm ▸ (proj ((ξ j).toFrame p)).2) x.2
    obtain ⟨z, hz⟩ := hsurj p ((Subtype.ext hxp : x = proj ((ξ j).toFrame p)) ▸ hx)
    exact ⟨(⟨z.1.1, z.1.1, z.1.2, rfl⟩, z.2), congrArg (Sigma.mk j) hz⟩
  toFrame_smul g p := (congrArg (openFrames o (U p.1)) ((ξ p.1).toFrame_smul g p.2)).trans
    (openFrames_frameOfMatrix _ _)

variable (hU : ∀ x, ∃ i, x ∈ U i) (hd : ∀ i j x, x ∈ U i → x ∈ U j → i = j)

/-- The restrictions of a glued reduction. -/
theorem equivalent_restrict_glue (ξ : ∀ i, Reduction.{max v w} (o.restrictOpens (U i))) (i : ι) :
    (ξ i).Equivalent ((glue hU hd ξ).restrict (U i)) := by
  have hi (p : (ξ i).TotalSpace) :
      proj ((glue hU hd ξ).toFrame (⟨i, p⟩ : Σ i, (ξ i).TotalSpace)) ∈ U i :=
    (proj ((ξ i).toFrame p)).2
  let f (p : (ξ i).TotalSpace) : ((glue hU hd ξ).restrict (U i)).TotalSpace := ⟨⟨i, p⟩, hi p⟩
  have hf : IsEmbedding f := (IsOpenEmbedding.sigmaMk (σ := fun i => (ξ i).TotalSpace)
    (i := i)).isEmbedding.codRestrict
      {p | proj ((glue hU hd ξ).toFrame p) ∈ U i} hi
  refine .of_homeomorph (hf.toHomeomorphOfSurjective ?_) (fun g p => rfl) fun p =>
    isEmbedding_openFrames.injective (openFrames_restrict _ _ _)
  rintro ⟨⟨j, p⟩, hp⟩
  obtain rfl : j = i := hd j i _ (proj ((ξ j).toFrame p)).2 hp
  exact ⟨p, rfl⟩

/-- A reduction is glued from its restrictions. -/
theorem equivalent_glue_restrict (ξ : Reduction.{max v w} o) :
    (glue hU hd fun i => ξ.restrict (U i)).Equivalent ξ := by
  let f (p : Σ i, (ξ.restrict (U i)).TotalSpace) : ξ.TotalSpace := p.2.1
  have hf : IsHomeomorph f := by
    refine ⟨continuous_sigma fun i => continuous_subtype_val, isOpenMap_sigma.2 fun i => ?_, ?_, ?_⟩
    · exact ((U i).isOpen.preimage
        ((map_continuous _).comp (map_continuous ξ.toFrame))).isOpenMap_subtype_val
    · rintro ⟨i, p, hp⟩ ⟨j, q, hq⟩ h
      obtain rfl : p = q := h
      obtain rfl : i = j := hd i j _ hp hq
      rfl
    · intro p
      obtain ⟨i, hi⟩ := hU (proj (ξ.toFrame p))
      exact ⟨⟨i, p, hi⟩, rfl⟩
  exact .of_homeomorph hf.homeomorph (fun g p => rfl) fun p =>
    (openFrames_restrict ξ (U p.1) p.2).symm

/-- Equivalent reductions over the parts give equivalent glued reductions. -/
theorem Equivalent.glue {ξ ξ' : ∀ i, Reduction.{max v w} (o.restrictOpens (U i))}
    (h : ∀ i, (ξ i).Equivalent (ξ' i)) : (glue hU hd ξ).Equivalent (glue hU hd ξ') := by
  choose ψ hψ F hF hFS using h
  let Ψ : (Σ i, (ξ i).TotalSpace) ≃ₜ Σ i, (ξ' i).TotalSpace :=
    { Equiv.sigmaCongrRight fun i => (ψ i).toEquiv with
      continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (ψ i).continuous
      continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (ψ i).symm.continuous }
  let G (a : unitInterval × Σ i, (ξ i).TotalSpace) : OrientedFrameBundle o :=
    openFrames o (U a.2.1) (F a.2.1 (a.1, a.2.2))
  have hG : Continuous G := by
    refine ((Homeomorph.prodComm _ _).trans
      Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff'.1 (continuous_sigma fun i => ?_)
    exact isEmbedding_openFrames.continuous.comp
      ((F i).continuous.comp continuous_swap)
  refine ⟨Ψ, fun g p => congrArg (Sigma.mk p.1) (hψ p.1 g p.2), ⟨⟨G, hG⟩, fun p => ?_, fun p => ?_⟩,
    fun t p => ?_, fun t g p => ?_⟩
  · exact congrArg (openFrames o _) ((F p.1).apply_zero p.2)
  · exact congrArg (openFrames o _) ((F p.1).apply_one p.2)
  · exact congrArg Subtype.val (hF p.1 t p.2)
  · exact (congrArg (openFrames o (U p.1)) (hFS p.1 t g p.2)).trans (openFrames_frameOfMatrix _ _)

include hU hd in
/-- Reductions over a manifold are families of reductions over the parts of a disjoint open cover,
up to equivalence. -/
theorem bijective_restrict : Function.Bijective
    fun (c : Quot (Equivalent.{max v w} (o := o))) (i : ι) =>
      Quot.map (fun ξ => ξ.restrict (U i)) (fun _ _ h => h.restrict (U i)) c := by
  have he (i : ι) : Equivalence (Equivalent.{max v w} (o := o.restrictOpens (U i))) :=
    ⟨.refl, .symm, .trans⟩
  refine ⟨?_, fun c => ⟨Quot.mk _ (glue.{v, w} hU hd fun i => (c i).out), funext fun i => ?_⟩⟩
  · rintro ⟨ξ⟩ ⟨ξ'⟩ h
    refine Quot.sound ((equivalent_glue_restrict.{v, w} hU hd ξ).symm.trans
      ((Equivalent.glue.{v, w} hU hd fun i => ?_).trans (equivalent_glue_restrict.{v, w} hU hd ξ')))
    exact (he i).quot_mk_eq_iff _ _ |>.1 (congrFun h i)
  · exact (Quot.sound (equivalent_restrict_glue.{v, w} hU hd _ i).symm).trans (c i).out_eq

end Glue

end Reduction

end Restriction

end FurtherNotions.SpinReduction

namespace FurtherNotions.VectorBundleSpinStructure

open SpinReduction SpinSurface

universe u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]

/-- The connected components of a manifold are disjoint connected open sets that cover it. -/
theorem exists_connected_opens (I : ModelWithCorners ℝ E H) (M : Type v) [TopologicalSpace M]
    [ChartedSpace H M] : ∃ U : ConnectedComponents M → TopologicalSpace.Opens M,
    (∀ c, ConnectedSpace (U c)) ∧ ∀ x, ∃! c, x ∈ U c := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have h (c : ConnectedComponents M) :
      IsOpen (ConnectedComponents.mk ⁻¹' {c}) ∧ IsConnected (ConnectedComponents.mk ⁻¹' {c}) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact ⟨isOpen_connectedComponent, isConnected_connectedComponent⟩
  exact ⟨fun c => ⟨_, (h c).1⟩, fun c => isConnected_iff_connectedSpace.1 (h c).2,
    fun x => ⟨x, rfl, fun c hc => hc.symm⟩⟩

/-- **Manifolds with several components.**  Let `M` be a smooth manifold with an orientation, and
let the open sets `U i` be its connected components (see `exists_connected_opens`).  The spin
structures on the tangent bundle that give the orientation, up to sameness, correspond one to one to
the families of a spin structure in cohomological form on each component.  A family corresponds to
the class of `P` when its values on a loop of frames of a component are `1` exactly for the loops
that can be deformed to the frames of a loop of `P`. -/
theorem exists_equiv_pi_spinStructureB [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {o : Manifold.Orientation I M} {ι : Type v} {U : ι → TopologicalSpace.Opens M}
    [∀ i, ConnectedSpace (U i)] (hU : ∀ x, ∃! i, x ∈ U i)
    (p₀ : ∀ i, OrientedFrameBundle (o.restrictOpens (U i))) :
    ∃ Φ : (∀ i, SpinStructureB (o.restrictOpens (U i)) (p₀ i)) ≃
        Quot (fun σ σ' : {σ : VectorBundleSpinStructure.{max u v u'} E
          (TangentSpace I : M → Type _) // σ.Induces o.toFun} => σ.1.Equivalent σ'.1),
      ∀ s σ, Φ s = Quot.mk _ σ ↔ ∀ i (ℓ : C(Circle, OrientedFrameBundle (o.restrictOpens (U i))))
        (g : FundamentalGroup (OrientedFrameBundle (o.restrictOpens (U i))) (p₀ i)),
          FundamentalGroup.RepresentsLoop g ℓ →
            ((s i).1 g = 1 ↔ ∃ m : C(Circle, σ.1.principal.E),
              ((σ.1.toReduction σ.2).toFrame.comp m).Homotopic ((openFrames o (U i)).comp ℓ)) := by
  have hc (i : ι) : IsClosed (U i : Set M) := by
    have h : (U i : Set M)ᶜ = ⋃ j : {j // j ≠ i}, (U j : Set M) := by
      ext x
      obtain ⟨j, hj, hx⟩ := hU x
      simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion]
      refine ⟨fun h => ⟨⟨j, fun h' => h (h' ▸ hj)⟩, hj⟩, fun ⟨k, hk⟩ hi => k.2 ?_⟩
      exact (hx _ hk).trans (hx _ hi).symm
    exact isOpen_compl_iff.1 (h ▸ isOpen_iUnion fun j => (U j).isOpen)
  have (i : ι) : SigmaCompactSpace (U i) := (hc i).sigmaCompactSpace
  choose Φ hΦ using fun i => exists_equiv_reduction.{u, v, w, u'} (p₀ i)
  let R := Equiv.ofBijective _ (Reduction.bijective_restrict.{v, max u v u'} (o := o)
    (fun x => (hU x).exists) fun i j x hi hj => (hU x).unique hi hj)
  refine ⟨(Equiv.piCongrRight Φ).trans (R.symm.trans (classEquivReduction o).symm), fun s σ => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
    funext_iff]
  refine forall_congr' fun i => (hΦ i (s i) ((σ.1.toReduction σ.2).restrict (U i))).trans ?_
  exact forall_congr' fun ℓ => forall_congr' fun g => imp_congr_right fun _ => iff_congr Iff.rfl
    ((σ.1.toReduction σ.2).exists_homotopic_restrict_iff (hc i) ℓ)

end FurtherNotions.VectorBundleSpinStructure
