/-
Bordisms with corners in their two versions.
-/
import Canon.Bordism.TwoClass
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Links3.Proofs.Bordism.CornerModel

/-!
# Bordisms with corners

The published notion `BordismB.TwoBordism S T` and the notion `Canon.CornerBordism W W'` of the
proofs describe the same manifolds with corners.  In the first the half line is the first factor
of every collar, in the second the last one, and the collars of the two cylinders at the sides have
other profiles.  Whenever `S` and `W`, and `T` and `W'`, are the same bordisms
(`Published3.Links.SameBordism`; for every `S` there is such a `W` and for every `W` such an `S`), a
bordism with corners of one kind is the same manifold with the same collars of the other kind, its
orientation reversed.

## Main definitions

* `Published3.Links.toCorner`, `Published3.Links.ofCorner`: the change of description.
* `Published3.Links.cornerClassEquiv`: the bijection of the classes.

## Main results

* `Published3.Links.isEquivalent_toCorner_iff`: equivalence is the same relation.
* `Published3.Links.isEquivalent_toCorner_ofCorner`: the two changes are inverse to each other.
* `Published3.Links.exists_twoBordism`: every bordism with corners of the proofs is a published one.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter
open BordismB (ClosedOrientedManifold halfLine TwoBordism)
open Published3.Links.OrientedBordism (official toOther_prod_halfLine)

noncomputable section

namespace Published3.Links

section Strips

variable {X : Type} [TopologicalSpace X]

/-- A property which holds near every point of a compact face holds on a strip along it. -/
theorem exists_strip [CompactSpace X] {P : X × EuclideanHalfSpace 1 → Prop}
    (h : ∀ x : X, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), P p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X, p.1.1 0 < ε → P p.swap := by
  obtain ⟨δ, hδ, hδ'⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (N := X) (O := Prod.swap ⁻¹' interior {p | P p}) (isOpen_interior.preimage continuous_swap)
    fun x => by
      rw [mem_preimage, Prod.swap_prod_mk, BordismB.halfLineMk_zero]
      exact mem_interior_iff_mem_nhds.2 (h x)
  exact ⟨δ, hδ, fun p hp => (interior_subset (hδ' p hp) :)⟩

/-- A property which holds near every point of a compact corner holds on a strip along it. -/
theorem exists_corner_strip [CompactSpace X]
    {P : (X × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 → Prop}
    (h : ∀ x : X, ∀ᶠ q in 𝓝 ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)), P q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : EuclideanHalfSpace 1) (x : X), s.1 0 < ε → t.1 0 < ε →
      P ((x, t), s) := by
  let r : (EuclideanHalfSpace 1 × EuclideanHalfSpace 1) × X →
      (X × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 := fun z => ((z.2, z.1.2), z.1.1)
  have hr : Continuous r := by fun_prop
  obtain ⟨u, v, hu, -, hsu, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0 : EuclideanHalfSpace 1), (0 : EuclideanHalfSpace 1))))
    (isCompact_univ (X := X)) ((isOpen_interior (s := {q | P q})).preimage hr) (by
      rintro ⟨a, x⟩ ⟨rfl, -⟩
      exact mem_interior_iff_mem_nhds.2 (h x))
  have h1 : (Prod.map Manifold.halfLineMk Manifold.halfLineMk) ⁻¹' u ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine (hu.preimage (Manifold.continuous_halfLineMk.prodMap
      Manifold.continuous_halfLineMk)).mem_nhds (hsu ?_)
    rw [Prod.map_apply, BordismB.halfLineMk_zero]
    rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun s t x hs ht => ?_⟩
  have h2 : ((Manifold.halfLineCoord s, Manifold.halfLineCoord t) : ℝ × ℝ) ∈
      Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (Manifold.halfLineCoord_nonneg _),
      abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact max_lt hs ht
  have h3 := hball h2
  rw [mem_preimage, Prod.map_apply, Manifold.halfLineMk_coord, Manifold.halfLineMk_coord] at h3
  exact (interior_subset (huv (mk_mem_prod h3 (hv (mem_univ x)))) :)

/-- Near a corner both half-line coordinates are small. -/
theorem eventually_corner {δ : ℝ} (hδ : 0 < δ) (x : X) :
    ∀ᶠ q : (X × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((x, 0), 0),
      q.2.1 0 < δ ∧ q.1.2.1 0 < δ :=
  ((Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < δ from hδ)).and
  ((Manifold.continuous_halfLineCoord.comp (continuous_snd.comp
    continuous_fst)).continuousAt.eventually_lt continuousAt_const
      (show (0 : EuclideanHalfSpace 1).1 0 < δ from hδ))

end Strips

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The exchange of the factors carries the boundary face to the boundary face. -/
theorem swapMap_image_zero {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) F] (f : G ≃ₘ^∞⟮IG, 𝓡∂ (m + 1)⟯ F) :
    swapMap f '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨⟨g, s⟩, hs, h⟩
    rw [← h]
    exact congrArg (fun u : EuclideanHalfSpace 1 => u.1 0) hs
  · intro ht
    refine ⟨(f.symm x, t), Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact ht), ?_⟩
    exact Prod.ext rfl (f.apply_symm_apply x)

/-- The inverse exchange of the factors carries the boundary face to the boundary face. -/
theorem swapMap_symm_image_zero {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) F] (f : G ≃ₘ^∞⟮IG, 𝓡∂ (m + 1)⟯ F) :
    (swapMap f).symm '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := by
  rw [← swapMap_image_zero f, image_image]
  simp

/-- The two cylinders have the same collar of the incoming end near the boundary. -/
theorem cylinderCopy_bot {s : EuclideanHalfSpace 1} (hs : s.1 0 < 1 / 16) (x : M.carrier) :
    cylinderCopy M (Canon.Manifold.cylinderCollarBot M.carrier (x, s)) =
      (BordismB.cylinder M).inCollar (s, x) := by
  refine (congrArg (fun u => (BordismB.cylinderDiffeomorph M).symm (u, x)) ?_ :)
  exact BordismB.intervalReparam.symm_apply_eq.2
    (BordismB.exists_intervalReparam.choose_spec.2.1 s hs.le).symm

/-- The two cylinders have the same collar of the outgoing end near the boundary. -/
theorem cylinderCopy_top {s : EuclideanHalfSpace 1} (hs : s.1 0 < 1 / 16) (x : M.carrier) :
    cylinderCopy M (Canon.Manifold.cylinderCollarTop M.carrier (x, s)) =
      (BordismB.cylinder M).outCollar (s, x) := by
  refine (congrArg (fun u => (BordismB.cylinderDiffeomorph M).symm (u, x)) ?_ :)
  exact BordismB.intervalReparam.symm_apply_eq.2
    (BordismB.exists_intervalReparam.choose_spec.2.2 s hs.le).symm

/-- The collar of the side over `M` at the incoming end of the cylinder. -/
theorem side_bot {s : EuclideanHalfSpace 1} (hs : s.1 0 < 1 / 16) (t : EuclideanHalfSpace 1)
    (x : M.carrier) : side M (Canon.Manifold.cylinderCollarBot M.carrier (x, s), t) =
      (t, (BordismB.cylinder M).inCollar (s, x)) :=
  Prod.ext rfl (cylinderCopy_bot hs x)

/-- The collar of the side over `M` at the outgoing end of the cylinder. -/
theorem side_top {s : EuclideanHalfSpace 1} (hs : s.1 0 < 1 / 16) (t : EuclideanHalfSpace 1)
    (x : M.carrier) : side M (Canon.Manifold.cylinderCollarTop M.carrier (x, s), t) =
      (t, (BordismB.cylinder M).outCollar (s, x)) :=
  Prod.ext rfl (cylinderCopy_top hs x)

variable {S T : BordismB M N} {W W' : Canon.Bordism M.toOther N.toOther}

/-- The collar of a face at its incoming end. -/
theorem SameBordism.face_inCollar (h : SameBordism S W) (s t : EuclideanHalfSpace 1)
    (x : M.carrier) : h.face (W.inCollar (x, t), s) = (s, S.inCollar (t, x)) :=
  Prod.ext rfl (h.diffeo.symm_apply_eq.2 (h.inCollar t x).symm)

/-- The collar of a face at its outgoing end. -/
theorem SameBordism.face_outCollar (h : SameBordism S W) (s t : EuclideanHalfSpace 1)
    (y : N.carrier) : h.face (W.outCollar (y, t), s) = (s, S.outCollar (t, y)) :=
  Prod.ext rfl (h.diffeo.symm_apply_eq.2 (h.outCollar t y).symm)

/-- The orientation of a published bordism with corners, read over the model of the proofs and
reversed. -/
def toCornerOrientation (K : TwoBordism S T) :
    Manifold.Orientation (Canon.cornerModel m) (OverCorner (m := m) K.carrier) :=
  Manifold.ModelChange.orientation (contMDiffOn_cornerHomeomorph m 1)
    (contMDiffOn_cornerHomeomorph_symm m 1) (-K.orientation)

/-- The identity reverses it. -/
theorem reverses_overCorner (K : TwoBordism S T) :
    K.orientation.Reverses (toCornerOrientation K) (OverCorner.diffeomorph (m := m) K.carrier) :=
  Manifold.Orientation.neg_preserves_iff.1 (Manifold.ModelChange.preserves_equiv
    (contMDiffOn_cornerHomeomorph m 1) (contMDiffOn_cornerHomeomorph_symm m 1) (-K.orientation))

/-- The orientation of the collar of a face is the product with the half line last. -/
theorem toOther_prod_face (W : Canon.Bordism M.toOther N.toOther) :
    ((Manifold.Orientation.ofOther W.orientation).prod halfLine).toOther =
      W.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine]
  rfl

/-- The orientation of the collar of a side is the product with the half line last. -/
theorem toOther_prod_side (M : ClosedOrientedManifold m) :
    ((M.orientation.prod (Manifold.Orientation.icc 0 1)).prod halfLine).toOther =
      M.toOther.sideCollarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine,
    Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]
  rfl

/-- A published bordism with corners between `S` and `T` as a bordism with corners of the proofs
between the same bordisms: the same manifold with the same collars, the orientation reversed. -/
def toCorner (h : SameBordism S W) (h' : SameBordism T W') (K : TwoBordism S T) :
    Canon.CornerBordism W W' where
  carrier := OverCorner (m := m) K.carrier
  orientation := (toCornerOrientation K).toOther
  botCollar := OverCorner.diffeomorph (m := m) K.carrier ∘ K.sourceCollar ∘ h.face
  topCollar := OverCorner.diffeomorph (m := m) K.carrier ∘ K.targetCollar ∘ h'.face
  inSide := OverCorner.diffeomorph (m := m) K.carrier ∘ K.inCollar ∘ side M
  outSide := OverCorner.diffeomorph (m := m) K.carrier ∘ K.outCollar ∘ side N
  isOpenEmbedding_botCollar :=
    (isLocalDiffeomorph_transport K.isLocalDiffeomorph_sourceCollar).isOpenEmbedding
      (injective_transport K.injective_sourceCollar)
  isOpenEmbedding_topCollar :=
    (isLocalDiffeomorph_transport K.isLocalDiffeomorph_targetCollar).isOpenEmbedding
      (injective_transport K.injective_targetCollar)
  isOpenEmbedding_inSide :=
    (isLocalDiffeomorph_transport K.isLocalDiffeomorph_inCollar).isOpenEmbedding
      (injective_transport K.injective_inCollar)
  isOpenEmbedding_outSide :=
    (isLocalDiffeomorph_transport K.isLocalDiffeomorph_outCollar).isOpenEmbedding
      (injective_transport K.injective_outCollar)
  isLocalDiffeomorph_botCollar := isLocalDiffeomorph_transport K.isLocalDiffeomorph_sourceCollar
  isLocalDiffeomorph_topCollar := isLocalDiffeomorph_transport K.isLocalDiffeomorph_targetCollar
  isLocalDiffeomorph_inSide := isLocalDiffeomorph_transport K.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outSide := isLocalDiffeomorph_transport K.isLocalDiffeomorph_outCollar
  isOrientationPreserving_botCollar := by
    rw [← toOther_prod_face, Manifold.Orientation.preserves_toOther_iff]
    exact preserves_transport h.reverses_face (reverses_overCorner K)
      K.isLocalDiffeomorph_sourceCollar K.preserves_sourceCollar
  isOrientationReversing_topCollar := by
    rw [← toOther_prod_face, Manifold.Orientation.reverses_toOther_iff]
    exact reverses_transport h'.reverses_face (reverses_overCorner K)
      K.isLocalDiffeomorph_targetCollar K.reverses_targetCollar
  isOrientationReversing_inSide := by
    rw [← toOther_prod_side, Manifold.Orientation.reverses_toOther_iff]
    exact reverses_transport (reverses_side M) (reverses_overCorner K)
      K.isLocalDiffeomorph_inCollar K.reverses_inCollar
  isOrientationPreserving_outSide := by
    rw [← toOther_prod_side, Manifold.Orientation.preserves_toOther_iff]
    exact preserves_transport (reverses_side N) (reverses_overCorner K)
      K.isLocalDiffeomorph_outCollar K.preserves_outCollar
  disjoint_faces := disjoint_transport K.disjoint_range_sourceCollar_targetCollar
  disjoint_sides := disjoint_transport K.disjoint_range_inCollar_outCollar
  boundary_eq := by
    have e₁ : h.face '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := swapMap_image_zero _
    have e₂ : h'.face '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := swapMap_image_zero _
    have e₃ : side M '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := swapMap_image_zero _
    have e₄ : side N '' {p | p.2 = 0} = {p | p.1.1 0 = 0} := swapMap_image_zero _
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_cornerHomeomorph m 1)
      (contMDiffOn_cornerHomeomorph_symm m 1) one_ne_zero K.carrier _, K.boundary_eq]
    simp only [image_comp, e₁, e₂, e₃, e₄, image_union]
    rfl
  botCollar_inCollar x := by
    obtain ⟨ε, hε, hc⟩ := K.exists_sourceCollar_inCollar
    filter_upwards [eventually_corner (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) x]
      with ⟨⟨x, t⟩, s⟩ ⟨hs, ht⟩
    simp only [comp_apply, h.face_inCollar, side_bot (lt_min_iff.1 hs).2]
    exact congrArg _ (hc s t x (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  botCollar_outCollar y := by
    obtain ⟨ε, hε, hc⟩ := K.exists_sourceCollar_outCollar
    filter_upwards [eventually_corner (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) y]
      with ⟨⟨y, t⟩, s⟩ ⟨hs, ht⟩
    simp only [comp_apply, h.face_outCollar, side_bot (lt_min_iff.1 hs).2]
    exact congrArg _ (hc s t y (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  topCollar_inCollar x := by
    obtain ⟨ε, hε, hc⟩ := K.exists_targetCollar_inCollar
    filter_upwards [eventually_corner (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) x]
      with ⟨⟨x, t⟩, s⟩ ⟨hs, ht⟩
    simp only [comp_apply, h'.face_inCollar, side_top (lt_min_iff.1 hs).2]
    exact congrArg _ (hc s t x (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  topCollar_outCollar y := by
    obtain ⟨ε, hε, hc⟩ := K.exists_targetCollar_outCollar
    filter_upwards [eventually_corner (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) y]
      with ⟨⟨y, t⟩, s⟩ ⟨hs, ht⟩
    simp only [comp_apply, h'.face_outCollar, side_top (lt_min_iff.1 hs).2]
    exact congrArg _ (hc s t y (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)

/-- The inverse of an orientation-reversing diffeomorphism reverses orientation. -/
theorem reverses_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' 1 B]
    {o : Manifold.Orientation I A} {o' : Manifold.Orientation I' B} {f : A ≃ₘ^∞⟮I, I'⟯ B}
    (hf : o.Reverses o' f) : o'.Reverses o f.symm :=
  Manifold.Orientation.neg_preserves_iff.1 (Manifold.Orientation.Preserves.diffeomorph_symm hf)

/-- The orientation of a bordism with corners of the proofs, read over the published model and
reversed. -/
def ofCornerOrientation (V : Canon.CornerBordism W W') :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (OverTwo (m := m) V.carrier) :=
  Manifold.ModelChange.orientation (contMDiffOn_cornerHomeomorph_symm m 1)
    (contMDiffOn_cornerHomeomorph m 1) (-Manifold.Orientation.ofOther V.orientation)

/-- The identity reverses it. -/
theorem reverses_overTwo (V : Canon.CornerBordism W W') :
    (Manifold.Orientation.ofOther V.orientation).Reverses (ofCornerOrientation V)
      (OverTwo.diffeomorph (m := m) V.carrier) :=
  Manifold.Orientation.neg_preserves_iff.1 (Manifold.ModelChange.preserves_equiv
    (contMDiffOn_cornerHomeomorph_symm m 1) (contMDiffOn_cornerHomeomorph m 1) _)

/-- A bordism with corners of the proofs between `W` and `W'` as a published one between the same
bordisms: the same manifold with the same collars, the orientation reversed. -/
def ofCorner (h : SameBordism S W) (h' : SameBordism T W') (V : Canon.CornerBordism W W') :
    TwoBordism S T where
  carrier := OverTwo (m := m) V.carrier
  orientation := ofCornerOrientation V
  sourceCollar := OverTwo.diffeomorph (m := m) V.carrier ∘ V.botCollar ∘ h.face.symm
  targetCollar := OverTwo.diffeomorph (m := m) V.carrier ∘ V.topCollar ∘ h'.face.symm
  inCollar := OverTwo.diffeomorph (m := m) V.carrier ∘ V.inSide ∘ (side M).symm
  outCollar := OverTwo.diffeomorph (m := m) V.carrier ∘ V.outSide ∘ (side N).symm
  isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_transport V.isLocalDiffeomorph_botCollar
  injective_sourceCollar := injective_transport V.isOpenEmbedding_botCollar.injective
  preserves_sourceCollar := by
    refine preserves_transport (reverses_symm h.reverses_face) (reverses_overTwo V)
      V.isLocalDiffeomorph_botCollar ?_
    rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_face]
    exact V.isOrientationPreserving_botCollar
  isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_transport V.isLocalDiffeomorph_topCollar
  injective_targetCollar := injective_transport V.isOpenEmbedding_topCollar.injective
  reverses_targetCollar := by
    refine reverses_transport (reverses_symm h'.reverses_face) (reverses_overTwo V)
      V.isLocalDiffeomorph_topCollar ?_
    rw [← Manifold.Orientation.reverses_toOther_iff, toOther_prod_face]
    exact V.isOrientationReversing_topCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_transport V.isLocalDiffeomorph_inSide
  injective_inCollar := injective_transport V.isOpenEmbedding_inSide.injective
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_transport V.isLocalDiffeomorph_outSide
  injective_outCollar := injective_transport V.isOpenEmbedding_outSide.injective
  disjoint_range_sourceCollar_targetCollar := disjoint_transport V.disjoint_faces
  disjoint_range_inCollar_outCollar := disjoint_transport V.disjoint_sides
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, hc⟩ := exists_corner_strip V.botCollar_inCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t x hs ht => ?_⟩
    simp only [comp_apply, ← h.face_inCollar, ← side_bot (lt_min_iff.1 hs).2,
      Diffeomorph.symm_apply_apply]
    exact congrArg _ (hc s t x (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, hc⟩ := exists_corner_strip V.botCollar_outCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t y hs ht => ?_⟩
    simp only [comp_apply, ← h.face_outCollar, ← side_bot (lt_min_iff.1 hs).2,
      Diffeomorph.symm_apply_apply]
    exact congrArg _ (hc s t y (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, hc⟩ := exists_corner_strip V.topCollar_inCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t x hs ht => ?_⟩
    simp only [comp_apply, ← h'.face_inCollar, ← side_top (lt_min_iff.1 hs).2,
      Diffeomorph.symm_apply_apply]
    exact congrArg _ (hc s t x (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, hc⟩ := exists_corner_strip V.topCollar_outCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t y hs ht => ?_⟩
    simp only [comp_apply, ← h'.face_outCollar, ← side_top (lt_min_iff.1 hs).2,
      Diffeomorph.symm_apply_apply]
    exact congrArg _ (hc s t y (lt_min_iff.1 hs).1 (lt_min_iff.1 ht).1)
  boundary_eq := by
    have e₁ : h.face.symm '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := swapMap_symm_image_zero _
    have e₂ : h'.face.symm '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := swapMap_symm_image_zero _
    have e₃ : (side M).symm '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := swapMap_symm_image_zero _
    have e₄ : (side N).symm '' {p | p.1.1 0 = 0} = {p | p.2 = 0} := swapMap_symm_image_zero _
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_cornerHomeomorph_symm m 1)
      (contMDiffOn_cornerHomeomorph m 1) one_ne_zero V.carrier _, V.boundary_eq]
    simp only [image_comp, e₁, e₂, e₃, e₄, image_union]
    rfl

/-- Two collars agree on a strip along a compact face exactly when they agree near every point of
the face after the exchange of the factors. -/
theorem eventuallyEq_swapMap_iff {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type} [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G] {F : Type*}
    [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (m + 1)) F]
    (f : G ≃ₘ^∞⟮IG, 𝓡∂ (m + 1)⟯ F) {A A' B B' : Type*} {c : EuclideanHalfSpace 1 × F → A}
    {c' : EuclideanHalfSpace 1 × F → A'} {ψ : A → A'} {φ : B → B'} {d : A → B} {d' : A' → B'}
    (hd' : Injective d') (hφ : ∀ z, φ (d z) = d' (ψ z)) :
    (∀ g, φ ∘ (d ∘ c ∘ swapMap f) =ᶠ[𝓝 (g, 0)] d' ∘ c' ∘ swapMap f) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → ψ (c p) = c' p := by
  constructor
  · intro h
    obtain ⟨ε, hε, he⟩ := exists_strip h
    refine ⟨ε, hε, fun p hp => hd' ?_⟩
    have h₁ := he (p.1, f.symm p.2) hp
    have h₂ : swapMap f (f.symm p.2, p.1) = p := Prod.ext rfl (f.apply_symm_apply p.2)
    simp only [comp_apply, Prod.swap_prod_mk, h₂, hφ] at h₁
    exact h₁
  · rintro ⟨ε, hε, he⟩ g
    refine ((Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < ε from hε)).mono fun p hp => ?_
    simp only [comp_apply, hφ]
    exact congrArg d' (he (swapMap f p) hp)

/-- **The two equivalences of bordisms with corners agree.** -/
theorem isEquivalent_toCorner_iff (h : SameBordism S W) (h' : SameBordism T W')
    {K K' : TwoBordism S T} :
    (toCorner h h' K).IsEquivalent (toCorner h h' K') ↔ K.Equiv K' := by
  have o := reverses_overCorner K
  have o' := reverses_overCorner K'
  let D := OverCorner.diffeomorph (m := m) K.carrier
  let D' := OverCorner.diffeomorph (m := m) K'.carrier
  constructor
  · rintro ⟨φ, ho, hb, ht, hi, hj⟩
    let ψ : K.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ K'.carrier :=
      (D.trans φ).trans D'.symm
    have hφ : ∀ z, φ (D z) = D' (ψ z) := fun z => (D'.apply_symm_apply _).symm
    obtain ⟨ε₁, h₁, hb⟩ := (eventuallyEq_swapMap_iff h.diffeo.symm D'.toEquiv.injective hφ).1 hb
    obtain ⟨ε₂, h₂, ht⟩ := (eventuallyEq_swapMap_iff h'.diffeo.symm D'.toEquiv.injective hφ).1 ht
    obtain ⟨ε₃, h₃, hi⟩ := (eventuallyEq_swapMap_iff (cylinderCopy M) D'.toEquiv.injective hφ).1 hi
    obtain ⟨ε₄, h₄, hj⟩ := (eventuallyEq_swapMap_iff (cylinderCopy N) D'.toEquiv.injective hφ).1 hj
    refine ⟨ψ, ?_, min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
      fun p hp => hb p ?_, fun p hp => ht p ?_, fun p hp => hi p ?_, fun p hp => hj p ?_⟩
    · have hp := (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ho
      exact fun x => ((Manifold.Orientation.Preserves.diffeomorph_trans o
        (Manifold.Orientation.preserves_neg_neg_iff.2 hp)).diffeomorph_trans
          (Manifold.Orientation.Preserves.diffeomorph_symm o')) x
    · exact (lt_min_iff.1 (lt_min_iff.1 hp).1).1
    · exact (lt_min_iff.1 (lt_min_iff.1 hp).1).2
    · exact (lt_min_iff.1 (lt_min_iff.1 hp).2).1
    · exact (lt_min_iff.1 (lt_min_iff.1 hp).2).2
  · rintro ⟨ψ, ho, ε, hε, hb, ht, hi, hj⟩
    let φ : (toCorner h h' K).carrier ≃ₘ^∞⟮Canon.cornerModel m, Canon.cornerModel m⟯
      (toCorner h h' K').carrier := (D.symm.trans ψ).trans D'
    have hφ : ∀ z, φ (D z) = D' (ψ z) := fun z =>
      congrArg (fun u => D' (ψ u)) (D.symm_apply_apply z)
    refine ⟨φ, ?_,
      (eventuallyEq_swapMap_iff h.diffeo.symm D'.toEquiv.injective hφ).2 ⟨ε, hε, hb⟩,
      (eventuallyEq_swapMap_iff h'.diffeo.symm D'.toEquiv.injective hφ).2 ⟨ε, hε, ht⟩,
      (eventuallyEq_swapMap_iff (cylinderCopy M) D'.toEquiv.injective hφ).2 ⟨ε, hε, hi⟩,
      (eventuallyEq_swapMap_iff (cylinderCopy N) D'.toEquiv.injective hφ).2 ⟨ε, hε, hj⟩⟩
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      ((Manifold.Orientation.Preserves.diffeomorph_trans (reverses_symm o)
        (Manifold.Orientation.preserves_neg_neg_iff.2 ho)).diffeomorph_trans
          (Manifold.Orientation.neg_preserves_iff.2 o'))

/-- A bordism with corners of the proofs is equivalent to itself, read as a published one and
back. -/
theorem isEquivalent_toCorner_ofCorner (h : SameBordism S W) (h' : SameBordism T W')
    (V : Canon.CornerBordism W W') : V.IsEquivalent (toCorner h h' (ofCorner h h' V)) := by
  let D := OverTwo.diffeomorph (m := m) V.carrier
  let D' := OverCorner.diffeomorph (m := m) (ofCorner h h' V).carrier
  refine ⟨D.trans D', ?_, fun w => .of_forall fun p => ?_, fun w => .of_forall fun p => ?_,
    fun x => .of_forall fun p => ?_, fun y => .of_forall fun p => ?_⟩
  · rw [← Manifold.Orientation.toOther_ofOther V.orientation]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (Manifold.Orientation.Preserves.diffeomorph_trans (reverses_overTwo V)
        (Manifold.Orientation.neg_preserves_iff.2 (reverses_overCorner (ofCorner h h' V))))
  · exact congrArg (fun q => D' (D (V.botCollar q))) (h.face.symm_apply_apply p).symm
  · exact congrArg (fun q => D' (D (V.topCollar q))) (h'.face.symm_apply_apply p).symm
  · exact congrArg (fun q => D' (D (V.inSide q))) ((side M).symm_apply_apply p).symm
  · exact congrArg (fun q => D' (D (V.outSide q))) ((side N).symm_apply_apply p).symm

/-- **Bordisms with corners are the same in the two descriptions**: the classes of the published
bordisms with corners between `S` and `T` correspond one to one to the classes of the bordisms
with corners of the proofs between the same bordisms. -/
def cornerClassEquiv (h : SameBordism S W) (h' : SameBordism T W') :
    TwoBordism.Class S T ≃ Quotient (Canon.CornerBordism.setoid W W') where
  toFun := Quotient.map (sa := TwoBordism.setoid S T) (toCorner h h') fun _ _ hK =>
    (isEquivalent_toCorner_iff h h').2 hK
  invFun := Quotient.map (sb := TwoBordism.setoid S T) (ofCorner h h') fun V V' hV =>
    (isEquivalent_toCorner_iff h h').1 (((isEquivalent_toCorner_ofCorner h h' V).symm.trans
      hV).trans (isEquivalent_toCorner_ofCorner h h' V'))
  left_inv a := by
    obtain ⟨K, rfl⟩ := TwoBordism.Class.exists_rep a
    exact Quotient.sound (s := TwoBordism.setoid S T) ((isEquivalent_toCorner_iff h h').1
      (isEquivalent_toCorner_ofCorner h h' (toCorner h h' K)).symm)
  right_inv a := by
    obtain ⟨V, rfl⟩ := Quotient.exists_rep a
    exact Quotient.sound (isEquivalent_toCorner_ofCorner h h' V).symm

/-- Every bordism with corners of the proofs is a published one between the same bordisms. -/
theorem exists_twoBordism (V : Canon.CornerBordism W W') :
    ∃ K : TwoBordism (M := M) (N := N) (official W) (official W'),
      V.IsEquivalent (toCorner (sameOfBordism W) (sameOfBordism W') K) :=
  ⟨_, isEquivalent_toCorner_ofCorner _ _ V⟩

/-- The class of a published bordism with corners goes to the class of the same manifold. -/
theorem cornerClassEquiv_mk (h : SameBordism S W) (h' : SameBordism T W') (K : TwoBordism S T) :
    cornerClassEquiv h h' (TwoBordism.Class.mk K) = ⟦toCorner h h' K⟧ :=
  rfl

end Published3.Links
