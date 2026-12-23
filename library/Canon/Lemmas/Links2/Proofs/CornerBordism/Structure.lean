/-
Bordisms with corners of the proofs and official bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Links2.Proofs.CornerBordism.Sides
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Bordisms with corners

`Canon.CornerBordism W W'` and the official `BordismB.TwoBordism` are the same notion: a compact
oriented manifold with corners, with collars of its bottom, its top and its two sides.  They differ
in the order of the factors of the collars and in the parameter of `[0, 1]` along the sides.

## Main definitions

* `Published2.Links.CornerBordism.officialEquiv`: the bijection between the two types of bordisms
  with corners, which keeps the space.

## Main results

* `Published2.Links.CornerBordism.official_equiv_iff`: two bordisms with corners are equivalent in
  the proofs exactly when the official ones are.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published2.Links.CornerBordism

open BordismB (halfLine)
open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Links.Bordism (officialPoint)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} {W W' : Canon.Bordism X Y}

/-- The orientation of the collar of a face, in the proofs. -/
theorem toOther_face (W : Canon.Bordism X Y) :
    ((Manifold.Orientation.ofOther W.orientation).prod halfLine).toOther = W.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine]
  rfl

/-- The orientation of the collar of a side, in the proofs. -/
theorem toOther_side (X : Canon.ClosedOrientedManifold m) :
    (((ofOther X).orientation.prod (Manifold.Orientation.icc 0 1)).prod halfLine).toOther =
      X.sideCollarOrientation := by
  rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_prod,
    BordismB.toOther_halfLine, Manifold.Orientation.toOther_icc]
  rfl

/-! ### From the proofs to the official bordisms -/

section Collar

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {ψ : OpenPartialHomeomorph H H'}
  {A B P : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' 1 B]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P] {h : ∀ x : P, chartAt H x x ∈ ψ.source}
  [IsManifold I' 1 (Manifold.ModelChange ψ P h)] (hψ : ContMDiffOn I I' 1 ψ ψ.source)
  (hψ' : ContMDiffOn I' I 1 ψ.symm ψ.target) {oA : Manifold.Orientation I A}
  {oB : Manifold.Orientation I' B} {oP : Manifold.Orientation I P} {c : A → P}
  (e : B ≃ₘ^∞⟮I', I⟯ A)

/-- A collar with other parameters and over another model preserves orientation if the change of the
parameters and the collar do. -/
theorem preserves_equiv_comp (he : oB.Preserves oA e) (hc : IsLocalDiffeomorph I I ∞ c)
    (ho : oA.Preserves oP c) :
    oB.Preserves (Manifold.ModelChange.orientation hψ hψ' oP)
      (Manifold.ModelChange.equiv ψ P h ∘ c ∘ e) :=
  (Manifold.ModelChange.preserves_equiv_comp_iff _ _
    ((hc.mdifferentiable (by simp)).comp (e.mdifferentiable (by simp)))).2 fun x =>
      (ho _).comp (he x) (hc.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)

/-- A collar with other parameters and over another model reverses orientation if the change of the
parameters preserves it and the collar reverses it. -/
theorem reverses_equiv_comp (he : oB.Preserves oA e) (hc : IsLocalDiffeomorph I I ∞ c)
    (ho : oA.Reverses oP c) :
    oB.Reverses (Manifold.ModelChange.orientation hψ hψ' oP)
      (Manifold.ModelChange.equiv ψ P h ∘ c ∘ e) :=
  (Manifold.ModelChange.reverses_equiv_comp_iff _ _
    ((hc.mdifferentiable (by simp)).comp (e.mdifferentiable (by simp)))).2 fun x =>
      (ho _).comp (he x) (hc.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)

end Collar

/-- Collars with disjoint images stay disjoint with other parameters and over another model. -/
theorem disjoint_range_comp {A A' B B' P Q : Type*} {D : P → Q} (hD : Injective D) {c : A → P}
    {c' : A' → P} (h : Disjoint (range c) (range c')) (e : B → A) (e' : B' → A') :
    Disjoint (range (D ∘ c ∘ e)) (range (D ∘ c' ∘ e')) := by
  rw [range_comp D (c ∘ e), range_comp D (c' ∘ e')]
  exact disjoint_image_of_injective hD
    (h.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))

/-- The official orientation of a bordism with corners of the proofs: the opposite one. -/
abbrev officialOrientation (M : Canon.CornerBordism W W') :
    Manifold.Orientation (officialModel m) (OverOfficialModel (m := m) M.carrier) :=
  Manifold.ModelChange.orientation (contMDiffOn_cornerHomeomorph m 1 _)
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (-Manifold.Orientation.ofOther M.orientation)

/-- A bordism with corners of the proofs as an official bordism between bordisms, on the same
space. -/
@[reducible]
def official (M : Canon.CornerBordism W W') :
    BordismB.TwoBordism (Bordism.official W) (Bordism.official W') where
  carrier := OverOfficialModel (m := m) M.carrier
  orientation := officialOrientation M
  sourceCollar := Manifold.ModelChange.equiv _ M.carrier _ ∘ M.botCollar ∘ faceDiffeomorph W
  targetCollar := Manifold.ModelChange.equiv _ M.carrier _ ∘ M.topCollar ∘ faceDiffeomorph W'
  inCollar := Manifold.ModelChange.equiv _ M.carrier _ ∘ M.inSide ∘ sideDiffeomorph X
  outCollar := Manifold.ModelChange.equiv _ M.carrier _ ∘ M.outSide ∘ sideDiffeomorph Y
  isLocalDiffeomorph_sourceCollar := fun p =>
    (((faceDiffeomorph W).isLocalDiffeomorph p).comp _ _ (M.isLocalDiffeomorph_botCollar _)).comp
      _ _ ((OverOfficialModel.diffeomorph M.carrier).isLocalDiffeomorph _)
  injective_sourceCollar := (Equiv.injective _).comp
    (M.isOpenEmbedding_botCollar.injective.comp (faceDiffeomorph W).injective)
  preserves_sourceCollar := by
    have h : ((Manifold.Orientation.ofOther W.orientation).prod halfLine).Preserves
        (Manifold.Orientation.ofOther M.orientation) M.botCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_face]
      exact M.isOrientationPreserving_botCollar
    exact preserves_equiv_comp _ _ (faceDiffeomorph W) (preserves_faceDiffeomorph W)
      M.isLocalDiffeomorph_botCollar (Manifold.Orientation.preserves_neg_neg_iff.2 h)
  isLocalDiffeomorph_targetCollar := fun p =>
    (((faceDiffeomorph W').isLocalDiffeomorph p).comp _ _ (M.isLocalDiffeomorph_topCollar _)).comp
      _ _ ((OverOfficialModel.diffeomorph M.carrier).isLocalDiffeomorph _)
  injective_targetCollar := (Equiv.injective _).comp
    (M.isOpenEmbedding_topCollar.injective.comp (faceDiffeomorph W').injective)
  reverses_targetCollar := by
    have h : ((Manifold.Orientation.ofOther W'.orientation).prod halfLine).Preserves
        (-Manifold.Orientation.ofOther M.orientation) M.topCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_face]
      exact M.isOrientationReversing_topCollar
    exact reverses_equiv_comp _ _ (faceDiffeomorph W') (preserves_faceDiffeomorph W')
      M.isLocalDiffeomorph_topCollar (Manifold.Orientation.preserves_neg_neg_iff.2 h)
  isLocalDiffeomorph_inCollar := fun p =>
    (((sideDiffeomorph X).isLocalDiffeomorph p).comp _ _ (M.isLocalDiffeomorph_inSide _)).comp
      _ _ ((OverOfficialModel.diffeomorph M.carrier).isLocalDiffeomorph _)
  injective_inCollar := (Equiv.injective _).comp
    (M.isOpenEmbedding_inSide.injective.comp (sideDiffeomorph X).injective)
  isLocalDiffeomorph_outCollar := fun p =>
    (((sideDiffeomorph Y).isLocalDiffeomorph p).comp _ _ (M.isLocalDiffeomorph_outSide _)).comp
      _ _ ((OverOfficialModel.diffeomorph M.carrier).isLocalDiffeomorph _)
  injective_outCollar := (Equiv.injective _).comp
    (M.isOpenEmbedding_outSide.injective.comp (sideDiffeomorph Y).injective)
  disjoint_range_sourceCollar_targetCollar :=
    disjoint_range_comp (Equiv.injective _) M.disjoint_faces _ _
  disjoint_range_inCollar_outCollar :=
    disjoint_range_comp (Equiv.injective _) M.disjoint_sides _ _
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := exists_square_of_eventually M.botCollar_inCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t x hs ht => ?_⟩
    refine congrArg (Manifold.ModelChange.equiv _ M.carrier _)
      ((h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg M.inSide
      (sideDiffeomorph_inCollar X (hs.le.trans (min_le_right _ _)) t x).symm
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := exists_square_of_eventually M.botCollar_outCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t y hs ht => ?_⟩
    refine congrArg (Manifold.ModelChange.equiv _ M.carrier _)
      ((h s t y (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg M.outSide
      (sideDiffeomorph_inCollar Y (hs.le.trans (min_le_right _ _)) t y).symm
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := exists_square_of_eventually M.topCollar_inCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t x hs ht => ?_⟩
    refine congrArg (Manifold.ModelChange.equiv _ M.carrier _)
      ((h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg M.inSide
      (sideDiffeomorph_outCollar X (hs.le.trans (min_le_right _ _)) t x).symm
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := exists_square_of_eventually M.topCollar_outCollar
    refine ⟨min ε (1 / 16), lt_min hε (by norm_num), fun s t y hs ht => ?_⟩
    refine congrArg (Manifold.ModelChange.equiv _ M.carrier _)
      ((h s t y (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg M.outSide
      (sideDiffeomorph_outCollar Y (hs.le.trans (min_le_right _ _)) t y).symm
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_cornerHomeomorph m 1 _)
      (contMDiffOn_cornerHomeomorph_symm m 1 _) one_ne_zero M.carrier _, M.boundary_eq]
    simp only [image_union, image_comp, image_sideDiffeomorph]
    exact congrArg₂ (fun A B => _ '' (M.botCollar '' A) ∪ _ '' (M.topCollar '' B) ∪ _)
      (image_faceDiffeomorph W).symm (image_faceDiffeomorph W').symm

/-! ### From the official bordisms to the proofs -/

/-- The orientation of an official bordism between bordisms in the proofs: the opposite one. -/
abbrev ofOfficialOrientation
    (T : BordismB.TwoBordism (Bordism.official W) (Bordism.official W')) :
    Manifold.Orientation (Canon.cornerModel m) (OverProofModel (m := m) T.carrier) :=
  Manifold.ModelChange.orientation (contMDiffOn_cornerHomeomorph_symm m 1 _)
    (contMDiffOn_cornerHomeomorph m 1 _) (-T.orientation)

/-- An official bordism between bordisms as a bordism with corners of the proofs, on the same
space. -/
@[reducible]
def ofOfficial (T : BordismB.TwoBordism (Bordism.official W) (Bordism.official W')) :
    Canon.CornerBordism W W' where
  carrier := OverProofModel (m := m) T.carrier
  orientation := (ofOfficialOrientation T).toOther
  botCollar := Manifold.ModelChange.equiv _ T.carrier _ ∘ T.sourceCollar ∘ (faceDiffeomorph W).symm
  topCollar := Manifold.ModelChange.equiv _ T.carrier _ ∘ T.targetCollar ∘ (faceDiffeomorph W').symm
  inSide := Manifold.ModelChange.equiv _ T.carrier _ ∘ T.inCollar ∘ (sideDiffeomorph X).symm
  outSide := Manifold.ModelChange.equiv _ T.carrier _ ∘ T.outCollar ∘ (sideDiffeomorph Y).symm
  isOpenEmbedding_botCollar :=
    (Manifold.ModelChange.homeomorph _ T.carrier _).isOpenEmbedding.comp
      ((T.isLocalDiffeomorph_sourceCollar.isOpenEmbedding T.injective_sourceCollar).comp
        (faceDiffeomorph W).symm.toHomeomorph.isOpenEmbedding)
  isOpenEmbedding_topCollar :=
    (Manifold.ModelChange.homeomorph _ T.carrier _).isOpenEmbedding.comp
      ((T.isLocalDiffeomorph_targetCollar.isOpenEmbedding T.injective_targetCollar).comp
        (faceDiffeomorph W').symm.toHomeomorph.isOpenEmbedding)
  isOpenEmbedding_inSide :=
    (Manifold.ModelChange.homeomorph _ T.carrier _).isOpenEmbedding.comp
      ((T.isLocalDiffeomorph_inCollar.isOpenEmbedding T.injective_inCollar).comp
        (sideDiffeomorph X).symm.toHomeomorph.isOpenEmbedding)
  isOpenEmbedding_outSide :=
    (Manifold.ModelChange.homeomorph _ T.carrier _).isOpenEmbedding.comp
      ((T.isLocalDiffeomorph_outCollar.isOpenEmbedding T.injective_outCollar).comp
        (sideDiffeomorph Y).symm.toHomeomorph.isOpenEmbedding)
  isLocalDiffeomorph_botCollar := fun p =>
    (((faceDiffeomorph W).symm.isLocalDiffeomorph p).comp _ _
      (T.isLocalDiffeomorph_sourceCollar _)).comp _ _
        ((OverProofModel.diffeomorph T.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_topCollar := fun p =>
    (((faceDiffeomorph W').symm.isLocalDiffeomorph p).comp _ _
      (T.isLocalDiffeomorph_targetCollar _)).comp _ _
        ((OverProofModel.diffeomorph T.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_inSide := fun p =>
    (((sideDiffeomorph X).symm.isLocalDiffeomorph p).comp _ _
      (T.isLocalDiffeomorph_inCollar _)).comp _ _
        ((OverProofModel.diffeomorph T.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outSide := fun p =>
    (((sideDiffeomorph Y).symm.isLocalDiffeomorph p).comp _ _
      (T.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverProofModel.diffeomorph T.carrier).isLocalDiffeomorph _)
  isOrientationPreserving_botCollar := by
    rw [← toOther_face, Manifold.Orientation.preserves_toOther_iff]
    exact preserves_equiv_comp _ _ (faceDiffeomorph W).symm
      (Manifold.Orientation.neg_preserves_iff.1 (preserves_faceDiffeomorph W).diffeomorph_symm)
      T.isLocalDiffeomorph_sourceCollar
      (Manifold.Orientation.preserves_neg_neg_iff.2 T.preserves_sourceCollar)
  isOrientationReversing_topCollar := by
    rw [← toOther_face, Manifold.Orientation.reverses_toOther_iff]
    exact reverses_equiv_comp _ _ (faceDiffeomorph W').symm
      (Manifold.Orientation.neg_preserves_iff.1 (preserves_faceDiffeomorph W').diffeomorph_symm)
      T.isLocalDiffeomorph_targetCollar
      (Manifold.Orientation.preserves_neg_neg_iff.2 T.reverses_targetCollar)
  isOrientationReversing_inSide := by
    rw [← toOther_side, Manifold.Orientation.reverses_toOther_iff]
    exact reverses_equiv_comp _ _ (sideDiffeomorph X).symm
      (Manifold.Orientation.neg_preserves_iff.1 (preserves_sideDiffeomorph X).diffeomorph_symm)
      T.isLocalDiffeomorph_inCollar
      (Manifold.Orientation.preserves_neg_neg_iff.2 T.reverses_inCollar)
  isOrientationPreserving_outSide := by
    rw [← toOther_side, Manifold.Orientation.preserves_toOther_iff]
    exact preserves_equiv_comp _ _ (sideDiffeomorph Y).symm
      (Manifold.Orientation.neg_preserves_iff.1 (preserves_sideDiffeomorph Y).diffeomorph_symm)
      T.isLocalDiffeomorph_outCollar
      (Manifold.Orientation.preserves_neg_neg_iff.2 T.preserves_outCollar)
  disjoint_faces := disjoint_range_comp (Equiv.injective _)
    T.disjoint_range_sourceCollar_targetCollar _ _
  disjoint_sides := disjoint_range_comp (Equiv.injective _) T.disjoint_range_inCollar_outCollar _ _
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_cornerHomeomorph_symm m 1 _)
      (contMDiffOn_cornerHomeomorph m 1 _) one_ne_zero T.carrier _, T.boundary_eq]
    simp only [image_union, image_comp, image_sideDiffeomorph_symm]
    exact congrArg₂ (fun A B => _ '' (T.sourceCollar '' A) ∪ _ '' (T.targetCollar '' B) ∪ _)
      (image_faceDiffeomorph_symm W).symm (image_faceDiffeomorph_symm W').symm
  botCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := T.exists_sourceCollar_inCollar
    refine eventually_of_square (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) fun s t x hs ht => ?_
    refine congrArg (Manifold.ModelChange.equiv _ T.carrier _)
      ((h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg T.inCollar ((sideDiffeomorph X).symm_apply_eq.2
      (sideDiffeomorph_inCollar X (hs.le.trans (min_le_right _ _)) t x).symm).symm
  botCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := T.exists_sourceCollar_outCollar
    refine eventually_of_square (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) fun s t y hs ht => ?_
    refine congrArg (Manifold.ModelChange.equiv _ T.carrier _)
      ((h s t y (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg T.outCollar ((sideDiffeomorph Y).symm_apply_eq.2
      (sideDiffeomorph_inCollar Y (hs.le.trans (min_le_right _ _)) t y).symm).symm
  topCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := T.exists_targetCollar_inCollar
    refine eventually_of_square (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) fun s t x hs ht => ?_
    refine congrArg (Manifold.ModelChange.equiv _ T.carrier _)
      ((h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg T.inCollar ((sideDiffeomorph X).symm_apply_eq.2
      (sideDiffeomorph_outCollar X (hs.le.trans (min_le_right _ _)) t x).symm).symm
  topCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := T.exists_targetCollar_outCollar
    refine eventually_of_square (lt_min hε (by norm_num : (0 : ℝ) < 1 / 16)) fun s t y hs ht => ?_
    refine congrArg (Manifold.ModelChange.equiv _ T.carrier _)
      ((h s t y (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))).trans ?_)
    exact congrArg T.outCollar ((sideDiffeomorph Y).symm_apply_eq.2
      (sideDiffeomorph_outCollar Y (hs.le.trans (min_le_right _ _)) t y).symm).symm

/-! ### The round trips -/

/-- Two bordisms with corners of the proofs with the same data are equal. -/
theorem cornerBordism_ext {M N : Canon.CornerBordism W W'} (hA : M.carrier = N.carrier)
    (ht : M.topologicalSpace ≍ N.topologicalSpace) (hc : M.chartedSpace ≍ N.chartedSpace)
    (ho : M.orientation ≍ N.orientation) (hb : M.botCollar ≍ N.botCollar)
    (ht' : M.topCollar ≍ N.topCollar) (hi : M.inSide ≍ N.inSide) (hj : M.outSide ≍ N.outSide) :
    M = N := by
  cases M
  cases N
  rw [Canon.CornerBordism.mk.injEq]
  exact ⟨hA, ht, hc, ho, hb, ht', hi, hj⟩

/-- Two official bordisms between bordisms with the same data are equal. -/
theorem twoBordism_ext {A B : BordismB.ClosedOrientedManifold m} {S S' : BordismB A B}
    {T U : BordismB.TwoBordism S S'} (hA : T.carrier = U.carrier)
    (ht : T.topologicalSpace ≍ U.topologicalSpace) (hc : T.chartedSpace ≍ U.chartedSpace)
    (ho : T.orientation ≍ U.orientation) (hb : T.sourceCollar ≍ U.sourceCollar)
    (ht' : T.targetCollar ≍ U.targetCollar) (hi : T.inCollar ≍ U.inCollar)
    (hj : T.outCollar ≍ U.outCollar) : T = U := by
  cases T
  cases U
  rw [BordismB.TwoBordism.mk.injEq]
  exact ⟨hA, ht, hc, ho, hb, ht', hi, hj⟩

/-- Reading a bordism with corners of the proofs officially and back changes nothing. -/
theorem ofOfficial_official (M : Canon.CornerBordism W W') : ofOfficial (official M) = M := by
  have hc := Bordism.chartedSpace_modelChange_symm (P := M.carrier) (cornerHomeomorph m)
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine cornerBordism_ext (M := ofOfficial (official M)) (N := M) rfl HEq.rfl (heq_of_eq hc) ?_
    (heq_of_eq (funext fun p => congrArg M.botCollar ((faceDiffeomorph W).apply_symm_apply p)))
    (heq_of_eq (funext fun p => congrArg M.topCollar ((faceDiffeomorph W').apply_symm_apply p)))
    (heq_of_eq (funext fun p => congrArg M.inSide ((sideDiffeomorph X).apply_symm_apply p)))
    (heq_of_eq (funext fun p => congrArg M.outSide ((sideDiffeomorph Y).apply_symm_apply p)))
  refine Bordism.toOther_heq (P := M.carrier) (cs := M.chartedSpace)
    (o := Manifold.Orientation.ofOther M.orientation)
    (o' := ofOfficialOrientation (official M)) hc ?_
  have h₁ := Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_cornerHomeomorph_symm m 1 _)
    (contMDiffOn_cornerHomeomorph m 1 _) (h := chartAt_mem_symm_source (official M).carrier)
    (-officialOrientation M)
  have h₂ := Manifold.Orientation.preserves_neg_neg_iff.2 (Manifold.ModelChange.preserves_equiv_symm
    (contMDiffOn_cornerHomeomorph m 1 _) (contMDiffOn_cornerHomeomorph_symm m 1 _)
    (h := chartAt_mem_source M.carrier) (-Manifold.Orientation.ofOther M.orientation))
  rw [Manifold.Orientation.neg_neg] at h₂
  exact fun x => (h₂ x).comp (h₁ x)
    ((OverOfficialModel.diffeomorph M.carrier).symm.mdifferentiable (by simp) _)
    ((OverProofModel.diffeomorph (official M).carrier).symm.mdifferentiable (by simp) _)

/-- Reading an official bordism between bordisms in the proofs and back changes nothing. -/
theorem official_ofOfficial (T : BordismB.TwoBordism (Bordism.official W) (Bordism.official W')) :
    official (ofOfficial T) = T := by
  have hc := Bordism.chartedSpace_modelChange_symm (P := T.carrier) (cornerHomeomorph m).symm
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine twoBordism_ext (T := official (ofOfficial T)) (U := T) rfl HEq.rfl (heq_of_eq hc) ?_
    (heq_of_eq (funext fun p => congrArg T.sourceCollar ((faceDiffeomorph W).symm_apply_apply p)))
    (heq_of_eq (funext fun p => congrArg T.targetCollar ((faceDiffeomorph W').symm_apply_apply p)))
    (heq_of_eq (funext fun p => congrArg T.inCollar ((sideDiffeomorph X).symm_apply_apply p)))
    (heq_of_eq (funext fun p => congrArg T.outCollar ((sideDiffeomorph Y).symm_apply_apply p)))
  refine Bordism.orientation_heq (P := T.carrier) (cs := T.chartedSpace) (o := T.orientation)
    (o' := (official (ofOfficial T)).orientation) hc ?_
  have h₁ := Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_cornerHomeomorph m 1 _)
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (h := chartAt_mem_source (ofOfficial T).carrier)
    (-ofOfficialOrientation T)
  have h₂ := Manifold.Orientation.preserves_neg_neg_iff.2 (Manifold.ModelChange.preserves_equiv_symm
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (contMDiffOn_cornerHomeomorph m 1 _)
    (h := chartAt_mem_symm_source T.carrier) (-T.orientation))
  rw [Manifold.Orientation.neg_neg] at h₂
  exact fun x => (h₂ x).comp (h₁ x)
    ((OverProofModel.diffeomorph T.carrier).symm.mdifferentiable (by simp) _)
    ((OverOfficialModel.diffeomorph (ofOfficial T).carrier).symm.mdifferentiable (by simp) _)

/-- **Bordisms with corners.**  The bordisms with corners of the proofs from `W` to `W'` are in
bijection with the official bordisms between the official bordisms `W` and `W'`.  The bijection
keeps the space and reverses the orientation, because the half line of each collar moves to the
first place; the sides get another parameter near the ends of `[0, 1]`. -/
@[simps] def officialEquiv : Canon.CornerBordism W W' ≃
    BordismB.TwoBordism (Bordism.official W) (Bordism.official W') where
  toFun := official
  invFun := ofOfficial
  left_inv := ofOfficial_official
  right_inv := official_ofOfficial

/-! ### Points, maps and equivalence -/

/-- The identity from a bordism with corners of the proofs to the official one, as a
diffeomorphism. -/
def officialDiffeomorph (M : Canon.CornerBordism W W') :
    M.carrier ≃ₘ^∞⟮Canon.cornerModel m, officialModel m⟯ (official M).carrier :=
  OverOfficialModel.diffeomorph M.carrier

/-- A differentiable map of bordisms with corners preserves the official orientations exactly when
it preserves those of the proofs. -/
theorem preserves_officialDiffeomorph_iff {X' Y' : Canon.ClosedOrientedManifold m}
    {V V' : Canon.Bordism X' Y'} {M : Canon.CornerBordism W W'} {N : Canon.CornerBordism V V'}
    {f : M.carrier → N.carrier}
    (hf : MDifferentiable (Canon.cornerModel m) (Canon.cornerModel m) f) :
    (official M).orientation.Preserves (official N).orientation
        (officialDiffeomorph N ∘ f ∘ (officialDiffeomorph M).symm) ↔
      Canon.IsOrientationPreserving M.orientation N.orientation f :=
  (Manifold.ModelChange.preserves_comp_equiv_symm_iff (contMDiffOn_cornerHomeomorph m 1 _)
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (h := chartAt_mem_source M.carrier)
    (((officialDiffeomorph N).mdifferentiable (by simp)).comp hf)).trans
      ((Manifold.ModelChange.preserves_equiv_comp_iff _ _ hf).trans
        (Manifold.Orientation.preserves_neg_neg_iff.trans
          (Manifold.Orientation.preserves_ofOther_iff _ _ _)))

/-- Near the zero section of a collar the half line coordinate is small. -/
theorem eventually_halfLine_lt {A : Type*} [TopologicalSpace A] {ε : ℝ} (hε : 0 < ε) (a : A) :
    ∀ᶠ q : A × EuclideanHalfSpace 1 in 𝓝 (a, 0), q.2.1 0 < ε :=
  (Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
    continuousAt_const (show (0 : EuclideanHalfSpace 1).1 0 < ε from hε)

/-- A property that holds near every point of a compact zero section holds where the half line
coordinate is small. -/
theorem exists_forall_halfLine_lt {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {P : A × EuclideanHalfSpace 1 → Prop} (h : ∀ a : A, ∀ᶠ q in 𝓝 (a, 0), P q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : A × EuclideanHalfSpace 1, q.2.1 0 < ε → P q := by
  have hc : Continuous fun q : ℝ × A => (q.2, Manifold.halfLineMk q.1) :=
    continuous_snd.prodMk (Manifold.continuous_halfLineMk.comp continuous_fst)
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ (univ : Set A), P (a, Manifold.halfLineMk t) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    refine hc.continuousAt.eventually ?_
    show ∀ᶠ q in 𝓝 (a, Manifold.halfLineMk 0), P q
    rw [BordismB.halfLineMk_zero]
    exact h a
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h₁
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h₂ := hε' (y := Manifold.halfLineCoord q.2) (by
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg q.2)]) q.1 (mem_univ _)
  rwa [Manifold.halfLineMk_coord] at h₂

/-- **Equivalence of bordisms with corners.**  Two bordisms with corners of the proofs are
equivalent exactly when the official ones are. -/
theorem official_equiv_iff {M N : Canon.CornerBordism W W'} :
    (official M).Equiv (official N) ↔ M.IsEquivalent N := by
  constructor
  · rintro ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩
    let φ := ((officialDiffeomorph M).trans ψ).trans (officialDiffeomorph N).symm
    refine ⟨φ, ?_, fun w => ?_, fun w => ?_, fun x => ?_, fun y => ?_⟩
    · refine (preserves_officialDiffeomorph_iff (φ.mdifferentiable (by simp))).1 fun x => ?_
      exact hψ x
    · filter_upwards [eventually_halfLine_lt hε w] with q hq
      exact hs ((faceDiffeomorph W).symm q) hq
    · filter_upwards [eventually_halfLine_lt hε w] with q hq
      exact ht ((faceDiffeomorph W').symm q) hq
    · filter_upwards [eventually_halfLine_lt hε x] with q hq
      have h : ψ (officialDiffeomorph M
          (M.inSide (sideDiffeomorph X ((sideDiffeomorph X).symm q)))) =
          officialDiffeomorph N (N.inSide (sideDiffeomorph X ((sideDiffeomorph X).symm q))) :=
        hi _ hq
      rw [(sideDiffeomorph X).apply_symm_apply] at h
      exact (congrArg (officialDiffeomorph N).symm h).trans
        ((officialDiffeomorph N).symm_apply_apply _)
    · filter_upwards [eventually_halfLine_lt hε y] with q hq
      have h : ψ (officialDiffeomorph M
          (M.outSide (sideDiffeomorph Y ((sideDiffeomorph Y).symm q)))) =
          officialDiffeomorph N (N.outSide (sideDiffeomorph Y ((sideDiffeomorph Y).symm q))) :=
        ho _ hq
      rw [(sideDiffeomorph Y).apply_symm_apply] at h
      exact (congrArg (officialDiffeomorph N).symm h).trans
        ((officialDiffeomorph N).symm_apply_apply _)
  · rintro ⟨φ, hφ, hb, ht, hi, ho⟩
    obtain ⟨ε₁, h₁, hb⟩ := exists_forall_halfLine_lt hb
    obtain ⟨ε₂, h₂, ht⟩ := exists_forall_halfLine_lt ht
    obtain ⟨ε₃, h₃, hi⟩ := exists_forall_halfLine_lt hi
    obtain ⟨ε₄, h₄, ho⟩ := exists_forall_halfLine_lt ho
    refine ⟨((officialDiffeomorph M).symm.trans φ).trans (officialDiffeomorph N),
      (preserves_officialDiffeomorph_iff (φ.mdifferentiable (by simp))).2 hφ,
      min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄), fun p hp => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · exact congrArg (officialDiffeomorph N) (hb (faceDiffeomorph W p)
        (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    · exact congrArg (officialDiffeomorph N) (ht (faceDiffeomorph W' p)
        (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    · exact congrArg (officialDiffeomorph N) (hi (sideDiffeomorph X p)
        (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    · exact congrArg (officialDiffeomorph N) (ho (sideDiffeomorph Y p)
        (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))))

end Published2.Links.CornerBordism

end
