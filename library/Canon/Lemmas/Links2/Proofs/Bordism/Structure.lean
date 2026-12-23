/-
Oriented bordisms of the proofs and official oriented bordisms, in every dimension.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Oriented bordisms

`Canon.Bordism X Y` and the official `BordismB M N` are the same notion in every dimension: a
compact oriented manifold with collars of its two ends.  They differ in the order of the factors of
a collar, `M × [0, ∞)` or `[0, ∞) × M`, hence in the model space of the charts and, for ends of odd
dimension, in the sign of the orientation.

## Main definitions

* `Published2.Links.Bordism.officialEquiv`: the bijection between the two types of bordisms, which
  keeps the space and the collars.

## Main results

* `Published2.Links.Bordism.official_equiv_iff`: two bordisms are equivalent in the proofs exactly
  when the official bordisms are.
* `Published2.Links.Bordism.preservesAt_officialPoint_iff`: the official orientations are preserved
  by the same maps.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.Bordism

/-! ### The sign of the exchange of the factors of a collar -/

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The orientation `o` with the sign `(-1) ^ m`: it is `o` when `m` is even and the opposite
orientation when `m` is odd. -/
def signed (m : ℕ) (o : Manifold.Orientation I M) : Manifold.Orientation I M :=
  if Even m then o else -o

/-- An even sign changes nothing. -/
theorem signed_of_even {m : ℕ} (h : Even m) (o : Manifold.Orientation I M) : signed m o = o :=
  if_pos h

/-- An odd sign reverses the orientation. -/
theorem signed_of_odd {m : ℕ} (h : Odd m) (o : Manifold.Orientation I M) : signed m o = -o :=
  if_neg (Nat.not_even_iff_odd.2 h)

/-- Changing the sign twice gives the orientation back. -/
@[simp] theorem signed_signed (m : ℕ) (o : Manifold.Orientation I M) :
    signed m (signed m o) = o := by
  rcases Nat.even_or_odd m with h | h
  · simp only [signed_of_even h]
  · simp only [signed_of_odd h, Manifold.Orientation.neg_neg]

/-- The sign commutes with reversal. -/
theorem signed_neg (m : ℕ) (o : Manifold.Orientation I M) : signed m (-o) = -signed m o := by
  rcases Nat.even_or_odd m with h | h
  · simp only [signed_of_even h]
  · simp only [signed_of_odd h]

/-- A map preserves two orientations at a point exactly when it preserves them after both have got
one sign. -/
theorem preservesAt_signed_iff (m : ℕ) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} {x : M} :
    (signed m o).PreservesAt (signed m o') f x ↔ o.PreservesAt o' f x := by
  rcases Nat.even_or_odd m with h | h
  · simp only [signed_of_even h]
  · simp only [signed_of_odd h, Manifold.Orientation.preservesAt_neg_neg_iff]

/-- A map preserves two orientations exactly when it preserves them after both have got one
sign. -/
theorem preserves_signed_iff (m : ℕ) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} :
    (signed m o).Preserves (signed m o') f ↔ o.Preserves o' f :=
  forall_congr' fun _ => preservesAt_signed_iff m

end Signed

open BordismB (halfLine)
open BordismB.ClosedOrientedManifold (ofOther)
open Unoriented.BordismB (collarCoords collarCoords_inr_zero collarHomeomorph OverCollarModel
  contMDiffOn_collarHomeomorph_symm contMDiffOn_collarHomeomorph_symm_symm
  chartAt_mem_collarHomeomorph_source image_swap_zero)

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {X Y : Canon.ClosedOrientedManifold m}

/-- Moving the half line of a collar from the first to the second place changes the product
orientation by the sign `(-1) ^ m`. -/
theorem preserves_swap_signed (M : BordismB.ClosedOrientedManifold m) :
    (halfLine.prod M.orientation).Preserves (signed m (M.orientation.prod halfLine))
      Prod.swap := by
  rcases Nat.even_or_odd m with h | h
  · rw [signed_of_even h]
    exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using h)
  · rw [signed_of_odd h]
    exact Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simpa using h)

/-- Moving the half line of a collar from the second to the first place changes the product
orientation by the sign `(-1) ^ m`. -/
theorem preserves_swap_signed_symm (M : BordismB.ClosedOrientedManifold m) :
    (M.orientation.prod halfLine).Preserves (signed m (halfLine.prod M.orientation))
      Prod.swap := by
  rcases Nat.even_or_odd m with h | h
  · rw [signed_of_even h]
    exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using h)
  · rw [signed_of_odd h]
    exact Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simpa using h)

/-- The collar orientation of the proofs is the product with the half line second. -/
theorem toOther_prod_halfLine (M : BordismB.ClosedOrientedManifold m) :
    (M.orientation.prod halfLine).toOther = M.toOther.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine]
  rfl

/-! ### From the proofs to the official bordisms -/

/-- A collar with the half line second, read with the half line first. -/
theorem preserves_comp_swap {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) W]
    [IsManifold (Canon.collarModel m) 1 W] {o : Manifold.Orientation (Canon.collarModel m) W}
    {c : M.carrier × EuclideanHalfSpace 1 → W}
    (hc : IsLocalDiffeomorph (Canon.collarModel m) (Canon.collarModel m) ∞ c)
    (ho : (M.orientation.prod halfLine).Preserves o c) :
    (halfLine.prod M.orientation).Preserves (signed m o) (c ∘ Prod.swap) := fun x =>
  ((preserves_signed_iff m).2 ho _).comp (preserves_swap_signed M x)
    (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) M.carrier ∞).mdifferentiable
      (by simp) _)

/-- The official orientation of the manifold of a bordism of the proofs: the same orientation with
the sign `(-1) ^ m`. -/
abbrev officialOrientation (W : Canon.Bordism X Y) :
    Manifold.Orientation (𝓡∂ (m + 1))
      (Manifold.EuclideanProdOverHalfSpace (collarCoords m) (collarCoords_inr_zero m)
        W.carrier) :=
  Manifold.ModelChange.orientation
    (Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m) (collarCoords_inr_zero m)
      1 _)
    (signed m (Manifold.Orientation.ofOther W.orientation))

/-- A bordism of the proofs as an official bordism: the same space, charted over the half-space, and
the same collars, with the half line as the first factor. -/
@[reducible]
def official (W : Canon.Bordism X Y) : BordismB (ofOther X) (ofOther Y) where
  carrier := Manifold.EuclideanProdOverHalfSpace (collarCoords m) (collarCoords_inr_zero m)
    W.carrier
  orientation := officialOrientation W
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) X.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m)
          (collarCoords_inr_zero m) W.carrier ∞).isLocalDiffeomorph _)
  injective_inCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_inCollar.injective.comp Prod.swap_injective)
  preserves_inCollar := by
    have h : ((ofOther X).orientation.prod halfLine).Preserves
        (Manifold.Orientation.ofOther W.orientation) W.inCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationPreserving_inCollar
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) X.carrier
          ∞).mdifferentiable (by simp)))).2
      (preserves_comp_swap W.isLocalDiffeomorph_inCollar h)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) Y.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m)
          (collarCoords_inr_zero m) W.carrier ∞).isLocalDiffeomorph _)
  injective_outCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_outCollar.injective.comp Prod.swap_injective)
  reverses_outCollar := by
    have h : ((ofOther Y).orientation.prod halfLine).Preserves
        (-Manifold.Orientation.ofOther W.orientation) W.outCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationReversing_outCollar
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) Y.carrier
          ∞).mdifferentiable (by simp)))).2 ?_
    have h' := preserves_comp_swap W.isLocalDiffeomorph_outCollar h
    rwa [signed_neg] at h'
  disjoint_range := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_collars
  boundary_eq := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, W.boundary_eq, image_union]
    simp only [image_comp, ← image_swap_zero, ← image_comp Prod.swap, Prod.swap_swap_eq, image_id]

/-! ### From the official bordisms to the proofs -/

/-- A collar with the half line first, read with the half line second. -/
theorem preserves_comp_swap_symm {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) W} {c : EuclideanHalfSpace 1 × M.carrier → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (ho : (halfLine.prod M.orientation).Preserves o c) :
    (M.orientation.prod halfLine).Preserves (signed m o) (c ∘ Prod.swap) := fun x =>
  ((preserves_signed_iff m).2 ho _).comp (preserves_swap_signed_symm M x)
    (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp) _)

/-- The orientation of the manifold of an official bordism in the proofs: the same orientation with
the sign `(-1) ^ m`. -/
abbrev ofOfficialOrientation (W : BordismB M N) :
    Manifold.Orientation (Canon.collarModel m) (OverCollarModel (m := m) W.carrier) :=
  Manifold.ModelChange.orientation (contMDiffOn_collarHomeomorph_symm m 1)
    (contMDiffOn_collarHomeomorph_symm_symm m 1) (signed m W.orientation)

/-- An official bordism as a bordism of the proofs: the same space, charted over `ℝᵐ × [0, ∞)`, and
the same collars, with the half line as the second factor. -/
@[reducible]
def ofOfficial (W : BordismB M N) : Canon.Bordism M.toOther N.toOther where
  carrier := OverCollarModel (m := m) W.carrier
  orientation := (ofOfficialOrientation W).toOther
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isOpenEmbedding_inCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_inCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isOpenEmbedding_outCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_outCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isOrientationPreserving_inCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.preserves_toOther_iff]
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1)
          ∞).mdifferentiable (by simp)))).2
      (preserves_comp_swap_symm W.isLocalDiffeomorph_inCollar W.preserves_inCollar)
  isOrientationReversing_outCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.reverses_toOther_iff]
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1)
          ∞).mdifferentiable (by simp)))).2 ?_
    have h := preserves_comp_swap_symm W.isLocalDiffeomorph_outCollar W.reverses_outCollar
    rwa [signed_neg] at h
  disjoint_collars := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_range
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_collarHomeomorph_symm m 1)
      (contMDiffOn_collarHomeomorph_symm_symm m 1) one_ne_zero W.carrier _, W.boundary_eq,
      image_union]
    simp only [image_comp, image_swap_zero]

/-! ### The round trips -/

/-- Following a chart by a homeomorphism of the model spaces and then by its inverse gives the chart
back. -/
theorem trans_trans_symm {P H H' : Type*} [TopologicalSpace P] [TopologicalSpace H]
    [TopologicalSpace H'] (e : OpenPartialHomeomorph P H) (ψ : H ≃ₜ H') :
    (e ≫ₕ ψ.toOpenPartialHomeomorph) ≫ₕ ψ.symm.toOpenPartialHomeomorph = e := by
  rw [OpenPartialHomeomorph.trans_assoc, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.self_trans_symm, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_refl]

/-- Changing the model space along a homeomorphism and then along its inverse gives the charts
back. -/
theorem chartedSpace_modelChange_symm {P H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace P] [cs : ChartedSpace H P] (ψ : H ≃ₜ H')
    (h : ∀ x : P, chartAt H x x ∈ ψ.toOpenPartialHomeomorph.source)
    (h' : ∀ x : Manifold.ModelChange ψ.toOpenPartialHomeomorph P h,
      chartAt H' x x ∈ ψ.symm.toOpenPartialHomeomorph.source) :
    Manifold.ModelChange.instChartedSpace ψ.symm.toOpenPartialHomeomorph
      (Manifold.ModelChange ψ.toOpenPartialHomeomorph P h) h' = cs := by
  ext1
  · ext e
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact (congrArg (· ∈ cs.atlas) (trans_trans_symm e ψ)).mpr he
    · intro he
      exact ⟨_, ⟨e, he, rfl⟩, trans_trans_symm e ψ⟩
  · funext x
    exact trans_trans_symm _ ψ

section Heq

variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] {cs cs' : ChartedSpace H P}
  {hm : @IsManifold ℝ _ E _ _ H _ I 1 P _ cs} {hm' : @IsManifold ℝ _ E _ _ H _ I 1 P _ cs'}
  {o : @Manifold.Orientation E _ _ H _ I P _ cs hm}
  {o' : @Manifold.Orientation E _ _ H _ I P _ cs' hm'}

/-- Orientations for two equal atlases are equal if the identity preserves them. -/
theorem orientation_heq (h : cs' = cs)
    (hid : @Manifold.Orientation.Preserves E _ _ H _ I P _ cs' hm' E _ _ H _ I P _ cs hm o' o id) :
    o' ≍ o := by
  subst h
  exact heq_of_eq (hid.eq_left fun x => o.preservesAt_id x)

/-- Orientations of the proofs for two equal atlases are equal if the identity preserves them. -/
theorem toOther_heq [FiniteDimensional ℝ E] (h : cs' = cs)
    (hid : @Manifold.Orientation.Preserves E _ _ H _ I P _ cs' hm' E _ _ H _ I P _ cs hm o' o id) :
    @Manifold.Orientation.toOther E _ _ _ H _ I P _ cs' hm' o' ≍
      @Manifold.Orientation.toOther E _ _ _ H _ I P _ cs hm o := by
  subst h
  exact heq_of_eq (congrArg Manifold.Orientation.toOther
    (hid.eq_left fun x => o.preservesAt_id x))

end Heq

/-- Two bordisms of the proofs with the same data are equal. -/
theorem bordism_ext {W V : Canon.Bordism X Y} (hA : W.carrier = V.carrier)
    (ht : W.topologicalSpace ≍ V.topologicalSpace) (hc : W.chartedSpace ≍ V.chartedSpace)
    (ho : W.orientation ≍ V.orientation) (hi : W.inCollar ≍ V.inCollar)
    (hj : W.outCollar ≍ V.outCollar) : W = V := by
  cases W
  cases V
  rw [Canon.Bordism.mk.injEq]
  exact ⟨hA, ht, hc, ho, hi, hj⟩

/-- Two official bordisms with the same data are equal. -/
theorem bordismB_ext {W V : BordismB M N} (hA : W.carrier = V.carrier)
    (ht : W.topologicalSpace ≍ V.topologicalSpace) (hc : W.chartedSpace ≍ V.chartedSpace)
    (ho : W.orientation ≍ V.orientation) (hi : W.inCollar ≍ V.inCollar)
    (hj : W.outCollar ≍ V.outCollar) : W = V := by
  cases W
  cases V
  rw [BordismB.mk.injEq]
  exact ⟨hA, ht, hc, ho, hi, hj⟩

/-- Reading a bordism of the proofs officially and back changes nothing. -/
theorem ofOfficial_official (W : Canon.Bordism X Y) : ofOfficial (official W) = W := by
  have hc := chartedSpace_modelChange_symm (P := W.carrier) (collarHomeomorph m)
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine bordism_ext (W := ofOfficial (official W)) (V := W) rfl HEq.rfl (heq_of_eq hc) ?_
    HEq.rfl HEq.rfl
  refine toOther_heq (P := W.carrier) (cs := W.chartedSpace)
    (o := Manifold.Orientation.ofOther W.orientation)
    (o' := ofOfficialOrientation (official W)) hc ?_
  have h₁ := Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm m 1)
    (contMDiffOn_collarHomeomorph_symm_symm m 1)
    (h := chartAt_mem_collarHomeomorph_source (official W).carrier)
    (signed m (officialOrientation W))
  have h₂ := (preserves_signed_iff m).2 (Manifold.ModelChange.preserves_equiv_symm
    (Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m) (collarCoords_inr_zero m)
      1 _) (h := Manifold.chartAt_mem_source_euclideanProdHalfSpace (collarCoords m)
        (collarCoords_inr_zero m) _) (signed m (Manifold.Orientation.ofOther W.orientation)))
  rw [signed_signed] at h₂
  exact fun x => (h₂ x).comp (h₁ x)
    ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
      W.carrier ∞).symm.mdifferentiable (by simp) _)
    ((OverCollarModel.diffeomorph (official W).carrier).symm.mdifferentiable (by simp) _)

/-- Reading an official bordism in the proofs and back changes nothing. -/
theorem official_ofOfficial (W : BordismB M N) : official (ofOfficial W) = W := by
  have hc := chartedSpace_modelChange_symm (P := W.carrier) (collarHomeomorph m).symm
    (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine bordismB_ext (W := official (ofOfficial W)) (V := W) rfl HEq.rfl (heq_of_eq hc) ?_
    HEq.rfl HEq.rfl
  refine orientation_heq (P := W.carrier) (cs := W.chartedSpace) (o := W.orientation)
    (o' := (official (ofOfficial W)).orientation) hc ?_
  have h₁ := Manifold.ModelChange.preserves_equiv_symm
    (Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m) (collarCoords_inr_zero m)
      1 _) (h := Manifold.chartAt_mem_source_euclideanProdHalfSpace (collarCoords m)
        (collarCoords_inr_zero m) _) (signed m (ofOfficialOrientation W))
  have h₂ := (preserves_signed_iff m).2 (Manifold.ModelChange.preserves_equiv_symm
    (contMDiffOn_collarHomeomorph_symm m 1) (contMDiffOn_collarHomeomorph_symm_symm m 1)
    (h := chartAt_mem_collarHomeomorph_source W.carrier) (signed m W.orientation))
  rw [signed_signed] at h₂
  exact fun x => (h₂ x).comp (h₁ x)
    ((OverCollarModel.diffeomorph W.carrier).symm.mdifferentiable (by simp) _)
    ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
      (ofOfficial W).carrier ∞).symm.mdifferentiable (by simp) _)

/-- **Oriented bordisms.**  The bordisms of the proofs from `X` to `Y` are in bijection with the
official bordisms from `X` to `Y`.  The bijection keeps the space and the collars; the half line
moves to the first place, and the orientation gets the sign `(-1) ^ m`, for ends of dimension
`m`. -/
@[simps] def officialEquiv : Canon.Bordism X Y ≃ BordismB (ofOther X) (ofOther Y) where
  toFun := official
  invFun := ofOfficial
  left_inv := ofOfficial_official
  right_inv := official_ofOfficial

/-! ### Points, maps and equivalence -/

/-- The identity from a bordism of the proofs to the official bordism, as a diffeomorphism. -/
def officialDiffeomorph (W : Canon.Bordism X Y) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯ (official W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
    W.carrier ∞

/-- A point of a bordism of the proofs as a point of the official bordism. -/
def officialPoint (W : Canon.Bordism X Y) : W.carrier ≃ (official W).carrier :=
  (officialDiffeomorph W).toEquiv

/-- The incoming collar of the official bordism is that of the bordism, with the factors
exchanged. -/
theorem official_inCollar (W : Canon.Bordism X Y) (p : EuclideanHalfSpace 1 × X.carrier) :
    (official W).inCollar p = officialPoint W (W.inCollar p.swap) :=
  rfl

/-- The outgoing collar of the official bordism is that of the bordism, with the factors
exchanged. -/
theorem official_outCollar (W : Canon.Bordism X Y) (p : EuclideanHalfSpace 1 × Y.carrier) :
    (official W).outCollar p = officialPoint W (W.outCollar p.swap) :=
  rfl

/-- A map of closed manifolds preserves the official orientations exactly when it preserves those of
the proofs. -/
theorem preserves_ofOther_iff {f : X.carrier → Y.carrier} :
    (ofOther X).orientation.Preserves (ofOther Y).orientation f ↔
      Canon.IsOrientationPreserving X.orientation Y.orientation f :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).symm

section Maps

variable {X' Y' : Canon.ClosedOrientedManifold m} {W : Canon.Bordism X Y}
  {V : Canon.Bordism X' Y'} {f : W.carrier → V.carrier} {w : W.carrier}

/-- A map of bordisms that is a local diffeomorphism at a point is one between the official
bordisms. -/
theorem isLocalDiffeomorphAt_officialPoint
    (hf : IsLocalDiffeomorphAt (Canon.collarModel m) (Canon.collarModel m) ∞ f w) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (officialPoint V ∘ f ∘ (officialPoint W).symm) (officialPoint W w) :=
  (((officialDiffeomorph W).symm.isLocalDiffeomorph (officialPoint W w)).comp _ _ (g := f) hf).comp
    _ _ ((officialDiffeomorph V).isLocalDiffeomorph _)

/-- A differentiable map of bordisms preserves the official orientations exactly where it preserves
those of the proofs. -/
theorem preservesAt_officialPoint_iff
    (hd : MDifferentiableAt (Canon.collarModel m) (Canon.collarModel m) f w) :
    (official W).orientation.PreservesAt (official V).orientation
        (officialPoint V ∘ f ∘ (officialPoint W).symm) (officialPoint W w) ↔
      Canon.PreservesOrientationAt W.orientation V.orientation f w :=
  (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
    (((officialDiffeomorph V).mdifferentiable (by simp) _).comp w hd)).trans
      ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).trans
        ((preservesAt_signed_iff m).trans (Manifold.Orientation.preservesAt_iff_other _ _ _ _)))

end Maps

/-- Two bordisms of the proofs are equivalent exactly when the official bordisms are. -/
theorem official_equiv_iff {W V : Canon.Bordism X Y} :
    (official W).Equiv (official V) ↔ W.IsEquivalent V := by
  constructor
  · rintro ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    refine ⟨((officialDiffeomorph W).trans ψ).trans (officialDiffeomorph V).symm, fun w => ?_,
      fun x => ?_, fun y => ?_⟩
    · exact (preservesAt_officialPoint_iff (W := W) (V := V)
        ((((officialDiffeomorph W).trans ψ).trans (officialDiffeomorph V).symm).mdifferentiable
          (by simp) w)).1 (hψ (officialPoint W w))
    · exact (Unoriented.BordismB.eventually_of_strip hε hin x).mono fun p hp =>
        (officialPoint V).injective hp
    · exact (Unoriented.BordismB.eventually_of_strip hδ hout y).mono fun p hp =>
        (officialPoint V).injective hp
  · rintro ⟨φ, hφ, hin, hout⟩
    refine ⟨((officialDiffeomorph W).symm.trans φ).trans (officialDiffeomorph V), fun w => ?_,
      ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := (officialPoint W).surjective w
      exact (preservesAt_officialPoint_iff (W := W) (V := V)
        (φ.mdifferentiable (by simp) w)).2 (hφ w)
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := m) hin
      exact ⟨ε, hε, fun p hp => congrArg (officialPoint V) (he p hp)⟩
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := m) hout
      exact ⟨ε, hε, fun p hp => congrArg (officialPoint V) (he p hp)⟩

end Published2.Links.Bordism

end
