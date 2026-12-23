/-
Oriented bordisms of any dimension in the two parts of the library: the change of model with boundary.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Oriented bordisms in the two parts of the library

A bordism `BordismB M N` between closed oriented `m`-manifolds is charted over the half-space of
dimension `m + 1`, and its collars are parametrised by `[0, ∞) × M`.  A bordism
`Canon.Bordism X Y` is charted over `ℝ^m × [0, ∞)`, and its collars are parametrised by
`X × [0, ∞)`.  The exchange of the factors of a collar multiplies orientations by `(-1)^m`, so a
bordism `W` of the first kind is the bordism `(-1)^m W` of the second kind.

## Main definitions

* `Published.Links.Bordism.signed m o`: the orientation `(-1)^m o`.
* `Published.Links.Bordism.toOther W`: the bordism `(-1)^m W` over the other model.
* `Published.Links.Bordism.ofOther W`: the same in the other direction.

## Main results

* `Published.Links.Bordism.isEquivalent_toOther_iff`: equivalence of bordisms is one relation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published.Links.Bordism

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The orientation `(-1)^m o` of a manifold. -/
def signed (m : ℕ) (o : Manifold.Orientation I M) : Manifold.Orientation I M :=
  if Even m then o else -o

/-- For even `m` the orientation `(-1)^m o` is `o`. -/
theorem signed_of_even {m : ℕ} (hm : Even m) (o : Manifold.Orientation I M) : signed m o = o :=
  if_pos hm

/-- For odd `m` the orientation `(-1)^m o` is the reversed orientation. -/
theorem signed_of_odd {m : ℕ} (hm : Odd m) (o : Manifold.Orientation I M) : signed m o = -o :=
  if_neg (Nat.not_even_iff_odd.2 hm)

/-- The sign can be moved past a reversal. -/
theorem signed_neg (m : ℕ) (o : Manifold.Orientation I M) : signed m (-o) = -signed m o := by
  rcases m.even_or_odd with hm | hm
  · rw [signed_of_even hm, signed_of_even hm]
  · rw [signed_of_odd hm, signed_of_odd hm]

/-- Taking the sign twice changes nothing. -/
@[simp] theorem signed_signed (m : ℕ) (o : Manifold.Orientation I M) :
    signed m (signed m o) = o := by
  rcases m.even_or_odd with hm | hm
  · rw [signed_of_even hm, signed_of_even hm]
  · rw [signed_of_odd hm, signed_of_odd hm, Manifold.Orientation.neg_neg]

/-- A map that preserves two orientations preserves them with the same sign, and conversely, at
each point. -/
theorem preservesAt_signed_iff (m : ℕ) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} {x : M} :
    (signed m o).PreservesAt (signed m o') f x ↔ o.PreservesAt o' f x := by
  rcases m.even_or_odd with hm | hm
  · rw [signed_of_even hm, signed_of_even hm]
  · rw [signed_of_odd hm, signed_of_odd hm]
    exact Manifold.Orientation.preservesAt_neg_neg_iff

/-- A map preserves two orientations exactly when it preserves them with the same sign. -/
theorem preserves_signed_iff (m : ℕ) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} :
    (signed m o).Preserves (signed m o') f ↔ o.Preserves o' f :=
  forall_congr' fun _ => preservesAt_signed_iff m

end Signed

/-! ### The change of model -/

/-- The distribution of the coordinates of `ℝ^m × [0, ∞)` in the half-space of dimension `m + 1`,
the coordinate of the half line first. -/
def coords (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
  (Equiv.sumComm (Fin m) (Fin 1)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))

/-- The half line is the coordinate `0`. -/
theorem coords_inr_zero (m : ℕ) : coords m (Sum.inr 0) = 0 := rfl

/-- The model `ℝ^m × [0, ∞)` as the half-space of dimension `m + 1`. -/
abbrev modelHomeomorph (m : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (m + 1) :=
  Manifold.euclideanProdHalfSpace (coords m) (coords_inr_zero m)

/-- The half-space of dimension `m + 1`, changed into `ℝ^m × [0, ∞)`, is smooth. -/
theorem contMDiffOn_modelHomeomorph_symm (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (m + 1)) (Canon.collarModel m) n
      (modelHomeomorph m).symm.toOpenPartialHomeomorph
      (modelHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  Manifold.contMDiffOn_euclideanProdHalfSpace_symm (coords m) (coords_inr_zero m) n _

/-- The model `ℝ^m × [0, ∞)`, changed into the half-space of dimension `m + 1`, is smooth. -/
theorem contMDiffOn_modelHomeomorph (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (Canon.collarModel m) (𝓡∂ (m + 1)) n
      (modelHomeomorph m).symm.toOpenPartialHomeomorph.symm
      (modelHomeomorph m).symm.toOpenPartialHomeomorph.target :=
  Manifold.contMDiffOn_euclideanProdHalfSpace (coords m) (coords_inr_zero m) n _

section Space

variable (m : ℕ) (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (m + 1)) P]

/-- The change of model is defined everywhere. -/
theorem chartAt_mem_source (x : P) :
    chartAt (EuclideanHalfSpace (m + 1)) x x ∈
      (modelHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A manifold with boundary over the half-space, charted over `ℝ^m × [0, ∞)` instead. -/
abbrev OverProduct : Type :=
  Manifold.ModelChange (modelHomeomorph m).symm.toOpenPartialHomeomorph P (chartAt_mem_source m P)

/-- Over `ℝ^m × [0, ∞)` the manifold is still smooth. -/
instance OverProduct.instIsManifold [IsManifold (𝓡∂ (m + 1)) ∞ P] :
    IsManifold (Canon.collarModel m) ∞ (OverProduct m P) :=
  Manifold.ModelChange.isManifold (𝓡∂ (m + 1)) (Canon.collarModel m)
    (contMDiffOn_modelHomeomorph_symm m ∞) (contMDiffOn_modelHomeomorph m ∞) P _

/-- The identity onto the manifold over `ℝ^m × [0, ∞)`. -/
def OverProduct.diffeomorph [IsManifold (𝓡∂ (m + 1)) ∞ P] :
    P ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ OverProduct m P :=
  Manifold.ModelChange.diffeomorph (𝓡∂ (m + 1)) (Canon.collarModel m)
    (contMDiffOn_modelHomeomorph_symm m ∞) (contMDiffOn_modelHomeomorph m ∞) P _

/-- The orientation of the manifold over `ℝ^m × [0, ∞)`. -/
abbrev OverProduct.orientation [IsManifold (𝓡∂ (m + 1)) ∞ P]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) P) :
    Manifold.Orientation (Canon.collarModel m) (OverProduct m P) :=
  Manifold.ModelChange.orientation (contMDiffOn_modelHomeomorph_symm m 1)
    (contMDiffOn_modelHomeomorph m 1) o

end Space

/-! ### The orientations of collars -/

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The exchange of the factors of a collar multiplies the orientations by `(-1)^m`. -/
theorem preserves_swap (M : BordismB.ClosedOrientedManifold m) :
    (M.orientation.prod BordismB.halfLine).Preserves
      (signed m (BordismB.halfLine.prod M.orientation)) Prod.swap := by
  rcases m.even_or_odd with hm | hm
  · rw [signed_of_even hm]
    exact M.orientation.preserves_prod_swap_of_even _ (by simpa using hm)
  · rw [signed_of_odd hm]
    exact M.orientation.reverses_prod_swap_of_odd _ (by simpa using hm)

/-- A collar with the factors exchanged is differentiable. -/
theorem mdifferentiable_comp_swap {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) P] {c : EuclideanHalfSpace 1 × M.carrier → P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    MDifferentiable ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (m + 1)) (c ∘ Prod.swap) :=
  (hc.mdifferentiable (by simp)).comp
    ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp))

/-- A collar that preserves an orientation `o` preserves `(-1)^m o` when its factors are
exchanged. -/
theorem preserves_comp_swap {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) 1 P]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) P} {c : EuclideanHalfSpace 1 × M.carrier → P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (ho : (BordismB.halfLine.prod M.orientation).Preserves o c) :
    (M.orientation.prod BordismB.halfLine).Preserves (signed m o) (c ∘ Prod.swap) := fun x =>
  ((preserves_signed_iff m).2 ho _).comp (preserves_swap M x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp) _)

/-- The collar orientation of the other part of the library is the product with the manifold first. -/
theorem toOther_prod_halfLine (M : BordismB.ClosedOrientedManifold m) :
    (M.orientation.prod BordismB.halfLine).toOther = M.toOther.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine]
  rfl

/-! ### Bordisms over the other model -/

/-- The part `t = 0` of a collar, with the factors exchanged. -/
theorem image_swap_zero (X : Type*) :
    Prod.swap '' {p : X × EuclideanHalfSpace 1 | p.2 = 0} =
      {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0} := by
  rw [image_swap_eq_preimage_swap]
  ext ⟨t, x⟩
  exact ⟨fun ht => by rw [show t = 0 from ht]; rfl, fun ht => Subtype.ext (by
    ext i; rw [Fin.fin_one_eq_zero i]; exact ht)⟩

/-- The bordism `(-1)^m W`, over the model `ℝ^m × [0, ∞)` and with the factors of the collars
exchanged. -/
@[reducible]
def toOther (W : BordismB M N) : Canon.Bordism M.toOther N.toOther where
  carrier := OverProduct m W.carrier
  orientation := (OverProduct.orientation m W.carrier (signed m W.orientation)).toOther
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
        ((OverProduct.diffeomorph m W.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverProduct.diffeomorph m W.carrier).isLocalDiffeomorph _)
  isOrientationPreserving_inCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.preserves_toOther_iff]
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _ (mdifferentiable_comp_swap
      W.isLocalDiffeomorph_inCollar)).2 (preserves_comp_swap W.isLocalDiffeomorph_inCollar
        W.preserves_inCollar)
  isOrientationReversing_outCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.reverses_toOther_iff]
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _ (mdifferentiable_comp_swap
      W.isLocalDiffeomorph_outCollar)).2 ?_
    unfold Manifold.Orientation.Reverses
    rw [← signed_neg]
    exact preserves_comp_swap W.isLocalDiffeomorph_outCollar W.reverses_outCollar
  disjoint_collars := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_range
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_modelHomeomorph_symm m 1)
      (contMDiffOn_modelHomeomorph m 1) one_ne_zero W.carrier _, W.boundary_eq, image_union]
    simp only [image_comp, image_swap_zero]

/-- The identity from a bordism to the same bordism over the other model. -/
def toOtherDiffeomorph (W : BordismB M N) :
    W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ (toOther W).carrier :=
  OverProduct.diffeomorph m W.carrier

/-! ### Bordisms over the other model, read over the half-space -/

/-- A manifold over `ℝ^m × [0, ∞)`, charted over the half-space instead. -/
abbrev OverHalfSpace (m : ℕ) (P : Type) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) P] : Type :=
  Manifold.EuclideanProdOverHalfSpace (coords m) (coords_inr_zero m) P

/-- The orientation of the manifold over the half-space. -/
abbrev OverHalfSpace.orientation (m : ℕ) (P : Type) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) P]
    [IsManifold (Canon.collarModel m) ∞ P] (o : Manifold.Orientation (Canon.collarModel m) P) :
    Manifold.Orientation (𝓡∂ (m + 1)) (OverHalfSpace m P) :=
  Manifold.ModelChange.orientation
    (Manifold.contMDiffOn_euclideanProdHalfSpace (coords m) (coords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (coords m) (coords_inr_zero m) 1 _) o

/-- The exchange of the factors of a collar multiplies the orientations by `(-1)^m`, in the other
direction. -/
theorem preserves_swap_symm (M : BordismB.ClosedOrientedManifold m) :
    (BordismB.halfLine.prod M.orientation).Preserves
      (signed m (M.orientation.prod BordismB.halfLine)) Prod.swap := by
  rcases m.even_or_odd with hm | hm
  · rw [signed_of_even hm]
    exact BordismB.halfLine.preserves_prod_swap_of_even _ (by simpa using hm)
  · rw [signed_of_odd hm]
    exact BordismB.halfLine.reverses_prod_swap_of_odd _ (by simpa using hm)

/-- A collar with the manifold first, read with the half line first: it preserves `(-1)^m o` if it
preserved `o`. -/
theorem preserves_comp_swap_symm {P : Type} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) P]
    [IsManifold (Canon.collarModel m) 1 P] {o : Manifold.Orientation (Canon.collarModel m) P}
    {c : M.carrier × EuclideanHalfSpace 1 → P}
    (hc : IsLocalDiffeomorph (Canon.collarModel m) (Canon.collarModel m) ∞ c)
    (ho : (M.orientation.prod BordismB.halfLine).Preserves o c) :
    (BordismB.halfLine.prod M.orientation).Preserves (signed m o) (c ∘ Prod.swap) := fun x =>
  ((preserves_signed_iff m).2 ho _).comp (preserves_swap_symm M x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) M.carrier ∞).mdifferentiable
      (by simp) _)

/-- A bordism over the model `ℝ^m × [0, ∞)` as the bordism `(-1)^m W` over the half-space. -/
@[reducible]
def ofOther (W : Canon.Bordism M.toOther N.toOther) : BordismB M N where
  carrier := OverHalfSpace m W.carrier
  orientation :=
    OverHalfSpace.orientation m W.carrier (signed m (Manifold.Orientation.ofOther W.orientation))
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) M.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (coords m) (coords_inr_zero m)
          W.carrier ∞).isLocalDiffeomorph _)
  injective_inCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_inCollar.injective.comp Prod.swap_injective)
  preserves_inCollar := by
    have h : (M.orientation.prod BordismB.halfLine).Preserves
        (Manifold.Orientation.ofOther W.orientation) W.inCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationPreserving_inCollar
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) M.carrier
          ∞).mdifferentiable (by simp)))).2
      (preserves_comp_swap_symm W.isLocalDiffeomorph_inCollar h)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) N.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (coords m) (coords_inr_zero m)
          W.carrier ∞).isLocalDiffeomorph _)
  injective_outCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_outCollar.injective.comp Prod.swap_injective)
  reverses_outCollar := by
    have h : (N.orientation.prod BordismB.halfLine).Preserves
        (-Manifold.Orientation.ofOther W.orientation) W.outCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationReversing_outCollar
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) N.carrier
          ∞).mdifferentiable (by simp)))).2 ?_
    unfold Manifold.Orientation.Reverses
    rw [← signed_neg]
    exact preserves_comp_swap_symm W.isLocalDiffeomorph_outCollar h
  disjoint_range := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_collars
  boundary_eq := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, W.boundary_eq, image_union]
    simp only [image_comp]
    have h : ∀ X : Type, (Prod.swap '' {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0}) =
        {p : X × EuclideanHalfSpace 1 | p.2 = 0} := fun X => by
      rw [← image_swap_zero, image_image]
      simp
    simp only [h]

/-- The identity from a bordism over the other model to the same bordism over the half-space. -/
def ofOtherDiffeomorph (W : Canon.Bordism M.toOther N.toOther) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯ (ofOther W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph (coords m) (coords_inr_zero m) W.carrier ∞

/-! ### Equivalent bordisms -/

/-- The identity from a bordism over the other model to the half-space and back. -/
def roundTrip (W : Canon.Bordism M.toOther N.toOther) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel m, Canon.collarModel m⟯ (toOther (ofOther W)).carrier :=
  (ofOtherDiffeomorph W).trans (toOtherDiffeomorph (ofOther W))

/-- A bordism over the other model is equivalent to itself read over the half-space and back. -/
theorem isEquivalent_toOther_ofOther (W : Canon.Bordism M.toOther N.toOther) :
    W.IsEquivalent (toOther (ofOther W)) := by
  refine ⟨roundTrip W, ?_, fun _ => .rfl, fun _ => .rfl⟩
  rw [← Manifold.Orientation.toOther_ofOther W.orientation]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  have h₁ := Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_euclideanProdHalfSpace (coords m) (coords_inr_zero m) 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (coords m) (coords_inr_zero m) 1 _)
      (h := Manifold.chartAt_mem_source_euclideanProdHalfSpace _ _ W.carrier)
      (signed m (Manifold.Orientation.ofOther W.orientation))
  have h₂ := Manifold.ModelChange.preserves_equiv (contMDiffOn_modelHomeomorph_symm m 1)
      (contMDiffOn_modelHomeomorph m 1) (h := chartAt_mem_source m (ofOther W).carrier)
      (signed m (ofOther W).orientation)
  rw [← preserves_signed_iff m, signed_signed] at h₁
  exact (h₂ _).comp (h₁ x) ((toOtherDiffeomorph (ofOther W)).mdifferentiable (by simp) _)
    ((ofOtherDiffeomorph W).mdifferentiable (by simp) _)

/-- Over a compact manifold, a property holds near every point of the end of a collar exactly when
it holds for all small values of the half-line coordinate. -/
theorem forall_eventually_zero_iff {X : Type} [TopologicalSpace X] [CompactSpace X]
    {P : X × EuclideanHalfSpace 1 → Prop} :
    (∀ x, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), P p) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X, p.1.1 0 < ε → P p.swap := by
  constructor
  · intro h
    obtain ⟨ε, hε, hU⟩ := Canon.Manifold.exists_collar_subset (M := X) continuous_id
      (isOpen_interior (s := {p | P p})) fun x => mem_interior_iff_mem_nhds.2 (h x)
    exact ⟨ε, hε, fun p hp => interior_subset (hU p.2 p.1 hp)⟩
  · rintro ⟨ε, hε, h⟩ x
    filter_upwards [(Canon.Manifold.continuous_halfLineCoord.comp
      continuous_snd).continuousAt.eventually_lt continuousAt_const
        (show Canon.Manifold.halfLineCoord ((x, (0 : EuclideanHalfSpace 1)).2) < ε by simpa)]
      with p hp
    exact h p.swap hp

/-- The identity onto the bordism over the other model preserves the orientations with sign. -/
theorem preserves_toOtherDiffeomorph (W : BordismB M N) :
    (signed m W.orientation).Preserves
      (Manifold.Orientation.ofOther (toOther W).orientation) (toOtherDiffeomorph W) :=
  Manifold.ModelChange.preserves_equiv (contMDiffOn_modelHomeomorph_symm m 1)
    (contMDiffOn_modelHomeomorph m 1) _

/-- The identity back from the bordism over the other model preserves the orientations with
sign. -/
theorem preserves_toOtherDiffeomorph_symm (W : BordismB M N) :
    (Manifold.Orientation.ofOther (toOther W).orientation).Preserves
      (signed m W.orientation) (toOtherDiffeomorph W).symm :=
  Manifold.ModelChange.preserves_equiv_symm (h := chartAt_mem_source m W.carrier)
    (contMDiffOn_modelHomeomorph_symm m 1) (contMDiffOn_modelHomeomorph m 1)
    (signed m W.orientation)

/-- **Equivalence of bordisms** is the same relation in both parts of the library: two bordisms are equivalent
exactly when they are so over the other model. -/
theorem isEquivalent_toOther_iff {W V : BordismB M N} :
    (toOther W).IsEquivalent (toOther V) ↔ W.Equiv V := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  constructor
  · rintro ⟨φ, hφ, hin, hout⟩
    refine ⟨(toOtherDiffeomorph W).trans (φ.trans (toOtherDiffeomorph V).symm), ?_, ?_, ?_⟩
    · refine (preserves_signed_iff m).1 fun x => ?_
      exact ((preserves_toOtherDiffeomorph_symm V _).comp
        ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ _)
        ((toOtherDiffeomorph V).symm.mdifferentiable hn _) (φ.mdifferentiable hn _)).comp
        (preserves_toOtherDiffeomorph W x)
        ((φ.trans (toOtherDiffeomorph V).symm).mdifferentiable hn _)
        ((toOtherDiffeomorph W).mdifferentiable hn _)
    · obtain ⟨ε, hε, h⟩ := forall_eventually_zero_iff.1 hin
      exact ⟨ε, hε, fun p hp => ((toOtherDiffeomorph V).symm_apply_eq).2 (h p hp)⟩
    · obtain ⟨ε, hε, h⟩ := forall_eventually_zero_iff.1 hout
      exact ⟨ε, hε, fun p hp => ((toOtherDiffeomorph V).symm_apply_eq).2 (h p hp)⟩
  · rintro ⟨ψ, hψ, ⟨ε, hε, hin⟩, δ, hδ, hout⟩
    refine ⟨(toOtherDiffeomorph W).symm.trans (ψ.trans (toOtherDiffeomorph V)), ?_, ?_, ?_⟩
    · refine (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 fun x => ?_
      exact ((preserves_toOtherDiffeomorph V _).comp ((preserves_signed_iff m).2 hψ _)
        ((toOtherDiffeomorph V).mdifferentiable hn _) (ψ.mdifferentiable hn _)).comp
        (preserves_toOtherDiffeomorph_symm W x)
        ((ψ.trans (toOtherDiffeomorph V)).mdifferentiable hn _)
        ((toOtherDiffeomorph W).symm.mdifferentiable hn _)
    · exact forall_eventually_zero_iff.2 ⟨ε, hε, fun p hp => congrArg (toOtherDiffeomorph V)
        (hin p hp)⟩
    · exact forall_eventually_zero_iff.2 ⟨δ, hδ, fun p hp => congrArg (toOtherDiffeomorph V)
        (hout p hp)⟩

end Published.Links.Bordism
