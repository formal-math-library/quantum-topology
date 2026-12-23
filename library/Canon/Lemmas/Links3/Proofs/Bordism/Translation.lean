/-
Collared oriented bordisms of the proofs as official bordisms, in every dimension.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Bordism.Unoriented.CollarModel

/-!
# Oriented bordisms of the two parts of the library, in every dimension

`Canon.Bordism X Y` and the official `BordismB M N` carry the same data.  The first is charted over
`ℝᵈ × [0, ∞)` and its collars start from `X × [0, ∞)`; the second is charted over the half-space of
dimension `d + 1` and its collars start from `[0, ∞) × M`.  Exchanging the factors of a collar has
the sign `(-1) ^ d`, so the orientation of the bordism is kept for even `d` and reversed for odd
`d`.

## Main definitions

* `Published3.Links.OrientedBordism.twist d o`: the orientation `o` with the sign `(-1) ^ d`.
* `Published3.Links.OrientedBordism.official W`: a bordism of the proofs as an official one, on the
  same points; `officialDiffeomorph W` is the identity.
* `Published3.Links.OrientedBordism.ofOfficial W`: the way back, with `ofOfficialDiffeomorph W`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Published3.Links.OrientedBordism

open BordismB (ClosedOrientedManifold halfLine)
open Unoriented.BordismB (collarCoords collarCoords_inr_zero OverCollarModel
  contMDiffOn_collarHomeomorph_symm contMDiffOn_collarHomeomorph_symm_symm image_swap_zero)

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]

/-- The orientation `o` for even `d`, the reversed orientation for odd `d`. -/
def twist (d : ℕ) (o : Manifold.Orientation I P) : Manifold.Orientation I P :=
  if Even d then o else -o

/-- In even dimension nothing changes. -/
theorem twist_of_even {d : ℕ} (h : Even d) (o : Manifold.Orientation I P) : twist d o = o :=
  if_pos h

/-- In odd dimension the orientation is reversed. -/
theorem twist_of_odd {d : ℕ} (h : Odd d) (o : Manifold.Orientation I P) : twist d o = -o :=
  if_neg (Nat.not_even_iff_odd.2 h)

/-- Reversal is an involution. -/
theorem neg_neg_orientation (o : Manifold.Orientation I P) : -(-o) = o :=
  Manifold.Orientation.ext fun x => neg_neg (o.toFun x)

/-- The sign commutes with reversal. -/
theorem twist_neg (d : ℕ) (o : Manifold.Orientation I P) : twist d (-o) = -twist d o := by
  unfold twist
  split_ifs <;> rfl

/-- The sign applied twice changes nothing. -/
theorem twist_twist (d : ℕ) (o : Manifold.Orientation I P) : twist d (twist d o) = o := by
  unfold twist
  split_ifs
  · rfl
  · exact neg_neg_orientation o

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P' : Type*} [TopologicalSpace P'] [ChartedSpace H' P'] [IsManifold I' 1 P']

/-- A map preserves two orientations exactly when it preserves them with the same sign. -/
theorem preserves_twist_twist_iff (d : ℕ) {o : Manifold.Orientation I P}
    {o' : Manifold.Orientation I' P'} {f : P → P'} :
    (twist d o).Preserves (twist d o') f ↔ o.Preserves o' f := by
  unfold twist
  split_ifs
  · rfl
  · exact Manifold.Orientation.preserves_neg_neg_iff

/-- Exchanging the two factors of a product multiplies the product orientation by a sign. -/
theorem preserves_swap_twist [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (d : ℕ)
    (o : Manifold.Orientation I P) (o' : Manifold.Orientation I' P')
    (h : finrank ℝ E * finrank ℝ E' = d) :
    (o.prod o').Preserves (twist d (o'.prod o)) Prod.swap := by
  subst h
  unfold twist
  split_ifs with hd
  · exact o.preserves_prod_swap_of_even o' hd
  · exact o.reverses_prod_swap_of_odd o' (Nat.not_even_iff_odd.1 hd)

end Twist

variable {d : ℕ}

/-- The orientation of a collar in the proofs is the product with the closed manifold first. -/
theorem toOther_prod_halfLine (M : ClosedOrientedManifold d) :
    (M.orientation.prod halfLine).toOther = M.toOther.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, BordismB.toOther_halfLine]
  rfl

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
  {o : Manifold.Orientation J P}

/-- A collar with the half line last, read with the half line first. -/
theorem preserves_comp_swap (M : ClosedOrientedManifold d)
    {c : M.carrier × EuclideanHalfSpace 1 → P}
    (hc : IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) J ∞ c)
    (ho : (M.orientation.prod halfLine).Preserves o c) :
    (halfLine.prod M.orientation).Preserves (twist d o) (c ∘ Prod.swap) := fun x =>
  ((preserves_twist_twist_iff d).2 ho _).comp
    (preserves_swap_twist d halfLine M.orientation (by simp) x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 d) (EuclideanHalfSpace 1) M.carrier ∞).mdifferentiable
      (by simp) _)

/-- A collar with the half line first, read with the half line last. -/
theorem preserves_comp_swap' (M : ClosedOrientedManifold d)
    {c : EuclideanHalfSpace 1 × M.carrier → P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 d)) J ∞ c)
    (ho : (halfLine.prod M.orientation).Preserves o c) :
    (M.orientation.prod halfLine).Preserves (twist d o) (c ∘ Prod.swap) := fun x =>
  ((preserves_twist_twist_iff d).2 ho _).comp
    (preserves_swap_twist d M.orientation halfLine (by simp) x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp) _)

end Collar

variable {X Y : Canon.ClosedOrientedManifold d}

/-- The orientation of a bordism of the proofs over the half-space, with the sign `(-1) ^ d`. -/
abbrev officialOrientation (W : Canon.Bordism X Y) : Manifold.Orientation (𝓡∂ (d + 1))
    (Manifold.EuclideanProdOverHalfSpace (collarCoords d) (collarCoords_inr_zero d) W.carrier) :=
  Manifold.ModelChange.orientation
    (Manifold.contMDiffOn_euclideanProdHalfSpace _ (collarCoords_inr_zero d) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm _ (collarCoords_inr_zero d) 1 _)
    (twist d (Manifold.Orientation.ofOther W.orientation))

/-- **A bordism of the proofs as an official bordism**, on the same points: charted over the
half-space, with the half line first in the collars, and with the orientation of sign `(-1) ^ d`. -/
@[reducible]
def official (W : Canon.Bordism X Y) :
    BordismB (ClosedOrientedManifold.ofOther X) (ClosedOrientedManifold.ofOther Y) where
  carrier := Manifold.EuclideanProdOverHalfSpace (collarCoords d) (collarCoords_inr_zero d)
    W.carrier
  orientation := officialOrientation W
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 d) (EuclideanHalfSpace 1) X.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords d) (collarCoords_inr_zero d)
          W.carrier ∞).isLocalDiffeomorph _)
  injective_inCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_inCollar.injective.comp Prod.swap_injective)
  preserves_inCollar := by
    have h : ((ClosedOrientedManifold.ofOther X).orientation.prod halfLine).Preserves
        (Manifold.Orientation.ofOther W.orientation) W.inCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationPreserving_inCollar
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 d) (EuclideanHalfSpace 1) X.carrier
          ∞).mdifferentiable (by simp)))).2
      (preserves_comp_swap _ W.isLocalDiffeomorph_inCollar h)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 d) (EuclideanHalfSpace 1) Y.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords d) (collarCoords_inr_zero d)
          W.carrier ∞).isLocalDiffeomorph _)
  injective_outCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_outCollar.injective.comp Prod.swap_injective)
  reverses_outCollar := by
    have h : ((ClosedOrientedManifold.ofOther Y).orientation.prod halfLine).Preserves
        (-Manifold.Orientation.ofOther W.orientation) W.outCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationReversing_outCollar
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 d) (EuclideanHalfSpace 1) Y.carrier
          ∞).mdifferentiable (by simp)))).2 ?_
    have h' := preserves_comp_swap _ W.isLocalDiffeomorph_outCollar h
    rw [twist_neg] at h'
    exact h'
  disjoint_range := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_collars
  boundary_eq := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, W.boundary_eq, image_union]
    simp only [image_comp, ← image_swap_zero, ← image_comp Prod.swap, Prod.swap_swap_eq, image_id]

/-- The identity from a bordism of the proofs to the same official bordism. -/
def officialDiffeomorph (W : Canon.Bordism X Y) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel d, 𝓡∂ (d + 1)⟯ (official W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords d) (collarCoords_inr_zero d)
    W.carrier ∞

/-- The identity carries the incoming collar to the incoming collar. -/
theorem officialDiffeomorph_inCollar (W : Canon.Bordism X Y) (p : X.Collar) :
    officialDiffeomorph W (W.inCollar p) = (official W).inCollar p.swap :=
  rfl

/-- The identity carries the outgoing collar to the outgoing collar. -/
theorem officialDiffeomorph_outCollar (W : Canon.Bordism X Y) (p : Y.Collar) :
    officialDiffeomorph W (W.outCollar p) = (official W).outCollar p.swap :=
  rfl

/-- The identity preserves the orientation up to the sign `(-1) ^ d`. -/
theorem preserves_officialDiffeomorph (W : Canon.Bordism X Y) :
    (twist d (Manifold.Orientation.ofOther W.orientation)).Preserves (official W).orientation
      (officialDiffeomorph W) :=
  Manifold.ModelChange.preserves_equiv
    (Manifold.contMDiffOn_euclideanProdHalfSpace _ (collarCoords_inr_zero d) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm _ (collarCoords_inr_zero d) 1 _)
    _

variable {M N : ClosedOrientedManifold d}

/-- **An official bordism as a bordism of the proofs**, on the same points: charted over
`ℝᵈ × [0, ∞)`, with the half line last in the collars, and with the orientation of sign
`(-1) ^ d`. -/
@[reducible]
def ofOfficial (W : BordismB M N) : Canon.Bordism M.toOther N.toOther where
  carrier := OverCollarModel (m := d) W.carrier
  orientation := (Manifold.ModelChange.orientation (contMDiffOn_collarHomeomorph_symm d 1)
    (contMDiffOn_collarHomeomorph_symm_symm d 1) (twist d W.orientation)).toOther
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isOpenEmbedding_inCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_inCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isOpenEmbedding_outCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_outCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isOrientationPreserving_inCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.preserves_toOther_iff]
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1)
          ∞).mdifferentiable (by simp)))).2
      (preserves_comp_swap' M W.isLocalDiffeomorph_inCollar W.preserves_inCollar)
  isOrientationReversing_outCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.reverses_toOther_iff]
    refine (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡 d) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1)
          ∞).mdifferentiable (by simp)))).2 ?_
    have h := preserves_comp_swap' N W.isLocalDiffeomorph_outCollar W.reverses_outCollar
    rw [twist_neg] at h
    exact h
  disjoint_collars := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_range
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_collarHomeomorph_symm d 1)
      (contMDiffOn_collarHomeomorph_symm_symm d 1) one_ne_zero W.carrier _, W.boundary_eq,
      image_union]
    simp only [image_comp, image_swap_zero]

/-- The identity from an official bordism to the same bordism of the proofs. -/
def ofOfficialDiffeomorph (W : BordismB M N) :
    W.carrier ≃ₘ^∞⟮𝓡∂ (d + 1), Canon.collarModel d⟯ (ofOfficial W).carrier :=
  OverCollarModel.diffeomorph W.carrier

/-- The identity preserves the orientation up to the sign `(-1) ^ d`. -/
theorem preserves_ofOfficialDiffeomorph (W : BordismB M N) :
    (twist d W.orientation).Preserves (Manifold.Orientation.ofOther (ofOfficial W).orientation)
      (ofOfficialDiffeomorph W) :=
  Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm d 1)
    (contMDiffOn_collarHomeomorph_symm_symm d 1) _

end Published3.Links.OrientedBordism
