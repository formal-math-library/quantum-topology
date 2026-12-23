/-
Unions of cobordisms between other parametrizations of their ends.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.FarUnion

/-!
# The ends of unions

A union of a cobordism with a far still link may end on any parametrization of the union of the
ends; one union decides which these are.

## Main definitions

* `FurtherProofs.SplitProduct.IsJoinOf`: a link is the oriented union of two others.

## Main results

* `FurtherProofs.SplitProduct.isJoinOf_ends`: the ends of a union are unions of the ends.
* `FurtherProofs.SplitProduct.exists_union_between`: **a union between given unions of the
  ends.**
-/

open Set Knot Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SplitProduct

variable {L K K' K'' U U' : SpaceLink}

/-- The link `U` is the union of the separated links `L` and `K`, orientations included. -/
def IsJoinOf (U L K : SpaceLink) : Prop :=
  ∃ h : IsSeparated L K,
    (LinkCobordism.cylinder (L.join K h).2).toSlab.IsSliceAt 0 U.2.toPeriodOne

theorem isJoinOf_join (h : IsSeparated L K) : IsJoinOf (L.join K h) L K :=
  ⟨h, (LinkCobordism.cylinder (L.join K h).2).toSlab.slice_zero⟩

/-- The union of a cylinder with itself stacked has the positive pieces of the cylinder. -/
theorem isPositiveChart_cylinder_stack {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ}
    (hφ : IsPositiveChart (LinkCobordism.cylinder L.2).carrier
      (LinkCobordism.cylinder L.2).coframe V φ) :
    IsPositiveChart ((LinkCobordism.cylinder L.2).stack (LinkCobordism.cylinder L.2)).carrier
      ((LinkCobordism.cylinder L.2).stack (LinkCobordism.cylinder L.2)).coframe V φ := by
  have hcar : ((LinkCobordism.cylinder L.2).stack (LinkCobordism.cylinder L.2)).carrier =
      (LinkCobordism.cylinder L.2).carrier := by
    ext p
    exact ⟨fun h => h.elim And.right And.right,
      fun h => (le_total p.2 (1 / 2)).imp (fun ht => ⟨ht, h⟩) fun ht => ⟨ht, h⟩⟩
  refine ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, hcar ▸ fun V' hV' ho => hφ.exists_isOpen_image hV' ho,
    fun q hq => ?_⟩
  show 0 < wedge (if (φ q).2 ≤ 1 / 2
    then rescaleCoframe 2 (collarCoframe (L.2.velocityAt (φ q).1))
    else rescaleCoframe 2 (collarCoframe (L.2.velocityAt (φ q).1))) _ _
  have hw := hφ.wedge_pos hq
  simp only [ite_self, LinkCobordism.cylinder, wedge, rescaleCoframe, collarCoframe] at hw ⊢
  simpa using hw

/-- The cylinder over a union of separated links is the union of the cylinders. -/
theorem isUnionOf_cylinder_join (h : IsSeparated L K) :
    IsUnionOf (U := L.join K h) (U' := L.join K h) (LinkCobordism.cylinder (L.join K h).2)
      (LinkCobordism.cylinder L.2) (LinkCobordism.cylinder K.2) := by
  obtain ⟨c, hL, hK⟩ := h
  have hv := SpaceLink.velocityAt_join L K ⟨c, hL, hK⟩
  have hcar : (LinkCobordism.cylinder (L.join K ⟨c, hL, hK⟩).2).carrier =
      (LinkCobordism.cylinder L.2).carrier ∪ (LinkCobordism.cylinder K.2).carrier := by
    ext p
    exact SpaceLink.mem_carrier_join L K _ p.1
  refine ⟨hcar, fun V φ hφ => ?_, fun V φ hφ => ?_⟩
  · refine hφ.of_inter_eq (isOpen_lt (f := fun p : R3 × ℝ => p.1 0) (by fun_prop)
      (continuous_const (y := c))) ?_ (fun q hq => hL _ (hφ.mapsTo hq)) fun q hq => ?_
    · rw [hcar]
      exact Subset.antisymm (inter_subset_inter_left _ subset_union_left)
        fun p hp => ⟨hp.1.resolve_right fun h₂ => lt_asymm hp.2 (hK p.1 h₂), hp.2⟩
    · exact congrArg collarCoframe (hv.1 _ (hφ.mapsTo hq))
  · refine hφ.of_inter_eq (isOpen_lt (g := fun p : R3 × ℝ => p.1 0) (continuous_const (y := c))
      (by fun_prop)) ?_ (fun q hq => hK _ (hφ.mapsTo hq)) fun q hq => ?_
    · rw [hcar]
      exact Subset.antisymm (inter_subset_inter_left _ subset_union_right)
        fun p hp => ⟨hp.1.resolve_left fun h₂ => lt_asymm hp.2 (hL p.1 h₂), hp.2⟩
    · exact congrArg collarCoframe (hv.2 _ (hφ.mapsTo hq))

/-- A cobordism with the frames of a union is the union. -/
theorem isUnionOf_of_sameFrames {V V' : SpaceLink} {L' : SpaceLink}
    {T : LinkCobordism U.2 U'.2} {T' : LinkCobordism V.2 V'.2} {S : LinkCobordism L.2 L'.2}
    {R : LinkCobordism K.2 K'.2} (h : IsUnionOf T S R) (hT : T.SameFrames T') :
    IsUnionOf T' S R :=
  ⟨hT.carrier_eq ▸ h.1, fun D φ hφ => hT.isPositiveChart (h.2.1 D φ hφ),
    fun D φ hφ => hT.isPositiveChart (h.2.2 D φ hφ)⟩

/-- A part of a union may be replaced by one with its frames. -/
theorem isUnionOf_sameFrames_right {L' M M' : SpaceLink} {T : LinkCobordism U.2 U'.2}
    {S : LinkCobordism L.2 L'.2} {R : LinkCobordism K.2 K'.2} {R' : LinkCobordism M.2 M'.2}
    (h : IsUnionOf T S R) (hR : R.SameFrames R') : IsUnionOf T S R' :=
  ⟨by rw [h.1, hR.carrier_eq], h.2.1, fun D φ hφ => h.2.2 D φ (hR.symm.isPositiveChart hφ)⟩

/-- The ends of a union with a still link are the unions of the ends. -/
theorem isJoinOf_ends {b : ℝ} {T : LinkCobordism U.2 U'.2} {R : LinkCobordism K.2 K'.2}
    (hT : IsUnionOf T (LinkCobordism.cylinder L.2) R) (hL : ∀ x ∈ L.2.carrier, x 0 < b)
    (hR : ∀ p ∈ R.carrier, b < p.1 0) : IsJoinOf U L K ∧ IsJoinOf U' L K' := by
  obtain ⟨h, h'⟩ := isSeparated_ends (cylinder_lt hL) hR
  obtain ⟨J, hJ⟩ := exists_isUnionOf (LinkCobordism.cylinder L.2) R (cylinder_lt hL) hR h h'
  have hs := sameFrames_of_isUnionOf hT hJ (LinkCobordism.SameFrames.refl R)
  exact ⟨⟨h, Canon.LinkCobordism.IsSliceAt.transfer J.toSlab.slice_zero
      ((hs.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 T.toSlab.slice_zero)
      (LinkCobordism.cylinder (L.join K h).2).toSlab.slice_zero⟩,
    ⟨h', Canon.LinkCobordism.IsSliceAt.transfer J.toSlab.slice_one
      ((hs.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).1 T.toSlab.slice_one)
      (LinkCobordism.cylinder (L.join K' h').2).toSlab.slice_zero⟩⟩

/-- **A union between given unions of the ends.** -/
theorem exists_union_between {b : ℝ} {R : LinkCobordism K.2 K'.2}
    (hL : ∀ x ∈ L.2.carrier, x 0 < b) (hR : ∀ p ∈ R.carrier, b < p.1 0) (h₀ : IsJoinOf U L K)
    (h₁ : IsJoinOf U' L K') :
    ∃ T : LinkCobordism U.2 U'.2, IsUnionOf T (LinkCobordism.cylinder L.2) R := by
  obtain ⟨h, hs₀⟩ := h₀
  obtain ⟨h', hs₁⟩ := h₁
  obtain ⟨J, hJ⟩ := exists_isUnionOf (LinkCobordism.cylinder L.2) R (cylinder_lt hL) hR h h'
  obtain ⟨T, hT⟩ := J.exists_sameFrames_of_isSliceAt (M₀ := U.2) (M₁ := U'.2)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder (L.join K h).2).toSlab.slice_zero
      hs₀ J.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer
      (LinkCobordism.cylinder (L.join K' h').2).toSlab.slice_zero hs₁ J.toSlab.slice_one)
  exact ⟨T, isUnionOf_of_sameFrames hJ hT⟩

/-- Stacked unions with one still link are the union of the stack. -/
theorem isUnionOf_stack_still {b : ℝ} {R : LinkCobordism K.2 K'.2}
    {R' : LinkCobordism K'.2 K''.2} {h : IsSeparated L K'}
    {T : LinkCobordism U.2 (L.join K' h).2} {T' : LinkCobordism (L.join K' h).2 U'.2}
    (hL : ∀ x ∈ L.2.carrier, x 0 < b) (hR : ∀ p ∈ R.carrier, b < p.1 0)
    (hR' : ∀ p ∈ R'.carrier, b < p.1 0) (hT : IsUnionOf T (LinkCobordism.cylinder L.2) R)
    (hT' : IsUnionOf T' (LinkCobordism.cylinder L.2) R') :
    IsUnionOf (T.stack T') (LinkCobordism.cylinder L.2) (R.stack R') := by
  have hs := Lasagna.GlTwo.IsUnionOf.stack (cylinder_lt hL) (cylinder_lt hL) hR hR' hT hT'
  refine ⟨hs.1.trans ?_, fun D φ hφ => hs.2.1 D φ (isPositiveChart_cylinder_stack hφ), hs.2.2⟩
  congr 1
  ext p
  exact ⟨fun h => h.elim And.right And.right,
    fun h => (le_total p.2 (1 / 2)).imp (fun ht => ⟨ht, h⟩) fun ht => ⟨ht, h⟩⟩

end FurtherProofs.SplitProduct

end
