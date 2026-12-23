/-
Unions of cobordisms on the two sides of a plane between given unions of the ends.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.UnionEnds

/-!
# Unions between given ends

* `KhovanovStudies.LasagnaNatural.isJoinOf_of_isUnionOf`: the ends of a union are unions of the ends.
* `KhovanovStudies.LasagnaNatural.exists_isUnionOf_between`: **a union between given unions of the
  ends.**
-/

open Set Knot Lasagna.GlTwo
open FurtherProofs.SplitProduct (IsJoinOf sameFrames_of_isUnionOf isUnionOf_of_sameFrames)
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaNatural

variable {L L' K K' U U' : SpaceLink} {c : ℝ} {S : LinkCobordism L.2 L'.2}
  {R : LinkCobordism K.2 K'.2}

/-- The ends of a union of cobordisms on the two sides of a plane are the unions of the ends. -/
theorem isJoinOf_of_isUnionOf {T : LinkCobordism U.2 U'.2} (hT : IsUnionOf T S R)
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hR : ∀ p ∈ R.carrier, c < p.1 0) :
    IsJoinOf U L K ∧ IsJoinOf U' L' K' := by
  obtain ⟨h, h'⟩ := isSeparated_ends hS hR
  obtain ⟨J, hJ⟩ := exists_isUnionOf S R hS hR h h'
  have hs := sameFrames_of_isUnionOf hT hJ (LinkCobordism.SameFrames.refl R)
  exact ⟨⟨h, Canon.LinkCobordism.IsSliceAt.transfer J.toSlab.slice_zero
      ((hs.isSliceAt_iff ⟨le_rfl, zero_le_one⟩).1 T.toSlab.slice_zero)
      (LinkCobordism.cylinder (L.join K h).2).toSlab.slice_zero⟩,
    ⟨h', Canon.LinkCobordism.IsSliceAt.transfer J.toSlab.slice_one
      ((hs.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).1 T.toSlab.slice_one)
      (LinkCobordism.cylinder (L'.join K' h').2).toSlab.slice_zero⟩⟩

/-- **A union between given unions of the ends.** -/
theorem exists_isUnionOf_between (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hR : ∀ p ∈ R.carrier, c < p.1 0) (h₀ : IsJoinOf U L K) (h₁ : IsJoinOf U' L' K') :
    ∃ T : LinkCobordism U.2 U'.2, IsUnionOf T S R := by
  obtain ⟨h, hs₀⟩ := h₀
  obtain ⟨h', hs₁⟩ := h₁
  obtain ⟨J, hJ⟩ := exists_isUnionOf S R hS hR h h'
  obtain ⟨T, hT⟩ := J.exists_sameFrames_of_isSliceAt (M₀ := U.2) (M₁ := U'.2)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder (L.join K h).2).toSlab.slice_zero
      hs₀ J.toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer
      (LinkCobordism.cylinder (L'.join K' h').2).toSlab.slice_zero hs₁ J.toSlab.slice_one)
  exact ⟨T, isUnionOf_of_sameFrames hJ hT⟩

end KhovanovStudies.LasagnaNatural

end
