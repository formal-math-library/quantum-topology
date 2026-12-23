import Canon.Lemmas.LanglandsStatement.HalfTwistedTensor
import Canon.Lemmas.LanglandsStatement.RightAdjointOnProduct
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyCorepresented
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyTwoPoints

/-!
# Cohomology twisted by a sheaf at one of two points

The tensor product with a sheaf that is the structure sheaf at one of two points and zero at the
other one keeps the values at the first point alone, so its cohomology is the fibre there.

## Main results

* `LanglandsStatement.IsTensorWith.isZeroVertex`: the tensor product with a zero sheaf is zero.
* `LanglandsStatement.isTwistedCohomology_twoPoints_iff`: the cohomology is the fibre at a point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The tensor product with a zero sheaf** has zero values. -/
theorem IsTensorWith.isZeroVertex {X : SSet.{u + 1}} {Z : Prestack k}
    {z : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {Q T : X ⟶ Prestack.QCoh Z}
    (h : IsTensorWith z Q T) (hz : IsZeroVertex (Prestack.QCoh Z : SSet.{u + 1}) z) (a : X _⦋0⦌) :
    IsZeroVertex (Prestack.QCoh Z : SSet.{u + 1}) (T.app _ a) := by
  have := quasicategory_sheaves Z
  have hZ := isSymmetricMonoidal_sheaves Z
  obtain ⟨G, hG⟩ := exists_isTensorWith hZ (Q.app _ a) (𝟙 _)
  have h₁ := h.comp_left (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have h₂ := hG.comp_left (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ _)
  rw [const_comp, const_comp] at h₁ h₂
  have e := h₂.unique hZ (h₁.comm hZ) (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent e (stdSimplex.obj₀Equiv.symm 0)
  rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero] at i
  exact isZeroVertex_of_iso i (isZeroVertex_of_isStronglyInitial ⟨z, hz⟩
    (isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits
      (hG.preservesSmallColimits (PresentableObj.preservesSmallColimits_id _)) hz.1)))

/-- **A twist at one of two points**: if `x` is the structure sheaf at the point named by `b` and
zero at the other point, the cohomology of `Q ⊗ x` is the fibre of `Q` at the first point. -/
theorem isTwistedCohomology_twoPoints_iff {b : Bool}
    {x : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌}
    (hx : (Prestack.underlyingPullback (twoPointPrestack.sect k b)).app _ x =
      Prestack.structureSheaf (Prestack.point k))
    (hx' : IsZeroVertex (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})
      ((Prestack.underlyingPullback (twoPointPrestack.sect k !b)).app _ x))
    {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh (twoPointPrestack k)}
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology Q x 0 c ↔
      AreNaturallyEquivalent c (Q ≫ Prestack.underlyingPullback (twoPointPrestack.sect k b)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_sheaves (Prestack.point k)
  have := quasicategory_sheaves (twoPointPrestack k)
  have := isIso_lift_sect (k := k) b
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hp := isSymmetricMonoidal_sheaves (Prestack.point k)
  obtain ⟨T, hT⟩ := exists_isTensorWith (isSymmetricMonoidal_sheaves _) x Q
  have hb := hT.pullback hM (twoPointPrestack.sect k b)
  rw [hx] at hb
  have hT₀ := isRightAdjointOn_of_isStronglyFinal (π := Prestack.underlyingPullback
      (Prestack.toPoint (twoPointPrestack k))) (T := T)
    (R := Q ≫ Prestack.underlyingPullback (twoPointPrestack.sect k b))
    (Prestack.underlyingPullback (twoPointPrestack.sect k b))
    (Prestack.underlyingPullback (twoPointPrestack.sect k !b))
    (fun a => (isStronglyFinal_iff_isHomTerminal _).2
      ((hT.pullback hM (twoPointPrestack.sect k !b)).isZeroVertex hx' a).2) (by
    rw [← Prestack.underlyingPullback_comp, comp_toPoint_eq_id, Prestack.underlyingPullback_id]
    let P : SSet.QCat.{u + 1} := ⟨Prestack.QCoh (Prestack.point k), inferInstance⟩
    obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory (𝟙 P) (𝟙 P)).2
      ⟨Bicategory.Adjunction.id P⟩
    exact (isRightAdjointOn_iff adj _ _).2
      (hb.unit hp (Prestack.isUnitVertex_structureSheaf _)).symm)
  have h : IsTwistedCohomology Q x 0
    (Q ≫ Prestack.underlyingPullback (twoPointPrestack.sect k b)) :=
    isTwistedCohomology_iff.2 ⟨T, _, hT, hT₀, ⟨Iso.refl _⟩⟩
  exact (TwistedValues.isTwistedCohomology_iff_areNaturallyEquivalent h).trans
    ⟨AreNaturallyEquivalent.symm, AreNaturallyEquivalent.symm⟩

end LanglandsStatement

end
