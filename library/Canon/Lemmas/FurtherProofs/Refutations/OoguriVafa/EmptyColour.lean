/-
Framed knots coloured by the empty partition.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Lemmas.Homfly.Annulus.SchurValues
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkMultiple
import Canon.Lemmas.FurtherProofs.SkeinCount.UnknotSatellite

/-!
# Framed knots coloured by the empty partition

## Main results

* `FurtherProofs.OoguriVafa.eq_linkClass_empty_of_isIdempotentClosure`: the closed idempotent of
  the empty partition is the empty link.
* `FurtherProofs.OoguriVafa.eq_one_of_isColouredInvariant_bot`: the invariant of a framed knot
  coloured by the empty partition is one.
* `FurtherProofs.OoguriVafa.finsum_framingCoeff_smul_of_card`: the sum of the coloured invariants
  for the winding number zero.
-/

open Homfly SkeinCount
open scoped LaurentPolynomial LaurentSeries

namespace FurtherProofs.OoguriVafa

/-- The empty link is the closed idempotent of the empty partition. -/
theorem isIdempotentClosure_bot {R : Type*} [CommRing R] (x v s : Rˣ) :
    Annulus.IsIdempotentClosure x v s ⊥ (.mk x v _ (ClosedLink.empty Annulus.region)) := by
  have h : aistonMortonElement x s ⊥ = 1 := by
    rw [aistonMortonElement, mkAlgHom_eq_skeinClass]
    exact braidSkeinClass_aistonMortonAt_zero x s ⊥ rfl
  refine ⟨1, by rw [h, mul_one, Units.val_one, one_smul], ?_⟩
  rw [h, Units.val_one, one_smul]
  exact (Annulus.closure_one_zero v).symm

/-- The closed idempotent of the empty partition is the empty link. -/
theorem eq_linkClass_empty_of_isIdempotentClosure {W : CountSkein Annulus.region}
    (h : Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar ⊥ W) :
    W = linkClass (ClosedLink.empty Annulus.region) :=
  isIdempotentClosure_unique h (isIdempotentClosure_bot _ _ _)

/-- The invariant of a framed knot coloured by the empty partition is one. -/
theorem eq_one_of_isColouredInvariant_bot {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {h : ℚ[T;T⁻¹]⸨X⸩} (hK : IsColouredInvariant framingVar⁻¹ rootVar K ⊥ h) : h = 1 := by
  obtain ⟨E, hE, W, hW, e⟩ := hK
  obtain rfl := eq_linkClass_empty_of_isIdempotentClosure hW
  refine smul_linkClass_injective (ClosedLink.empty Set.univ) (e.symm.trans ?_)
  rw [linkClass, ClosedSkein.pushMap_mk]
  refine Eq.trans (congrArg (fun q => ClosedSkein.proj Set.univ 1 framingVar⁻¹ _
    (Finsupp.single q 1)) (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)) (one_smul _ _).symm
  refine (hE.isEmbeddingFamily.points_pushUnion fun _ =>
    (ClosedLink.empty Annulus.region).2).trans ?_
  simp [ClosedLink.empty, FramedCurves.points]

/-- The series `1` has only the power zero of `a`. -/
theorem framingCoeff_one (m : ℤ) : framingCoeff m 1 = if m = 0 then 1 else 0 := by
  have h1 : (1 : ℚ[T;T⁻¹]).coeff m = if m = 0 then 1 else 0 := by
    rw [← LaurentPolynomial.T_zero]
    exact Finsupp.single_apply.trans (by simp only [eq_comm])
  refine (HahnSeries.map_single _).trans ?_
  change HahnSeries.single 0 (LaurentPolynomial.C ((1 : ℚ[T;T⁻¹]).coeff m)) = _
  rw [h1]
  split_ifs <;> simp

/-- Only the empty partition has no cells. -/
theorem setOf_card_eq_zero : {μ : YoungDiagram | (μ.card : ℤ) = 0} = {⊥} :=
  Set.ext fun μ => Int.ofNat_eq_zero.trans (Finset.card_eq_zero.trans
    (YoungDiagram.ext_iff (x := μ) (y := ⊥)).symm)

/-- The coloured invariants of a framed knot for partitions without cells have the sum one, times
the empty link. -/
theorem finsum_framingCoeff_smul_of_card {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {W : YoungDiagram → CountSkein Annulus.region} {H : YoungDiagram → ℚ[T;T⁻¹]⸨X⸩}
    (hW : ∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ))
    (hH : ∀ μ, IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) (m : ℤ) :
    ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = 0}, framingCoeff m (H μ) • W μ =
      if m = 0 then linkClass (ClosedLink.empty Annulus.region) else 0 := by
  rw [setOf_card_eq_zero, finsum_mem_singleton, eq_one_of_isColouredInvariant_bot (hH ⊥),
    eq_linkClass_empty_of_isIdempotentClosure (hW ⊥), framingCoeff_one, ite_smul, one_smul,
    zero_smul]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
