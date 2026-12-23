/-
Projective quotients.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.FurtherProofs.BundleQuotient.CompactPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.Coordinates
import Canon.Lemmas.FurtherProofs.BundleQuotient.Separated

/-!
# Projective quotients

Let finitely many charts modulo a linearly reductive group cover a stack over the complex numbers.
If the scheme glued from their quotients has a compact space of complex points, it is projective:
it is proper, and the ratios are coordinates.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.isProjectiveOverComplex`: the quotient is projective.
-/

noncomputable section

universe v w

open CategoryTheory Limits RightComodule

namespace AlgebraicGeometry.QuotientCharts.Quotient

/-- A quotient over the complex numbers with compact set of points is projective. -/
theorem isProjectiveOverComplex {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type w}
    [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} [π.IsFiberedInGroupoids] {ι : Type}
    [Finite ι] {A : QuotientCharts H π ι} [∀ i, Algebra.FiniteType ℂ (A.B i)] (hA : A.IsAtlas)
    {μ : H →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ) (Q : A.Quotient)
    [CompactSpace (analyticPoints Q.pt)] : IsProjectiveOverComplex Q.pt.hom := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : IsEmpty Q.pt.left := ⟨fun m ↦ h.elim (Q.exists_mem_range m).choose⟩
    exact ⟨0, isInitialOfIsEmpty.to _, inferInstance, isInitialOfIsEmpty.hom_ext _ _⟩
  have := Q.isSeparated hA hμ
  have := Q.locallyOfFiniteType hμ
  have : QuasiCompact Q.pt.hom := (quasiCompact_iff_compactSpace _).2 Q.compactSpace
  have : UniversallyClosed Q.pt.hom := BundleQuotient.universallyClosed_of_compactSpace
  have : IsProper Q.pt.hom := ⟨⟩
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (ι ≃ Fin (n + 1)) :=
    ⟨Nat.card ι - 1, ⟨(Finite.equivFin ι).trans (finCongr (Nat.succ_pred Nat.card_pos.ne').symm)⟩⟩
  have h₁ (i j : ι) : (Spec (.of (A.invariants i))).basicOpen (ratioSection hA i j) =
      PrimeSpectrum.basicOpen (⟨A.ratio i j, hA.ratio_mem_invariants i j⟩ : A.invariants i) :=
    basicOpen_eq_of_affine (R := .of (A.invariants i)) _
  let D : ProjectiveCoordinates Q.pt.hom n := .ofOpenImmersion e Q.chartMap Q.exists_mem_range
    (ratioSection hA) (ratioSection_self hA)
    (fun i j ↦ (Q.range_fst_chartMap hA hμ i j).trans (congrArg _ (h₁ i j).symm))
    (Q.ratioSection_mul hA hμ)
  exact D.exists_isClosedImmersion
    (fun (i : ι) ↦ (isAffineOpen_top _).image_of_isOpenImmersion (Q.chartMap i)) e.surjective

end AlgebraicGeometry.QuotientCharts.Quotient
