import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BunUnipotentCoefficientExists
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientClauses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedOfUniversalArrow
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.HalfTwistedUniversal
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistExponential
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistField

/-!
# The coefficient from a corepresenting crystal on the gerbe

Twisted cohomology by a pullback of the exponential crystal is right adjoint, on pullbacks of
half-twisted crystals, to tensoring the untwisted sheaf with complexes.  So, if that sheaf has a
universal arrow to pullback of crystals on the gerbe of square roots with compact end, the
coefficient is linear over complexes, preserves small colimits and is corepresented by a compact
half-twisted crystal.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, Section 1.3.

## Main results

* `LanglandsStatement.coefficient_clauses_of_universal`: on a de Rham prestack.
* `LanglandsStatement.coefficient_clauses_bunUnipotent`: on `Bun_{N,F}`, with existence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **The clauses of the coefficient from a corepresenting crystal on the gerbe.** -/
theorem coefficient_clauses_of_universal [Quasicategory (DGAlgebra k)]
    (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
    {N : ClassicalPrestack k} (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    (f : N.deRham ⟶ (squareRootGerbe L).deRham)
    {ex : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hex : IsExponentialCrystal ex) (χ : N.deRham ⟶ (ClassicalPrestack.affineLine k).deRham) (n : ℤ)
    (hB : ∀ (x' : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌)
      (w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌),
      IsTensorWith x' (SSet.const ((Prestack.underlyingPullback χ).app _ ex) :
          Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const (Prestack.structureSheaf N.deRham)) →
      IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) (-n)
        (Prestack.structureSheaf (Prestack.point k)) w →
      IsTensorWith x' (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
          Δ[0] ⟶ Prestack.QCoh N.deRham) (SSet.const y) →
      ∃ B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
        (∃ e : Edge y ((Prestack.underlyingPullback f).app _ B),
          IsUniversalArrow (Prestack.underlyingPullback f) e) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} B)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback f)
      ((Prestack.underlyingPullback χ).app _ ex) n c) :
    IsVectLinear c ∧ SSet.PreservesSmallColimits.{u} c ∧ IsCompactlyCorepresented c := by
  obtain ⟨x', hx⟩ := hex.1.exists_isTensorWith_pullback χ
  obtain ⟨w, y, Ψ, hw, hy, hT, hR⟩ := hc.exists_untwist_deRham_field hN hpath hx
  obtain ⟨B, ⟨e, he⟩, hBc⟩ := hB x' w y hx hw hy
  obtain ⟨A, η, hη, hAc⟩ := exists_isUniversalArrow_halfTwisted L f he
  have h := isCompactlyCorepresented_of_isUniversalArrow hC
    (N.isPresentablySymmetricMonoidal_qcoh_deRham hN hpath _) f hT hR (hAc hBc) hη
  obtain ⟨h₁, h₂⟩ := isVectLinear_and_preservesSmallColimits hC h
  exact ⟨h₁, h₂, h⟩

/-- **The coefficient on `Bun_{N,F}` exists and has its clauses**, given a corepresenting crystal
on the gerbe. -/
theorem coefficient_clauses_bunUnipotent [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
    (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    {Y : Type u} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : HopfAlgebra.BorelTorus k H Y) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] (F : SchemeTorsor P.torusGroup C)
    (f : (bunUnipotentStack P C F).deRham ⟶ (squareRootGerbe L).deRham)
    {ex : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hex : IsExponentialCrystal ex)
    (χ : (bunUnipotentStack P C F).deRham ⟶ (ClassicalPrestack.affineLine k).deRham) (n : ℤ)
    (hB : ∀ (x' : (Prestack.QCoh (bunUnipotentStack P C F).deRham : SSet.{u + 1}) _⦋0⦌)
      (w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (Prestack.QCoh (bunUnipotentStack P C F).deRham : SSet.{u + 1}) _⦋0⦌),
      IsTensorWith x' (SSet.const ((Prestack.underlyingPullback χ).app _ ex) :
          Δ[0] ⟶ Prestack.QCoh (bunUnipotentStack P C F).deRham)
        (SSet.const (Prestack.structureSheaf (bunUnipotentStack P C F).deRham)) →
      IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) (-n)
        (Prestack.structureSheaf (Prestack.point k)) w →
      IsTensorWith x' (SSet.const ((Prestack.underlyingPullback
          (Prestack.toPoint (bunUnipotentStack P C F).deRham)).app _ w) :
          Δ[0] ⟶ Prestack.QCoh (bunUnipotentStack P C F).deRham) (SSet.const y) →
      ∃ B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
        (∃ e : Edge y ((Prestack.underlyingPullback f).app _ B),
          IsUniversalArrow (Prestack.underlyingPullback f) e) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} B) :
    (∃ c, IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback f)
        ((Prestack.underlyingPullback χ).app _ ex) n c) ∧
      ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
        IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback f)
            ((Prestack.underlyingPullback χ).app _ ex) n c →
          IsVectLinear c ∧ SSet.PreservesSmallColimits.{u} c ∧ IsCompactlyCorepresented c := by
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hG P C F
  exact ⟨exists_isTwistedCohomology_bunUnipotent hG P C F _ _ n,
    fun c hc => coefficient_clauses_of_universal hC hN hpath f hex χ n hB hc⟩

end LanglandsStatement

end
