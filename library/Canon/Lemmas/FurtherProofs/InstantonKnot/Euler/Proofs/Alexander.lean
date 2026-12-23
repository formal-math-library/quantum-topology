/-
The graded Euler characteristic of instanton knot homology from the laws of instanton homology.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.PreferredCloses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.SkeinInduction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Function
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParityPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.StandardCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.KnotSpan
import Canon.Lemmas.GaugeAnalysis.KnotSummands

/-!
# The graded Euler characteristic of instanton knot homology

The Euler characteristic for the canonical grading is a skein function, so on the preferred closure
it is the Alexander polynomial with the sign `-1`.  All other data give the same summands.

## Main results

* `InstantonKnot.exists_knotData_isPreferredClosure`: data on a preferred closure.
* `InstantonKnot.khiEuler_eq_neg_coeff`: the Euler characteristics on preferred closures.
* `InstantonKnot.khiEuler_eq_alexander_of_laws`: those of all data.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Module InstantonFloer.Admissible LaurentPolynomial

noncomputable section

namespace FurtherProofs.InstantonKnot

open Marked GradedOperators GaugeAnalysis

attribute [local instance] Marked.finiteDimensional_homology

variable {L : Laws} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Data for the instanton knot homology exist on a preferred closure with a standard curve. -/
theorem exists_knotData_isPreferredClosure (L : Laws)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ D : KnotData K, IsPreferredClosure D.geometry ∧
      IsStandardCurve D.geometry.closure D.curve := by
  obtain ⟨G, w, hG, hw⟩ := exists_isPreferredClosure_isStandardCurve K
  have := connectedSpace_knotClosure G
  have hw' : MeetsOddly G.closure.fibreSurface w := hw.isOddCurve.meetsOddly
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data (.ofClosure G.closure hw' (isCircleMap_cappedDual G))
  exact ⟨⟨G, w, hw.isOddCurve, hw.disjoint_inclM, a, d, _, rfl⟩, hG, hw⟩

/-- The even and the odd part of the homology are the classes of the cycles on the generators of the
even and of the odd degree in the canonical grading. -/
theorem mem_parityPart_iff {D : KnotData K} {ε : D.floerData.CriticalClass → ZMod 2}
    (hε : IsCanonicalParity D.orientations ε) (p : ZMod 2) (c : D.orientations.homology) :
    c ∈ D.orientations.parityPart p ↔
      ∃ z : LinearMap.ker D.orientations.differential,
        (∀ x ∈ z.1.support, ε x = p) ∧ Submodule.Quotient.mk z = c := by
  rw [parityPart_eq_degreePart hε]
  rfl

/-- The summands are the sums of their even and their odd parts. -/
theorem isCompl_khi_inf_parityPart (P : CanonicalLaws L) (D : KnotData K) (i : ℤ) :
    Disjoint (D.khi i ⊓ D.orientations.parityPart 0) (D.khi i ⊓ D.orientations.parityPart 1) ∧
      D.khi i ⊓ D.orientations.parityPart 0 ⊔ D.khi i ⊓ D.orientations.parityPart 1 = D.khi i := by
  obtain ⟨ε, hε⟩ : ∃ ε, IsCanonicalParity D.orientations ε :=
    P.exists_isCanonicalParity (A := ofKnotData D) D.orientations
  have h := (operators (A := ofKnotData D) L D.orientations
    (P.isParity (A := ofKnotData D) _ hε)).isGradedBy_summand (g := D.geometry.closure.genus) i
  rw [parityPart_eq_degreePart hε, khi_eq]
  exact ⟨h.1.mono inf_le_right inf_le_right,
    le_antisymm (sup_le inf_le_left inf_le_left) h.2⟩

/-- The Euler characteristics in terms of the canonical grading. -/
theorem khiEuler_eq {D : KnotData K} {ε : D.floerData.CriticalClass → ZMod 2}
    (hε : IsCanonicalParity D.orientations ε) (i : ℤ) :
    D.orientations.euler (D.khi i) = gradedDifference (D.khi i) (D.orientations.degreePart ε) := by
  rw [← parityPart_eq_degreePart hε]

/-- The Euler characteristics are the coefficients of minus the value of all skein functions. -/
theorem khiEuler_eq_neg_coeff_of_isDiffeo (P : CanonicalLaws L) (hT : TriangleLaw) {Δ : ℤ[T;T⁻¹]}
    {D : KnotData K} {A : Marked} (hA : (ofKnotData D).IsDiffeo A) (hg : A.genus = 1)
    (h : ∀ χ, IsSkeinFunction χ → χ A = -Δ) (i : ℤ) :
    D.orientations.euler (D.khi i) = -Δ.coeff i := by
  obtain ⟨χ, hχ, hχ'⟩ := exists_isSkeinFunction P hT
  obtain ⟨ε, hε⟩ := P.exists_isCanonicalParity (A := ofKnotData D) D.orientations
  have hp := P.isParity (A := ofKnotData D) D.orientations hε
  have h1 := hχ' (A := ofKnotData D) D.orientations hε hp
  rw [hχ.isDiffeo hA, h χ hχ] at h1
  have h2 : D.geometry.closure.genus = 1 := hA.1.trans hg
  have h3 : (-Δ).coeff i = -Δ.coeff i := rfl
  rw [← h3, h1, khiEuler_eq hε, khi_eq]
  show gradedDifference (doubledEigenPart (topEigenspace _ _ D.geometry.closure.genus) _ i) _ = _
  rw [h2]
  rfl

/-- **On a preferred closure** the Euler characteristics are the coefficients of the Alexander
polynomial with the sign `-1`. -/
theorem khiEuler_eq_neg_coeff (P : CanonicalLaws L) (hT : TriangleLaw) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) {D : KnotData K}
    (h : IsPreferredClosure D.geometry) (i : ℤ) : D.orientations.euler (D.khi i) = -Δ.coeff i :=
  (exists_isDiffeo_closes D h).elim fun _ hA => khiEuler_eq_neg_coeff_of_isDiffeo P hT hA.1
    (hA.2.1.elim fun _ h1 => h1.elim fun _ h1 => h1.elim fun _ h1 => h1.2.genus)
    (fun _ hχ => hχ.eq_neg_alexander hA.2.1 hA.2.2 hΔ) i

/-- Two data with the same summands have the same Euler characteristics up to a common sign. -/
theorem exists_khiEuler_eq_mul (P : CanonicalLaws L) {D D' : KnotData K}
    (h : (ofKnotData D).HasSameSummands (ofKnotData D') L) :
    ∃ s : ℤ, IsUnit s ∧
      ∀ i, D.orientations.euler (D.khi i) = s * D'.orientations.euler (D'.khi i) := by
  obtain ⟨ε, hε⟩ := P.exists_isCanonicalParity (A := ofKnotData D) D.orientations
  obtain ⟨ε', hε'⟩ := P.exists_isCanonicalParity (A := ofKnotData D') D'.orientations
  obtain ⟨s, hs, h2⟩ := exists_khiEuler_eq h (P.isParity (A := ofKnotData D) _ hε)
    (P.isParity (A := ofKnotData D') _ hε')
  exact ⟨s, hs, fun i => by rw [khiEuler_eq hε, h2, ← khiEuler_eq hε']⟩

/-- **The graded Euler characteristic of instanton knot homology** is the Alexander polynomial, if
the laws of instanton homology hold and the closures of the knot have the same summands. -/
theorem khiEuler_eq_alexander_of_laws (P : CanonicalLaws L) (hT : TriangleLaw)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hI : ∀ D D' : KnotData K, (ofKnotData D).HasSameSummands (ofKnotData D') L ∧
      (ofKnotData D).ungraded.HasSameSummands (ofKnotData D').ungraded L) :
    (∃ D : KnotData K, IsPreferredClosure D.geometry ∧
        IsStandardCurve D.geometry.closure D.curve) ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        ∀ D : KnotData K,
          FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧
            iSupIndep D.khi ∧ (∃! ε, IsCanonicalParity D.orientations ε) ∧
            (∀ ε, IsCanonicalParity D.orientations ε → ∀ p c,
              c ∈ D.orientations.parityPart p ↔
                ∃ z : LinearMap.ker D.orientations.differential,
                  (∀ x ∈ z.1.support, ε x = p) ∧ Submodule.Quotient.mk z = c) ∧
            (∀ i, Disjoint (D.khi i ⊓ D.orientations.parityPart 0)
                (D.khi i ⊓ D.orientations.parityPart 1) ∧
              D.khi i ⊓ D.orientations.parityPart 0 ⊔ D.khi i ⊓ D.orientations.parityPart 1 =
                D.khi i) ∧
            (∃ s : ℤ, IsUnit s ∧ ∀ i, D.orientations.euler (D.khi i) = s * Δ.coeff i) ∧
            (IsPreferredClosure D.geometry → IsStandardCurve D.geometry.closure D.curve →
              ∀ i, D.orientations.euler (D.khi i) = -Δ.coeff i) := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  refine ⟨exists_knotData_isPreferredClosure L K, Δ, hΔ, fun D => ⟨finiteDimensional_khi D,
    le_antisymm (iSup_khi_le D) (suturedHomology_le_iSup_khi_of_hasSameSummands hI D),
    iSupIndep_khi D, (exists_isCanonicalParity D.orientations).elim fun ε hε =>
      ⟨ε, hε, fun _ h => isCanonicalParity_unique h hε⟩, fun _ => mem_parityPart_iff,
    isCompl_khi_inf_parityPart P D,
    (exists_knotData_isPreferredClosure L K).elim fun D₀ h => ?_,
    fun h _ => khiEuler_eq_neg_coeff P hT hΔ h⟩⟩
  exact (exists_khiEuler_eq_mul P (hI D D₀).1).elim fun s hs => ⟨-s, hs.1.neg, fun i =>
    (hs.2 i).trans (by rw [khiEuler_eq_neg_coeff P hT hΔ h.1, mul_neg, neg_mul])⟩

end FurtherProofs.InstantonKnot
