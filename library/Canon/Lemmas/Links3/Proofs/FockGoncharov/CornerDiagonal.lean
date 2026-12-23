/-
The diagonal of the monodromy at a corner of an ideal triangulation.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle
import Canon.Published3.FockGoncharov.SemisimplePart

/-!
# The semisimple part of the monodromy at a corner

The corners of an ideal triangulation at a puncture form a cycle.  The monodromy round the puncture
fixes the flag of each of these corners, and the proofs compute its diagonal there from the cluster
coordinates, as `GarsideBaxter.DonaldsonThomas.cornerDiagonal`.  These numbers are the official
eigenvalues of the monodromy at the flag.
-/

open Surface FockGoncharov GarsideBaxter.DonaldsonThomas Matrix
open scoped MatrixGroups

namespace Published3.Links.CornerDiagonal

universe u v

variable {K : Type v} [Field K] {m : ℕ}

/-- If a conjugate of an element of `PGL_m` is triangular, then its diagonal consists of the
eigenvalues of the element at the flag which the conjugation carries to the standard flag. -/
theorem isFlagSpectrum_of_isTriangularClass {A p : PGL(m, K)} {t : Fin m → K}
    (h : IsTriangularClass (p * A * p⁻¹) t) {F : Flag K m}
    (hF : p • F = ((1 : GL (Fin m) K) : Flag K m)) : IsFlagSpectrum A F t := by
  obtain ⟨b, hb, hbA, ht⟩ := h
  induction p using ProjGenLinGroup.induction_on with
  | mk q =>
    refine ⟨q⁻¹, b, ?_, hb, ?_, ht⟩
    · rw [← eq_inv_smul_iff] at hF
      rw [hF, ← map_inv]
      show _ = ((q⁻¹ * 1 : GL (Fin m) K) : Flag K m)
      rw [mul_one]
    · rw [map_mul, map_mul, hbA]
      simp [mul_assoc]

variable {M : Type u} [TopologicalSpace M] [T2Space M] {P : Finset M} {F E : Type*}
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem K m P}

/-- **The diagonal of the monodromy at a corner.** Let a framed local system have the coordinates
`x` with respect to an ideal triangulation, and let the corners at the marked point of the corner
`q` form a cycle.  Then the products of coordinates along this cycle are the official eigenvalues of
the monodromy round the marked point, at the flag of the corner. -/
theorem isFlagSpectrum_cornerDiagonal (hm : 0 < m) {x : Cluster.InnerVertex T.side m → K}
    (hx : ∀ v, x v ≠ 0) (h : HasInnerCoordinates T L x) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {q : F × Fin 3}
    (hq : IsClosedCorner T q) :
    IsFlagSpectrum (cornerLoop T L q.1 q.2) (G q.1 q.2) (cornerDiagonal T x q) := by
  refine isFlagSpectrum_of_isTriangularClass (isTriangularClass_cornerLoop hm hx h hG hq) ?_
  have := (projFrame_smul_first
    ((((hasInnerCoordinates_iff hm hx hG).1 h).1 q.1).1.rotate q.2) hm).1
  simpa only [add_zero] using this

end Published3.Links.CornerDiagonal
