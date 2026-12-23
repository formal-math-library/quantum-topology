import Canon.Lemmas.Kontsevich.Link.Normalized
import Canon.Lemmas.Links2.Proofs.Kontsevich.Normalized

/-!
# The correction of the Kontsevich integral for the maxima of a link

The proof that the Kontsevich integral is an invariant corrects a series of chord diagrams for the
critical points of a link by `Canon.Kontsevich.curveCorrection`: on each component it takes the
connected sum with a power of a series whose exponent is the number of maxima less one
(`Published2.Links.Kontsevich.ofUnframedTerms_curveCorrection`).  The correction of the integral of
a Morse link by the inverse of the integral of the hump is the official
`Kontsevich.normalizedIntegral`, and one more connected sum with this inverse on each component
gives the official `Kontsevich.finalIntegral`.

## Main statements

* `Published2.Links.Kontsevich.unframedSeriesEquiv_curveCorrection`
* `Published2.Links.Kontsevich.foldr_connectedSum_curveCorrection`
-/

open scoped Manifold
open Real ChordDiagram
open Canon.FiniteType (Skeleton ChordSpace UnframedCircleSeries)

namespace Published2.Links.Kontsevich

variable {n : ℕ}

/-- Connected sums with products along the circles of a list are those with the second factors
followed by those with the first ones. -/
theorem foldr_connectedSum_mul {R : Type*} [CommRing R] (a b : Fin n → Completed R 1)
    (l : List (Fin n)) (x : Completed R n) :
    l.foldr (fun i y ↦ Completed.connectedSum i (a i * b i) y) x =
      l.foldr (fun i y ↦ Completed.connectedSum i (a i) y)
        (l.foldr (fun i y ↦ Completed.connectedSum i (b i) y) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih, Completed.connectedSum_mul]
    congr 1
    generalize l.foldr (fun i y ↦ Completed.connectedSum i (b i) y) x = z
    clear ih
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih, Completed.connectedSum_connectedSum_comm]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
  {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}

/-- **The correction of the integral of a Morse link by the inverse of the integral of the hump is
the official normalised Kontsevich integral.** -/
theorem unframedSeriesEquiv_curveCorrection (hL : L.IsMorse)
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    (hZ : Canon.Kontsevich.HasIntegral (fun i s ↦ L i (2 * π * s)) Z) :
    ChordDiagram.unframedSeriesEquiv
        (Canon.Kontsevich.curveCorrection (fun i s ↦ L i (2 * π * s)) ν Z) =
      _root_.Kontsevich.normalizedIntegral L := by
  rw [ChordDiagram.unframedSeriesEquiv_apply, ofUnframedTerms_curveCorrection,
    _root_.Kontsevich.ofCircleSeries_nu hH hν,
    _root_.Kontsevich.ofUnframedTerms_eq_integral_of_hasIntegral L hL hZ,
    _root_.Kontsevich.normalizedIntegral_of_isMorse hL]
  rfl

/-- **With one more connected sum on each component it is the official final Kontsevich
integral**, where the exponent is the number of maxima itself. -/
theorem foldr_connectedSum_curveCorrection (hL : L.IsMorse)
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    (hZ : Canon.Kontsevich.HasIntegral (fun i s ↦ L i (2 * π * s)) Z) :
    (List.finRange n).foldr (fun i y ↦ Completed.connectedSum i (Completed.ofCircleSeries ν) y)
        (ChordDiagram.unframedSeriesEquiv
          (Canon.Kontsevich.curveCorrection (fun i s ↦ L i (2 * π * s)) ν Z)) =
      _root_.Kontsevich.finalIntegral L := by
  rw [unframedSeriesEquiv_curveCorrection hL hH hν hZ,
    _root_.Kontsevich.normalizedIntegral_of_isMorse hL,
    _root_.Kontsevich.finalIntegral_of_isMorse hL, _root_.Kontsevich.normalizedIntegral.ofMorse,
    ← foldr_connectedSum_mul, _root_.Kontsevich.ofCircleSeries_nu hH hν]
  refine congrArg (fun f ↦ List.foldr f _ _) (funext fun i ↦ ?_)
  have h : 1 ≤ _root_.Kontsevich.finalIntegral.numMaxima L i :=
    (Nat.le_div_iff_mul_le two_pos).2 (_root_.Kontsevich.LinkInvariance.two_le_numCritical hL i)
  rw [← pow_succ', Nat.sub_add_cancel h]

end Published2.Links.Kontsevich
