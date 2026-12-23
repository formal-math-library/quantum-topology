import Canon.Bridge.Proofs.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpGeometry

/-!
# The hump

The hump of the proof of the invariance of the Kontsevich integral, a family of one closed curve of
period one, is the official hump `Kontsevich.hump`, of period `2π`, raised by one half.

## Main results

* `Published2.Links.Kontsevich.humpFamily_apply`
* `Published2.Links.Kontsevich.exists_isotopicB_hump`
* `Published2.Links.Kontsevich.ofUnframedTerms_eq_integral_hump`
-/

open scoped Manifold
open Real

namespace Published2.Links.Kontsevich

/-- At every parameter `s` the hump of the proof is the point of the official hump at `2πs`, raised
by one half. -/
theorem humpFamily_apply (i : Fin 1) (s : ℝ) :
    Canon.Kontsevich.humpFamily i s =
      _root_.Kontsevich.hump i (2 * π * s) + (1 / 2 : ℝ) • EuclideanSpace.single 2 1 := by
  change Canon.Kontsevich.humpCurve s =
    _root_.Kontsevich.humpCurve (2 * π * s) + (1 / 2 : ℝ) • EuclideanSpace.single 2 1
  ext j
  fin_cases j <;>
    simp [_root_.Kontsevich.humpCurve, Canon.Kontsevich.humpCurve, _root_.Kontsevich.humpHeight]

/-- The hump of the proof, read with period `2π`, is a Morse link isotopic to the official hump, on
which the height has the same critical parameters. -/
theorem exists_isotopicB_hump :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i s, Canon.Kontsevich.humpFamily i s = L i (2 * π * s)) ∧ L.IsMorse ∧
        L.IsotopicB _root_.Kontsevich.hump ∧
          ∀ i, deriv (L.height i) = deriv (_root_.Kontsevich.hump.height i) := by
  refine ⟨_root_.Kontsevich.raisedHump (1 / 2), humpFamily_apply,
    _root_.Kontsevich.isMorse_raisedHump _, _root_.Kontsevich.isotopicB_raisedHump _, fun i ↦ ?_⟩
  rw [_root_.Kontsevich.height_raisedHump]
  exact funext fun s ↦ deriv_add_const _

/-- The Kontsevich integral of the hump of the proof is that of the official hump. -/
theorem ofUnframedTerms_eq_integral_hump
    {H : ∀ m, Canon.FiniteType.ChordSpace ℂ (Canon.FiniteType.Skeleton.circles 1) m}
    (hH : Canon.Kontsevich.HasIntegral Canon.Kontsevich.humpFamily H) :
    ChordDiagram.Completed.ofUnframedTerms H =
      _root_.Kontsevich.integral _root_.Kontsevich.hump :=
  _root_.Kontsevich.ofUnframedTerms_eq_integral_hump ⟨Canon.Kontsevich.isMorse_hump, hH⟩

end Published2.Links.Kontsevich
