import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Other.Proofs.CharacterVariety.DeformationVariety
import Canon.QHolonomic.EssentialEquality

/-!
# Essential equality of plane algebraic sets

Some proofs compare subsets of `ℂ × ℂ` through their curve parts, defined with polynomials in
`ℂ[X][X]`.  The official notion compares subsets of `Fin 2 → ℂ` through their parts of pure
dimension one, defined with polynomials in two variables.  Under the identification of a pair
`(l, m)` with the point `![l, m]` the two are the same.

## Main results

* `Published3.Links.EssentialEquality.mem_curvePart_iff`: the curve part is the part of pure
  dimension one.
* `Published3.Links.EssentialEquality.essentiallyEqual_iff`: the two relations agree.
-/

open Canon.CharacterVariety APolynomial
open scoped Polynomial

namespace Published3.Links.EssentialEquality

variable (S V W : Set (ℂ × ℂ))

/-- The polynomials that vanish on a set of pairs are those that vanish on the corresponding set of
points. -/
theorem comap_planeVanishingIdeal :
    (planeVanishingIdeal S).comap (toIterated (R := ℂ)).toRingHom =
      MvPolynomial.vanishingIdeal ℂ ((finTwoArrowEquiv ℂ).symm '' S) := by
  refine Ideal.ext fun p => Iff.trans ?_ Set.forall_mem_image.symm
  exact forall₂_congr fun x _ => (congrArg (· = 0) (evalEval_toIterated p x.1 x.2)).to_iff

/-- **The curve part.**  A pair lies in the curve part of a set of pairs exactly when the point with
these coordinates lies in the part of pure dimension one of the corresponding set of points. -/
theorem mem_curvePart_iff (x : ℂ × ℂ) :
    x ∈ curvePart S ↔
      (finTwoArrowEquiv ℂ).symm x ∈ MvPolynomial.purePart ℂ 1 ((finTwoArrowEquiv ℂ).symm '' S) := by
  have hs : Function.Surjective (toIterated (R := ℂ)).toRingHom := toIterated.surjective
  have hdim (P : Ideal ℂ[X][X]) :
      ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ P.comap (toIterated (R := ℂ)).toRingHom) =
        ringKrullDim (ℂ[X][X] ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv _ _ toIterated (Ideal.map_comap_of_surjective _ hs P).symm)
  have hx (P : Ideal ℂ[X][X]) : (finTwoArrowEquiv ℂ).symm x ∈
      MvPolynomial.zeroLocus ℂ (P.comap (toIterated (R := ℂ)).toRingHom) ↔
        ∀ p ∈ P, p.evalEval x.2 x.1 = 0 := by
    refine Iff.trans ?_ toIterated.forall_congr_right
    exact forall₂_congr fun p _ => (congrArg (· = 0) (evalEval_toIterated p x.1 x.2)).to_iff.symm
  rw [MvPolynomial.mem_purePart, ← comap_planeVanishingIdeal,
    Ideal.comap_minimalPrimes_eq_of_surjective hs, Set.exists_mem_image]
  exact exists_congr fun P => and_congr_right fun _ => and_congr (by rw [hdim]; rfl) (hx P).symm

/-- **Essential equality.**  Two sets of pairs `(l, m)` are essentially equal in the sense of the
proofs exactly when the corresponding sets of points `![l, m]` are essentially equal in the official
sense. -/
theorem essentiallyEqual_iff :
    EssentiallyEqual V W ↔ QHolonomic.IsEssentiallyEqual ((finTwoArrowEquiv ℂ).symm '' V)
      ((finTwoArrowEquiv ℂ).symm '' W) := by
  refine exists_congr fun F => ?_
  rw [Set.ext_iff, Set.ext_iff, ← (finTwoArrowEquiv ℂ).symm.forall_congr_right]
  exact forall_congr' fun x => iff_congr (mem_curvePart_iff V x)
    (or_congr (mem_curvePart_iff W x) Iff.rfl)

end Published3.Links.EssentialEquality
