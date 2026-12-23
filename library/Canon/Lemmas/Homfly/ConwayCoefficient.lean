/-
The HOMFLY polynomial at `l = 1` is the Conway polynomial.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.QuantumSpecialization
import Canon.Lemmas.LinkPoly.ConwayDescent

/-!
# The HOMFLY polynomial at `l = 1` and the Conway polynomial

At `l = 1` the skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` of the HOMFLY polynomial becomes
the relation `∇(L₊) - ∇(L₋) = z ∇(L₀)` of the Conway polynomial.  Since a function on links with
the normalisation and the skein relation is unique, the HOMFLY polynomial of a link, read at
`l = 1` coefficient by coefficient, is the Conway polynomial of every diagram of the link.

## Main results

* `Homfly.mapRingHom_polynomial_eq_conway`: the equality in the Laurent polynomials in `m` over
  the rational numbers.
* `Homfly.eval₂_one_coeff_polynomial`, `Homfly.eval₂_one_coeff_polynomial_of_neg`: the
  coefficient of `m ^ l` at `l = 1` is the coefficient of `z ^ l` of the Conway polynomial, and
  `0` for negative `l`.
-/

open scoped Manifold

open LaurentPolynomial

namespace Homfly

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
  {D : Σ D : Diagram.PD, D.Orientation}

/-- The HOMFLY polynomial of a link at `l = 1`, every coefficient of a power of `m` being
evaluated there, is the Conway polynomial of each oriented diagram of the link. -/
theorem mapRingHom_polynomial_eq_conway (hD : D.1.IsDiagramOfSphere D.2 L) :
    AddMonoidAlgebra.mapRingHom ℤ (eval₂ (Int.castRingHom ℚ) 1) (polynomial L) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Polynomial.toLaurent (LinkPoly.conway D.1 D.2)) := by
  obtain ⟨Pc, hPc, hval⟩ := exists_isHomflyPolynomial_of_isHomflyPT
    (Polynomial.isRegular_X (R := ℤ)).left LinkPoly.isHomflyPT_conway
  let f : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (eval₂ (Int.castRingHom ℚ) 1)
  let g : Polynomial ℤ →+* LaurentPolynomial ℚ :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).comp Polynomial.toLaurent
  have ef : ∀ (p : LaurentPolynomial (LaurentPolynomial ℤ)) (a : ℤ),
      (f p).coeff a = eval₂ (Int.castRingHom ℚ) 1 (p.coeff a) := fun p a =>
    AddMonoidAlgebra.coeff_mapRingHom _ _ _
  have ea : Units.map (f : LaurentPolynomial (LaurentPolynomial ℤ) →* LaurentPolynomial ℚ)
      laurentV⁻¹ = Units.map (g : Polynomial ℤ →* LaurentPolynomial ℚ) 1 := by
    rw [map_one]
    refine Units.ext (LaurentPolynomial.ext fun a => ?_)
    show (f (C (T (-1)))).coeff a = (1 : LaurentPolynomial ℚ).coeff a
    rw [ef, C_apply, ← map_one (C : ℚ →+* LaurentPolynomial ℚ), C_apply]
    split_ifs <;> simp
  have eg : g Polynomial.X = T 1 := by
    refine LaurentPolynomial.ext fun a => ?_
    show (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
      (Polynomial.toLaurent Polynomial.X)).coeff a = _
    rw [Polynomial.toLaurent_X, AddMonoidAlgebra.coeff_mapRingHom, T_apply, T_apply]
    split_ifs <;> simp
  have ez : f (T 1) = g Polynomial.X := by
    rw [eg]
    refine LaurentPolynomial.ext fun a => ?_
    rw [ef, T_apply, T_apply]
    split_ifs <;> simp
  have hz : IsLeftRegular (g Polynomial.X) := by
    rw [eg]
    exact (isUnit_T 1).isRegular.left
  have h1 := polynomial_isHomflyPolynomial.map f (ez ▸ hz)
  have h2 := hPc.map g hz
  rw [ea, ez] at h1
  have h3 := congrFun (congrFun (h1.ext h2) n) L
  rw [← hval n L D hD]
  exact h3

/-- The coefficient of `m ^ l` of the HOMFLY polynomial of a link, at `l = 1`, is the coefficient
of `z ^ l` of the Conway polynomial of each oriented diagram of the link. -/
theorem eval₂_one_coeff_polynomial (hD : D.1.IsDiagramOfSphere D.2 L) (l : ℕ) :
    eval₂ (Int.castRingHom ℚ) 1 ((polynomial L).coeff l) = (LinkPoly.conway D.1 D.2).coeff l := by
  have h := congrArg (fun p => p.coeff (l : ℤ)) (mapRingHom_polynomial_eq_conway hD)
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at h
  rw [h, coeff_toLaurent]
  have h6 : Finsupp.mapDomain (⇑Nat.castEmbedding) (LinkPoly.conway D.1 D.2).toFinsupp.coeff
      ((l : ℕ) : ℤ) = (LinkPoly.conway D.1 D.2).toFinsupp.coeff l :=
    Finsupp.mapDomain_apply Nat.cast_injective _ l
  rw [h6]
  rfl

/-- The coefficient of a negative power of `m` of the HOMFLY polynomial of a link vanishes at
`l = 1`. -/
theorem eval₂_one_coeff_polynomial_of_neg
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {l : ℤ}
    (hl : l < 0) : eval₂ (Int.castRingHom ℚ) 1 ((polynomial L).coeff l) = 0 := by
  obtain ⟨P, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link L
  have h := congrArg (fun p => p.coeff l)
    (mapRingHom_polynomial_eq_conway (D := ⟨P, o⟩) hD)
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at h
  rw [h, coeff_toLaurent, Finsupp.mapDomain_of_notMem_range, map_zero]
  rintro ⟨k, hk⟩
  have : (0 : ℤ) ≤ l := hk ▸ Int.natCast_nonneg k
  exact absurd this (not_le.2 hl)

end Homfly
