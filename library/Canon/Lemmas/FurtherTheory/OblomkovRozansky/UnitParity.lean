import Canon.OblomkovRozansky.ClosureInvariants

/-!
# Parity and degree of the unit of convolution

The scalar `-1` in the factor of `T_sc` that counts the degree `t` fixes every triple.  Together
with the sign of the parity it acts as one and the same scalar on a factorization and on its derived
invariants, and on the unit of convolution it is the identity: there the parity is that of the
degree.

## Main results

* `FurtherTheory.sign_rep_derivedInvariants`: the derived invariants keep the scalar.
* `FurtherTheory.sign_rep_unit`: the scalar of the unit is `1`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

open FreeTriple

variable {n : ℕ}

/-- The element `-1` of the factor of `T_sc` that counts the degree `t`. -/
def minusDegree (n : ℕ) : EquivGroup Unit n 1 :=
  ((), fun _ => 1, 1, -1)

theorem minusDegree_smul (z : (restrictedSpace n).Point) : (minusDegree n)⁻¹ • z = z := by
  refine RestrictedPoint.ext (FreeTriple.ext ?_ ?_ ?_) ?_
  · show pairFactor _ 0 • conj _ z.triple.pair 0 = _
    simp [pairFactor, conj, matrixPart, pair, minusDegree]
  · show pairFactor _ 1 • conj _ z.triple.pair 1 = _
    simp [pairFactor, conj, matrixPart, pair, minusDegree]
  · rw [show ((minusDegree n)⁻¹ • z).triple = (minusDegree n)⁻¹ • z.triple from rfl, v_smul]
    simp [matrixPart, minusDegree]
  · rw [smul_Y']
    simp [pairFactor, matrixPart, minusDegree]

theorem monomialWeight_minusDegree (T : Finset (Root n 1)) :
    ((monomialWeight Unit T (scalingStrong n (minusDegree n)) : ℂˣ) : ℂ) = (-1) ^ T.card := by
  have h : ∀ a : Root n 1, rootWeight Unit a (scalingStrong n (minusDegree n)) = -1 := fun a => by
    simp [rootWeight, scalingStrong, minusDegree]
  simp [monomialWeight, MonoidHom.finsetProd_apply, h]

/-- If the sign of the parity times that of the degree is the scalar `c` on a factorization, it is
so on its derived invariants. -/
theorem sign_rep_derivedInvariants {P : MixedFactorization (restrictedSpace n) fun _ => 0}
    {c : ℂ} (h : ∀ w, P.sign (P.rep (minusDegree n) w) = c • w)
    (m : (invariantComplex P).carrier) :
    (invariantComplex P).sign ((invariantComplex P).rep (minusDegree n) m) = c • m := by
  refine Subtype.ext (funext fun T => funext fun (z : ProductPoint (restrictedSpace n)) => ?_)
  let m' : Finset (Root n 1) → (productSpace (restrictedSpace n)).Point → P.carrier := m.1
  have hs : strongIncl Unit n 1 (scalingStrong n (minusDegree n)) = minusDegree n := by
    rw [strongIncl_scalingStrong]
    rfl
  have hz : translatePoint (1 : borelSubgroup n)⁻¹
      ((strongIncl Unit n 1 (scalingStrong n (minusDegree n)))⁻¹ • z) = z := by
    refine Prod.ext ?_ ?_
    · show (1 : borelSubgroup n)⁻¹ * (z.1 * _) = z.1
      rw [hs]
      simp [minusDegree]
    · rw [hs]
      exact minusDegree_smul z.2
  have h1 := h (m' T z)
  rw [← hs] at h1
  refine Eq.trans (b := (-1 : ℂ) ^ T.card •
    P.sign ((monomialWeight Unit T (scalingStrong n (minusDegree n)) : ℂ) •
      P.rep (strongIncl Unit n 1 (scalingStrong n (minusDegree n))) (m' T z))) ?_ ?_
  · exact congrArg (fun q => (-1 : ℂ) ^ T.card •
      P.sign ((monomialWeight Unit T (scalingStrong n (minusDegree n)) : ℂ) •
        P.rep (strongIncl Unit n 1 (scalingStrong n (minusDegree n))) (m' T q))) hz
  · rw [map_smul, h1, monomialWeight_minusDegree, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]
    rfl

/-- On the unit of convolution the parity is that of the degree `t`. -/
theorem sign_rep_unit {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (w : U.carrier) :
    U.sign (U.rep (closureHom n (minusDegree n)) w) = w := by
  obtain ⟨e, he, hs, -, -⟩ := hU
  let s : StrongGroup (GL (Fin n) ℂ) n 2 := (1, 1, 1, -1)
  have h1 : closureHom n (minusDegree n) = strongIncl (GL (Fin n) ℂ) n 2 s :=
    Prod.ext rfl (Prod.ext (funext fun _ => (map_one borelDiag).symm) rfl)
  have h2 : ∀ a : Root n 2, unitRowWeight a s = -1 := fun a => by
    by_cases h : a.copy = 0 <;> simp [unitRowWeight, s, h]
  have h3 : unitBottom s = (-1) ^ lowerCount n := by simp [unitBottom, s]
  suffices U.sign.comp (U.rep (closureHom n (minusDegree n))) = LinearMap.id from
    LinearMap.congr_fun this w
  refine e.ext fun A => ?_
  show U.sign (U.rep (closureHom n (minusDegree n)) (e A)) = e A
  rw [h1, he, map_smul, hs, h3, smul_smul]
  simp [h2, ← mul_pow, ← pow_add]

end FurtherTheory
