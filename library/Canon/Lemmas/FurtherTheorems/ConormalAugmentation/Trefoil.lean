/-
The augmentation variety of the conormal of the right-handed trefoil.
-/
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Homogeneous
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilSubstitution
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.ClosedBraid

/-!
# The conormal of the right-handed trefoil

The algebra of holomorphic discs on the conormal torus of a right-handed trefoil is that of Ng's
formula for every braid word that closes to the trefoil.  Its augmentation variety is compared with
the coloured HOMFLY-PT invariants.

## Main results

* `FurtherTheorems.ConormalAugmentation.isStableTameIsomorphic_rightTrefoil`: the two algebras.
* `FurtherTheorems.ConormalAugmentation.exists_conormal_rightTrefoil`: there are knots and data for
  which the algebra is defined.
* `FurtherTheorems.ConormalAugmentation.exists_aeval_conormal_rightTrefoil`: the augmentation
  polynomial and the Q-deformed A-polynomial.
-/

noncomputable section

namespace FurtherTheorems.ConormalAugmentation

open Braid KnotContact NgDGA Polynomial Windows
open scoped LaurentPolynomial

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The right-handed trefoil is the closure of `σ³`. -/
theorem isClosure_trefoilWord :
    IsClosure (BraidGroup.mk 2 (FreeGroup.mk trefoilWord)) Knot.rightTrefoil := by
  rw [mk_trefoilWord]
  exact ClosedBraid.isClosure_rightTrefoil

/-- **The Legendrian algebra of the conormal of a right-handed trefoil** is that of every braid word
that closes to the trefoil, read backwards. -/
theorem isStableTameIsomorphic_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil)
    (hd : IsConormalDifferential K J d)
    (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) Knot.rightTrefoil) :
    IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
        w.reverse) := by
  have h := isStableTameIsomorphic_of_isClosure hK hd hw
  with_reducible exact h

/-- Some right-handed trefoil has generic data. -/
theorem exists_conormal_rightTrefoil : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
    K.IsotopicB Knot.rightTrefoil ∧ IsConormalDifferential K J d :=
  let ⟨K, J, d, hK, hd, _⟩ := exists_conormal isClosure_trefoilWord
  ⟨K, J, d, hK, hd⟩

/-- The polynomial that cuts out the surfaces of the variety. -/
theorem cutsOut_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil)
    (hd : IsConormalDifferential K J d) :
    CutsOut (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]
      (trefoilPoly ℤ) : MvPolynomial (Fin 3) ℤ) 2 (conormalVariety d) := by
  rw [conormalVariety_eq_of_isClosure hK hd isClosure_trefoilWord]
  exact FurtherTheory.cutsOut_atV isAugmentationPolynomial_trefoilWord

/-- **The right-handed trefoil.** The surfaces of the augmentation variety of the Legendrian algebra
are cut out by an integer polynomial `Aug`.  Let `A` be the Q-deformed A-polynomial of the coloured
invariants.  Then `Aug(t λ, μ, t²)` is a non-zero constant times `A` at `y = λ`, `x = μ`,
`a = t⁻¹`. -/
theorem exists_aeval_conormal_rightTrefoil (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (μ t : Fˣ)
    (hμ : (μ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0))
    (ht : (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1))
    (hK : K.IsotopicB Knot.rightTrefoil) (hd : IsConormalDifferential K J d)
    {P : ℕ → Homfly.AQField} (hP : Homfly.IsSymmetricColouredHomfly Knot.rightTrefoil P)
    {A : ℤ[T;T⁻¹][X][X]} (hA : Homfly.IsQDeformedAPolynomial P A) :
    (∃ Aug : MvPolynomial (Fin 3) ℤ, CutsOut Aug 2 (conormalVariety d)) ∧
      ∀ Aug : MvPolynomial (Fin 3) ℤ, CutsOut Aug 2 (conormalVariety d) → ∃ c : F, c ≠ 0 ∧
        (MvPolynomial.aeval ![LaurentPolynomial.C (t : F) * LaurentPolynomial.T 1,
          LaurentPolynomial.C (μ : F), LaurentPolynomial.C ((t : F) ^ 2)] Aug : F[T;T⁻¹]) =
          LaurentPolynomial.C c * toLaurent ((A.map (mapRingHom
            (LaurentPolynomial.eval₂ (Int.castRingHom F) t⁻¹))).map (evalRingHom (μ : F))) := by
  refine ⟨⟨_, cutsOut_rightTrefoil hK hd⟩, fun Aug hAug => ?_⟩
  obtain rfl := Homfly.SymColour.eq_trefoilSeq hP
  obtain ⟨r, hr, rfl⟩ := Homfly.SymColour.eq_of_isQDeformedAPolynomial_trefoilSeq hA
  have hne : (μ : F) ^ 2 ≠ (t : F) ^ 2 := fun h => by
    rw [hμ, ht, ← map_pow, ← map_pow] at h
    have h2 := congrArg (MvPolynomial.eval ![1, 2])
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F h)
    norm_num at h2
  obtain ⟨c, hc, heq⟩ := Homfly.SymColour.exists_mul_eq_map_trefoilA hne hr
  set l : F[T;T⁻¹] := LaurentPolynomial.C ((t⁻¹ : Fˣ) : F) * LaurentPolynomial.T 1 with hl
  set m : F[T;T⁻¹] := LaurentPolynomial.C ((t⁻¹ : Fˣ) ^ 2 * μ : Fˣ) with hm
  set V : F[T;T⁻¹] := LaurentPolynomial.C ((t : F) ^ 2) with hV
  have e0 : LaurentPolynomial.C (t : F) * LaurentPolynomial.T 1 = V * l := by
    rw [hV, hl, ← mul_assoc, ← map_mul]
    congr 2
    simp [pow_two]
  have e1 : LaurentPolynomial.C (μ : F) = V * m := by
    rw [hV, hm, ← map_mul]
    congr 1
    simp
  have hval : MvPolynomial.aeval ![V * l, V * m, V] (MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] (trefoilPoly ℤ) :
        MvPolynomial (Fin 3) ℤ) = -V ^ 3 * Homfly.SymColour.trefoilCordPoly l m V := by
    rw [aeval_trefoilPoly, Homfly.SymColour.trefoilCordPoly]
    simp
    ring
  rw [e0, e1]
  have hV3 : V ^ 3 = LaurentPolynomial.C ((t : F) ^ 6) := by
    rw [hV, ← map_pow, ← pow_mul]
  have h6 : (t : F) ^ 6 * c ≠ 0 := mul_ne_zero (pow_ne_zero 6 t.ne_zero) hc
  have hT := cutsOut_rightTrefoil hK hd
  rcases PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq hT.1 hAug.1 hT.2.1 hAug.2.1
    (hT.2.2.2.trans hAug.2.2.2.symm) with rfl | rfl
  · exact ⟨-((t : F) ^ 6 * c), neg_ne_zero.2 h6, by rw [hval, heq, hV3]; simp; ring⟩
  · exact ⟨(t : F) ^ 6 * c, h6, by rw [map_neg, hval, heq, hV3]; simp; ring⟩

end FurtherTheorems.ConormalAugmentation
