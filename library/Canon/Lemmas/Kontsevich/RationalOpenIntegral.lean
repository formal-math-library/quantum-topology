/-
The Kontsevich integral of a knot as a series of open diagrams with rational coefficients.
-/
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.OpenIntegral

/-!
# The open Kontsevich integral over the rational numbers

The final framed integral of a Morse knot is a series of chord diagrams with rational
coefficients.  The symmetrisation is a bijection over the rational numbers too, so the series of
open diagrams made from the integral, in both normalisations, comes from exactly one series of
open diagrams over the rational numbers.  The change of coefficients respects the disjoint union,
hence the logarithm and its parts with a given number of loops, so these are rational as well.

## Main results

* `ChordDiagram.Space.Completed.IsRational.exists_mapCoeff`: a rational series of chord diagrams
  comes from one over the rational numbers.
* `SkeinStructure.LoopExpansion.component_log_eq_baseChange`,
  `SkeinStructure.LoopExpansion.component_loopPart_log_eq_baseChange`: the logarithm and its loop
  parts under the change of coefficients.
* `Kontsevich.existsUnique_rational_openIntegral`,
  `Kontsevich.existsUnique_rational_normalizedOpenIntegral`: the integral among open diagrams
  comes from exactly one series over the rational numbers.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

/-- A rational series of chord diagrams comes from a series over the rational numbers. -/
theorem Space.Completed.IsRational.exists_mapCoeff {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {x : Space.Completed R k} (hx : x.IsRational) :
    ∃ y : Space.Completed ℚ k, Space.Completed.mapCoeff (algebraMap ℚ R) y = x := by
  choose c hc hxc using hx
  refine ⟨fun d => ⟨(c d).sum fun D q => q • Space.of ℚ D, Submodule.sum_mem _ fun D hD =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hc d D hD, rfl⟩)⟩, ?_⟩
  funext d
  refine Subtype.ext ((Space.Completed.mapCoeff_apply _ _ d).trans ?_)
  rw [hxc d]
  refine (map_sum (Space.mapCoeff (k := k) (algebraMap ℚ R)) _ _).trans
    (Finset.sum_congr rfl fun D _ => ?_)
  rw [Space.mapCoeff_smul, Space.mapCoeff_of]

end ChordDiagram

namespace SkeinStructure.LoopExpansion

open Jacobi

variable {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L] (φ : F →+* L)

/-- The change of coefficients respects the disjoint union of open diagrams. -/
theorem baseChange_mul (x y : OpenSpace F) :
    baseChange φ _ (x * y) = baseChange φ _ x * baseChange φ _ y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      rw [OpenSpace.of_mul_of, baseChange_of, baseChange_of, baseChange_of, OpenSpace.of_mul_of]
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha =>
      rw [Algebra.mul_smul_comm (A := OpenSpace F), map_smulₛₗ, ha, map_smulₛₗ,
        Algebra.mul_smul_comm (A := OpenSpace L)]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha =>
    rw [Algebra.smul_mul_assoc (A := OpenSpace F), map_smulₛₗ, ha, map_smulₛₗ,
      Algebra.smul_mul_assoc (A := OpenSpace L)]

/-- The change of coefficients keeps the empty diagram. -/
theorem baseChange_one : baseChange φ _ (1 : OpenSpace F) = 1 := by
  rw [OpenSpace.one_def, baseChange_of, OpenSpace.one_def]

variable {φ} {x : GradedCompletion (TangleSpace.degreePart F fun _ : Unit => SiteKind.asterisk)}
  {X : GradedCompletion (TangleSpace.degreePart L fun _ : Unit => SiteKind.asterisk)}

/-- **The logarithm under the change of coefficients.**  If the terms of one series of open
diagrams come from those of another, so do the terms of their logarithms. -/
theorem component_log_eq_baseChange
    (h : ∀ d, GradedCompletion.component _ d X = baseChange φ _ (GradedCompletion.component _ d x))
    (d : ℕ) : GradedCompletion.component _ d (GradedCompletion.log X) =
      baseChange φ _ (GradedCompletion.component _ d (GradedCompletion.log x)) := by
  have h1 : ∀ e, GradedCompletion.component _ e (X - 1) =
      baseChange φ _ (GradedCompletion.component _ e (x - 1)) := fun e => by
    refine (map_sub (GradedCompletion.component _ e) X 1).trans (Eq.trans ?_
      (congrArg (baseChange φ _) (map_sub (GradedCompletion.component _ e) x 1)).symm)
    rw [h, GradedCompletion.component_one, GradedCompletion.component_one]
    refine Eq.trans ?_ (map_sub (baseChange φ _) _ _).symm
    split_ifs
    · rw [baseChange_one]
    · rw [map_zero]
  have hp : ∀ j e, GradedCompletion.component _ e ((X - 1) ^ j) =
      baseChange φ _ (GradedCompletion.component _ e ((x - 1) ^ j)) := fun j => by
    induction j with
    | zero =>
      intro e
      rw [pow_zero, pow_zero, GradedCompletion.component_one, GradedCompletion.component_one]
      split_ifs
      · rw [baseChange_one]
      · rw [map_zero]
    | succ j ih =>
      intro e
      rw [pow_succ, pow_succ, GradedCompletion.component_mul, GradedCompletion.component_mul,
        map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [baseChange_mul, ih, h1]
  rw [GradedCompletion.component_log, GradedCompletion.component_log, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp, map_smulₛₗ]
  congr 1
  exact (map_ratCast φ _).symm

/-- The parts of the logarithm with a given number of loops under the change of coefficients. -/
theorem component_loopPart_log_eq_baseChange
    (h : ∀ d, GradedCompletion.component _ d X = baseChange φ _ (GradedCompletion.component _ d x))
    (n d : ℕ) : GradedCompletion.component _ d (loopPart L n (GradedCompletion.log X)) =
      baseChange φ _ (GradedCompletion.component _ d (loopPart F n (GradedCompletion.log x))) := by
  rw [loopPart, GradedCompletion.component_mapL, loopPart, GradedCompletion.component_mapL,
    component_log_eq_baseChange h, baseChange_loopComponent]

end SkeinStructure.LoopExpansion

namespace Kontsevich

open Jacobi SkeinStructure.LoopExpansion

/-- The series of open diagrams made from a rational series of chord diagrams on a circle comes
from exactly one series of open diagrams over the rational numbers. -/
theorem existsUnique_rational_symmetrizationInverse {z : ChordDiagram.Space.Completed ℂ 1}
    (hz : z.IsRational) :
    ∃! x : GradedCompletion (TangleSpace.degreePart ℚ fun _ : Unit => SiteKind.asterisk),
      ∀ d, GradedCompletion.component _ d (symmetrizationInverse (ofCompletedChordSpace ℂ z)) =
        baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d x) := by
  obtain ⟨y, rfl⟩ := hz.exists_mapCoeff
  obtain ⟨x, hx⟩ := (completedSymmetrization_bijective ℚ).2 (ofCompletedChordSpace ℚ y)
  have key : ∀ d, GradedCompletion.component _ d (symmetrizationInverse
      (ofCompletedChordSpace ℂ (ChordDiagram.Space.Completed.mapCoeff (algebraMap ℚ ℂ) y))) =
        baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d x) := fun d => by
    refine (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
      (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
      ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
    refine (symmetrizationAt_component_symmetrizationInverse _ d).trans ?_
    have h := congrArg (GradedCompletion.component _ d) hx
    rw [completedSymmetrization, GradedCompletion.component_mapL,
      component_ofCompletedChordSpace] at h
    rw [← baseChange_symmetrizationAt, h, baseChange_ofChordSpace,
      ChordDiagram.Space.Completed.mapCoeff_apply]
  exact ⟨x, key, fun x' hx' => GradedCompletion.ext fun d =>
    baseChange_rat_injective (L := ℂ) _ ((hx' d).symm.trans (key d))⟩

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- **The open integral is rational**: it comes from exactly one series of open diagrams over the
rational numbers. -/
theorem existsUnique_rational_openIntegral :
    ∃! x : GradedCompletion (TangleSpace.degreePart ℚ fun _ : Unit => SiteKind.asterisk),
      ∀ d, GradedCompletion.component _ d (openIntegral K) =
        baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d x) :=
  existsUnique_rational_symmetrizationInverse <| isRational_finalFramedIntegral_of_isMorse _
    (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.2 _

/-- **The normalised open integral is rational**: it comes from exactly one series of open
diagrams over the rational numbers. -/
theorem existsUnique_rational_normalizedOpenIntegral :
    ∃! x : GradedCompletion (TangleSpace.degreePart ℚ fun _ : Unit => SiteKind.asterisk),
      ∀ d, GradedCompletion.component _ d (normalizedOpenIntegral K) =
        baseChange (algebraMap ℚ ℂ) _ (GradedCompletion.component _ d x) :=
  existsUnique_rational_symmetrizationInverse <|
    (isRational_finalFramedIntegral_of_isMorse _
      (framedLinkIntegral.morsePosition ⟨K, 0⟩).2.2 _).mul
        ((isRational_finalFramedIntegral_of_isMorse _ Invariance.isMorse_hump 0).ringInverse
          (finalFramedIntegral_apply_zero _ _))

end Kontsevich

end
