/-
Lemmas only: the bottom of the tower of the diagram of genus one of the three-sphere.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerTheory.Naturality.System.TorusEdge
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram

/-!
# The diagram of genus one in any degrees

The torus diagram of the three-sphere has one generator.  All classes of discs at it agree, with
index and multiplicity zero, so every function is a relative grading, the indeterminacy is zero and
nothing is counted over the integers.  The bottom of its tower is the degree given to the generator.

## Main results

* `FloerTheory.CorrectionTermTests.isLeastFreeDegree_genusOne`: that degree and no other number.
-/

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer FloerAnalysis HeegaardFloer.PolynomialHomology
open FloerAnalysis.GradedTower FloerAnalysis.PolynomialHomology
open StabilisationExample (stabilisedBase)

noncomputable section

namespace FloerTheory.CorrectionTermTests

/-- Every class between generators of the torus diagram has multiplicity zero at the basepoint. -/
theorem eq_zero_of_hasClassMultiplicity_genusOne (x y : stabilisedBase.Generator)
    (φ : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      x.1 y.1) (n : ℤ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint φ n) : n = 0 := by
  have := NaturalitySystem.subsingleton_whitneyClass_stabilisedBase x y
  have h1 := StabilisedVertex.continuationCount_eq x y 0
  rw [if_pos rfl] at h1
  unfold continuationCount at h1
  have hne : ∀ {α : Type} (U : Set α), (U.ncard : ZMod 2) = 1 → U.Nonempty := fun U h => by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp at h
    · exact hU
  obtain ⟨_, φ₀, -, hm₀, -⟩ := hne _ h1
  exact (hm₀ n).1 (Subsingleton.elim φ φ₀ ▸ hn)

/-- Every class between generators of the torus diagram has index zero. -/
theorem eq_zero_of_hasClassMaslovIndex_genusOne (x y : stabilisedBase.Generator)
    (φ : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      x.1 y.1) (μ : ℤ)
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) φ μ) : μ = 0 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b →
      ∀ ψ : WhitneyClass (torus a) (torus b) u v,
        HasClassMaslovIndex SymmetricProductSpace.mk a b ψ μ → μ = 0 from
    this _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle x.2 y.2 φ hμ
  rintro _ _ u v rfl rfl hu hv ψ hψ
  exact (TorusModel.isMaslovIndex_iff hu hv ψ μ).1 hψ

/-- The torus diagram has no indeterminacy. -/
theorem gradingIndeterminacy_genusOne (G : Set stabilisedBase.Generator) :
    stabilisedBase.gradingIndeterminacy G = 0 := by
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  refine Int.natAbs_eq_zero.2 ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).1
    (le_bot_iff.1 (Ideal.span_le.2 ?_)))
  rintro _ ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  rw [eq_zero_of_hasClassMaslovIndex_genusOne x x ψ μ hμ,
    eq_zero_of_hasClassMultiplicity_genusOne x x ψ n hn]
  rfl

/-- Every function grades the torus diagram, which has one generator. -/
theorem isRelativeGrading_genusOne (G : Set stabilisedBase.Generator)
    (M : stabilisedBase.Generator → ℤ) : stabilisedBase.IsRelativeGrading G M := by
  intro x _ y _ φ μ n hμ hn
  obtain rfl : x = y := Subtype.ext
    ((StabilisedVertex.coe_generator x).trans (StabilisedVertex.coe_generator y).symm)
  rw [eq_zero_of_hasClassMaslovIndex_genusOne x x φ μ hμ,
    eq_zero_of_hasClassMultiplicity_genusOne x x φ n hn, sub_self]
  rfl

/-- The one generator. -/
theorem nonempty_unique_genusOne :
    Nonempty (Unique (Set.univ : Set stabilisedBase.Generator)) := by
  have h : (StabilisedVertex.crossing : SymmetricProductSpace AngleTorus 1) ∈
      torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) := by
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus]
    rfl
  exact ⟨{ default := ⟨⟨_, h⟩, trivial⟩
           uniq := fun y => Subtype.ext (Subtype.ext (StabilisedVertex.coe_generator y.1)) }⟩

/-- Over the integers nothing is counted on the torus diagram. -/
theorem integralCoefficients_genusOne (or : stabilisedBase.Orientations)
    (J : stabilisedBase.StructurePath) (G : Set stabilisedBase.Generator) (x y : G) (n : ℤ) :
    integralCoefficients or J G x y n = 0 := by
  simp only [integralCoefficients, integralCoefficients.model,
    AnalyticDiagram.integralHomology.count]
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => one_ne_zero
      (eq_zero_of_hasClassMaslovIndex_genusOne _ _ φ 1 ((h.1 1).2 rfl))

/-- **With the one generator of `G` in degree `M x` and the shift `a` the bottom is `M x + a` and
no other number.** -/
theorem isLeastFreeDegree_genusOne (or : stabilisedBase.Orientations)
    (J : stabilisedBase.StructurePath) (G : Set stabilisedBase.Generator) [Unique G]
    (M : stabilisedBase.Generator → ℤ) (a d : ℚ) :
    IsLeastFreeDegree
        (plusPiece or J G
          ⟨M, isRelativeGrading_genusOne _ _, gradingIndeterminacy_genusOne _⟩)
        (infinityImage or J G) a d ↔ d = M (default : G).1 + a := by
  have H : IsGradedBy (integralCoefficients or J G) fun x : G => M x.1 :=
    ⟨fun x y n _ => integralCoefficients_genusOne or J _ x y n,
      fun x y n h => absurd (integralCoefficients_genusOne or J _ x y n) h⟩
  have h := FloerTheory.isLevelTowerBottom_of_unique H a
  exact ⟨fun hd => IsLeast.unique hd h, fun hd => hd ▸ h⟩

end FloerTheory.CorrectionTermTests

end
