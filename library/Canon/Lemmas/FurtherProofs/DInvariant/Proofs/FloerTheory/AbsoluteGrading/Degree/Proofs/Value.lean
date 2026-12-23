import Canon.Lemmas.FloerTheory.AbsoluteGrading.Algebra.PairValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Values
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.FrameTerm

/-!
# The value of a generator

For a diffeomorphism `s` in general position the standard system and its image, with the stems and
the moved stems as tethers, give to a generator a class `l` and, for each choice of the orientations
of the circles, a crossing value. The mean of the crossing values, plus a quarter of the turns of
the moved tether, is the number whose centred value with the winding vectors of the two frames
makes, with the term of the two frames, the degree.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.orient`,
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.signAngle`: chosen orientations.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsPairData`: what a crossing
  value is computed with.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.tetherTurns`: the turns of the
  moved tether.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue`: the value. -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} {n : ℕ}

/-- The circles, reversed where `ε` is false. -/
def orient (ε : Fin n → Bool) (g : Fin n → Circle → S) (k : Fin n) (t : Circle) : S :=
  g k (if ε k then t else t⁻¹)

/-- The angles read on the oriented circles. -/
def signAngle (ε : Fin n → Bool) (θ : Fin n → ℝ) (k : Fin n) : ℝ := if ε k then θ k else -θ k

/-- They give the same points. -/
theorem orient_exp_signAngle (ε : Fin n → Bool) (g : Fin n → Circle → S) (θ : Fin n → ℝ)
    (k : Fin n) : orient ε g k (Circle.exp (signAngle ε θ k)) = g k (Circle.exp (θ k)) := by
  cases h : ε k <;> simp [orient, signAngle, h, Circle.exp_neg]

/-- Oriented circles have the same ranges. -/
theorem range_orient (ε : Fin n → Bool) (g : Fin n → Circle → S) (k : Fin n) :
    range (orient ε g k) = range (g k) := by
  cases h : ε k
  · rw [show orient ε g k = g k ∘ Equiv.inv Circle from funext fun t => by simp [orient, h]]
    exact (Equiv.inv Circle).surjective.range_comp (g k)
  · exact congrArg range (funext fun t => by simp [orient, h])

/-- A core function with the values on the block twists. -/
def coreFun (n : ℕ) : wordStabilizer n → ℚ := (exists_isCoreFun_blockTwist n).choose

/-- It is a core function. -/
theorem isCoreFun_coreFun (n : ℕ) : IsCoreFun 3 (coreFun n) :=
  (exists_isCoreFun_blockTwist n).choose_spec.1

namespace GradingModel

variable (M : GradingModel n)
  (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)

/-- The standard circles and the dual ones as maps. -/
def generatorMap (j : Fin n ⊕ Fin n) : C(Circle, M.Surface) :=
  j.elim (fun i => FloerTheory.AbsoluteGrading.circleMap
      (M.circle_attaching.1 i)) fun i => FloerTheory.AbsoluteGrading.circleMap (M.dual_attaching.1 i)

/-- The class of an integral vector. -/
def classMap (K : Type*) [Field K] (v : Vec n) : H1 M.Surface →ₗ[ℤ] K :=
  ∑ j, (v j : K) • circleClass K (M.generatorMap j)

/-- The span of the classes of the moved circles. -/
def movedSpan (K : Type*) [Field K] : Submodule K (H1 M.Surface →ₗ[ℤ] K) :=
  Submodule.span K (range fun i => circleClass K
    ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl i))))

/-- The span of the classes of the standard circles. -/
def standardSpan (K : Type*) [Field K] : Submodule K (H1 M.Surface →ₗ[ℤ] K) :=
  Submodule.span K (range fun i => circleClass K (M.generatorMap (.inl i)))

/-- The intersection form. -/
def form : LinearMap.BilinForm ℚ (H1 M.Surface →ₗ[ℤ] ℚ) :=
  (exists_intersectionForm ℚ M.isOfType M.isDualPair M.circle_attaching M.dual_attaching).choose

/-- It is the intersection form, alternating and nondegenerate. -/
theorem form_spec : IsIntersectionForm ℚ M.form ∧ M.form.IsAlt ∧ M.form.Nondegenerate :=
  let h := (exists_intersectionForm ℚ M.isOfType M.isDualPair M.circle_attaching
    M.dual_attaching).choose_spec
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The tether of the standard system, for the chosen orientations. -/
def tether (ε : Fin n → Bool) : Tether M.Surface n :=
  ⟨signAngle ε M.baseAngle, ∑ k, Finsupp.single (M.stem k) 1⟩

/-- The moved tether. -/
def movedTether (ε : Fin n → Bool) : Tether M.Surface n :=
  ⟨signAngle ε M.baseAngle, ∑ k, Finsupp.single (s ∘ M.stem k) 1⟩

/-- The basepoint, the two sets of base points and the points of the generator. -/
def cornerSet (x : SymmetricProductSpace M.Surface n) : Set M.Surface :=
  insert M.base (range M.basePoint ∪ range (fun k => s (M.basePoint k)) ∪
    {p | p ∈ SymmetricProductSpace.points x})

/-- Index data for the two systems with the orientations `ε`, `ε'`: the section of the model, a
field to the left of both and on the first side of the stems, a push and a time that keeps all
apart. -/
structure IsPairData (x : SymmetricProductSpace M.Surface n) (ε ε' : Fin n → Bool)
    (I : IndexData M.Surface) : Prop where
  /-- The data. -/
  index : IsIndexData I (M.cornerSet s x) M.base
  /-- The section. -/
  sect_eq : I.sect = M.sect
  /-- Its zeros. -/
  zeros_eq : I.zeros = M.zeros
  /-- Their signs. -/
  sign_eq : I.sign = M.sign
  /-- The standard system. -/
  standard : IsSystemData I (M.cornerSet s x) M.base (orient ε M.circle)
  /-- The moved system. -/
  moved : IsSystemData I (M.cornerSet s x) M.base (orient ε' (M.movedCircle s))
  /-- The stems. -/
  tether : IsTether I.push I.time (M.cornerSet s x) (orient ε M.circle) M.base (M.tether ε)
  /-- The moved stems. -/
  moved_tether : IsTether I.push I.time (M.cornerSet s x) (orient ε' (M.movedCircle s)) M.base
    (M.movedTether s ε')
  /-- The side of the stems at the basepoint. -/
  stem_side : 0 < (conj M.stemDir * I.field M.base).im

/-- The whole turns by which the logarithm of the velocity against the section, continued along
the moved stems from the standard ones, exceeds the principal one at the moved base points. -/
def tetherTurns : ℤ :=
  round ((∑ k, (increment (fun t => shiftRatio s M.sect (s (M.stem k t))) 0 1 +
    Complex.log (velocity (M.circle k) (Circle.exp (M.baseAngle k)) ^ 4 /
      M.sect (M.basePoint k)) +
    4 * Complex.log (velocity (M.movedCircle s k) (Circle.exp (M.baseAngle k)) /
      (holFactor s (M.basePoint k) * velocity (M.circle k) (Circle.exp (M.baseAngle k)))) -
    Complex.log (velocity (M.movedCircle s k) (Circle.exp (M.baseAngle k)) ^ 4 /
      M.sect (s (M.basePoint k))))) / (2 * Real.pi * Complex.I)).re

/-- The class of a generator with angles `θ` on the standard and `θ'` on the moved circles. -/
def positionClass (θ θ' : Fin n → ℝ) : H1 M.Surface →ₗ[ℤ] ℚ :=
  FloerTheory.AbsoluteGrading.chainClass (position (M.tether fun _ => true) M.circle θ -
    position (M.movedTether s fun _ => true) (M.movedCircle s) θ')

/-- The number of a generator: the mean of the crossing values, plus a quarter of the turns of
the moved tether. -/
def meanNumber (I : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface) (θ θ' : Fin n → ℝ) :
    ℚ :=
  (∑ ε, ∑ ε', crossingValue (I ε ε') (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
    (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ')) /
      (Fintype.card (Fin n → Bool) : ℚ) ^ 2 + (M.tetherTurns s : ℚ) / 4

/-- The degree from the class and the number. -/
def degreeOf (l : H1 M.Surface →ₗ[ℤ] ℚ) (q : ℚ) : ℚ :=
  pairValue M.form (M.standardSpan ℚ) (M.movedSpan s ℚ) (M.classMap ℚ (frameWinding 1))
      (M.classMap ℚ (frameWinding (M.reading s))) l q +
    framePair (coreFun n) 1 (M.reading s)

/-- `q` is a value of the generator `x` of the standard and the moved system. -/
def HasValue (x : SymmetricProductSpace M.Surface n) (q : ℚ) : Prop :=
  ∃ (θ θ' : Fin n → ℝ) (I : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface),
    SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x ∧
    SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x ∧
    (∀ ε ε', M.IsPairData s x ε ε' (I ε ε')) ∧
    q = M.degreeOf s (M.positionClass s θ θ') (M.meanNumber s I θ θ')

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
