/-
The space of the solutions of a family of equations of gauge theory, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Class
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The space of solutions over orbifolds

The solutions of a family of equations form a space with the distances of the parameters and of the
fields in `L²` and in `L⁴`.  Fields whose difference is not of these classes have infinite distance.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.sectionDist A B`: the distance of two sections.
* `FurtherProofs.Orbifold.Problem.IsInvariant P K`: gauge invariance.
* `FurtherProofs.Orbifold.Problem.SolutionSpace P K`: the space of the solutions in `K`.

## Main results

* `FurtherProofs.Orbifold.Problem.SolutionSpace.secondCountableTopology`: the solutions near
  a section have a countable basis.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {V : Type*} [NormedAddCommGroup V]

namespace MetricFrame

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {A B C : M → V}

variable (T) in
/-- The larger one of the distances of two sections in `L²` and in `L⁴`.  It is infinite if their
difference is not measurable. -/
def sectionDist (A B : M → V) : ℝ≥0∞ :=
  ⨅ _ : AEStronglyMeasurable (fun x => A x - B x) T.volume,
    max (eLpNorm (fun x => A x - B x) 2 T.volume) (eLpNorm (fun x => A x - B x) 4 T.volume)

omit [I.Boundaryless] in
theorem sectionDist_eq (h : AEStronglyMeasurable (fun x => A x - B x) T.volume) :
    T.sectionDist A B = max (eLpNorm (fun x => A x - B x) 2 T.volume)
      (eLpNorm (fun x => A x - B x) 4 T.volume) :=
  iInf_pos h

omit [I.Boundaryless] in
variable (T) in
theorem sectionDist_self (A : M → V) : T.sectionDist A A = 0 := by
  rw [sectionDist_eq (by simpa using aestronglyMeasurable_const)]
  simp

omit [I.Boundaryless] in
variable (T) in
theorem sectionDist_comm (A B : M → V) : T.sectionDist A B = T.sectionDist B A := by
  have key (A B : M → V) : T.sectionDist A B ≤ T.sectionDist B A := le_iInf fun h => by
    have h1 : (fun x => A x - B x) = -fun x => B x - A x := funext fun x => (neg_sub _ _).symm
    rw [sectionDist_eq (h1 ▸ h.neg), h1, eLpNorm_neg, eLpNorm_neg]
  exact (key A B).antisymm (key B A)

omit [I.Boundaryless] in
variable (T) in
theorem sectionDist_triangle (A B C : M → V) :
    T.sectionDist A C ≤ T.sectionDist A B + T.sectionDist B C := by
  by_cases h : AEStronglyMeasurable (fun x => A x - B x) T.volume
  · by_cases h' : AEStronglyMeasurable (fun x => B x - C x) T.volume
    · have h1 : (fun x => A x - C x) = (fun x => A x - B x) + fun x => B x - C x :=
        funext fun x => (sub_add_sub_cancel _ _ _).symm
      rw [sectionDist_eq h, sectionDist_eq h', sectionDist_eq (h1 ▸ h.add h'), h1]
      exact max_le ((eLpNorm_add_le h h' one_le_two).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((eLpNorm_add_le h h' (by norm_num)).trans (add_le_add (le_max_right _ _)
          (le_max_right _ _)))
    · simp [sectionDist, h']
  · simp [sectionDist, h]

end MetricFrame

variable [NormedSpace ℝ V] {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {T : MetricFrame I M 4} {𝒯 : Theory T V D} {Λ Φ : Type*} [Zero Φ]

namespace Problem

/-- Gauge transforms of the solutions in `K` are solutions in `K`. -/
class IsInvariant (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V))) : Prop where
  mem_solutions {z : Λ × (M → V)} {A : M → V} : z ∈ P.solutions K → 𝒯.IsField A →
    𝒯.IsGaugeEquivalent z.2 A → (z.1, A) ∈ P.solutions K

/-- The space of the solutions in `K`. -/
def SolutionSpace (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V))) : Type _ := P.solutions K

namespace SolutionSpace

variable {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))}

/-- The parameter of a solution. -/
def parameter (z : P.SolutionSpace K) : Λ := z.1.1

/-- The field of a solution. -/
def field (z : P.SolutionSpace K) : M → V := z.1.2

omit [I.Boundaryless] in
theorem isSolution (z : P.SolutionSpace K) : P.IsSolution (z.parameter, z.field) := z.2.1

omit [I.Boundaryless] in
theorem mem (z : P.SolutionSpace K) : (z.parameter, z.field) ∈ K := z.2.2

omit [I.Boundaryless] in
@[ext]
theorem ext {z w : P.SolutionSpace K} (h : z.parameter = w.parameter) (h' : z.field = w.field) :
    z = w :=
  Subtype.ext (Prod.ext h h')

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Λ]

instance : PseudoEMetricSpace (P.SolutionSpace K) where
  edist z w := max (edist z.parameter w.parameter) (T.sectionDist z.field w.field)
  edist_self z := by simp [T.sectionDist_self]
  edist_comm z w := by simp only [edist_comm z.parameter, T.sectionDist_comm z.field]
  edist_triangle z w v := max_le
    ((edist_triangle _ w.parameter _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((T.sectionDist_triangle _ w.field _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [I.Boundaryless] in
theorem edist_def (z w : P.SolutionSpace K) :
    edist z w = max (edist z.parameter w.parameter) (T.sectionDist z.field w.field) := rfl

omit [I.Boundaryless] in
/-- The parameter is continuous. -/
theorem continuous_parameter : Continuous (parameter : P.SolutionSpace K → Λ) :=
  (LipschitzWith.of_edist_le fun _ _ => le_max_left _ _).continuous

/-- **The solutions near a section have a countable basis.** -/
theorem secondCountableTopology [SigmaCompactSpace M]
    [FiniteDimensional ℝ V] [SecondCountableTopology Λ] (A₀ : M → V) :
    SecondCountableTopology {z : P.SolutionSpace K // T.IsNear z.field A₀} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := secondCountableTopology_quotient I M
  suffices hf : Isometry fun z : {z : P.SolutionSpace K // T.IsNear z.field A₀} =>
      (z.1.parameter, (z.2.memLp_two.toLp, z.2.memLp_four.toLp)) from
    hf.isUniformInducing.isInducing.secondCountableTopology
  intro z w
  have h : (fun x => z.1.field x - w.1.field x) =
      (fun x => z.1.field x - A₀ x) - fun x => w.1.field x - A₀ x :=
    funext fun x => (sub_sub_sub_cancel_right _ _ _).symm
  rw [Subtype.edist_eq, edist_def,
    MetricFrame.sectionDist_eq (h ▸ z.2.memLp_two.1.sub w.2.memLp_two.1), h,
    Prod.edist_eq, Prod.edist_eq, Lp.edist_toLp_toLp, Lp.edist_toLp_toLp]

end SolutionSpace

end Problem

end FurtherProofs.Orbifold
