import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ArrivalSide
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Separation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.WindingShift
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.VertexFun

/-!
# Models for the grading

A model of genus `n` is a closed surface with a standard system of circles and its dual system, a
quartic section with zeros in a closed disc about the basepoint, against which the standard circles
have winding zero and the dual ones winding one, stems from the basepoint to the standard circles,
tangent at both ends and arriving from the left, and a reading of the diffeomorphisms that fix the
disc as elements of the stabiliser of the surface word, through which they act on the classes of the
circles and shift the windings by the crossed homomorphism.

The two systems of a pointed diagram are read in a model as the standard one and its image under a
diffeomorphism `s` that fixes the disc.

## Main definitions

* `FloerTheory.AbsoluteGrading.GradingModel n`: the data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.fixedGroup`: the
  diffeomorphisms that fix the disc.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsGeneral`: the position in
  which a degree is computed. -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open FloerTheory.GradingAgreement (IsDualPair)

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- The diffeomorphisms of positive Jacobian that fix every point of a set. -/
def fixedSubgroup (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (A : Set S) : Set (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :=
  {s | IsOrientationPreservingOn s univ ∧ EqOn s id A}

/-- A model of genus `n` of a tethered, framed system with a section. -/
structure GradingModel (n : ℕ) where
  /-- The surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  [nonemptySurface : Nonempty Surface]
  /-- Its genus. -/
  isOfType : _root_.Surface.IsOfType Surface n 0 0
  /-- The basepoint. -/
  base : Surface
  /-- The disc about the basepoint that frames fix. -/
  disc : Set Surface
  /-- It is a neighbourhood of the basepoint. -/
  disc_mem : disc ∈ 𝓝 base
  /-- It is closed. -/
  disc_closed : IsClosed disc
  /-- It is connected by paths. -/
  disc_connected : IsPathConnected disc
  /-- The standard circles. -/
  circle : Fin n → Circle → Surface
  /-- The dual circles. -/
  dual : Fin n → Circle → Surface
  /-- The standard circles form an attaching family. -/
  circle_attaching : IsAttachingFamily circle base
  /-- So do the dual circles. -/
  dual_attaching : IsAttachingFamily dual base
  /-- The two families are dual. -/
  isDualPair : IsDualPair circle dual
  /-- Partners cross positively. -/
  intersection_eq_one : ∀ i, algebraicIntersection (circle i) (dual i) = 1
  /-- Both families avoid the disc. -/
  disc_off : ∀ i, Disjoint disc (range (circle i)) ∧ Disjoint disc (range (dual i))
  /-- The section. -/
  sect : Surface → ℂ
  /-- Its zeros. -/
  zeros : Finset Surface
  /-- Their signs. -/
  sign : Surface → ℤ
  /-- It is continuous. -/
  sect_continuous : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Surface,
    ContinuousOn (quarticComponent sect φ) φ.source
  /-- The zeros. -/
  zero_iff : ∀ p, sect p = 0 ↔ p ∈ zeros
  /-- They lie inside the disc. -/
  zeros_subset : (zeros : Set Surface) ⊆ interior disc
  /-- They are simple, of the given signs. -/
  zeros_simple : ∀ q ∈ zeros, (sign q = 1 ∨ sign q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => quarticComponent sect (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q) ∧ 0 < sign q * L.det
  /-- Their number with signs. -/
  sum_sign : ∑ q ∈ zeros, sign q = 4 * (2 - 2 * (n : ℤ))
  /-- The standard circles have winding zero. -/
  turning_circle : ∀ i, circleTurning sect (circle i) = 0
  /-- The dual circles have winding one. -/
  turning_dual : ∀ i, circleTurning sect (dual i) = 4
  /-- The base angles. -/
  baseAngle : Fin n → ℝ
  /-- The stems to the base points. -/
  stem : Fin n → ℝ → Surface
  /-- They are continuous. -/
  stem_continuous : ∀ i, Continuous (stem i)
  /-- Before their start they stand at the basepoint. -/
  stem_of_nonpos : ∀ i t, t ≤ 0 → stem i t = base
  /-- After their end they stand at the base point. -/
  stem_of_one_le : ∀ i t, 1 ≤ t → stem i t = circle i (Circle.exp (baseAngle i))
  /-- They return to no point at which they start or end. -/
  stem_ne_base : ∀ i t, 0 < t → stem i t ≠ base
  /-- Between their ends they are off the standard circles. -/
  stem_off : ∀ i t, t < 1 → stem i t ∉ ⋃ j, range (circle j)
  /-- Their ranges are nowhere dense. -/
  stem_thin : ∀ i, interior (range (stem i)) = ∅
  /-- They reach their ends along the circles. -/
  stem_tangent : ∀ i, IsTangentTo (range (stem i)) (circle i (Circle.exp (baseAngle i)))
    (velocity (circle i) (Circle.exp (baseAngle i)))
  /-- They reach them from the left. -/
  stem_left : ∀ i, ArrivesSide 1 (stem i) (circle i) (baseAngle i)
  /-- The direction in which they leave. -/
  stemDir : ℂ
  /-- It is not zero. -/
  stemDir_ne_zero : stemDir ≠ 0
  /-- They leave in this direction. -/
  stem_start : ∀ i, IsTangentTo (range (stem i)) base stemDir
  /-- The reading of the diffeomorphisms that fix the disc. -/
  reading : (Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Surface) → wordStabilizer n
  /-- It is multiplicative on them. -/
  reading_trans : ∀ s ∈ fixedSubgroup Surface disc, ∀ t ∈ fixedSubgroup Surface disc,
    reading (t.trans s) = reading s * reading t
  /-- It is their action on the classes of the circles. -/
  degree_moved : ∀ s ∈ fixedSubgroup Surface disc, ∀ (e : Fin n ⊕ Fin n → C(Circle, Surface)),
    (∀ j, ⇑(e j) = Sum.elim circle dual j) → ∀ j (u : H1 Surface),
      degree ((⟨s, s.continuous⟩ : C(Surface, Surface)).comp (e j)) u =
        ∑ i, classMatrix (reading s : Aut n) i j * degree (e i) u
  /-- The windings are shifted by the crossed homomorphism. -/
  turns_shift : ∀ s ∈ fixedSubgroup Surface disc, ∀ j,
    loopTurns (shiftRatio s sect ∘ Sum.elim circle dual j) =
      4 * omega (windingCrossed (reading s)) (Pi.single j 1)

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

instance : TopologicalSpace M.Surface := M.topology

instance : ChartedSpace ℂ M.Surface := M.chartedSpace

instance : RiemannSurface M.Surface := M.riemannSurface

instance : Nonempty M.Surface := M.nonemptySurface

instance : CompactSpace M.Surface := M.isOfType.compactSpace

instance : ConnectedSpace M.Surface := M.isOfType.connectedSpace

/-- The diffeomorphisms that the model reads. -/
@[reducible] def fixedGroup : Set (M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) :=
  fixedSubgroup M.Surface M.disc

/-- The base points. -/
def basePoint (i : Fin n) : M.Surface := M.circle i (Circle.exp (M.baseAngle i))

/-- The standard circles moved by `s`. -/
def movedCircle (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) (i : Fin n) :
    Circle → M.Surface :=
  s ∘ M.circle i

/-- The standard system and its image under `s` are in the position of a degree: they cross
transversally, and each base point of either is off the circles and the stems of the other. -/
structure IsGeneral (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) : Prop where
  /-- The diffeomorphism fixes the disc. -/
  mem : s ∈ M.fixedGroup
  /-- The systems cross. -/
  transverse : IsTransversePair M.circle (M.movedCircle s)
  /-- The standard base points. -/
  base_off : ∀ i j, M.basePoint i ∉ range (M.movedCircle s j) ∪ range (s ∘ M.stem j)
  /-- The moved base points. -/
  moved_off : ∀ i j, s (M.basePoint i) ∉ range (M.circle j) ∪ range (M.stem j)

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
