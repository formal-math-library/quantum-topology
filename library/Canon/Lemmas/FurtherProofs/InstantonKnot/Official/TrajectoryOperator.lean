/-
The linearised equation along a trajectory on official decaying sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FormSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathRealises
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# The linearised equation along a trajectory

A trajectory of a slice term whose critical connections are non-degenerate is an official gradient
line.  The linearised flow equation along it is realised by the linearised anti-self-duality
equation over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Official.isConnection_add_ofForm`: functions as connections.
* `FurtherProofs.InstantonKnot.Official.realises_of_isTrajectory`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Function Manifold InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (restrictPair)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Connection

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B) {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (ha : (quaternionBundle (I := I) g ho hA hB).IsConnection a)

include ha

/-- A function gives a connection. -/
theorem isConnection_add_ofForm : P.IsConnection (B + ofForm (I := I) g ho hA P a) :=
  isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)

/-- The function of this connection. -/
theorem toForm_ofForm_add : toForm (I := I) g ho hA (B + ofForm (I := I) g ho hA P a - B) = a := by
  rw [add_sub_cancel_left, toForm_ofForm g ho hA P ha.2]

end Connection

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

include hS

/-- Non-degenerate critical connections. -/
theorem isNondegenerate_add_ofForm (hS' : S.IsRegular) (hX : S.IsCritical X) :
    IsNondegenerate g π L (B + ofForm (I := I) g ho hA P X) := by
  have h1 := isConnection_add_ofForm g ho hA hB hX.1
  have h2 := toForm_ofForm_add g ho hA hB hX.1
  have h3 {b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : b = X)
      (hs : (quaternionBundle (I := I) g ho hA hB).forms.IsSmooth b)
      {v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs}
      (hv : ∀ p, ((quaternionBundle (I := I) g ho hA hB).hessian hs v p).1 +
        WithLp.toLp 2 (0, S.deriv b (fun y => (v y).1.snd) p) = 0) : v = 0 := by
    subst hb
    exact hS' b hX v (DFunLike.ext _ _ fun p => Subtype.ext (hv p))
  exact (isNondegenerate_iff g ho hA hB hS h1).2 fun v hv => h3 h2 _ hv

variable [SecondCountableTopology M] {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : S.IsTrajectory X Y a)

include h

/-- **The linearised flow equation along a trajectory** is realised by the linearised
anti-self-duality equation. -/
theorem realises_of_isTrajectory (hS' : S.IsRegular)
    (ha : (quaternionBundle (I := I) g ho hA hB).cylinder.IsConnection (pathForm a))
    (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded C) :
    (decayingSpaces g ho hA hB).Realises (fun u t => restrictPair (linearizedOperator g π L
      (fun t => B + ofForm (I := I) g ho hA P (a t)) u t)) (S.line.sliceDeriv ha hb hC 0) := by
  have hX := (h.exists_orderSize_left_le (by simp)).1
  have hY := (h.exists_orderSize_right_le (by simp)).1
  exact (isPathBetween_of_isFlowLine (isFlowLine_of_isTrajectory g ho hA hB hS h)).realises g ho hA
    hB hS (isConnection_add_ofForm g ho hA hB hX.1) (isConnection_add_ofForm g ho hA hB hY.1)
    (isNondegenerate_add_ofForm g ho hA hB hS hS' hX)
    (isNondegenerate_add_ofForm g ho hA hB hS hS' hY) ha hb hC (hφ := contDiff_const)
    (hφ' := fun k => ⟨1, fun t => by rw [iteratedDeriv_const]; split_ifs <;> simp⟩) (fun _ => rfl)
    fun p => congrArg liftForm (congrFun (toForm_ofForm_add g ho hA hB
      (h.isFlowLine.isConnectionPath.isConnection p.1)).symm p.2)

end FurtherProofs.InstantonKnot.Official
