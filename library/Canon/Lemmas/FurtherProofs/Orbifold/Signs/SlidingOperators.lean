/-
The operators on slow paths over an orbifold along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SwitchTime
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels

/-!
# Operators on slow paths along trajectories

The operators along a trajectory over a closed three-orbifold are moved to their complex linear
parts at another time.  They are realised by operators over the cylinder for small weights, and
their framings have signs.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.trajectoryTerm`: the terms of order zero.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.IsTrajectoryTerm`: their extensions.
* `FurtherProofs.Orbifold.SlowOperators.pathOperator`: the operators along a trajectory.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily`: operators whose terms depend on two times.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.IsFamily.eventually_realises`: they are realised over the
  cylinder.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.eventually_isFraming`: framings on faster paths
  are framings.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.eventually_exists_hasSign`: framings have signs.
-/

open Filter Module UniformSpace
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (HasSmoothCore IsPathOperator IsSlidingTerm diagonal diagonal_apply fasterPart
  hasRates_mul hessianMap_hessianMap inner_pairSymbol isSwitch_switchTime pairSymbol switchTime
  termCongr_refl weightedTerm weightedTerm_apply withEnds)

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- Terms after a weight. -/
private theorem weightedTerm_refl {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (c : ℝ →ᵇ Completion S →L[ℝ] Completion S) (δ : ℝ) :
    weightedTerm (.refl ℝ S) (hasRates_mul δ) c = c - .const ℝ (δ • .id ℝ _) :=
  BoundedContinuousFunction.ext fun t => by
    rw [weightedTerm_apply, termCongr_refl]
    simp

/-- Terms which slide and are sums of symmetric operators are their own adjoints. -/
private theorem adjoint_apply_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {K : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (hK : IsSlidingTerm hT k K)
    {p q : EReal} {r s : ℝ} {β γ : Completion S →L[ℝ] Completion S} (h : K (p, q) = r • β + s • γ)
    (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) (hγ : ∀ x y, ⟪γ x, y⟫ = ⟪x, γ y⟫) (u : S) :
    (K (p, q)).adjoint u = (k p q u : S) := by
  have h1 : K (p, q) = (K (p, q)).adjoint :=
    (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
      simp [h, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hβ, hγ]
  rw [← h1]
  simpa [diagonal_apply] using (hK.isOrderZero p q).apply_coe 0 u

variable {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

theorem SliceTerm.IsTrajectory.isConnection_withEnds (h : N.term.IsTrajectory Y Z a) (q : EReal) :
    N.bundle.IsConnection (withEnds Y Z a q) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  induction q with
  | bot => exact (h.exists_orderSize_left_le hE).1.1
  | coe t => exact h.isFlowLine.isConnectionPath.isConnection t
  | top => exact (h.exists_orderSize_right_le hE).1.1

namespace SliceDatum.UnitForm.IsSmooth

/-- The perturbed Hessians along a trajectory and its limits, moved to their complex linear parts at
another time, as terms of order zero. -/
def trajectoryTerm (hv : v.IsSmooth) (h : N.term.IsTrajectory Y Z a) (p q : EReal) :
    End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  complexHomotopy hv.isComplexField.sections.toLinearMap
    (N.term.hessian (h.isConnection_withEnds q)) (switchTime p) -
      N.bundle.hessian N.bundle.isConnection_zero.1

/-- The operators `K` extend the terms of order zero along a trajectory. -/
structure IsTrajectoryTerm (hv : v.IsSmooth) (h : N.term.IsTrajectory Y Z a)
    (K : C(EReal × EReal, N.ZeroTerm)) : Prop where
  isSlidingTerm : IsSlidingTerm N.solvableOperator (hv.trajectoryTerm h) K
  apply_eq (p q : EReal) : K (p, q) =
    (1 - switchTime p) • N.term.limitTerm (h.isConnection_withEnds q) +
      switchTime p • v.complexPart (N.term.limitTerm (h.isConnection_withEnds q))

theorem exists_isTrajectoryTerm (hv : v.IsSmooth) (h : N.term.IsTrajectory Y Z a) :
    ∃ K, hv.IsTrajectoryTerm h K :=
  (hv.exists_isSlidingTerm (by simp) h h.isConnection_withEnds (InstantonKnot.isDirac_neg
    (QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1).choose_spec.choose_spec)
      isSwitch_switchTime).imp fun _ hK => ⟨hK.1, hK.2⟩

namespace IsTrajectoryTerm

variable {hv : v.IsSmooth} {h : N.term.IsTrajectory Y Z a} {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : hv.IsTrajectoryTerm h K)

include hK

theorem adjoint_coe (p q : EReal) (u : SmoothSection N.bundle.imaginaryPairs) :
    (K (p, q)).adjoint u = hv.trajectoryTerm h p q u :=
  have h1 := N.term.inner_limitTerm (h.isConnection_withEnds q)
  adjoint_apply_coe hK.isSlidingTerm (hK.apply_eq p q) h1 (v.inner_complexPart h1) u

end IsTrajectoryTerm

end SliceDatum.UnitForm.IsSmooth

/-- The points of every order are smooth pairs. -/
theorem SliceDatum.hasSmoothCore (N : SliceDatum (𝓡 3)) : HasSmoothCore N.solvableOperator :=
  InstantonKnot.hasSmoothCore_of_isDirac (InstantonKnot.isDirac_neg
    (QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1).choose_spec.choose_spec)

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] (𝒮 : SlowOperators hv X)

/-- The operators along the path `a` with the limits `Y` and `Z`, which are moved to complex linear
operators at another time. -/
def pathOperator (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p q : EReal) : X → X :=
  𝒮.operator (fun t => withEnds Y Z a (t + q)) fun t => switchTime (t + p)

theorem isPathOperator_pathOperator (h : N.term.IsTrajectory Y Z a) (p q : EReal) :
    IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => hv.trajectoryTerm h (t + p) (t + q)) 𝒮.path (𝒮.pathOperator Y Z a p q) :=
  𝒮.isPathOperator (fun t => h.isConnection_withEnds (t + q)) _

/-- The operators `D p q` on slow paths have the terms of order zero `k (t + p) (t + q)`, which have
the extensions `K` and the adjoints `k'`. -/
structure IsFamily (k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs))
    (K : C(EReal × EReal, N.ZeroTerm)) (D : EReal → EReal → X → X) : Prop where
  isSlidingTerm : IsSlidingTerm N.solvableOperator k K
  adjoint_coe (p q : EReal) (u : SmoothSection N.bundle.imaginaryPairs) :
    (K (p, q)).adjoint u = k' p q u
  isPathOperator (p q : EReal) : IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun t => k (t + p) (t + q)) 𝒮.path (D p q)

/-- **The operators along a trajectory** are such a family. -/
theorem isFamily_pathOperator {h : N.term.IsTrajectory Y Z a} {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : hv.IsTrajectoryTerm h K) :
    𝒮.IsFamily (hv.trajectoryTerm h) (hv.trajectoryTerm h) K (𝒮.pathOperator Y Z a) :=
  ⟨hK.isSlidingTerm, hK.adjoint_coe, 𝒮.isPathOperator_pathOperator h⟩

namespace IsFamily

variable {𝒮} {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} (h : 𝒮.IsFamily k k' K D)

include h

/-- **The operators** are realised over the cylinder for small weights. -/
theorem eventually_realises : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (p q : EReal),
    (slidingOperator pairSymbol K δ p q).IsFredholm ∧
      (𝒮.fasterSpaces hδ).Realises (D p q) (slidingOperator pairSymbol K δ p q) :=
  IsSlidingTerm.eventually_realises h.isSlidingTerm h.adjoint_coe N.hasSmoothCore
    (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]; rfl)

/-- **Framings on faster paths** are framings on all slow paths. -/
theorem eventually_isFraming : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal) {b : Border X X},
    b.IsFraming (D p q) (fasterPart N.solvableOperator 𝒮.path δ)
      (fasterPart N.solvableOperator 𝒮.path δ) 𝒮.forms →
        b.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms :=
  IsSlidingTerm.eventually_isFraming h.isSlidingTerm h.adjoint_coe N.hasSmoothCore
    (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator])
    fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ 𝒮.space.subtype).isLinear

theorem eventually_exists_hasSign {p q : EReal} {b : Border X X}
    (hb : b.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ, ∃ s, (𝒮.fasterSpaces hδ).HasSign
      (slidingOperator pairSymbol K δ p q) σ b s :=
  IsSlidingTerm.eventually_exists_hasSign h.isSlidingTerm h.adjoint_coe N.hasSmoothCore
    (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]) hb

end IsFamily

/-- The operator which orients a critical connection belongs to the constant trajectory. -/
theorem endOperator_eq (Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    𝒮.endOperator Y = 𝒮.pathOperator Y Y (fun _ => Y) 0 ⊥ := by
  simp only [endOperator, pathOperator, add_zero, EReal.add_bot]
  rfl

theorem slidingOperator_eq (K : C(EReal × EReal, N.ZeroTerm)) (δ : ℝ) (p q : EReal) :
    slidingOperator pairSymbol K δ p q = N.pairLine (diagonal K p q - .const ℝ (δ • .id ℝ _)) := by
  refine Eq.trans ?_ (congrArg N.pairLine (weightedTerm_refl (diagonal K p q) δ))
  exact (evolution_weightedTerm (Ψ := N.frame.earlyEnd) (F := N.bundle.imaginaryPairs)
    pairSymbol δ p q).symm.trans (MetricBundle.evolution_eq_lineOperator
      (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) (F := N.bundle.imaginaryPairs) pairSymbol _)

end SlowOperators

end FurtherProofs.Orbifold
