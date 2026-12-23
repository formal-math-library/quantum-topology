/-
Framings of the linearised equations along a trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowBorders

/-!
# Framings along a trajectory

The sign of a trajectory between non-degenerate critical connections compares two framings of
operators on slow paths.  One frames the linearised equation by equations which are positive on a
basis of its solutions.  The other is a complex framing of the operators along the trajectory which
commute with the complex structure.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.hasGap_zero`: the limits have no imaginary
  eigenvalue.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_isFraming_isPositiveOn`: the
  linearised equation.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.apply_comm`: the complex linear operators.
-/

open Filter Manifold Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a) {b c : _}
  (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian F.isConnection_zero.1) b c)
  {J : End ℝ (SmoothSection F.imaginaryPairs)}
  {K : C(EReal × EReal, Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs))}
  (hK : IsSlidingTerm hT.solvableOperator (h.switchedHessian J switchTime) K)

include hK in
/-- **The limits of the linearised equations** between non-degenerate critical connections have no
imaginary eigenvalue. -/
theorem hasGap_zero (hS : S.IsRegular) {q : EReal} (hq : S.IsCritical (withEnds X Y a q)) :
    HasGap (-F.hessian F.isConnection_zero.1) 0 (K (⊤, q)) := by
  have h1 : h.switchedHessian J switchTime ⊤ q =
      S.hessian (h.isConnection_withEnds q) - F.hessian F.isConnection_zero.1 := by
    simp [switchedHessian, switchedTerm, switchTime]
  refine hasGap_zero_of_isSymmetric (hT := hT.solvableOperator) (hasSmoothCore_of_isDirac hT)
    (Q := S.hessian (h.isConnection_withEnds q) - F.hessian F.isConnection_zero.1) (fun v => ?_)
    (fun n => ?_) ((isSymmetric_hessian _).sub (QuaternionBundle.isSymmetric_hessian _))
    fun v hv => hS _ hq v ?_
  · rw [← h1]
    simpa [diagonal_apply] using (hK.isOrderZero ⊤ q).apply_coe 0 v
  · obtain ⟨C, hC⟩ := hK.exists_norm_embed_le n
    exact ⟨C, fun v => by simpa [SpectralFlow.SolvableOperator.embed_apply, h1] using hC ⊤ q v⟩
  · simpa using hv

variable [Nonempty N] {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {U U₁ : Submodule ℝ Z}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs} {D : EReal → EReal → Z → Z}
  (hΦ : IsSlowSpace hT.solvableOperator Φ 0)
  (hD : ∀ p q, IsPathOperator (-F.hessian F.isConnection_zero.1)
    (fun t : ℝ => h.switchedHessian J switchTime (t + p) (t + q)) Φ (D p q)) {Q₀ : Set (Z → ℝ)}
  (hQ : ∀ l ∈ Q₀, IsLinearMap ℝ fun u : U => l u) (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0)

include hK hΦ hD hQ hsep

/-- **The linearised equation of a trajectory** has a framing without unknowns whose equations are
positive on given solutions, if equations which are positive there make it invertible on decaying
paths. -/
theorem exists_isFraming_isPositiveOn (hS : S.IsRegular) (hX : S.IsCritical X)
    (hY : S.IsCritical Y)
    {Φ₁ : U₁ →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs}
    (h₁ : IsPathSpace hT.solvableOperator Φ₁ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ))
      fun i _ => (i : ℝ)) (hU : U₁ ≤ U) (hΦ₁ : Φ₁ = Φ ∘ₗ Submodule.inclusion hU)
    {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] {P : WeakSpaces U₁ E₁ F₁} {k : ℕ}
    {R : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin k → ℝ)} (hP : P.Realises (D ⊤ 0) (corner R))
    (hR : R.IsInvertible) {x : Fin k → E₁} {w : Fin k → U₁} (hx : ∀ j, P.incl (x j) = P.value (w j))
    (hx0 : ∀ j, (R (x j, 0)).1 = 0) (hdet : 0 < (Matrix.of fun i j => (R (x j, 0)).2 i).det)
    (hmul : ∀ c : ℝ, ∀ q ∈ Q₀, c • q ∈ Q₀) :
    ∃ b : Border Z Z, b.IsFraming (D ⊤ 0) U U Q₀ ∧ b.m = 0 ∧
      MonopoleFloer.IsPositiveOn b fun j => (w j : Z) := by
  have h1 : Tendsto (diagonal K ⊤ 0) atBot (𝓝 (K (⊤, ⊥))) :=
    tendsto_diagonal (by simp) (tendsto_coe_add_atBot (by simp))
  have h2 : Tendsto (diagonal K ⊤ 0) atTop (𝓝 (K (⊤, ⊤))) :=
    tendsto_diagonal (by simp) (tendsto_coe_add_atTop (by simp))
  exact hΦ.exists_isFraming_isPositiveOn h₁ hU hΦ₁ (hasSmoothCore_of_isDirac hT)
    (hK.isOrderZero ⊤ 0) (hD ⊤ 0) h1 h2 (h.hasGap_zero hT hK hS hX)
    (h.hasGap_zero hT hK hS hY)
    F.isParallelSymbol_imaginaryPairs (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) hP hR hx hx0 hdet hQ hmul hsep

omit hQ hsep [Nonempty N] in
/-- **The complex linear operators along a trajectory** commute with the complex structure. -/
theorem apply_comm (hJ : IsBoundedTerm hT.solvableOperator J) (hJJ : ∀ v, J (J v) = -v) {τ : Z → Z}
    (hτ : ∀ u v : U, (Φ v = fun t => J (Φ u t)) → τ u = v) (u : U) :
    D ⊥ 0 (τ u) = τ (D ⊥ 0 u) := by
  refine hΦ.apply_comm (hasSmoothCore_of_isDirac hT) (hK.isOrderZero ⊥ 0) (hD ⊥ 0) hJ
    (fun t v => ?_) hτ u
  have h1 : switchTime ⊥ = 1 := rfl
  simp only [switchedHessian, switchedTerm, EReal.add_bot, h1, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, complexPart_apply, map_sub, map_add, map_smul,
    map_neg, hJJ]
  module

end FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory
