/-
The limits of the linearised equations without a perturbation over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConnectionLimits

/-!
# Linearised equations without a perturbation

If a connection over a four-orbifold with ends tends exponentially to connections of the slices,
then the limits of the linearised equation without a perturbation are the extended Hessians of these
connections, also without a perturbation.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.limitTerm_zero`: the extended Hessian.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.operator_zero_mem_operators`: **the limits.**
-/

open scoped Manifold Quaternion
open MeasureTheory UniformSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The part of order zero of the extended Hessian without a perturbation. -/
theorem SliceTerm.limitTerm_zero (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    (0 : SliceTerm F).limitTerm hA u =
      ((F.hessian hA.1 u - F.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection F.imaginaryPairs) : Completion (SmoothSection F.imaginaryPairs)) := by
  have h : (0 : SliceTerm F).hessian hA u = F.hessian hA.1 u :=
    DFunLike.ext _ _ fun _ => Subtype.ext (add_zero _)
  rw [limitTerm_coe, h]

end Slice

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [Fintype κ] in
private theorem isCylindrical_zero (W : F.Ends N ε) :
    ((0 : Perturbation F).family Unit).IsCylindrical (W.withTerm fun _ => 0) where
  isStraight _ _ := .one
  isAdapted := ⟨0, fun _ _ _ _ _ _ => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i⟩
  exists_isLocalOver := ⟨0, fun _ _ _ _ => rfl, fun m => m.elim⟩

section Limits

variable {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hB : ∀ k, (N k).bundle.IsConnection (B k)) {A A₁ : M → FormSpace} (hA₁ : F.IsConnection A₁)
  {R : ℝ} (h : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
include hA₁ h

/-- **The linearised equation without a perturbation** at a connection which tends to given
connections of the slices. -/
theorem QuaternionBundle.Ends.operator_zero_mem_operators_of_isNear (hA : F.theory.IsField A)
    (hn : T.IsNear A A₁) : ((0 : Perturbation F).family Unit).operator () A ∈
      W.operators fun k => (0 : SliceTerm (N k).bundle).limitTerm (hB k) :=
  (W.withTerm fun _ => 0).operator_mem_operators (isCylindrical_zero W) rfl hB hA hA₁ hn h

/-- **The linearised equation without a perturbation** at a connection which tends exponentially to
given connections of the slices. -/
theorem QuaternionBundle.Ends.operator_zero_mem_operators (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hd : A - A₁ ∈ W.decayingForms) :
    ((0 : Perturbation F).family Unit).operator () A ∈
      W.operators fun k => (0 : SliceTerm (N k).bundle).limitTerm (hB k) := by
  obtain ⟨hw, r, hr, h1⟩ := hd
  obtain ⟨C, hC⟩ := h1 1
  obtain ⟨-, K, hK⟩ := exists_norm_le_of_exp hw.1 hr hC
  exact operator_zero_mem_operators_of_isNear hB hA₁ h ⟨hA, hb⟩
    ⟨(exists_isJet_of_exp hw.1 hr hC).1, K, hK⟩

end Limits

end FurtherProofs.Orbifold
