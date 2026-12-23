/-
Small linear combinations of slice terms have common bounds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic

/-!
# Bounds of linear combinations of slice terms

The constants in the estimates of solutions depend on the bounds which belong to a slice term.  The
combinations of given terms with small coefficients are given by terms with common bounds.  The
solutions and the obstructions of the linearised equation only depend on the field of the term.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_bound_combination`: the common bounds.
* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionOn.congr_term`,
  `FurtherProofs.InstantonKnot.SliceTerm.isObstruction_congr`: terms with the same field.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S S' : SliceTerm F}

/-- **Small linear combinations** are given by terms with common bounds. -/
theorem exists_bound_combination (S : SliceTerm F) {ι : Type*} [Fintype ι] (R : ι → SliceTerm F) :
    ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 → ∃ S' : SliceTerm F, S'.bound ≤ K ∧ S'.majorant.bound ≤ K ∧
      ∀ A, S'.toFun A = (S + combination R c).toFun A := by
  classical
  have h (s : Finset ι) : ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 → ∃ S' : SliceTerm F, S'.bound ≤ K ∧
      S'.majorant.bound ≤ K ∧ ∀ A, S'.toFun A = S.toFun A + ∑ j ∈ s, c j • (R j).toFun A := by
    induction s using Finset.induction_on with
    | empty => exact ⟨max S.bound S.majorant.bound, fun c _ => ⟨S, le_max_left _ _,
        le_max_right _ _, fun A => by rw [Finset.sum_empty, add_zero]⟩⟩
    | insert j s hj ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨6 * ((R j).bound + (R j).majorant.bound) + 2 * K, fun c hc => ?_⟩
      obtain ⟨S', h1, h2, h3⟩ := hK c hc
      have hcj : ‖c j‖₊ ≤ 1 := (norm_le_pi_norm c j).trans hc
      refine ⟨c j • R j + S', ?_, ?_, fun A => ?_⟩
      · have h4 : (c j • R j + S').bound =
            2 * ((1 + ‖c j‖₊) * (R j).bound + ‖c j‖₊ * (R j).bound + S'.bound) := (two_mul _).symm
        rw [h4]
        calc 2 * ((1 + ‖c j‖₊) * (R j).bound + ‖c j‖₊ * (R j).bound + S'.bound)
            ≤ 2 * ((1 + 1) * (R j).bound + 1 * (R j).bound + K) := by gcongr
          _ = 6 * (R j).bound + 2 * K := by ring
          _ ≤ _ := by gcongr; exact le_self_add
      · have h4 : (c j • R j + S').majorant.bound =
            (1 + ‖c j‖₊) * (R j).majorant.bound + S'.majorant.bound := rfl
        rw [h4]
        calc (1 + ‖c j‖₊) * (R j).majorant.bound + S'.majorant.bound
            ≤ (1 + 1) * (R j).majorant.bound + K := by gcongr
          _ ≤ 6 * ((R j).bound + (R j).majorant.bound) + 2 * K := by
            gcongr
            · norm_num
            · exact le_add_self
            · exact le_mul_of_one_le_left' one_le_two
      · rw [add_toFun, smul_toFun, h3, Finset.sum_insert hj]
        abel
  obtain ⟨K, hK⟩ := h Finset.univ
  refine ⟨K, fun c hc => ?_⟩
  obtain ⟨S', h1, h2, h3⟩ := hK c hc
  exact ⟨S', h1, h2, fun A => by rw [h3, add_toFun, combination_toFun]⟩

omit [I.Boundaryless] [CompactSpace N] in
/-- The derivative is determined by the field. -/
theorem deriv_congr_term (h : ∀ A, S'.toFun A = S.toFun A)
    {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a) :
    S'.deriv A a = S.deriv A a := by
  funext x
  refine (S'.hasDerivAt_line hA ha x).unique ?_
  simp only [h]
  exact S.hasDerivAt_line hA ha x

omit [I.Boundaryless] [CompactSpace N] in
/-- **Solutions** for terms with the same field. -/
theorem IsSolutionOn.congr_term {s : Set ℝ} {A : ℝ × N → FormSpace} (hA : S.IsSolutionOn s A)
    (h : ∀ A, S'.toFun A = S.toFun A) : S'.IsSolutionOn s A :=
  ⟨hA.isConnection, fun t ht y i => by rw [h]; exact hA.selfDualCurvature_add t ht y i⟩

variable [SecondCountableTopology N]

/-- **Obstructions** for terms with the same field. -/
theorem isObstruction_congr (h : ∀ A, S'.toFun A = S.toFun A) {A ψ : ℝ × N → FormSpace}
    (hA : F.cylinder.IsConnection A) : S'.line.IsObstruction A ψ ↔ S.line.IsObstruction A ψ := by
  have h1 {a : ℝ × N → FormSpace} (ha : F.cylinder.IsConnection a) :
      S'.line.deriv A a = S.line.deriv A a := funext fun p => by
    rw [line_deriv, line_deriv, deriv_congr_term h (hA.isConnectionPath_timeSlice.isConnection _)
      (ha.isConnectionPath_timeSlice.isConnection _)]
  constructor
  · exact fun hψ => ⟨hψ.1, hψ.2, hψ.3, fun ha h0 => by rw [← h1 ha]; exact hψ.4 ha h0⟩
  · exact fun hψ => ⟨hψ.1, hψ.2, hψ.3, fun ha h0 => by rw [h1 ha]; exact hψ.4 ha h0⟩

end FurtherProofs.InstantonKnot.SliceTerm
