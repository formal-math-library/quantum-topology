/-
Linear combinations of slice terms and the linearised equation with coefficients.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum

/-!
# Linear combinations of slice terms

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.combination R c`: the linear combination.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isSmoothTerm_combination`: combinations of smooth terms.
* `FurtherProofs.Orbifold.SliceTerm.combination_deriv`: the derivative of a combination.
* `FurtherProofs.Orbifold.SliceTerm.exists_add_combination_bound_le`: common bounds.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ι : Type*} [Fintype ι] (R : ι → SliceTerm F) (c : ι → ℝ)

/-- The gradient of a sum. -/
theorem add_toFun (P Q : SliceTerm F) : (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

omit [CompactSpace N] in
/-- The gradient of a multiple. -/
theorem smul_toFun (P : SliceTerm F) (s : ℝ) : (s • P).toFun A = s • P.toFun A := rfl

/-- The linear combination of slice terms. -/
def combination : SliceTerm F := (Finset.univ.toList.map fun j => c j • R j).sum

/-- Additive functions of a combination. -/
private theorem apply_combination {V : Type*} [AddCommMonoid V] (f : SliceTerm F → V)
    (h0 : f 0 = 0) (hadd : ∀ P Q, f (P + Q) = f P + f Q) :
    f (combination R c) = ∑ j, f (c j • R j) := by
  rw [combination, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => exact h0
  | cons j l ih => rw [List.map_cons, List.sum_cons, hadd, ih, List.map_cons, List.sum_cons]

theorem combination_toFun (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (combination R c).toFun A = ∑ j, c j • (R j).toFun A :=
  apply_combination R c (fun P => P.toFun A) rfl fun _ _ => rfl

theorem combination_function (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (combination R c).function A = ∑ j, c j * (R j).function A :=
  apply_combination R c (fun P => P.function A) rfl fun _ _ => rfl

variable {R} in
/-- Linear combinations of smooth terms are smooth. -/
theorem isSmoothTerm_combination (hR : ∀ j, (R j).IsSmoothTerm) :
    (combination R c).IsSmoothTerm := by
  rw [combination]
  induction (Finset.univ : Finset ι).toList with
  | nil => exact (isSmoothTerm_ofField .zero : (0 : SliceTerm F).IsSmoothTerm)
  | cons j l ih =>
    have h : (c j • R j).IsSmoothTerm := isSmoothTerm_ofField ((hR j).smul (c j))
    rw [List.map_cons, List.sum_cons]
    exact isSmoothTerm_ofField (h.add ih)

/-- **Common bounds** for all combinations with small coefficients. -/
theorem exists_add_combination_bound_le (S : SliceTerm F) : ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 →
    (S + combination R c).bound ≤ K ∧ (S + combination R c).majorant.bound ≤ K := by
  have h (P Q : SliceTerm F) : (P + Q).bound = 2 * (P.bound + Q.bound) := (two_mul _).symm
  have h' (P Q : SliceTerm F) : (P + Q).majorant.bound = P.majorant.bound + Q.majorant.bound := rfl
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 →
      (combination R c).bound ≤ K ∧ (combination R c).majorant.bound ≤ K := by
    simp only [combination]
    induction (Finset.univ : Finset ι).toList with
    | nil => exact ⟨0, fun c _ => ⟨le_of_eq (add_zero 0), le_rfl⟩⟩
    | cons j l ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨2 * (3 * (R j).bound + K) + (2 * (R j).majorant.bound + K), fun c hc => ?_⟩
      have h1 : ‖c j‖₊ ≤ 1 := (norm_le_pi_norm c j).trans hc
      have h2 : (c j • R j).bound = (1 + ‖c j‖₊) * (R j).bound + ‖c j‖₊ * (R j).bound := rfl
      have h3 : (c j • R j).majorant.bound = (1 + ‖c j‖₊) * (R j).majorant.bound := rfl
      rw [List.map_cons, List.sum_cons, h, h', h2, h3]
      constructor
      · refine le_trans ?_ le_self_add
        calc _ ≤ 2 * ((1 + 1) * (R j).bound + 1 * (R j).bound + K) := by gcongr; exact (hK c hc).1
          _ = _ := by ring
      · refine le_trans ?_ le_add_self
        calc _ ≤ (1 + 1) * (R j).majorant.bound + K := by gcongr; exact (hK c hc).2
          _ = _ := by ring
  refine ⟨2 * (S.bound + K) + (S.majorant.bound + K), fun c hc => ?_⟩
  rw [h, h']
  exact ⟨le_add_right (by gcongr; exact (hK c hc).1), le_add_left (by gcongr; exact (hK c hc).2)⟩

/-- The derivative of the gradient of a combination. -/
theorem combination_deriv {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (ha : F.IsConnection a) :
    (combination R c).deriv A a = ∑ j, c j • (R j).deriv A a := by
  funext x
  refine ((combination R c).hasDerivAt_line hA ha x).unique ?_
  simp only [combination_toFun, Finset.sum_apply, Pi.smul_apply]
  exact HasDerivAt.fun_sum fun j _ => ((R j).hasDerivAt_line hA ha x).const_smul (c j)

end FurtherProofs.Orbifold.SliceTerm
