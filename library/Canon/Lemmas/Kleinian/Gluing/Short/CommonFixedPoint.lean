/-
Limits with a common fixed point force commuting elements.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.Gluing.NormalisedEntries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Limits with a common fixed point

If two sequences in discrete torsion free groups tend, in suitable coordinates, to matrices with
a common eigenvector, then their terms eventually commute: the commutator of the limits is
unipotent and shares that eigenvector, so by Jørgensen's inequality the commutators of the terms
commute with both of them.

## Main results

* `Kleinian.Gluing.eventually_commute_of_eigenvector`: the statement.
* `Kleinian.Gluing.eventually_commute_of_scalar`: the case of a limit `±1`.
-/

open Filter Topology Matrix Kleinian.Deformation
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- Every matrix has an eigenvector. -/
theorem exists_mulVec_eq_smul (B : SL(2, ℂ)) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∃ b : ℂ, B.val *ᵥ v = b • v := by
  obtain ⟨e, he⟩ := IsAlgClosed.exists_eq_mul_self ((B 0 0 + B 1 1) ^ 2 - 4)
  set b := (B 0 0 + B 1 1 + e) / 2 with hb
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show (B.val - b • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 by
      simp [Matrix.det_fin_two, hb]
      linear_combination det_entries B + (-1 / 4 : ℂ) * he)
  refine ⟨v, hv, b, ?_⟩
  rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hv0

/-- The vectors fixed up to a factor by a product of matrices that fix them up to a factor. -/
theorem mul_mulVec_eq_smul {A B : SL(2, ℂ)} {v : Fin 2 → ℂ} {a b : ℂ}
    (hA : A.val *ᵥ v = a • v) (hB : B.val *ᵥ v = b • v) :
    (A * B : SL(2, ℂ)).val *ᵥ v = (a * b) • v := by
  show (A.val * B.val) *ᵥ v = _
  rw [← mulVec_mulVec, hB, mulVec_smul, hA, smul_smul, mul_comm]

/-- An eigenvector of a matrix is one of its inverse. -/
theorem inv_mulVec_eq_smul {A : SL(2, ℂ)} {v : Fin 2 → ℂ} (hv : v ≠ 0) {a : ℂ}
    (hA : A.val *ᵥ v = a • v) : (A⁻¹ : SL(2, ℂ)).val *ᵥ v = a⁻¹ • v := by
  have h : v = a • ((A⁻¹ : SL(2, ℂ)).val *ᵥ v) := by
    rw [← mulVec_smul, ← hA, mulVec_mulVec]
    refine (one_mulVec v).symm.trans (congrArg (· *ᵥ v) ?_)
    exact (congrArg Subtype.val (inv_mul_cancel A)).symm
  have ha : a ≠ 0 := fun h0 => hv (by rw [h, h0, zero_smul])
  conv_rhs => rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- Matrices with a common eigenvector have commutator of trace two. -/
theorem trace_commutator_eq_two_of_eigenvector {A B : SL(2, ℂ)} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    {a b : ℂ} (hA : A.val *ᵥ v = a • v) (hB : B.val *ᵥ v = b • v) :
    (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace = 2 := by
  rw [← sub_eq_zero, trace_commutator_sub_two, neg_eq_zero,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hA, hB, mulVec_smul, mulVec_smul, hA, hB,
    smul_smul, smul_smul, mul_comm, sub_self]

variable {ι : Type*} {l : Filter ι} {Γ : ι → Subgroup SL(2, ℂ)} [∀ n, DiscreteTopology (Γ n)]
  {w : ι → ℂ} {s : ι → ℂˣ} {g h : ι → SL(2, ℂ)} {A B : SL(2, ℂ)}

/-- **Limits with a common eigenvector.**  The terms eventually commute. -/
theorem eventually_commute_of_eigenvector
    (htf : ∀ n, ∀ g ∈ Γ n, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1)
    (hg : ∀ n, g n ∈ Γ n) (hh : ∀ n, h n ∈ Γ n)
    (hA : Tendsto (fun n => inCoordinate (w n) (s n) (g n)) l (𝓝 A))
    (hB : Tendsto (fun n => inCoordinate (w n) (s n) (h n)) l (𝓝 B))
    {v : Fin 2 → ℂ} (hv : v ≠ 0) {a b : ℂ} (hAv : A.val *ᵥ v = a • v)
    (hBv : B.val *ᵥ v = b • v) : ∀ᶠ n in l, Commute (g n) (h n) := by
  have hK := mul_mulVec_eq_smul (mul_mulVec_eq_smul (mul_mulVec_eq_smul hAv hBv)
    (inv_mulVec_eq_smul hv hAv)) (inv_mulVec_eq_smul hv hBv)
  set K := A * B * A⁻¹ * B⁻¹
  set k := fun n => g n * h n * (g n)⁻¹ * (h n)⁻¹
  have hk : Tendsto (fun n => inCoordinate (w n) (s n) (k n)) l (𝓝 K) := by
    simp only [k, map_mul, map_inv]
    exact ((hA.mul hB).mul hA.inv).mul hB.inv
  have htrc : Continuous fun x : SL(2, ℂ) => x.val.trace :=
    continuous_subtype_val.matrix_trace
  have key : ∀ {c : ι → SL(2, ℂ)} {C : SL(2, ℂ)},
      Tendsto (fun n => inCoordinate (w n) (s n) (c n)) l (𝓝 C) → (∀ n, c n ∈ Γ n) →
      (K * C * K⁻¹ * C⁻¹ : SL(2, ℂ)).val.trace = 2 → ∀ᶠ n in l, Commute (k n) (c n) := by
    intro c C hc hcΓ hKC
    have hsum := (((htrc.tendsto K).comp hk).pow 2 |>.sub_const 4).norm.add
      (((htrc.tendsto _).comp (((hk.mul hc).mul hk.inv).mul hc.inv)).sub_const 2).norm
    rw [trace_commutator_eq_two_of_eigenvector hv hAv hBv, hKC] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds (show ‖(2 : ℂ) ^ 2 - 4‖ + ‖(2 : ℂ) - 2‖ < (1 : ℝ) by
      norm_num))] with n hn
    simp only [Function.comp_apply, ← map_inv, ← map_mul, trace_inCoordinate] at hn
    exact Hyperbolic.commute_of_jorgensen_lt (fun a ha j hj h => .inl (htf n a ha j hj h))
      ((Γ n).mul_mem ((Γ n).mul_mem ((Γ n).mul_mem (hg n) (hh n)) ((Γ n).inv_mem (hg n)))
        ((Γ n).inv_mem (hh n))) (hcΓ n) hn
  filter_upwards [key hA hg (trace_commutator_eq_two_of_eigenvector hv hK hAv),
    key hB hh (trace_commutator_eq_two_of_eigenvector hv hK hBv)] with n hn hn'
  by_cases h1 : k n = 1
  · exact eq_mul_inv_iff_mul_eq.1 (mul_inv_eq_one.1 (by simpa [k] using h1)).symm |>.symm
  · refine Hyperbolic.commute_of_commute_of_ne h1 (fun h2 => h1 (htf n _ ?_ 2 two_pos ?_)) hn hn'
    · exact (Γ n).mul_mem ((Γ n).mul_mem ((Γ n).mul_mem (hg n) (hh n)) ((Γ n).inv_mem (hg n)))
        ((Γ n).inv_mem (hh n))
    · simp [h2]

/-- **A limit `±1`.**  The terms eventually commute with those of every convergent sequence. -/
theorem eventually_commute_of_scalar
    (htf : ∀ n, ∀ g ∈ Γ n, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1)
    (hg : ∀ n, g n ∈ Γ n) (hh : ∀ n, h n ∈ Γ n)
    (hA : Tendsto (fun n => inCoordinate (w n) (s n) (g n)) l (𝓝 A))
    (hB : Tendsto (fun n => inCoordinate (w n) (s n) (h n)) l (𝓝 B))
    {a : ℂ} (ha : A.val = a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∀ᶠ n in l, Commute (g n) (h n) := by
  obtain ⟨v, hv, b, hBv⟩ := exists_mulVec_eq_smul B
  exact eventually_commute_of_eigenvector htf hg hh hA hB hv (a := a)
    (by rw [ha, smul_mulVec, one_mulVec]) hBv

end Kleinian.Gluing
