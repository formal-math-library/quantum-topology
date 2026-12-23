/-
Hitchin's formula defines an operator for every tangent vector of Teichmüller space.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Decomposition

/-!
# The operator of Hitchin's formula

The value of Hitchin's formula does not depend on the decomposition of Hitchin's tensor.  With
horizontal vectors it is linear in the section.  So the formula defines a linear operator.

## Main results

* `FurtherNotions.HitchinFormula.exists_formulaOperator`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {G : irreducibleModuli g n d →
    LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
  {p : IrrTotal Q} {N : ℕ} {a : Fin N → Fin N → irreducibleModuli g n d → ℂ}
  {H : Fin N → irreducibleModuli g n d → ℝ}
  {W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}

/-- The vectors of a decomposition may be taken smooth and horizontal. -/
theorem IsHamiltonianDecomposition.exists_horizontal (h : IsHamiltonianDecomposition Q G p a H W) :
    ∃ W' : Fin N → Π q : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) q,
      (∀ i, ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
        fun q => (⟨q, W' i q⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) (IrrTotal Q))) ∧
      (∀ i q, Q.θ q (W' i q) = 0) ∧ IsHamiltonianDecomposition Q G p a H W' := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  let Ω : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := fun m => Q.symplecticForm m
  have hnd : ∀ m v, (∀ w, Ω m v w = 0) → v = 0 := fun m v hv =>
    σ.nondegenerate m v fun w => (hσ m v w).trans (hv w)
  have hinj : ∀ m v w, (∀ Y, Ω m v Y = Ω m w Y) → v = w := fun m v w hvw =>
    sub_eq_zero.1 (hnd m _ fun Y => by rw [map_sub, sub_apply, hvw, sub_self])
  choose X hX hXH using fun i => exists_representingField (I := 𝓡 (moduliDim g n)) (B := Ω)
    (fun Z Z' hZ hZ' m => (σ.contMDiffAt_apply (hZ m) (hZ' m)).congr_of_eventuallyEq
      (.of_forall fun x => (hσ x _ _).symm)) hnd
    (α := fun m => rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m)
    fun Z hZ => contMDiff_mfderiv_apply (h.isSmoothFunction i) hZ
  choose W' hW' hWX using fun i =>
    exists_horizontalLift (isCircleConnection Q.toPrequantumModuli) rfl (hX i)
  refine ⟨W', hW', fun i q => (hWX i q).2, h.isSmoothFunction_coefficient, h.isSmoothFunction,
    .of_forall fun q i Y => ?_, ?_⟩
  · have h1 : Q.dproj q (W' i q) = X i (Q.projIrr q) := (hWX i q).1
    rw [h1]
    exact hXH i _ Y
  · filter_upwards [h.isBivectorDecomposition, h.form_eq] with q hq hf
    have h1 : (fun i => Q.dproj q (W i q)) = fun i => Q.dproj q (W' i q) := funext fun i =>
      (hinj _ _ _ fun Y => (hf i Y).trans (hXH i _ Y).symm).trans (hWX i q).1.symm
    rwa [h1] at hq

variable (Q G) in
/-- **Hitchin's formula defines an operator.** -/
theorem exists_formulaOperator (k : ℕ+) (l : ℕ) (F : irreducibleModuli g n d → ℝ)
    (f : irreducibleModuli g n d → ℂ) :
    ∃ T : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ), ∀ s ∈ Q.smoothSections k, ∀ (p : IrrTotal Q)
      (N : ℕ) (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
      (H : Fin N → irreducibleModuli g n d → ℝ)
      (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      IsHamiltonianDecomposition Q G p a H W →
        T s p = hitchinFormulaValue (Q.cov k) k l (fun i j q => a i j (Q.projIrr q)) W
          (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
          (f (Q.projIrr p)) s p := by
  let := Q.charted
  let := Q.isManifold
  have hL : ∀ p : IrrTotal Q, ∃ L : Q.smoothSections k →ₗ[ℂ] ℂ, ∀ s (N : ℕ)
      (a : Fin N → Fin N → irreducibleModuli g n d → ℂ) (H : Fin N → irreducibleModuli g n d → ℝ)
      (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      IsHamiltonianDecomposition Q G p a H W →
        L s = hitchinFormulaValue (Q.cov k) k l (fun i j q => a i j (Q.projIrr q)) W
          (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
          (f (Q.projIrr p)) s.1 p := fun p => by
    by_cases hp : ∃ (N : ℕ) (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
      (H : Fin N → irreducibleModuli g n d → ℝ)
      (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      IsHamiltonianDecomposition Q G p a H W
    · obtain ⟨N, a, H, W₀, h₀⟩ := hp
      obtain ⟨W, hW, hθ, h⟩ := h₀.exists_horizontal
      let A : Fin N → Fin N → IrrTotal Q → ℂ := fun i j q => a i j (Q.projIrr q)
      have hA : ∀ i j, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (A i j) := fun i j =>
        (contMDiff_of_re_im (h.isSmoothFunction_coefficient i j)).comp
          (isCircleConnection Q.toPrequantumModuli).contMDiff_proj
      let B : Fin N → IrrTotal Q → ℂ := fun i q => ∑ j, 2 * (a i j (Q.projIrr q) *
        (Q.dFunction F (Q.projIrr q) (Q.dproj q (W j q)) : ℂ))
      let b : IrrTotal Q → ℂ := fun q => 8 * Real.pi * k * f (Q.projIrr q)
      let μ : ℂ := -(1 / (8 * Real.pi * ((k : ℂ) + l)))
      refine ⟨{ toFun := fun s => μ * secondOrderOperator W A B b s.1 p
                map_add' := fun s s' => ?_
                map_smul' := fun c s => ?_ }, fun s N' a' H' W' h' => ?_⟩
      · exact (congrArg (μ * ·) (secondOrderOperator_add hW hA B b s.2.1 s'.2.1 p)).trans
          (mul_add _ _ _)
      · exact (congrArg (μ * ·) (secondOrderOperator_smul hW hA B b c s.2.1 p)).trans
          (mul_left_comm _ _ _)
      · rw [hitchinFormulaValue_eq h' h s.2]
        have hcov : ∀ s q i, Q.cov k s q (W i q) = fieldDeriv (W i) s q := fun s q i => by
          change fieldDeriv (W i) s q + _ = _
          rw [hθ]
          simp
        have h1 : ∀ i, fieldDeriv (W i) (fun q => ∑ j, A i j q * fieldDeriv (W j) s.1 q) p =
            ∑ j, fieldDeriv (W i) (fun q => A i j q * fieldDeriv (W j) s.1 q) p := fun i =>
          fieldDeriv_sum (W i) _ fun j => (contMDiff_complex_mul (hA i j)
            (contMDiff_fieldDeriv s.2.1 (hW j))).mdifferentiableAt (by simp)
        simp only [hitchinFormulaValue, hitchinCombination, hcov]
        change μ * secondOrderOperator W A B b s.1 p = _
        rw [secondOrderOperator]
        simp only [h1, A, B, b, Finset.sum_mul, Finset.mul_sum, μ, mul_assoc]
    · exact ⟨0, fun s N a H W h => absurd ⟨N, a, H, W, h⟩ hp⟩
  choose L hL using hL
  obtain ⟨T, hT⟩ := (LinearMap.pi L).exists_extend
  exact ⟨T, fun s hs p N a H W h =>
    (congrFun (LinearMap.congr_fun hT ⟨s, hs⟩) p).trans (hL p ⟨s, hs⟩ N a H W h)⟩

end FurtherNotions.HitchinFormula

end
