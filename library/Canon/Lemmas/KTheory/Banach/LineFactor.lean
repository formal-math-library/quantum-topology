/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Compression
import Canon.Lemmas.KTheory.Banach.LineSymbol
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module

/-!
# The class of a symbol extended by a line is a product

Pulled back to functions of two variables, the class of the symbol `[[z, -mᴴ], [m, z̄]]` is the
product of the Bott element of the line with the class of `m`.  The proof is an explicit
equivalence of idempotents: a constant intertwiner between the ambient spaces whose compression
to the images has no kernel at any point.

## Main results

* `KTheory.IsProperSymbol.map_symbolClass_lineSymbol`: the product formula.
-/

open Filter Matrix Topology
open scoped ComplexConjugate OnePoint Kronecker

namespace KTheory

section Vectors

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- A Kronecker product applied to a vector. -/
theorem kronecker_mulVec_apply {μ ν : Type*} [Fintype ν] (A : Matrix μ ν ℂ) (B : Matrix κ ι ℂ)
    (x : ν × ι → ℂ) (i : μ) (k : κ) :
    ((A ⊗ₖ B) *ᵥ x) (i, k) = ∑ j, A i j * (B *ᵥ fun l => x (j, l)) k := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- A block diagonal matrix applied to a vector, in the first block. -/
theorem fromBlocks_mulVec_inl (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) (x : ι ⊕ κ → ℂ) (i : ι) :
    (fromBlocks A 0 0 D *ᵥ x) (Sum.inl i) = (A *ᵥ fun j => x (Sum.inl j)) i := by
  simp [fromBlocks_mulVec, Function.comp_def]

/-- A block diagonal matrix applied to a vector, in the second block. -/
theorem fromBlocks_mulVec_inr (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) (x : ι ⊕ κ → ℂ) (k : κ) :
    (fromBlocks A 0 0 D *ᵥ x) (Sum.inr k) = (D *ᵥ fun l => x (Sum.inr l)) k := by
  simp [fromBlocks_mulVec, Function.comp_def]

/-- The trace of a block diagonal matrix is the sum of the traces. -/
theorem trace_fromBlocks_diagonal (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    (fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- The only critical point of the system at two finite points is zero. -/
theorem eq_zero_of_line_system [DecidableEq ι] [DecidableEq κ] {M : Matrix κ ι ℂ} {w : ℝ}
    (hw : 0 ≤ w) (hNM : Mᴴ * M = (w : ℂ) • 1) (hMN : M * Mᴴ = (w : ℂ) • 1) (z : ℂ)
    {a q : ι → ℂ} {q' r : κ → ℂ}
    (h₁ : a + (conj z • (z • a + q) + Mᴴ *ᵥ (M *ᵥ a + r)) = 0)
    (h₂ : q' + (-(M *ᵥ (z • a + q)) + z • (M *ᵥ a + r)) = 0)
    (h₃ : (M *ᵥ a - r) + conj z • (z • (M *ᵥ a) + q') = 0)
    (h₄ : (z • a - q) + Mᴴ *ᵥ (z • (M *ᵥ a) - q') = 0) :
    a = 0 ∧ q' = 0 ∧ q = 0 ∧ r = 0 := by
  have hNMv : ∀ v, Mᴴ *ᵥ (M *ᵥ v) = (w : ℂ) • v := fun v => by
    rw [mulVec_mulVec, hNM, smul_mulVec, one_mulVec]
  have hMNv : ∀ v, M *ᵥ (Mᴴ *ᵥ v) = (w : ℂ) • v := fun v => by
    rw [mulVec_mulVec, hMN, smul_mulVec, one_mulVec]
  have hZ : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
  have hr : r = (1 + conj z * z) • (M *ᵥ a) + conj z • q' := by
    linear_combination (norm := module) -h₃
  rw [mulVec_sub, mulVec_smul, hNMv] at h₄
  have hq : q = ((1 + (w : ℂ)) * z) • a - Mᴴ *ᵥ q' := by
    linear_combination (norm := module) -h₄
  subst hr hq
  simp only [mulVec_add, mulVec_smul, hNMv] at h₁
  have ha : (1 + 2 * (conj z * z) + 2 * (w : ℂ) + 2 * (conj z * z) * w) • a = 0 := by
    linear_combination (norm := module) h₁
  have hne : (1 + 2 * (conj z * z) + 2 * (w : ℂ) + 2 * (conj z * z) * w) ≠ 0 := by
    rw [hZ]
    exact_mod_cast (show (0 : ℝ) < 1 + 2 * ‖z‖ ^ 2 + 2 * w + 2 * ‖z‖ ^ 2 * w by positivity).ne'
  obtain rfl : a = 0 := (smul_eq_zero.1 ha).resolve_left hne
  simp only [mulVec_zero, smul_zero, zero_add, zero_sub, mulVec_neg, hMNv, neg_neg]
    at h₂ ⊢
  have hne' : (1 + (w : ℂ) + z * conj z) ≠ 0 := by
    rw [mul_comm, hZ]
    exact_mod_cast (show (0 : ℝ) < 1 + w + ‖z‖ ^ 2 by positivity).ne'
  obtain rfl : q' = 0 := (smul_eq_zero.1 (show (1 + (w : ℂ) + z * conj z) • q' = 0 by
    linear_combination (norm := module) h₂)).resolve_left hne'
  simp

end Vectors

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

section BottValues

/-- The Bott idempotent at a finite point. -/
theorem bottProjection_coe (x : WeightLine χ) :
    (bottProjection χ).map (evalHom ((x : OnePoint (WeightLine χ)))) =
      ((1 + ‖WeightLine.toComplex χ x‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        !![1, conj (WeightLine.toComplex χ x);
          WeightLine.toComplex χ x, ((‖WeightLine.toComplex χ x‖ ^ 2 : ℝ) : ℂ)] := by
  set z := WeightLine.toComplex χ x
  have hne : (![1, z] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hsq : Bergman.sq ![1, z] = 1 + ‖z‖ ^ 2 := by simp [Bergman.sq]
  have hs : 0 ≤ Bergman.sq ![1, z] := hsq ▸ by positivity
  ext i j
  rw [Matrix.map_apply, evalHom_apply, ← sphereToLine_lineLift χ (x : OnePoint (WeightLine χ)),
    bottProjection_sphereToLine,
    show lineLift χ (x : OnePoint (WeightLine χ)) = Bergman.proj ![1, z] from rfl,
    Bergman.coe_proj hne, hsq]
  have hr : ((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ)⁻¹ =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.ofReal_inv]
  rw [mul_mul_mul_comm, hr]
  fin_cases i <;> fin_cases j <;> simp [← Complex.mul_conj']

/-- The Bott idempotent at infinity. -/
theorem bottProjection_infty :
    (bottProjection χ).map (evalHom (∞ : OnePoint (WeightLine χ))) = !![0, 0; 0, 1] := by
  ext i j
  rw [Matrix.map_apply, evalHom_apply, ← sphereToLine_lineLift χ (∞ : OnePoint (WeightLine χ)),
    bottProjection_sphereToLine]
  fin_cases i <;> fin_cases j <;> simp [lineLift]

/-- The Bott idempotent is self-adjoint at every point. -/
theorem conjTranspose_bottProjection (a : OnePoint (WeightLine χ)) :
    ((bottProjection χ).map (evalHom a))ᴴ = (bottProjection χ).map (evalHom a) := by
  ext i j
  simp only [conjTranspose_apply, Matrix.map_apply, evalHom_apply]
  rw [← sphereToLine_lineLift χ a, bottProjection_sphereToLine, bottProjection_sphereToLine]
  simp [mul_comm]

/-- The Bott idempotent has trace one at every point. -/
theorem trace_bottProjection (a : OnePoint (WeightLine χ)) :
    ((bottProjection χ).map (evalHom a)).trace = 1 := by
  induction a using OnePoint.rec with
  | infty => simp [bottProjection_infty, Matrix.trace_fin_two]
  | coe x =>
    have h : ((1 + ‖WeightLine.toComplex χ x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity)
    simp only [bottProjection_coe, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    push_cast at h ⊢
    field_simp

end BottValues

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
  {m : X → Matrix κ ι ℂ} {q : X → ℝ}

/-- The columns of the comparison matrix. -/
abbrev LineFactorSource (ι κ : Type*) : Type _ :=
  (Fin 2 × (ι ⊕ κ)) ⊕ ((Fin 1 × κ) ⊕ (ι ⊕ κ))

/-- The rows of the comparison matrix. -/
abbrev LineFactorTarget (ι κ : Type*) : Type _ :=
  ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ⊕ ((Fin 2 × κ) ⊕ (Fin 1 × (ι ⊕ κ)))

/-- The comparison applied to a vector. -/
def compareVector (x : LineFactorSource ι κ → ℂ) : LineFactorTarget ι κ → ℂ
  | .inl (.inl (.inl i)) => x (.inl (0, .inl i))
  | .inl (.inl (.inr k)) => x (.inr (.inl (0, k)))
  | .inl (.inr (.inl i)) => x (.inl (1, .inl i)) + x (.inr (.inr (.inl i)))
  | .inl (.inr (.inr k)) => x (.inl (0, .inr k)) + x (.inr (.inr (.inr k)))
  | .inr (.inl (j, k)) => ![x (.inl (0, .inr k)) - x (.inr (.inr (.inr k))),
      x (.inl (1, .inr k)) + x (.inr (.inl (0, k)))] j
  | .inr (.inr (_, .inl i)) => x (.inl (1, .inl i)) - x (.inr (.inr (.inl i)))
  | .inr (.inr (_, .inr k)) => x (.inl (1, .inr k)) - x (.inr (.inl (0, k)))

/-- The comparison matrix. -/
def compareMatrix : Matrix (LineFactorTarget ι κ) (LineFactorSource ι κ) ℂ :=
  Matrix.of fun r l => compareVector (Pi.single l 1) r

/-- The comparison matrix applied to a vector. -/
theorem compareMatrix_mulVec (x : LineFactorSource ι κ → ℂ) :
    compareMatrix *ᵥ x = compareVector x := by
  funext r
  rcases r with ((i | k) | (i | k)) | (⟨j, k⟩ | ⟨j, i | k⟩) <;>
    first
    | (fin_cases j <;> simp [compareMatrix, compareVector, mulVec, dotProduct, Pi.single_apply,
        Fintype.sum_sum_type, sub_eq_add_neg])
    | simp [compareMatrix, compareVector, mulVec, dotProduct, Pi.single_apply,
        Fintype.sum_sum_type, sub_eq_add_neg]

/-- The adjoint of the comparison applied to a vector. -/
def compareAdjoint (y : LineFactorTarget ι κ → ℂ) : LineFactorSource ι κ → ℂ
  | .inl (j, .inl i) => ![y (.inl (.inl (.inl i))),
      y (.inl (.inr (.inl i))) + y (.inr (.inr (0, .inl i)))] j
  | .inl (j, .inr k) => ![y (.inl (.inr (.inr k))) + y (.inr (.inl (0, k))),
      y (.inr (.inl (1, k))) + y (.inr (.inr (0, .inr k)))] j
  | .inr (.inl (_, k)) => y (.inl (.inl (.inr k))) + y (.inr (.inl (1, k))) -
      y (.inr (.inr (0, .inr k)))
  | .inr (.inr (.inl i)) => y (.inl (.inr (.inl i))) - y (.inr (.inr (0, .inl i)))
  | .inr (.inr (.inr k)) => y (.inl (.inr (.inr k))) - y (.inr (.inl (0, k)))

/-- The adjoint of the comparison matrix applied to a vector. -/
theorem compareMatrix_conjTranspose_mulVec (y : LineFactorTarget ι κ → ℂ) :
    compareMatrixᴴ *ᵥ y = compareAdjoint y := by
  funext l
  rcases l with ⟨j, i | k⟩ | (⟨j, k⟩ | (i | k)) <;>
    first
    | (fin_cases j <;> simp [compareMatrix, compareVector, compareAdjoint, mulVec, dotProduct,
        Pi.single_apply, apply_ite (starRingEnd ℂ), Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, sub_eq_add_neg, add_assoc])
    | simp [compareMatrix, compareVector, compareAdjoint, mulVec, dotProduct, Pi.single_apply,
        apply_ite (starRingEnd ℂ), Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
        sub_eq_add_neg]

/-- The representation on the columns. -/
noncomputable def sourceRep (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) :
    G →* Matrix (LineFactorSource ι κ) (LineFactorSource ι κ) ℂ :=
  blockRep (tensorRep (bottRep χ) (blockRep ρ π))
    (blockRep (tensorRep (lineRep χ) π) (blockRep (charTwist χ ρ) π))

/-- The representation on the rows. -/
noncomputable def targetRep (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) :
    G →* Matrix (LineFactorTarget ι κ) (LineFactorTarget ι κ) ℂ :=
  blockRep (blockRep (blockRep ρ (charTwist χ π)) (blockRep (charTwist χ ρ) π))
    (blockRep (tensorRep (bottRep χ) π) (tensorRep (lineRep χ) (blockRep ρ π)))

/-- The comparison intertwines the representations. -/
theorem targetRep_mul_compareMatrix (g : G) :
    targetRep χ ρ π g * compareMatrix = compareMatrix * sourceRep χ ρ π g := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  generalize (Pi.single l (1 : ℂ) : LineFactorSource ι κ → ℂ) = x
  rw [← mulVec_mulVec, ← mulVec_mulVec, compareMatrix_mulVec, compareMatrix_mulVec]
  funext r
  rcases r with ((i | k) | (i | k)) | (⟨j, k⟩ | ⟨j, i | k⟩) <;>
    first
    | (fin_cases j <;> simp [targetRep, sourceRep, compareVector, fromBlocks_mulVec_inl,
        fromBlocks_mulVec_inr, kronecker_mulVec_apply, Matrix.diagonal,
        smul_mulVec, ← Pi.add_def, ← Pi.sub_def, mulVec_add, mulVec_sub, mul_add, mul_sub])
    | simp [targetRep, sourceRep, compareVector, fromBlocks_mulVec_inl,
        fromBlocks_mulVec_inr, kronecker_mulVec_apply, Matrix.diagonal,
        smul_mulVec, ← Pi.add_def, mulVec_add]

/-- The adjoint of the comparison intertwines the representations. -/
theorem sourceRep_mul_compareMatrix_conjTranspose (g : G) :
    sourceRep χ ρ π g * compareMatrixᴴ = compareMatrixᴴ * targetRep χ ρ π g := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  generalize (Pi.single l (1 : ℂ) : LineFactorTarget ι κ → ℂ) = y
  rw [← mulVec_mulVec, ← mulVec_mulVec, compareMatrix_conjTranspose_mulVec,
    compareMatrix_conjTranspose_mulVec]
  funext r
  rcases r with ⟨j, i | k⟩ | (⟨j, k⟩ | (i | k)) <;>
    first
    | (fin_cases j <;> simp [targetRep, sourceRep, compareAdjoint, fromBlocks_mulVec_inl,
        fromBlocks_mulVec_inr, kronecker_mulVec_apply, Matrix.diagonal,
        smul_mulVec, ← Pi.add_def, ← Pi.sub_def, mulVec_add, mulVec_sub, mul_add, mul_sub])
    | simp [targetRep, sourceRep, compareAdjoint, fromBlocks_mulVec_inl,
        fromBlocks_mulVec_inr, kronecker_mulVec_apply, Matrix.diagonal,
        smul_mulVec, ← Pi.sub_def, mulVec_sub]

variable [T2Space X] [LocallyCompactSpace X] (hm : IsProperSymbol ρ π m q)

/-- The matrix of the columns at a pair of points. -/
noncomputable def sourceValue (a : OnePoint (WeightLine χ)) (b : OnePoint X) :
    Matrix (LineFactorSource ι κ) (LineFactorSource ι κ) ℂ :=
  fromBlocks (((bottProjection χ).map (evalHom a)) ⊗ₖ (hm.graphProjection.map (evalHom b)))
    0 0 1

/-- The matrix of the rows at a pair of points. -/
noncomputable def targetValue (a : OnePoint (WeightLine χ)) (b : OnePoint X) :
    Matrix (LineFactorTarget ι κ) (LineFactorTarget ι κ) ℂ :=
  fromBlocks
    ((hm.lineSymbol χ).graphProjection.map (evalHom (onePointCollapse (WeightLine χ) X (a, b))))
    0 0 (fromBlocks (((bottProjection χ).map (evalHom a)) ⊗ₖ (1 : Matrix κ κ ℂ)) 0 0
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (hm.graphProjection.map (evalHom b))))

/-- The compression of the comparison has no kernel. -/
theorem eq_zero_of_compare (a : OnePoint (WeightLine χ)) (b : OnePoint X)
    (x : LineFactorSource ι κ → ℂ) (hx : sourceValue χ hm a b *ᵥ x = x)
    (hy : targetValue χ hm a b *ᵥ (compareMatrix *ᵥ x) = 0) : x = 0 := by
  rw [compareMatrix_mulVec] at hy
  set A := (bottProjection χ).map (evalHom a) with hA
  set B := hm.graphProjection.map (evalHom b) with hB
  set y := compareVector x with hy'
  set u₀ : ι ⊕ κ → ℂ := fun w => x (.inl (0, w)) with hu₀
  set u₁ : ι ⊕ κ → ℂ := fun w => x (.inl (1, w)) with hu₁
  set f₀ : κ → ℂ := fun k => x (.inr (.inl (0, k))) with hf₀
  set f₁ : ι ⊕ κ → ℂ := fun w => x (.inr (.inr w)) with hf₁
  suffices u₀ = 0 ∧ u₁ = 0 ∧ f₀ = 0 ∧ f₁ = 0 by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := this
    funext l
    rcases l with ⟨j, w⟩ | (⟨j, k⟩ | w)
    · fin_cases j
      · exact congrFun h₀ w
      · exact congrFun h₁ w
    · obtain rfl := Subsingleton.elim j 0
      exact congrFun h₂ k
    · exact congrFun h₃ w
  have hE : ∀ i, (fun w => x (.inl (i, w))) = A i 0 • (B *ᵥ u₀) + A i 1 • (B *ᵥ u₁) :=
    fun i => funext fun w => by
      conv_lhs => rw [← hx]
      simp [sourceValue, fromBlocks_mulVec_inl, kronecker_mulVec_apply, Fin.sum_univ_two, u₀, u₁,
        A, B]
  have hE₀ : u₀ = A 0 0 • (B *ᵥ u₀) + A 0 1 • (B *ᵥ u₁) := hE 0
  have hE₁ : u₁ = A 1 0 • (B *ᵥ u₀) + A 1 1 • (B *ᵥ u₁) := hE 1
  have hC : ((hm.lineSymbol χ).graphProjection.map
      (evalHom (onePointCollapse (WeightLine χ) X (a, b)))) *ᵥ (fun s => y (.inl s)) = 0 :=
    funext fun s => by
      have := congrFun hy (.inl s)
      simpa [targetValue, fromBlocks_mulVec_inl] using this
  have h₁ : A 0 0 • (fun k => y (.inr (.inl (0, k)))) + A 0 1 • (fun k => y (.inr (.inl (1, k)))) =
      0 := funext fun k => by
    have := congrFun hy (.inr (.inl (0, k)))
    simpa [targetValue, fromBlocks_mulVec_inl, fromBlocks_mulVec_inr, kronecker_mulVec_apply,
      Fin.sum_univ_two, A] using this
  have h₁' : A 1 0 • (fun k => y (.inr (.inl (0, k)))) + A 1 1 • (fun k => y (.inr (.inl (1, k)))) =
      0 := funext fun k => by
    have := congrFun hy (.inr (.inl (1, k)))
    simpa [targetValue, fromBlocks_mulVec_inl, fromBlocks_mulVec_inr, kronecker_mulVec_apply,
      Fin.sum_univ_two, A] using this
  have h₂ : B *ᵥ (fun w => y (.inr (.inr (0, w)))) = 0 := funext fun w => by
    have := congrFun hy (.inr (.inr (0, w)))
    simpa [targetValue, fromBlocks_mulVec_inr, kronecker_mulVec_apply] using this
  have hBB : B * B = B := (hm.isIdempotentElem_graphProjection.map (evalHom b).mapMatrix).eq
  have hB₀ : B *ᵥ u₀ = u₀ := by
    conv_rhs => rw [hE₀]
    conv_lhs => rw [hE₀]
    simp [mulVec_add, mulVec_smul, mulVec_mulVec, hBB]
  have hB₁ : B *ᵥ u₁ = u₁ := by
    conv_rhs => rw [hE₁]
    conv_lhs => rw [hE₁]
    simp [mulVec_add, mulVec_smul, mulVec_mulVec, hBB]
  rw [hB₀, hB₁] at hE₀ hE₁
  induction a using OnePoint.rec with
  | infty =>
    rw [onePointCollapse_infty_left, IsProperSymbol.map_evalHom_infty] at hC
    simp only [hA, bottProjection_infty, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_smul, one_smul, zero_add, add_zero] at hE₀ hE₁ h₁'
    have hq : ∀ i, x (.inl (1, .inl i)) + x (.inr (.inr (.inl i))) = 0 := fun i => by
      simpa [fromBlocks_mulVec_inr, hy', compareVector] using congrFun hC (.inr (.inl i))
    have hr : ∀ k, x (.inl (0, .inr k)) + x (.inr (.inr (.inr k))) = 0 := fun k => by
      simpa [fromBlocks_mulVec_inr, hy', compareVector] using congrFun hC (.inr (.inr k))
    have hp : ∀ k, x (.inl (1, .inr k)) + x (.inr (.inl (0, k))) = 0 := fun k => by
      simpa [hy', compareVector] using congrFun h₁' k
    have hz : ∀ w, x (.inl (0, w)) = 0 := fun w => congrFun hE₀ w
    have hu : (fun i => x (.inl (1, .inl i))) = 0 ∧ (fun k => x (.inl (1, .inr k))) = 0 := by
      induction b using OnePoint.rec with
      | infty =>
        have hl : ∀ i, x (.inl (1, .inl i)) = 0 := fun i => by
          have := congrFun hB₁ (.inl i)
          simpa [hB, IsProperSymbol.map_evalHom_infty, fromBlocks_mulVec_inl, hu₁] using this.symm
        refine ⟨funext hl, funext fun k => ?_⟩
        have h := congrFun h₂ (.inr k)
        simp only [hB, IsProperSymbol.map_evalHom_infty, fromBlocks_mulVec_inr, one_mulVec, hy',
          compareVector, Pi.zero_apply] at h
        rw [Pi.zero_apply]
        linear_combination (h + hp k) / 2
      | coe y₀ =>
        rw [hB, IsProperSymbol.map_evalHom_coe] at h₂ hB₁
        have e := hm.eq_mulVec_of_graphValue hB₁
        have e₂ := hm.add_eq_zero_of_graphValue h₂
        have hl : (fun i => y (.inr (.inr (0, .inl i)))) = (2 : ℂ) • fun i => x (.inl (1, .inl i)) :=
          funext fun i => by
            simp only [hy', compareVector, Pi.smul_apply, smul_eq_mul]
            linear_combination -(hq i)
        have hk : (fun k => y (.inr (.inr (0, .inr k)))) =
            (2 : ℂ) • fun k => x (.inl (1, .inr k)) :=
          funext fun k => by
            simp only [hy', compareVector, Pi.smul_apply, smul_eq_mul]
            linear_combination -(hp k)
        rw [hl, hk, show (fun k => x (.inl (1, .inr k))) = m y₀ *ᵥ fun i => x (.inl (1, .inl i))
          from e, mulVec_smul, mulVec_mulVec, hm.conjTranspose_mul, smul_mulVec, one_mulVec,
          ← smul_add, smul_eq_zero] at e₂
        have hne : (1 + (q y₀ : ℂ)) ≠ 0 := by
          exact_mod_cast (show (0 : ℝ) < 1 + q y₀ by linarith [hm.nonneg y₀]).ne'
        have h0 : (fun i => x (.inl (1, .inl i))) = 0 := by
          refine (smul_eq_zero.1 (show (1 + (q y₀ : ℂ)) •
            (fun i => x (.inl (1, .inl i))) = 0 from ?_)).resolve_left hne
          rw [add_smul, one_smul]
          exact e₂.resolve_left (two_ne_zero (α := ℂ))
        refine ⟨h0, ?_⟩
        rw [show (fun k => x (.inl (1, .inr k))) = m y₀ *ᵥ fun i => x (.inl (1, .inl i)) from e,
          h0, mulVec_zero]
    refine ⟨funext hz, funext fun w => ?_, funext fun k => ?_, funext fun w => ?_⟩
    · rcases w with i | k
      exacts [congrFun hu.1 i, congrFun hu.2 k]
    · simpa [hf₀, congrFun hu.2 k] using hp k
    · rcases w with i | k
      · simpa [hf₁, congrFun hu.1 i] using hq i
      · simpa [hf₁, hz] using hr k
  | coe x₀ =>
    set z := WeightLine.toComplex χ x₀
    have hs : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    simp only [hA, bottProjection_coe, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one] at hE₀ hE₁ h₁
    have hu : u₁ = z • u₀ := by
      conv_lhs => rw [hE₁]
      conv_rhs => rw [hE₀]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      module
    have h₁ : (fun k => y (.inr (.inl (0, k)))) + conj z • (fun k => y (.inr (.inl (1, k)))) = 0 :=
      (smul_eq_zero.1 (show ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ • _ = (0 : κ → ℂ) by
        rw [smul_add, smul_smul, h₁])).resolve_left (inv_ne_zero hs)
    induction b using OnePoint.rec with
    | infty =>
      rw [onePointCollapse_infty_right, IsProperSymbol.map_evalHom_infty] at hC
      have hl : ∀ i, x (.inl (0, .inl i)) = 0 := fun i => by
        have := congrFun hB₀ (.inl i)
        simpa [hB, IsProperSymbol.map_evalHom_infty, fromBlocks_mulVec_inl, hu₀] using this.symm
      have hq : ∀ i, x (.inl (1, .inl i)) + x (.inr (.inr (.inl i))) = 0 := fun i => by
        simpa [fromBlocks_mulVec_inr, hy', compareVector] using congrFun hC (.inr (.inl i))
      have hr : ∀ k, x (.inl (0, .inr k)) + x (.inr (.inr (.inr k))) = 0 := fun k => by
        simpa [fromBlocks_mulVec_inr, hy', compareVector] using congrFun hC (.inr (.inr k))
      have hp : ∀ k, x (.inl (1, .inr k)) - x (.inr (.inl (0, k))) = 0 := fun k => by
        simpa [hB, IsProperSymbol.map_evalHom_infty, fromBlocks_mulVec_inr, hy', compareVector]
          using congrFun h₂ (.inr k)
      have hl' : ∀ i, x (.inl (1, .inl i)) = 0 := fun i => by
        have := congrFun hu (.inl i)
        simpa [hu₁, hu₀, hl] using this
      have hk : ∀ k, x (.inl (0, .inr k)) = 0 := fun k => by
        have h := congrFun h₁ k
        have e := congrFun hu (.inr k)
        simp only [hu₁, hu₀, Pi.smul_apply, smul_eq_mul] at e
        simp only [hy', compareVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hne : (2 + 2 * (conj z * z)) ≠ 0 := by
          rw [Complex.conj_mul']
          exact_mod_cast (show (0 : ℝ) < 2 + 2 * ‖z‖ ^ 2 by positivity).ne'
        refine (mul_eq_zero.1 (show (2 + 2 * (conj z * z)) * x (.inl (0, .inr k)) = 0 from ?_))
          |>.resolve_left hne
        linear_combination h + hr k - 2 * conj z * e + conj z * hp k
      have hk' : ∀ k, x (.inl (1, .inr k)) = 0 := fun k => by
        simpa [hu₁, hu₀, hk] using congrFun hu (.inr k)
      refine ⟨funext fun w => ?_, funext fun w => ?_, funext fun k => ?_, funext fun w => ?_⟩
      · rcases w with i | k
        exacts [hl i, hk k]
      · rcases w with i | k
        exacts [hl' i, hk' k]
      · simpa [hf₀, hk'] using hp k
      · rcases w with i | k
        · simpa [hf₁, hl'] using hq i
        · simpa [hf₁, hk] using hr k
    | coe y₀ =>
      rw [onePointCollapse_coe, IsProperSymbol.map_evalHom_coe] at hC
      rw [hB, IsProperSymbol.map_evalHom_coe] at h₂ hB₀
      have e := hm.eq_mulVec_of_graphValue hB₀
      have e₂ := hm.add_eq_zero_of_graphValue h₂
      have eC := (hm.lineSymbol χ).add_eq_zero_of_graphValue hC
      set a₀ : ι → ℂ := fun i => x (.inl (0, .inl i))
      set r₀ : κ → ℂ := fun k => x (.inr (.inr (.inr k)))
      set q₀ : ι → ℂ := fun i => x (.inr (.inr (.inl i)))
      have ek : (fun k => x (.inl (0, .inr k))) = m y₀ *ᵥ a₀ := e
      have ei : (fun i => x (.inl (1, .inl i))) = z • a₀ :=
        funext fun i => congrFun hu (.inl i)
      have ek' : (fun k => x (.inl (1, .inr k))) = z • (m y₀ *ᵥ a₀) := by
        rw [← ek]
        exact funext fun k => congrFun hu (.inr k)
      simp only [lineSymbol, fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one,
        conjTranspose_neg, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_conj,
        fromBlocks_mulVec, Function.comp_def] at eC
      obtain ⟨ha, hq', hq, hr⟩ := eq_zero_of_line_system (hm.nonneg y₀) (hm.conjTranspose_mul y₀)
        (hm.mul_conjTranspose y₀) z (a := a₀) (q := q₀) (q' := f₀) (r := r₀)
        (by
          rw [← ei, ← ek]
          funext i
          have := congrFun eC (.inl i)
          simpa [hy', compareVector, smul_mulVec, q₀, r₀, a₀, Pi.add_def] using this)
        (by
          rw [← ei, ← ek]
          funext k
          have := congrFun eC (.inr k)
          simpa [hy', compareVector, smul_mulVec, neg_mulVec, q₀, r₀, a₀, hf₀, Pi.add_def] using this)
        (by
          rw [← ek', ← ek]
          exact h₁)
        (by
          rw [← ek', ← ei]
          exact e₂)
      rw [ha, mulVec_zero] at ek
      rw [ha, smul_zero] at ei
      rw [ha, mulVec_zero, smul_zero] at ek'
      refine ⟨funext fun w => ?_, funext fun w => ?_, hq', funext fun w => ?_⟩
      · rcases w with i | k
        exacts [congrFun ha i, congrFun ek k]
      · rcases w with i | k
        exacts [congrFun ei i, congrFun ek' k]
      · rcases w with i | k
        exacts [congrFun hq i, congrFun hr k]

variable [ContinuousConstSMul G X]

/-- The class of the symbol extended by the line is the product of the Bott element of the line
with the class of the symbol. -/
theorem IsProperSymbol.map_symbolClass_lineSymbol (hρ : Continuous ρ) (hπ : Continuous π) :
    equivariantK0.map (collapseCurry (WeightLine χ) X)
        (collapseCurry_onePointAction (WeightLine χ) X (1 : G →* (ℂ →ₐ[ℂ] ℂ))
          fun _ => continuous_id)
        ((hm.lineSymbol χ).symbolClass
          (continuous_blockRep hρ (continuous_charTwist χ hπ))
          (continuous_blockRep (continuous_charTwist χ hρ) hπ)) =
      bottMul χ (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
          (continuous_onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (hm.symbolClass hρ hπ) := by
  set s := onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have hs : ∀ g, Continuous (s g) :=
    continuous_onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set h := isCommutingPair_line χ s hs
  set t := onePointAction (WeightLine χ) s hs
  have hi : ∀ g F, collapseCurry (WeightLine χ) X
      (onePointAction (WeightLine χ × X) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
        t g (collapseCurry (WeightLine χ) X F) :=
    collapseCurry_onePointAction (WeightLine χ) X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set hl := hm.lineSymbol χ
  set Ec := hl.graphProjection.map (collapseCurry (WeightLine χ) X) with hEc
  have hEc₁ : IsIdempotentElem Ec :=
    isIdempotentElem_map_algHom hl.isIdempotentElem_graphProjection _
  have hEc₂ : Intertwines t (blockRep (blockRep ρ (charTwist χ π)) (blockRep (charTwist χ ρ) π))
      (blockRep (blockRep ρ (charTwist χ π)) (blockRep (charTwist χ ρ) π)) Ec :=
    hl.intertwines_graphProjection.map_algHom _ hi
  have b₁ := isIdempotentElem_bottProjection χ
  have b₂ := intertwines_bottProjection χ
  have m₁ := hm.isIdempotentElem_graphProjection
  have m₂ := hm.intertwines_graphProjection
  have hcB := continuous_powersRep χ.continuous fun i : Fin 2 => (i : ℕ)
  have hcL := continuous_powersRep χ.continuous fun _ : Fin 1 => 1
  have hcm := continuous_blockRep hρ hπ
  have hcc := continuous_blockRep (continuous_charTwist χ hρ) hπ
  have e₁ : IsIdempotentElem (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
      (bottProjection χ) hm.graphProjection) := isIdempotentElem_tensorMatrix h b₁ m₁
  have e₂ : IsIdempotentElem (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
      (bottProjection χ) (1 : Matrix κ κ C(OnePoint X, ℂ))) :=
    isIdempotentElem_tensorMatrix h b₁ IsIdempotentElem.one
  have e₃ : IsIdempotentElem (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
      (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ)) hm.graphProjection) :=
    isIdempotentElem_tensorMatrix h IsIdempotentElem.one m₁
  have e₄ : IsIdempotentElem (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
      (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ))
      (1 : Matrix κ κ C(OnePoint X, ℂ))) :=
    isIdempotentElem_tensorMatrix h IsIdempotentElem.one IsIdempotentElem.one
  have q₁ : Intertwines t (tensorRep (bottRep χ) (blockRep ρ π))
      (tensorRep (bottRep χ) (blockRep ρ π)) (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ))
        (constAlgHom (X := WeightLine χ)) (bottProjection χ) hm.graphProjection) := b₂.tensor h m₂
  have q₂ : Intertwines t (tensorRep (bottRep χ) π) (tensorRep (bottRep χ) π)
      (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ)) (bottProjection χ)
        (1 : Matrix κ κ C(OnePoint X, ℂ))) := b₂.tensor h intertwines_one
  have q₃ : Intertwines t (tensorRep (lineRep χ) (blockRep ρ π))
      (tensorRep (lineRep χ) (blockRep ρ π)) (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ))
        (constAlgHom (X := WeightLine χ))
        (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ)) hm.graphProjection) :=
    intertwines_one.tensor h m₂
  have q₄ : Intertwines t (tensorRep (lineRep χ) π) (tensorRep (lineRep χ) π)
      (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
        (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ))
        (1 : Matrix κ κ C(OnePoint X, ℂ))) := intertwines_one.tensor h intertwines_one
  have o₁ : IsIdempotentElem (1 : Matrix (ι ⊕ κ) (ι ⊕ κ)
      C(OnePoint (WeightLine χ), C(OnePoint X, ℂ))) := IsIdempotentElem.one
  have o₂ : Intertwines t (blockRep (charTwist χ ρ) π) (blockRep (charTwist χ ρ) π) 1 :=
    intertwines_one
  have key : IdemEquiv t (sourceRep χ ρ π)
      (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ)) (bottProjection χ)
        hm.graphProjection) 0 0 (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ))
          (constAlgHom (X := WeightLine χ))
          (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ))
          (1 : Matrix κ κ C(OnePoint X, ℂ))) 0 0 1))
      (targetRep χ ρ π)
      (fromBlocks Ec 0 0 (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ))
          (constAlgHom (X := WeightLine χ)) (bottProjection χ) (1 : Matrix κ κ C(OnePoint X, ℂ)))
        0 0 (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
          (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ)) hm.graphProjection))) := by
    let φ : OnePoint (WeightLine χ) × OnePoint X →
        C(OnePoint (WeightLine χ), C(OnePoint X, ℂ)) →ₐ[ℂ] ℂ :=
      fun p => (evalHom p.2).comp (evalHom p.1)
    have hS : ∀ p : OnePoint (WeightLine χ) × OnePoint X, (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ))
        (constAlgHom (X := WeightLine χ)) (bottProjection χ) hm.graphProjection) 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
          (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ))
          (1 : Matrix κ κ C(OnePoint X, ℂ))) 0 0 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) _))).map (φ p) =
          sourceValue χ hm p.1 p.2 := fun p => by
      ext i j
      rcases i with i | ⟨i, k⟩ | i <;> rcases j with j | ⟨j, l⟩ | j <;>
        simp [sourceValue, φ, Matrix.one_apply, apply_ite, Prod.mk.injEq,
          Subsingleton.elim _ (0 : Fin 1)]
    have hT : ∀ p : OnePoint (WeightLine χ) × OnePoint X, (fromBlocks Ec 0 0
        (fromBlocks (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
          (bottProjection χ) (1 : Matrix κ κ C(OnePoint X, ℂ)))
        0 0 (tensorMatrix (scalarFun C(OnePoint X, ℂ) (WeightLine χ)) (constAlgHom (X := WeightLine χ))
          (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ)) hm.graphProjection))).map
          (φ p) = targetValue χ hm p.1 p.2 := fun p => by
      ext i j
      rcases i with i | ⟨i, k⟩ | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩ | ⟨j, l⟩ <;>
        simp [targetValue, φ, Ec, Matrix.one_apply, apply_ite] <;> split_ifs <;> simp_all
    refine idemEquiv_of_compression φ
      (fun r r' hr => ContinuousMap.ext fun a => ContinuousMap.ext fun b => hr (a, b))
      (fun r hr => isUnit_of_forall_ne_zero _ _ fun a b => hr (a, b))
      (isIdempotentElem_fromBlocks e₁ (isIdempotentElem_fromBlocks e₄ o₁))
      (isIdempotentElem_fromBlocks hEc₁ (isIdempotentElem_fromBlocks e₂ e₃))
      (q₁.fromBlocks intertwines_zero intertwines_zero
        (q₄.fromBlocks intertwines_zero intertwines_zero o₂))
      (hEc₂.fromBlocks intertwines_zero intertwines_zero
        (q₂.fromBlocks intertwines_zero intertwines_zero q₃))
      compareMatrix (targetRep_mul_compareMatrix χ) (sourceRep_mul_compareMatrix_conjTranspose χ)
      (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p x => ?_)
    · rw [hS, sourceValue, fromBlocks_conjTranspose, conjTranspose_kronecker,
        conjTranspose_bottProjection, hm.conjTranspose_graphProjection]
      simp
    · rw [hT, targetValue, fromBlocks_conjTranspose, fromBlocks_conjTranspose,
        conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_bottProjection,
        hm.conjTranspose_graphProjection, hl.conjTranspose_graphProjection]
      simp
    · rw [hS, hT, sourceValue, targetValue, trace_fromBlocks_diagonal,
        trace_fromBlocks_diagonal, trace_fromBlocks_diagonal, hl.trace_graphProjection rfl,
        Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
        trace_bottProjection]
      simp only [Matrix.trace_one, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, one_mul]
      push_cast
      ring
    · rw [hS, hT]
      exact eq_zero_of_compare χ hm p.1 p.2 x
  have hsum := idemClass_congr
    (continuous_blockRep (continuous_tensorRep hcB hcm)
      (continuous_blockRep (continuous_tensorRep hcL hπ) hcc))
    (continuous_blockRep (continuous_blockRep (continuous_blockRep hρ (continuous_charTwist χ hπ))
        hcc)
      (continuous_blockRep (continuous_tensorRep hcB hπ) (continuous_tensorRep hcL hcm)))
    (isIdempotentElem_fromBlocks e₁ (isIdempotentElem_fromBlocks e₄ o₁))
    (isIdempotentElem_fromBlocks hEc₁ (isIdempotentElem_fromBlocks e₂ e₃))
    (q₁.fromBlocks intertwines_zero intertwines_zero
      (q₄.fromBlocks intertwines_zero intertwines_zero o₂))
    (hEc₂.fromBlocks intertwines_zero intertwines_zero
      (q₂.fromBlocks intertwines_zero intertwines_zero q₃)) key
  rw [idemClass_fromBlocks (continuous_tensorRep hcB hcm)
      (continuous_blockRep (continuous_tensorRep hcL hπ) hcc) e₁
      (isIdempotentElem_fromBlocks e₄ o₁) q₁
      (q₄.fromBlocks intertwines_zero intertwines_zero o₂),
    idemClass_fromBlocks (continuous_tensorRep hcL hπ) hcc e₄ o₁ q₄ o₂,
    idemClass_fromBlocks (continuous_blockRep (continuous_blockRep hρ (continuous_charTwist χ hπ))
      hcc) (continuous_blockRep (continuous_tensorRep hcB hπ)
      (continuous_tensorRep hcL hcm)) hEc₁ (isIdempotentElem_fromBlocks e₂ e₃) hEc₂
      (q₂.fromBlocks intertwines_zero intertwines_zero q₃),
    idemClass_fromBlocks (continuous_tensorRep hcB hπ) (continuous_tensorRep hcL hcm) e₂ e₃ q₂ q₃]
    at hsum
  have hone := map_idemClass (σ := onePointAction (WeightLine χ × X) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
    fun _ => continuous_id) hcc IsIdempotentElem.one intertwines_one
    (collapseCurry (WeightLine χ) X) hi
  have hEc' := map_idemClass (continuous_blockRep
    (continuous_blockRep hρ (continuous_charTwist χ hπ)) hcc) hl.isIdempotentElem_graphProjection
    hl.intertwines_graphProjection (collapseCurry (WeightLine χ) X) hi
  simp only [IsProperSymbol.symbolClass, bottMul, bottElement, map_sub, AddMonoidHom.sub_apply]
  rw [hEc', hone,
    k0Product_idemClass h hcB b₁ b₂ hcm m₁ m₂,
    k0Product_idemClass h hcB b₁ b₂ hπ IsIdempotentElem.one intertwines_one,
    k0Product_idemClass h hcL IsIdempotentElem.one intertwines_one hcm m₁ m₂,
    k0Product_idemClass h hcL IsIdempotentElem.one intertwines_one hπ IsIdempotentElem.one
      intertwines_one,
    idemClass_of_eq hcc _ o₁ _ o₂ (Matrix.map_one _ (map_zero _) (map_one _))]
  rw [← sub_eq_zero] at hsum ⊢
  rw [← neg_eq_zero, ← hsum]
  abel

end KTheory
