/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BottMap
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The class of a proper symbol

A symbol on a space with an action is a family of matrices `c x` with `cᴴ c = q` and `c cᴴ = q`
for a proper invariant function `q ≥ 0`, intertwining two representations.  The projection to
its graph extends to the one-point compactification by the projection to the target, and the
difference of the two is the class of the symbol.  Clifford multiplication on a representation
gives the Thom class in this way.

## Main results

* `KTheory.IsProperSymbol`: the symbols.
* `KTheory.IsProperSymbol.graphProjection`: the projection to the graph.
* `KTheory.IsProperSymbol.symbolClass`: the class of a symbol.
-/

open Filter Matrix Topology
open scoped ComplexOrder OnePoint

namespace KTheory

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A proper symbol: matrices `c x` with `cᴴ c = q` and `c cᴴ = q` for a proper invariant
function `q ≥ 0`, intertwining two representations along the action. -/
structure IsProperSymbol (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ)
    (c : X → Matrix κ ι ℂ) (q : X → ℝ) : Prop where
  /-- The matrices depend continuously on the point. -/
  continuous_symbol : Continuous c
  /-- The function depends continuously on the point. -/
  continuous_norm : Continuous q
  /-- The function is not negative. -/
  nonneg : ∀ x, 0 ≤ q x
  /-- The function tends to infinity. -/
  tendsto : Tendsto q (coclosedCompact X) atTop
  /-- The square on the source. -/
  conjTranspose_mul : ∀ x, (c x)ᴴ * c x = (q x : ℂ) • 1
  /-- The square on the target. -/
  mul_conjTranspose : ∀ x, c x * (c x)ᴴ = (q x : ℂ) • 1
  /-- The symbol intertwines the representations. -/
  equivariant : ∀ (g : G) (x : X), π g * c x = c (g • x) * ρ g
  /-- The function is invariant. -/
  invariant : ∀ (g : G) (x : X), q (g • x) = q x

namespace IsProperSymbol

variable {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ}
  (hc : IsProperSymbol ρ π c q)

include hc

/-- The adjoints intertwine the representations in the opposite direction. -/
theorem equivariant_conjTranspose (g : G) (x : X) : ρ g * (c x)ᴴ = (c (g • x))ᴴ * π g := by
  rcases (hc.nonneg x).eq_or_lt with h | h
  · have hz : ∀ y, q y = 0 → c y = 0 := fun y hy =>
      conjTranspose_mul_self_eq_zero.1 (by rw [hc.conjTranspose_mul y, hy]; simp)
    simp [hz x h.symm, hz (g • x) (by rw [hc.invariant, h])]
  · have hne : (q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    refine (smul_right_injective _ hne) ?_
    calc (q x : ℂ) • (ρ g * (c x)ᴴ)
        = (c (g • x))ᴴ * (c (g • x) * ρ g) * (c x)ᴴ := by
          rw [← Matrix.mul_assoc, hc.conjTranspose_mul, hc.invariant, Matrix.smul_mul,
            Matrix.one_mul, Matrix.smul_mul]
      _ = (c (g • x))ᴴ * π g * (c x * (c x)ᴴ) := by
          rw [← hc.equivariant g x]
          simp only [Matrix.mul_assoc]
      _ = (q x : ℂ) • ((c (g • x))ᴴ * π g) := by
          rw [hc.mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one]

/-- An entry of the symbol is bounded by the root of the function. -/
theorem norm_sq_apply_le (x : X) (i : κ) (j : ι) : ‖c x i j‖ ^ 2 ≤ q x := by
  have h := congrFun (congrFun (hc.conjTranspose_mul x) j) j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, Complex.star_def, Complex.conj_mul'] at h
  have h' : ∑ k, ‖c x k j‖ ^ 2 = q x := by exact_mod_cast h
  exact h' ▸ Finset.single_le_sum (f := fun k => ‖c x k j‖ ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)

omit hc in
/-- The projection to the graph at a finite point. -/
noncomputable def graphValue (c : X → Matrix κ ι ℂ) (q : X → ℝ) (x : X) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  ((1 + q x : ℝ) : ℂ)⁻¹ • fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • 1)

/-- Multiples of the symbol tend to zero at infinity. -/
theorem tendsto_div (i : κ) (j : ι) :
    Tendsto (fun x => ((1 + q x : ℝ) : ℂ)⁻¹ * c x i j) (coclosedCompact X) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun x => Real.sqrt (1 + q x)⁻¹) (fun x => ?_) ?_
  · have h₀ : 0 < 1 + q x := by linarith [hc.nonneg x]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq (1 + q x)⁻¹, mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 h₀.le) ?_
    rw [inv_mul_le_iff₀ h₀, mul_one]
    linarith [hc.norm_sq_apply_le x i j]
  · have h := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      ((tendsto_atTop_add_const_left _ 1 hc.tendsto).inv_tendsto_atTop)
    exact h

/-- The graph projection tends to the projection to the target. -/
theorem tendsto_graphValue :
    Tendsto (graphValue c q) (coclosedCompact X) (𝓝 (fromBlocks 0 0 0 1)) := by
  have hq : Tendsto (fun x => 1 + q x) (coclosedCompact X) atTop :=
    tendsto_atTop_add_const_left _ 1 hc.tendsto
  have h₀ : Tendsto (fun x => ((1 + q x : ℝ) : ℂ)⁻¹) (coclosedCompact X) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hq.inv_tendsto_atTop
    simpa [Function.comp_def] using this
  have h₁ : Tendsto (fun x => ((1 + q x : ℝ) : ℂ)⁻¹ * (q x : ℂ)) (coclosedCompact X) (𝓝 1) := by
    refine ((tendsto_const_nhds (x := (1 : ℂ))).sub h₀).congr' ?_ |>.trans (by rw [sub_zero])
    refine Eventually.of_forall fun x => ?_
    have : ((1 + q x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x])
    field_simp
    push_cast
    ring
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [graphValue, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, smul_eq_mul, Matrix.zero_apply, conjTranspose_apply]
  · simpa using h₀.mul_const ((1 : Matrix ι ι ℂ) a b)
  · have h := (Complex.continuous_conj.tendsto' 0 0 (map_zero _)).comp (hc.tendsto_div b a)
    simpa [Function.comp_def, Complex.conj_ofReal] using h
  · exact hc.tendsto_div a b
  · simpa [← mul_assoc] using h₁.mul_const ((1 : Matrix κ κ ℂ) a b)

/-- The graph projection depends continuously on the point. -/
theorem continuous_graphValue : Continuous (graphValue c q) := by
  have h : Continuous fun x => ((1 + q x : ℝ) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (continuous_const.add hc.continuous_norm)).inv₀ fun x =>
      Complex.ofReal_ne_zero.2 (by simp only [Pi.add_apply]; linarith [hc.nonneg x])
  exact h.smul (continuous_const.matrix_fromBlocks hc.continuous_symbol.matrix_conjTranspose
    hc.continuous_symbol ((Complex.continuous_ofReal.comp hc.continuous_norm).smul
      (continuous_const : Continuous fun _ : X => (1 : Matrix κ κ ℂ))))

/-- The projection to the graph of a symbol, on the one-point compactification. -/
noncomputable def graphProjection : Matrix (ι ⊕ κ) (ι ⊕ κ) C(OnePoint X, ℂ) :=
  Matrix.of fun a b =>
    OnePoint.continuousMapMk ⟨fun x => graphValue c q x a b, hc.continuous_graphValue.matrix_elem a b⟩
      (fromBlocks 0 0 0 1 a b)
      (((continuous_id.matrix_elem a b).tendsto _).comp hc.tendsto_graphValue)

/-- The graph projection at a finite point. -/
@[simp]
theorem graphProjection_coe (a b : ι ⊕ κ) (x : X) :
    hc.graphProjection a b (x : OnePoint X) = graphValue c q x a b := rfl

/-- The graph projection at infinity. -/
@[simp]
theorem graphProjection_infty (a b : ι ⊕ κ) :
    hc.graphProjection a b (∞ : OnePoint X) = fromBlocks (0 : Matrix ι ι ℂ) 0 0 1 a b := rfl

/-- The graph projection at a finite point is idempotent. -/
theorem graphValue_mul_self (x : X) : graphValue c q x * graphValue c q x = graphValue c q x := by
  have h₀ : ((1 + q x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x])
  have h : fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • 1) * fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • 1) =
      ((1 + q x : ℝ) : ℂ) • fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • (1 : Matrix κ κ ℂ)) := by
    rw [fromBlocks_multiply, fromBlocks_smul, hc.conjTranspose_mul, hc.mul_conjTranspose]
    simp [add_smul, smul_smul, add_comm]
  rw [graphValue, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ h₀, mul_one]

/-- The graph projection is idempotent. -/
theorem isIdempotentElem_graphProjection : IsIdempotentElem hc.graphProjection := by
  refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      graphProjection_infty]
    have h : fromBlocks (0 : Matrix ι ι ℂ) 0 0 (1 : Matrix κ κ ℂ) * fromBlocks 0 0 0 1 =
        fromBlocks 0 0 0 1 := by simp [fromBlocks_multiply]
    exact (congrFun (congrFun h a) b)
  | coe x =>
    simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      graphProjection_coe]
    exact congrFun (congrFun (hc.graphValue_mul_self x) a) b

/-- The graph projection at a finite point moves with the representations. -/
theorem blockRep_mul_graphValue (g : G) (x : X) :
    blockRep ρ π g * graphValue c q x = graphValue c q (g • x) * blockRep ρ π g := by
  simp [graphValue, Matrix.mul_smul, fromBlocks_multiply, hc.invariant,
    hc.equivariant, hc.equivariant_conjTranspose]

/-- The graph projection at a point, as a matrix. -/
theorem map_evalHom_coe (x : X) :
    hc.graphProjection.map (evalHom (x : OnePoint X)) = graphValue c q x := rfl

/-- The graph projection at infinity, as a matrix. -/
theorem map_evalHom_infty :
    hc.graphProjection.map (evalHom (∞ : OnePoint X)) = fromBlocks 0 0 0 1 := rfl

/-- The graph projection is self-adjoint at every point. -/
theorem conjTranspose_graphProjection (b : OnePoint X) :
    (hc.graphProjection.map (evalHom b))ᴴ = hc.graphProjection.map (evalHom b) := by
  induction b using OnePoint.rec with
  | infty => rw [map_evalHom_infty, fromBlocks_conjTranspose]; simp
  | coe x =>
    simp [map_evalHom_coe, graphValue, conjTranspose_smul, fromBlocks_conjTranspose,
      Complex.conj_ofReal]

/-- The trace of the graph projection of a symbol between spaces of one dimension. -/
theorem trace_graphProjection (h : Fintype.card ι = Fintype.card κ) (b : OnePoint X) :
    (hc.graphProjection.map (evalHom b)).trace = Fintype.card κ := by
  induction b using OnePoint.rec with
  | infty => simp [map_evalHom_infty, Matrix.trace, Fintype.sum_sum_type]
  | coe x =>
    have h₀ : ((1 + q x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x])
    have h₁ : Matrix.trace (fromBlocks 1 (c x)ᴴ (c x) ((q x : ℂ) • (1 : Matrix κ κ ℂ))) =
        (Fintype.card ι : ℂ) + (q x : ℂ) * Fintype.card κ := by
      simp [Matrix.trace, Fintype.sum_sum_type, mul_comm]
    rw [map_evalHom_coe, graphValue, Matrix.trace_smul, h₁, h, smul_eq_mul]
    push_cast at h₀ ⊢
    field_simp

/-- A vector killed by the graph projection at a finite point. -/
theorem add_eq_zero_of_graphValue {x : X} {v : ι ⊕ κ → ℂ} (h : graphValue c q x *ᵥ v = 0) :
    (fun i => v (Sum.inl i)) + (c x)ᴴ *ᵥ (fun k => v (Sum.inr k)) = 0 := by
  have h₀ : ((1 + q x : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x]))
  rw [graphValue, smul_mulVec, smul_eq_zero] at h
  funext i
  have := congrFun (h.resolve_left h₀) (Sum.inl i)
  simpa [fromBlocks_mulVec, Function.comp_def] using this

/-- A vector kept by the graph projection at a finite point. -/
theorem eq_mulVec_of_graphValue {x : X} {v : ι ⊕ κ → ℂ} (h : graphValue c q x *ᵥ v = v) :
    (fun k => v (Sum.inr k)) = c x *ᵥ (fun i => v (Sum.inl i)) := by
  have hl : (fun i => v (Sum.inl i)) = ((1 + q x : ℝ) : ℂ)⁻¹ •
      ((fun i => v (Sum.inl i)) + (c x)ᴴ *ᵥ (fun k => v (Sum.inr k))) := funext fun i => by
    conv_lhs => rw [← h]
    simp [graphValue, smul_mulVec, fromBlocks_mulVec, Function.comp_def]
  rw [hl, mulVec_smul, mulVec_add, mulVec_mulVec, hc.mul_conjTranspose, smul_mulVec, one_mulVec]
  funext k
  conv_lhs => rw [← h]
  simp [graphValue, smul_mulVec, fromBlocks_mulVec, Function.comp_def]

variable [ContinuousConstSMul G X]

/-- The graph projection is invariant. -/
theorem intertwines_graphProjection :
    Intertwines (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (blockRep ρ π) (blockRep ρ π) hc.graphProjection := fun g => by
  refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
  simp only [Matrix.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
    Matrix.map_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one]
  induction z using OnePoint.rec with
  | infty =>
    have h : blockRep ρ π g * fromBlocks (0 : Matrix ι ι ℂ) 0 0 1 =
        fromBlocks 0 0 0 1 * blockRep ρ π g := by simp [fromBlocks_multiply]
    exact congrFun (congrFun h a) b
  | coe x =>
    have h := hc.blockRep_mul_graphValue g (g⁻¹ • x)
    rw [smul_inv_smul] at h
    exact congrFun (congrFun h a) b

variable [TopologicalSpace G]

/-- The class of a symbol: the projection to its graph less the projection to the target. -/
noncomputable def symbolClass (hρ : Continuous ρ) (hπ : Continuous π) :
    equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) :=
  idemClass _ (blockRep ρ π) (continuous_blockRep hρ hπ) hc.graphProjection
      hc.isIdempotentElem_graphProjection hc.intertwines_graphProjection -
    idemClass _ π hπ 1 IsIdempotentElem.one intertwines_one

end IsProperSymbol

end KTheory
