/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PushForward.LocalTriviality
import Canon.Lemmas.KTheory.PushForward.ProjectionFamily
import Canon.Lemmas.KTheory.PushForward.TrivialBundle

/-!
# Complex line bundles are `K`-oriented

A complex line bundle over a compact space, given as an equivariant family of lines of a unitary
representation, has a Thom class in equivariant `K`-theory: the class of the graphs of its vectors,
completed by the complements of the lines.

## Main results

* `KTheory.IsLineFamily.bundle`: the line bundle of a family of lines.
* `KTheory.IsLineFamily.isThomClass`: its Thom class.
* `KTheory.IsLineFamily.oriented`: the `K`-oriented line bundle.
-/

noncomputable section

open Matrix Topology
open scoped ComplexConjugate

namespace KTheory

open CompactOperatorBundle SpinorModule

/-! ### One line -/

namespace LineFamily

variable {n : ℕ}

/-- The square length of a vector is its product with itself. -/
theorem ofReal_linesNorm (v : Fin n → ℂ) : (linesNorm v : ℂ) = star v ⬝ᵥ v := by
  simp [linesNorm, dotProduct, Complex.conj_mul']

/-- It is not negative. -/
theorem linesNorm_nonneg (v : Fin n → ℂ) : 0 ≤ linesNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The matrix `1/(1 + |v|²) (1, v*; v, -p)` plus the projection on the second summand. -/
def lineValue (p : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ :=
  fromBlocks 0 0 0 1 + ((1 + linesNorm v : ℝ) : ℂ)⁻¹ •
    fromBlocks 1 (replicateRow Unit (star v)) (replicateCol Unit v) (-p)

/-- The inclusion of the plane spanned by the first basis vector and a vector `l`. -/
def lineInclusion (l : Fin n → ℂ) : Matrix (Unit ⊕ Fin n) (Fin 2) ℂ :=
  Matrix.of fun a j => a.elim (fun _ => if j = 0 then 1 else 0) fun b => if j = 0 then 0 else l b

variable {l : Fin n → ℂ} (hl : star l ⬝ᵥ l = 1)

include hl in
/-- For a unit vector it is isometric. -/
theorem conjTranspose_mul_lineInclusion : (lineInclusion l)ᴴ * lineInclusion l = 1 := by
  have hl' : ∑ a, conj (l a) * l a = 1 := hl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineInclusion, mul_apply, Fintype.sum_sum_type, hl']

include hl in
/-- The square length of a multiple of a unit vector. -/
theorem linesNorm_smul (z : ℂ) : linesNorm (z • l) = Complex.normSq z := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_linesNorm, star_smul, smul_dotProduct, dotProduct_smul, hl, Complex.star_def]
  simp [Complex.normSq_eq_conj_mul_self]

/-- The projection on the graph of multiplication by `z`. -/
def planeGraph (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + Complex.normSq z : ℝ) : ℂ)⁻¹ • !![1, conj z; z, Complex.normSq z]

/-- It is a projection. -/
theorem planeGraph_mul_self (z : ℂ) : planeGraph z * planeGraph z = planeGraph z := by
  have hne : (1 + (Complex.normSq z : ℂ)) ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
  have hz : conj z * z = Complex.normSq z := Complex.normSq_eq_conj_mul_self.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeGraph, mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    linear_combination hz

include hl in
/-- On the line of a unit vector the values are those of the graph of a number. -/
theorem lineValue_smul (z : ℂ) : lineValue (vecMulVec l (star l)) (z • l) =
    lineInclusion l * planeGraph z * (lineInclusion l)ᴴ +
      fromBlocks 0 0 0 (1 - vecMulVec l (star l)) := by
  have hne : (1 + (Complex.normSq z : ℂ)) ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
  rw [lineValue, linesNorm_smul hl]
  ext (a | a) (b | b)
  · simp [lineInclusion, planeGraph, mul_apply]
  · simp [lineInclusion, planeGraph, mul_apply, Fin.sum_univ_two]
    ring
  · simp [lineInclusion, planeGraph, mul_apply, Fin.sum_univ_two]
    ring
  · simp [lineInclusion, planeGraph, mul_apply, Fin.sum_univ_two, vecMulVec_apply]
    field_simp
    ring

/-- The limit at infinity in the same form. -/
theorem limit_eq_lineInclusion : (fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) =
    lineInclusion l * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * (lineInclusion l)ᴴ +
      fromBlocks 0 0 0 (1 - vecMulVec l (star l)) := by
  ext (a | a) (b | b) <;>
    simp [lineInclusion, mul_apply, Fin.sum_univ_two, vecMulVec_apply]

include hl in
/-- The projection on the complement of the line vanishes on the line. -/
theorem complement_mul_lineInclusion :
    (fromBlocks 0 0 0 (1 - vecMulVec l (star l)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) *
      lineInclusion l = 0 := by
  have h : (1 - vecMulVec l (star l)) *ᵥ l = 0 := by
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, hl]
    simp
  ext (a | a) j
  · simp [lineInclusion, mul_apply]
  · have ha := congrFun h a
    fin_cases j
    · simp [lineInclusion, mul_apply]
    · simpa [lineInclusion, mul_apply, mulVec, dotProduct] using ha

include hl in
/-- It is a projection. -/
theorem complement_mul_self :
    (fromBlocks 0 0 0 (1 - vecMulVec l (star l)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) *
        fromBlocks 0 0 0 (1 - vecMulVec l (star l)) =
      fromBlocks 0 0 0 (1 - vecMulVec l (star l)) := by
  have h : vecMulVec l (star l) * vecMulVec l (star l) = vecMulVec l (star l) := by
    rw [vecMulVec_mul_vecMulVec, hl]
    simp
  rw [fromBlocks_multiply]
  simp [mul_sub, sub_mul, h]

/-- It is self-adjoint. -/
theorem conjTranspose_complement :
    (fromBlocks 0 0 0 (1 - vecMulVec l (star l)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ)ᴴ =
      fromBlocks 0 0 0 (1 - vecMulVec l (star l)) := by
  rw [fromBlocks_conjTranspose]
  simp [conjTranspose_vecMulVec]

include hl in
/-- The values are projections. -/
theorem lineValue_mul_self (z : ℂ) : lineValue (vecMulVec l (star l)) (z • l) *
    lineValue (vecMulVec l (star l)) (z • l) = lineValue (vecMulVec l (star l)) (z • l) := by
  have h₁ := conjTranspose_mul_lineInclusion hl
  have h₂ := complement_mul_lineInclusion hl
  have h₃ := congrArg conjTranspose h₂
  rw [conjTranspose_mul, conjTranspose_complement, conjTranspose_zero] at h₃
  rw [lineValue_smul hl, add_mul, mul_add, mul_add, complement_mul_self hl]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (lineInclusion l) (planeGraph z * _), h₁, h₃, Matrix.one_mul,
    ← Matrix.mul_assoc (planeGraph z) (planeGraph z), planeGraph_mul_self,
    ← Matrix.mul_assoc _ (lineInclusion l) (planeGraph z * _), h₂]
  simp

/-- The values are equivariant. -/
theorem fromBlocks_mul_lineValue {U p p' : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (hp : U * p = p' * U) (v : Fin n → ℂ) : fromBlocks 1 0 0 U * lineValue p v =
      lineValue p' (U *ᵥ v) * fromBlocks 1 0 0 U := by
  have hq : linesNorm (U *ᵥ v) = linesNorm v := by
    refine Complex.ofReal_injective ?_
    rw [ofReal_linesNorm, ofReal_linesNorm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU,
      vecMul_one]
  have hr : replicateRow Unit (star (U *ᵥ v)) * U = replicateRow Unit (star v) := by
    rw [← replicateRow_vecMul, star_mulVec, vecMul_vecMul, hU, vecMul_one]
  rw [lineValue, lineValue, hq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp only [fromBlocks_multiply]
  simp [hp, hr, replicateCol_mulVec]

/-- An entry of a vector is at most its length. -/
theorem normSq_le_linesNorm (v : Fin n → ℂ) (a : Fin n) : Complex.normSq (v a) ≤ linesNorm v := by
  rw [Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- The largest entry of a vector is at most its length. -/
theorem norm_sq_le_linesNorm (v : Fin n → ℂ) : ‖v‖ ^ 2 ≤ linesNorm v := by
  rw [← Real.le_sqrt (norm_nonneg v) (linesNorm_nonneg v)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
  rw [Real.le_sqrt (norm_nonneg _) (linesNorm_nonneg v), ← Complex.normSq_eq_norm_sq]
  exact normSq_le_linesNorm v a

include hl in
/-- For long vectors the values are close to the limit. -/
theorem norm_lineValue_sub_le (v : Fin n → ℂ) (i j : Unit ⊕ Fin n) :
    ‖lineValue (vecMulVec l (star l)) v i j - (fromBlocks 0 0 0 1 : Matrix _ _ ℂ) i j‖ ^ 2 ≤
      (1 + linesNorm v)⁻¹ := by
  have h0 := linesNorm_nonneg v
  have hl' : linesNorm l = 1 :=
    Complex.ofReal_injective ((ofReal_linesNorm l).trans (by simpa using hl))
  have hN : Complex.normSq ((fromBlocks 1 (replicateRow Unit (star v)) (replicateCol Unit v)
      (-vecMulVec l (star l)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) i j) ≤ 1 + linesNorm v := by
    rcases i with i | a <;> rcases j with j | b
    · simpa using h0
    · simpa using (normSq_le_linesNorm v b).trans (by linarith)
    · simpa using (normSq_le_linesNorm v a).trans (by linarith)
    · have ha := normSq_le_linesNorm l a
      have hb := normSq_le_linesNorm l b
      rw [hl'] at ha hb
      have := mul_le_one₀ ha (Complex.normSq_nonneg _) hb
      simp only [fromBlocks_apply₂₂, Matrix.neg_apply, Complex.normSq_neg, vecMulVec_apply,
        Pi.star_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      linarith
  rw [Complex.normSq_eq_norm_sq] at hN
  rw [lineValue, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul,
    mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 + linesNorm v)]
  calc (1 + linesNorm v)⁻¹ ^ 2 * _ ≤ (1 + linesNorm v)⁻¹ ^ 2 * (1 + linesNorm v) :=
        mul_le_mul_of_nonneg_left hN (sq_nonneg _)
    _ = (1 + linesNorm v)⁻¹ := by field_simp

section spinors

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] (χ : G →ₜ* Circle) (e : V ≃L[ℝ] ℂ)
  (he : ∀ (g : G) v, e (g • v) = χ g • e v)

/-- The spinors `ℂ ⊕ ℂ` of a complex line on which a group acts by a character. -/
def lineSpinors : SpinorModule G V fun v => Complex.normSq (e v) where
  m := 1
  finiteDimensional := e.symm.toLinearEquiv.finiteDimensional
  finrank_eq := by rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  rep :=
    { toFun := fun g => diagonal ![1, (χ g : ℂ)]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun g h => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  continuous_rep := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const, continuous_subtype_val.comp (map_continuous χ)]
  rep_mem_unitary g := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_eq_conjTranspose, Complex.mul_conj]
  even := ![true, false]
  rep_even g i j h := diagonal_apply_ne _ fun hij => h (congrArg _ hij)
  clifford := planeClifford ∘ₗ e.toLinearEquiv.toLinearMap
  continuous_clifford := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [planeClifford] <;> fun_prop
  clifford_odd v i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [planeClifford]
  clifford_conjTranspose v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeClifford]
  clifford_mul_self v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeClifford, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
        mul_comm]
  rep_clifford g v := by
    have hg : conj (e v) * ((conj (χ g : ℂ)) * (χ g : ℂ)) = conj (e v) := by
      rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeClifford, he, Circle.smul_def, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hg
  continuous_form := Complex.continuous_normSq.comp e.continuous
  tendsto_form := by
    have h : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ 2) (Filter.cocompact ℂ) Filter.atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
    simp only [Complex.normSq_eq_norm_sq]
    exact h.comp e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  form_pos v hv := Complex.normSq_pos.2 fun h => hv (e.map_eq_zero_iff.1 h)

/-- The graph projections of a complex line. -/
theorem graphProj_lineSpinors (v : V) : (lineSpinors χ e he).graphProj v = planeGraph (e v) := by
  change ((1 + Complex.normSq (e v) : ℝ) : ℂ)⁻¹ • ((diagonal fun i : Fin 2 =>
    if (![true, false] : Fin 2 → Bool) i then (1 : ℂ) else 0) +
      !![0, conj (e v); e v, 0] + (Complex.normSq (e v) : ℂ) • diagonal fun i : Fin 2 =>
    if (![true, false] : Fin 2 → Bool) i then (0 : ℂ) else 1) = _
  rw [planeGraph]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The odd projection of a complex line. -/
theorem oddProj_lineSpinors :
    (lineSpinors χ e he).oddProj = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  change (diagonal fun i : Fin 2 => if (![true, false] : Fin 2 → Bool) i then (0 : ℂ) else 1) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end spinors

end LineFamily

open LineFamily

/-! ### A family of lines -/

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] {n : ℕ}

/-- An equivariant continuous family `p` of projections on lines of a unitary representation. -/
structure IsLineFamily (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (p : X → Matrix (Fin n) (Fin n) ℂ) :
    Prop where
  /-- The representation is continuous. -/
  continuous_rep : Continuous ρ
  /-- It is unitary. -/
  rep_mem_unitary : ∀ g, ρ g ∈ unitaryGroup (Fin n) ℂ
  /-- The family is continuous. -/
  continuous_proj : Continuous p
  /-- Its values are the projections on lines. -/
  exists_unit : ∀ x, ∃ l : Fin n → ℂ, star l ⬝ᵥ l = 1 ∧ p x = vecMulVec l (star l)
  /-- It is equivariant. -/
  rep_proj : ∀ g x, ρ g * p x = p (g • x) * ρ g

namespace IsLineFamily

variable {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {p : X → Matrix (Fin n) (Fin n) ℂ}
  (h : IsLineFamily ρ p)

include h in
/-- The projections are idempotent. -/
theorem proj_mul_self (x : X) : p x * p x = p x := by
  obtain ⟨l, hl, hx⟩ := h.exists_unit x
  rw [hx, vecMulVec_mul_vecMulVec, hl]
  simp

section fibre

variable {x : X} {l : Fin n → ℂ} (hl : star l ⬝ᵥ l = 1) (hx : p x = vecMulVec l (star l))

include h in
/-- The stabiliser of a point commutes with the projection on its line. -/
theorem rep_mul_proj (k : MulAction.stabilizer G x) : ρ (k : G) * p x = p x * ρ (k : G) :=
  (h.rep_proj k x).trans (congrArg (fun y => p y * ρ (k : G)) (show (k : G) • x = x from k.2))

include h hl hx in
/-- The stabiliser of a point multiplies the vectors of its line by numbers. -/
theorem rep_mulVec_eq (k : MulAction.stabilizer G x) :
    ρ k *ᵥ l = (star l ⬝ᵥ ρ k *ᵥ l) • l := by
  have hpl : p x *ᵥ l = l := by
    rw [hx, vecMulVec_mulVec, hl]
    simp
  conv_lhs => rw [← hpl, mulVec_mulVec, h.rep_mul_proj k, ← mulVec_mulVec, hx, vecMulVec_mulVec]
  simp

include h hl hx in
/-- The numbers have modulus one. -/
theorem norm_character (k : MulAction.stabilizer G x) : ‖star l ⬝ᵥ ρ k *ᵥ l‖ = 1 := by
  have hU : (ρ (k : G))ᴴ * ρ k = 1 := mem_unitaryGroup_iff'.1 (h.rep_mem_unitary k)
  have h₁ : star (ρ k *ᵥ l) ⬝ᵥ (ρ k *ᵥ l) = 1 := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one, hl]
  rw [h.rep_mulVec_eq hl hx k, star_smul, smul_dotProduct, dotProduct_smul, hl, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.star_def, Complex.conj_mul'] at h₁
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h₁)

/-- The character of the stabiliser of a point on its line. -/
def character : MulAction.stabilizer G x →ₜ* Circle where
  toFun k := ⟨star l ⬝ᵥ ρ k *ᵥ l, mem_sphere_zero_iff_norm.2 (h.norm_character hl hx k)⟩
  map_one' := Circle.ext (by simp [hl])
  map_mul' k k' := Circle.ext (by
    change star l ⬝ᵥ ρ (k * k' : G) *ᵥ l = (star l ⬝ᵥ ρ k *ᵥ l) * (star l ⬝ᵥ ρ k' *ᵥ l)
    rw [map_mul, ← mulVec_mulVec, h.rep_mulVec_eq hl hx k', mulVec_smul, dotProduct_smul,
      dotProduct_smul, hl, smul_eq_mul, smul_eq_mul, mul_one, mul_comm])
  continuous_toFun := Continuous.subtype_mk (continuous_const.dotProduct
    ((h.continuous_rep.comp continuous_subtype_val).matrix_mulVec continuous_const)) _

include hx in
omit [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] in
/-- A vector of the line is its product with the unit vector times the unit vector. -/
theorem dotProduct_smul_eq {v : Fin n → ℂ} (hv : p x *ᵥ v = v) : (star l ⬝ᵥ v) • l = v := by
  conv_rhs => rw [← hv, hx, vecMulVec_mulVec]
  simp

include hl hx in
omit [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] in
/-- The multiples of the unit vector lie in the line. -/
theorem proj_mulVec_smul (z : ℂ) : p x *ᵥ (z • l) = z • l := by
  rw [hx, mulVec_smul, vecMulVec_mulVec, hl]
  simp

include h hl hx in
/-- The inclusion of the spinors of a line is equivariant. -/
theorem rep_mul_lineInclusion (k : MulAction.stabilizer G x) :
    blockRep (1 : G →* Matrix Unit Unit ℂ) ρ k * lineInclusion l =
      lineInclusion l * (diagonal ![1, star l ⬝ᵥ ρ k *ᵥ l] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hk := h.rep_mulVec_eq hl hx k
  rw [blockRep_apply]
  ext (a | a) j
  · fin_cases j <;> simp [lineInclusion, mul_apply]
  · fin_cases j
    · simp [lineInclusion, mul_apply]
    · have ha := congrFun hk a
      rw [Pi.smul_apply, smul_eq_mul, mul_comm] at ha
      simpa [lineInclusion, mul_apply, mulVec, dotProduct] using ha

include h hl hx in
/-- So is its adjoint. -/
theorem mul_conjTranspose_lineInclusion (k : MulAction.stabilizer G x) :
    (diagonal ![1, star l ⬝ᵥ ρ k *ᵥ l] : Matrix (Fin 2) (Fin 2) ℂ) * (lineInclusion l)ᴴ =
      (lineInclusion l)ᴴ * blockRep (1 : G →* Matrix Unit Unit ℂ) ρ k := by
  have h₁ := congrArg (fun A => (diagonal ![1, star l ⬝ᵥ ρ k *ᵥ l] : Matrix (Fin 2) (Fin 2) ℂ) *
    Aᴴ * blockRep (1 : G →* Matrix Unit Unit ℂ) ρ k) (h.rep_mul_lineInclusion hl hx k)
  have hU : (ρ (k : G))ᴴ * ρ k = 1 := mem_unitaryGroup_iff'.1 (h.rep_mem_unitary k)
  have hB : (blockRep (1 : G →* Matrix Unit Unit ℂ) ρ k)ᴴ *
      blockRep (1 : G →* Matrix Unit Unit ℂ) ρ k = 1 := by
    rw [blockRep_apply, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hU]
  have hD : (diagonal ![1, star l ⬝ᵥ ρ k *ᵥ l] : Matrix (Fin 2) (Fin 2) ℂ) *
      (diagonal ![1, star l ⬝ᵥ ρ k *ᵥ l])ᴴ = 1 := by
    have hz : (star l ⬝ᵥ ρ k *ᵥ l) * conj (star l ⬝ᵥ ρ k *ᵥ l) = 1 := by
      rw [Complex.mul_conj', h.norm_character hl hx k]
      simp
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext j
    fin_cases j
    · simp
    · exact hz
  rwa [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one,
    ← Matrix.mul_assoc, hD, Matrix.one_mul] at h₁

end fibre

/-- The family of lines as a summand of a product bundle. -/
def summand : TrivialSummand G X where
  Ambient := Fin n → ℂ
  rep :=
    { toFun := fun g => ((ρ g).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun v =>
        (congrArg (· *ᵥ v) (map_one ρ)).trans (one_mulVec v)
      map_mul' := fun g k => ContinuousLinearMap.ext fun v =>
        (congrArg (· *ᵥ v) (map_mul ρ g k)).trans (mulVec_mulVec v _ _).symm }
  continuous_rep :=
    continuous_clm_apply.2 fun v => h.continuous_rep.matrix_mulVec (continuous_const (y := v))
  proj x := ((p x).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  continuous_proj :=
    continuous_clm_apply.2 fun v => h.continuous_proj.matrix_mulVec (continuous_const (y := v))
  proj_mul_self x := ContinuousLinearMap.ext fun v =>
    (mulVec_mulVec v _ _).trans (congrArg (· *ᵥ v) (h.proj_mul_self x))
  proj_mul_rep g x := ContinuousLinearMap.ext fun v => ((mulVec_mulVec v _ _).trans
    (congrArg (· *ᵥ v) (h.rep_proj g x).symm)).trans (mulVec_mulVec v _ _).symm

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **The complex line bundle** of a family of lines. -/
abbrev bundle : EquivariantVectorBundle G X :=
  h.summand.bundle

/-- The vector of a point of the total space. -/
def vec (t : h.bundle.Total) : Fin n → ℂ :=
  t.2.1

/-- It lies in its line. -/
theorem proj_mulVec_vec (t : h.bundle.Total) : p t.1 *ᵥ h.vec t = h.vec t :=
  t.2.2

/-- The vector depends continuously on the point. -/
theorem continuous_vec : Continuous h.vec :=
  h.summand.continuous_coe.snd

/-- A vector of a line is a multiple of a unit vector. -/
theorem exists_eq_smul (t : h.bundle.Total) : ∃ (l : Fin n → ℂ) (z : ℂ), star l ⬝ᵥ l = 1 ∧
    p t.1 = vecMulVec l (star l) ∧ h.vec t = z • l := by
  obtain ⟨l, hl, hx⟩ := h.exists_unit t.1
  refine ⟨l, star l ⬝ᵥ h.vec t, hl, hx, ?_⟩
  conv_lhs => rw [← h.proj_mulVec_vec, hx, vecMulVec_mulVec]
  simp

/-- The vectors of bounded length form a compact set. -/
theorem isCompact_norm_vec_le [CompactSpace X] (r : ℝ) :
    IsCompact {t : h.bundle.Total | ‖h.vec t‖ ≤ r} := by
  have hc := h.summand.isClosedEmbedding_coe.isCompact_preimage
    (isCompact_univ.prod (isCompact_closedBall (0 : Fin n → ℂ) r))
  refine hc.of_isClosed_subset (isClosed_le h.continuous_vec.norm continuous_const) fun t ht =>
    ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 ht⟩

/-- The family of projections on the graphs of the vectors of the lines. -/
theorem isProjectionFamily [CompactSpace X] : IsProjectionFamily
    (blockRep (1 : G →* Matrix Unit Unit ℂ) ρ)
    (fun t : h.bundle.Total => lineValue (p t.1) (h.vec t)) (fromBlocks 0 0 0 1) where
  continuous_rep := continuous_blockRep continuous_const h.continuous_rep
  continuous_values := by
    have hv := h.continuous_vec
    have hp : Continuous fun t : h.bundle.Total => p t.1 :=
      h.continuous_proj.comp h.summand.continuous_coe.fst
    have hs : Continuous fun t => linesNorm (h.vec t) :=
      continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hv).norm.pow 2
    refine continuous_const.add (((Complex.continuous_ofReal.comp (continuous_const.add hs)).inv₀
      fun t => ?_).smul ?_)
    · exact Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (linesNorm_nonneg _)).ne'
    · exact continuous_const.matrix_fromBlocks hv.star.matrix_replicateRow hv.matrix_replicateCol
        hp.neg
  mul_self t := by
    obtain ⟨l, z, hl, hx, hv⟩ := h.exists_eq_smul t
    rw [hx, hv, lineValue_mul_self hl]
  limit_mul_self := by simp [fromBlocks_multiply]
  rep_values g t := fromBlocks_mul_lineValue
    (mem_unitaryGroup_iff'.1 (h.rep_mem_unitary g)) (h.rep_proj g t.1) (h.vec t)
  rep_limit g := by simp [blockRep_apply, fromBlocks_multiply]
  small i j ε hε := by
    refine ⟨_, h.isCompact_norm_vec_le ε⁻¹, fun t ht => ?_⟩
    obtain ⟨l, hl, hx⟩ := h.exists_unit t.1
    have hq := norm_sq_le_linesNorm (h.vec t)
    have hs : (ε⁻¹) ^ 2 < 1 + linesNorm (h.vec t) := by
      have := pow_lt_pow_left₀ (not_le.1 ht) (inv_nonneg.2 hε.le) two_ne_zero
      linarith
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ (inv_lt_of_inv_lt₀ (by positivity)
      (by rwa [← inv_pow])))
    simp only [hx]
    exact norm_lineValue_sub_le hl _ _ _

section spinors

variable {x : X} {l : Fin n → ℂ} (hl : star l ⬝ᵥ l = 1) (hx : p x = vecMulVec l (star l))

/-- The coordinate of a vector of the line. -/
def coordinate : h.bundle.Fibre x ≃L[ℝ] ℂ where
  toFun v := star l ⬝ᵥ (v.1 : Fin n → ℂ)
  invFun z := ⟨(z • l : Fin n → ℂ), proj_mulVec_smul hl hx z⟩
  left_inv v := Subtype.ext (dotProduct_smul_eq hx (v := v.1) v.2)
  right_inv z := by
    change star l ⬝ᵥ (z • l) = z
    rw [dotProduct_smul, hl, smul_eq_mul, mul_one]
  map_add' v w := dotProduct_add _ _ _
  map_smul' c v := dotProduct_smul _ _ _
  continuous_toFun := continuous_const.dotProduct (h.summand.isInducing_coe_fibre x).continuous
  continuous_invFun := (h.summand.isInducing_coe_fibre x).continuous_iff.2
    (show Continuous fun z : ℂ => z • l from continuous_id.smul continuous_const)

/-- The stabiliser acts on the coordinate by its character. -/
theorem coordinate_smul (k : MulAction.stabilizer G x) (v : h.bundle.Fibre x) :
    h.coordinate hl hx (k • v) = h.character hl hx k • h.coordinate hl hx v := by
  refine (congrArg (star l ⬝ᵥ ·) (h.summand.coe_smul k v)).trans ?_
  obtain ⟨z, rfl⟩ := (h.coordinate hl hx).symm.surjective v
  change star l ⬝ᵥ ρ k *ᵥ (z • l) = (star l ⬝ᵥ ρ k *ᵥ l) * (star l ⬝ᵥ (z • l))
  rw [mulVec_smul, dotProduct_smul, dotProduct_smul, hl, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm]

/-- The spinors of the line: numbers and vectors. -/
def spinors := lineSpinors (h.character hl hx) (h.coordinate hl hx) (h.coordinate_smul hl hx)

end spinors

/-- **A complex line bundle has a Thom class**: the class of the graphs of its vectors. -/
theorem isThomClass [CompactSpace G] [T2Space X] [CompactSpace X] : h.bundle.IsThomClass
      ⟨h.isProjectionFamily.compactClass, h.isProjectionFamily.augmentation_compactClass⟩ := by
  intro x
  obtain ⟨l, hl, hx⟩ := h.exists_unit x
  refine ⟨_, h.spinors hl hx, Subtype.ext ?_⟩
  have hφ : ∀ (k : MulAction.stabilizer G x) v, h.bundle.fibreMap x (k • v) =
      k • h.bundle.fibreMap x v := fun k v => congrArg (Along.mk _) (h.bundle.mk_smul k v)
  have hc := congrArg conjTranspose (complement_mul_lineInclusion hl)
  rw [conjTranspose_mul, conjTranspose_complement, conjTranspose_zero] at hc
  refine ((h.isProjectionFamily.k0Map_compactClass _ _ hφ).trans
    ((h.spinors hl hx).isProjectionFamily.compactClass_summand (i := lineInclusion l)
      (q := (lineInclusion l)ᴴ) (R := fromBlocks 0 0 0 (1 - vecMulVec l (star l)))
      (conjTranspose_mul_lineInclusion hl) (fun k => ?_) (fun k => ?_) (complement_mul_self hl)
      (complement_mul_lineInclusion hl) hc (fun k => ?_) (fun v => ?_) ?_ _)).trans
    (h.spinors hl hx).compactClass_isProjectionFamily
  · exact h.rep_mul_lineInclusion hl hx k
  · exact h.mul_conjTranspose_lineInclusion hl hx k
  · change fromBlocks 1 0 0 (ρ (k : G)) * _ = _ * fromBlocks 1 0 0 (ρ (k : G))
    have hk := h.rep_mul_proj k
    rw [hx] at hk
    simp [fromBlocks_multiply, mul_sub, sub_mul, hk]
  · have hv := dotProduct_smul_eq hx (v := (v.1 : Fin n → ℂ)) v.2
    refine Eq.trans (?_ : lineValue (p x) (v.1 : Fin n → ℂ) = _) (congrArg
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => lineInclusion l * A * (lineInclusion l)ᴴ +
        fromBlocks 0 0 0 (1 - vecMulVec l (star l)))
      (graphProj_lineSpinors (h.character hl hx) (h.coordinate hl hx) (h.coordinate_smul hl hx)
        v).symm)
    rw [hx]
    conv_lhs => rw [← hv]
    exact lineValue_smul hl _
  · exact limit_eq_lineInclusion.trans (congrArg
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => lineInclusion l * A * (lineInclusion l)ᴴ +
        fromBlocks 0 0 0 (1 - vecMulVec l (star l))) (oddProj_lineSpinors (h.character hl hx)
          (h.coordinate hl hx) (h.coordinate_smul hl hx)).symm)

/-- **A complex line bundle is `K`-oriented.** -/
def oriented [CompactSpace G] [T2Space X] [CompactSpace X] : KOrientedBundle G X where
  toEquivariantVectorBundle := h.bundle
  thomClass := ⟨h.isProjectionFamily.compactClass, h.isProjectionFamily.augmentation_compactClass⟩
  isThomClass := h.isThomClass

end IsLineFamily

end KTheory
