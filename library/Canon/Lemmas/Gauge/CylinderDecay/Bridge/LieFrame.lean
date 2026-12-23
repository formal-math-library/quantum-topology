/-
The Lie algebras of `SU(2)` and `SO(3)` as Euclidean three-space, and their adjoint actions.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Frames
import Canon.Lemmas.Gauge.Uhlenbeck.Groups
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Frames of three-dimensional Lie algebras

The Lie algebras of `SU(2)` and of `SO(3)` are copies of Euclidean three-space with the cross
product as bracket, and conjugation by an element of the group is a rotation.

## Main definitions and results

* `Gauge.CylinderDecay.LieFrame`: a linear identification of the fibre with the Lie algebra.
* `Gauge.CylinderDecay.LieFrame.adjoint`: conjugation, as an endomorphism of the fibre.
* `Gauge.CylinderDecay.suTwoLieFrame`, `Gauge.CylinderDecay.soThreeLieFrame`: the two examples.
-/

open scoped RealInnerProductSpace Topology
open Set Matrix

noncomputable section

namespace Gauge.CylinderDecay

/-- A linear map of the fibre that preserves the bracket and is injective preserves the inner
product. -/
theorem isRot_of_map_br {L : Fib →L[ℝ] Fib} (h : ∀ v w, L (br v w) = br (L v) (L w))
    (hinj : Function.Injective L) : IsRot L := by
  have hdbl : ∀ v w : Fib, br v (br v w) = ⟪v, w⟫ • v - ⟪v, v⟫ • w := fun v w => by
    ext i
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;>
      simp [br_apply_apply, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  have hdiag : ∀ v, ⟪L v, L v⟫ = ⟪v, v⟫ := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨e, he⟩ : ∃ e, br v e ≠ 0 := by
      by_contra! he
      exact hv (eq_zero_of_br_eq_zero he)
    have horth : ⟪v, br v e⟫ = 0 := by
      rw [real_inner_comm]
      have := inner_br_cycle v e v
      rw [inner_br_cycle e v v, br_self, inner_zero_left] at this
      exact this
    have h1 := h v (br v (br v e))
    rw [h v (br v e)] at h1
    have h2 : (⟪L v, L v⟫ - ⟪v, v⟫) • L (br v e) = ⟪L v, L (br v e)⟫ • L v := by
      have h3 := hdbl (L v) (L (br v e))
      rw [← h, ← h, hdbl v (br v e), horth] at h3
      simp only [zero_smul, zero_sub, map_neg, map_smul] at h3
      rw [sub_smul]
      linear_combination (norm := module) h3
    rw [← ContinuousLinearMap.map_smul L, ← ContinuousLinearMap.map_smul L] at h2
    have h4 : ⟪br v e, (⟪L v, L v⟫ - ⟪v, v⟫) • br v e⟫ =
        ⟪br v e, ⟪L v, L (br v e)⟫ • v⟫ := congrArg (inner ℝ (br v e)) (hinj h2)
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm v (br v e), horth,
      mul_zero] at h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right
      (inner_self_ne_zero.2 he : ⟪br v e, br v e⟫ ≠ 0))
  refine ⟨fun v w => ?_, h⟩
  have h1 := hdiag (v + w)
  simp only [map_add, inner_add_left, inner_add_right, hdiag] at h1
  linarith [real_inner_comm w v, real_inner_comm (L w) (L v)]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A linear identification of the fibre with the Lie algebra of a group `G` of matrices that
carries the bracket to the commutator, for a group that contains the logarithmic derivatives of
its curves in its Lie algebra. -/
structure LieFrame (G : Submonoid 𝔸) where
  /-- The element of the Lie algebra of a vector. -/
  toAlg : Fib →L[ℝ] 𝔸
  /-- The vector of an element of the Lie algebra. -/
  coord : 𝔸 →L[ℝ] Fib
  /-- The vector of the element of a vector is the vector. -/
  coord_toAlg : ∀ v, coord (toAlg v) = v
  /-- The elements of vectors fill the Lie algebra. -/
  range_eq : Set.range toAlg = lieAlgebra G
  /-- The bracket goes to the commutator. -/
  toAlg_br : ∀ v w, toAlg (br v w) = toAlg v * toAlg w - toAlg w * toAlg v
  /-- The logarithmic derivative of a curve in the group lies in the Lie algebra. -/
  logDeriv_mem : ∀ (u : ℝ → 𝔸) (t : ℝ) (v w : 𝔸), (∀ s, u s ∈ G) → HasDerivAt u v t →
    w ∈ G → w * u t = 1 → w * v ∈ lieAlgebra G

namespace LieFrame

variable {G : Submonoid 𝔸} (L : LieFrame G)

/-- An element of the Lie algebra is the element of its vector. -/
theorem toAlg_coord {X : 𝔸} (hX : X ∈ lieAlgebra G) : L.toAlg (L.coord X) = X := by
  rw [← L.range_eq] at hX
  obtain ⟨v, rfl⟩ := hX
  rw [L.coord_toAlg]

/-- The element of a vector lies in the Lie algebra. -/
theorem toAlg_mem (v : Fib) : L.toAlg v ∈ lieAlgebra G :=
  L.range_eq ▸ mem_range_self v

include L in
/-- The Lie algebra is closed under sums and multiples: it is a linear space. -/
theorem mem_lieAlgebra_of_mem_span {X : 𝔸} (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    X ∈ lieAlgebra G := by
  rw [← L.range_eq] at hX ⊢
  have h : Set.range L.toAlg = (LinearMap.range L.toAlg.toLinearMap : Set 𝔸) := rfl
  rw [h, Submodule.span_eq] at hX
  exact hX

/-- The map to the Lie algebra is injective. -/
theorem toAlg_injective : Function.Injective L.toAlg :=
  Function.LeftInverse.injective L.coord_toAlg

/-- The action of `g` on the fibre by conjugation, `h` being its inverse. -/
def adjoint (g h : 𝔸) : Fib →L[ℝ] Fib :=
  L.coord ∘L ContinuousLinearMap.mulLeftRight ℝ 𝔸 g h ∘L L.toAlg

/-- The value of the conjugation. -/
theorem adjoint_apply (g h : 𝔸) (v : Fib) : L.adjoint g h v = L.coord (g * L.toAlg v * h) :=
  rfl

/-- Conjugation by elements of the group preserves the Lie algebra. -/
theorem conj_mem [CompleteSpace 𝔸] {g h X : 𝔸} (hg : g ∈ G) (hh : h ∈ G) (hgh : g * h = 1)
    (hhg : h * g = 1) (hX : X ∈ lieAlgebra G) : g * X * h ∈ lieAlgebra G := fun t => by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [← smul_mul_assoc, ← mul_smul_comm]
  have h1 := NormedSpace.exp_units_conj (⟨g, h, hgh, hhg⟩ : 𝔸ˣ) (t • X)
  simp only [Units.inv_mk] at h1
  rw [h1]
  exact mul_mem (mul_mem hg (hX t)) hh

/-- The element of a conjugated vector is the conjugate element. -/
theorem toAlg_adjoint [CompleteSpace 𝔸] {g h : 𝔸} (hg : g ∈ G) (hh : h ∈ G) (hgh : g * h = 1)
    (hhg : h * g = 1) (v : Fib) : L.toAlg (L.adjoint g h v) = g * L.toAlg v * h :=
  L.toAlg_coord (conj_mem hg hh hgh hhg (L.toAlg_mem v))

/-- Conjugation by one is the identity. -/
theorem adjoint_one : L.adjoint 1 1 = ContinuousLinearMap.id ℝ Fib := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [adjoint_apply, L.coord_toAlg]

/-- Conjugation by a product is the composite of the conjugations. -/
theorem adjoint_mul [CompleteSpace 𝔸] (g h : 𝔸) {g' h' : 𝔸} (hg : g' ∈ G) (hh : h' ∈ G)
    (hgh : g' * h' = 1) (hhg : h' * g' = 1) :
    L.adjoint (g * g') (h' * h) = L.adjoint g h ∘L L.adjoint g' h' := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [adjoint_apply, adjoint_apply L g h, toAlg_adjoint L hg hh hgh hhg]
  simp only [mul_assoc]

/-- Conjugation by an element of the group is a rotation. -/
theorem isRot_adjoint [CompleteSpace 𝔸] {g h : 𝔸} (hg : g ∈ G) (hh : h ∈ G) (hgh : g * h = 1)
    (hhg : h * g = 1) : IsRot (L.adjoint g h) := by
  have hc := toAlg_adjoint L hg hh hgh hhg
  refine isRot_of_map_br (fun v w => L.toAlg_injective ?_) fun v w hvw => ?_
  · rw [hc, L.toAlg_br, L.toAlg_br, hc, hc]
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [← mul_assoc h g, hhg, one_mul, ← mul_assoc h g, hhg, one_mul]
  · refine L.toAlg_injective ?_
    have h1 := congrArg (fun u => h * L.toAlg u * g) hvw
    simpa [hc, mul_assoc, hhg, ← mul_assoc h g] using h1

end LieFrame

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

/-- The trace-free skew-Hermitian matrix `-(i/2) (v₀ σ₁ + v₁ σ₂ + v₂ σ₃)` of a vector, by the
Pauli matrices. -/
def suTwoMatrix : Fib →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !![⟨0, -v 2 / 2⟩, ⟨-v 1 / 2, -v 0 / 2⟩; ⟨v 1 / 2, -v 0 / 2⟩, ⟨0, v 2 / 2⟩]
      map_add' := fun v w => by
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun c v => by
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring }

/-- The vector of a trace-free skew-Hermitian matrix. -/
def suTwoCoord : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fib :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 ![-2 * (X 0 1).im, 2 * (X 1 0).re, -2 * (X 0 0).im]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c X => by ext i; fin_cases i <;> simp <;> ring }

/-- **The frame of the Lie algebra of `SU(2)`.** -/
def suTwoLieFrame : LieFrame (specialUnitaryGroup (Fin 2) ℂ) where
  toAlg := suTwoMatrix
  coord := suTwoCoord
  coord_toAlg v := by
    ext i
    fin_cases i <;> simp [suTwoMatrix, suTwoCoord] <;> ring
  range_eq := by
    ext X
    rw [mem_lieAlgebra_specialUnitaryGroup_iff]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [suTwoMatrix, Matrix.conjTranspose_apply] <;> ring
      · apply Complex.ext <;> simp [suTwoMatrix, Matrix.trace_fin_two]
        ring
    · rintro ⟨hX, htr⟩
      refine ⟨suTwoCoord X, ?_⟩
      have h00 := congrFun (congrFun hX 0) 0
      have h10 := congrFun (congrFun hX 1) 0
      rw [Matrix.trace_fin_two] at htr
      simp [Matrix.conjTranspose_apply, Complex.ext_iff] at h00 h10 htr
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [suTwoMatrix, suTwoCoord] <;> linarith [h00, h10.1, h10.2, htr.1, htr.2]
  toAlg_br v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [suTwoMatrix, br_apply_apply] <;> ring
  logDeriv_mem u t v w hu hv hw hwu := by
    have h1 := Uhlenbeck.logDeriv_mem_specialUnitaryGroup hu hv
    have h2 : star (u t) = w :=
      (left_inv_eq_right_inv hwu (Unitary.mul_star_self_of_mem (hu t).1)).symm
    rw [h2, Uhlenbeck.mem_span_lieAlgebra_specialUnitaryGroup_iff, star_eq_conjTranspose] at h1
    exact (mem_lieAlgebra_specialUnitaryGroup_iff _).2 h1

end SpecialUnitary

section SpecialOrthogonal

open scoped Matrix.Norms.L2Operator

/-- The infinitesimal rotation about an axis. -/
def soThreeMatrix : Fib →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]
      map_add' := fun v w => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }

/-- The axis of an infinitesimal rotation. -/
def soThreeCoord : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Fib :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 ![X 2 1, X 0 2, X 1 0]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp
      map_smul' := fun c X => by ext i; fin_cases i <;> simp }

/-- The transpose times the derivative of a curve of orthogonal matrices is skew. -/
theorem transpose_mul_deriv_skew {u : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    {v : Matrix (Fin 3) (Fin 3) ℝ} (hu : ∀ s, u s ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hv : HasDerivAt u v t) : ((u t)ᵀ * v)ᵀ = -((u t)ᵀ * v) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap
  have h := (T.hasFDerivAt.comp_hasDerivAt t hv).mul hv
  have hconst : ((T ∘ u) * u) = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun s => (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      (mem_specialOrthogonalGroup_iff.1 (hu s)).1
  rw [hconst] at h
  have h0 : vᵀ * u t + (u t)ᵀ * v = 0 := h.unique (hasDerivAt_const t 1)
  rw [transpose_mul, transpose_transpose]
  exact eq_neg_of_add_eq_zero_left h0

/-- The Lie algebra of the rotation group consists of the skew matrices. -/
theorem mem_lieAlgebra_specialOrthogonalGroup_three_iff (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X ∈ lieAlgebra (specialOrthogonalGroup (Fin 3) ℝ) ↔ Xᵀ = -X := by
  constructor
  · intro hX
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simpa using transpose_mul_deriv_skew hX hd
  · intro hX t
    have horth : ∀ s : ℝ, NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᵀ = 1 := fun s => by
      rw [← Matrix.exp_transpose, transpose_smul, hX, smul_neg,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • X)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    refine mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (horth t), ?_⟩
    have h1 : (NormedSpace.exp (t • X)).det ^ 2 = 1 := by
      have := congrArg Matrix.det (horth t)
      rwa [det_mul, det_transpose, det_one, ← sq] at this
    have h2 : NormedSpace.exp (t • X) =
        NormedSpace.exp ((t / 2) • X) * NormedSpace.exp ((t / 2) • X) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
    have h3 : 0 ≤ (NormedSpace.exp (t • X)).det := by
      rw [h2, det_mul]
      exact mul_self_nonneg _
    nlinarith

/-- **The frame of the Lie algebra of `SO(3)`.** -/
def soThreeLieFrame : LieFrame (specialOrthogonalGroup (Fin 3) ℝ) where
  toAlg := soThreeMatrix
  coord := soThreeCoord
  coord_toAlg v := by
    ext i
    fin_cases i <;> simp [soThreeMatrix, soThreeCoord]
  range_eq := by
    ext X
    rw [mem_lieAlgebra_specialOrthogonalGroup_three_iff]
    constructor
    · rintro ⟨v, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [soThreeMatrix]
    · intro hX
      refine ⟨soThreeCoord X, ?_⟩
      have h : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
      ext i j
      fin_cases i <;> fin_cases j <;> simp [soThreeMatrix, soThreeCoord] <;>
        linarith [h 0 0, h 1 1, h 2 2, h 0 1, h 0 2, h 1 2]
  toAlg_br v w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [soThreeMatrix, br_apply_apply] <;> ring
  logDeriv_mem u t v w hu hv _ hwu := by
    have h2 : w = (u t)ᵀ := left_inv_eq_right_inv hwu
      ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 (hu t)).1)
    rw [h2]
    exact (mem_lieAlgebra_specialOrthogonalGroup_three_iff _).2 (transpose_mul_deriv_skew hu hv)

end SpecialOrthogonal

end Gauge.CylinderDecay

end
