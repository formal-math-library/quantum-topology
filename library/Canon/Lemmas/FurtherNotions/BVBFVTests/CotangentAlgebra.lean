import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-!
# The sum of a Lie algebra and its dual

The sum of a Lie algebra `𝔤` and its dual, on which `𝔤` acts and which is abelian, has an invariant
pairing for which both summands are isotropic. The cubic form of the sum, at anticommuting elements
of a ring, is the cubic form `½ ⟨B, [A, A]⟩` of `𝔤`.
-/

noncomputable section

namespace FurtherNotions.BVBFVTests

variable (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The sum of a Lie algebra and its dual. -/
@[ext]
structure Cotangent where
  /-- The component in the Lie algebra. -/
  base : 𝔤
  /-- The component in the dual. -/
  form : Module.Dual ℝ 𝔤

namespace Cotangent

variable {𝔤}

/-- The components of an element. -/
def toProd : Cotangent 𝔤 ≃ 𝔤 × Module.Dual ℝ 𝔤 where
  toFun p := (p.base, p.form)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Cotangent 𝔤) := toProd.addCommGroup

instance : Module ℝ (Cotangent 𝔤) := toProd.module ℝ

instance : Bracket (Cotangent 𝔤) (Cotangent 𝔤) where
  bracket p q := ⟨⁅p.base, q.base⁆, ⁅p.base, q.form⁆ - ⁅q.base, p.form⁆⟩

@[simp] theorem add_base (p q : Cotangent 𝔤) : (p + q).base = p.base + q.base := rfl

@[simp] theorem add_form (p q : Cotangent 𝔤) : (p + q).form = p.form + q.form := rfl

@[simp] theorem zero_base : (0 : Cotangent 𝔤).base = 0 := rfl

@[simp] theorem zero_form : (0 : Cotangent 𝔤).form = 0 := rfl

@[simp] theorem smul_base (c : ℝ) (p : Cotangent 𝔤) : (c • p).base = c • p.base := rfl

@[simp] theorem smul_form (c : ℝ) (p : Cotangent 𝔤) : (c • p).form = c • p.form := rfl

@[simp] theorem lie_base (p q : Cotangent 𝔤) : ⁅p, q⁆.base = ⁅p.base, q.base⁆ := rfl

@[simp] theorem lie_form (p q : Cotangent 𝔤) :
    ⁅p, q⁆.form = ⁅p.base, q.form⁆ - ⁅q.base, p.form⁆ := rfl

instance : LieRing (Cotangent 𝔤) where
  add_lie p q r := by ext1 <;> simp; abel
  lie_add p q r := by ext1 <;> simp; abel
  lie_self p := by ext1 <;> simp
  leibniz_lie p q r := by
    ext1
    · simp
    · simp only [add_form, lie_form, lie_base, lie_sub, lie_lie]
      abel

instance : LieAlgebra ℝ (Cotangent 𝔤) where
  lie_smul c p q := by
    ext1
    · simp
    · rw [lie_form, smul_form, smul_form, lie_form, smul_base, smul_lie, smul_sub]
      exact congrArg (· - _) (lie_smul c p.base q.form)

variable (𝔤)

/-- The pairing of the summands. -/
def pairing : LinearMap.BilinForm ℝ (Cotangent 𝔤) :=
  LinearMap.mk₂ ℝ (fun p q => q.form p.base + p.form q.base)
    (fun p q r => by simp; ring) (fun c p q => by simp; ring) (fun p q r => by simp; ring)
    (fun c p q => by simp; ring)

variable {𝔤}

theorem pairing_apply (p q : Cotangent 𝔤) : pairing 𝔤 p q = q.form p.base + p.form q.base := rfl

theorem pairing_comm (p q : Cotangent 𝔤) : pairing 𝔤 p q = pairing 𝔤 q p :=
  add_comm _ _

/-- The pairing is invariant. -/
theorem pairing_lie (p q r : Cotangent 𝔤) : pairing 𝔤 ⁅p, q⁆ r = pairing 𝔤 p ⁅q, r⁆ := by
  simp only [pairing_apply, lie_base, lie_form, LinearMap.sub_apply, Module.Dual.lie_apply]
  rw [← lie_skew r.base p.base, ← lie_skew q.base p.base, map_neg, map_neg]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤)

/-- The components of an element, as a linear map. -/
def linearEquiv : Cotangent 𝔤 ≃ₗ[ℝ] 𝔤 × Module.Dual ℝ 𝔤 :=
  { toProd with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- A basis of the Lie algebra with the dual basis. -/
def basis : Module.Basis (ι ⊕ ι) ℝ (Cotangent 𝔤) :=
  (b.prod b.dualBasis).map linearEquiv.symm

theorem basis_inl (i : ι) : basis b (.inl i) = ⟨b i, 0⟩ := by
  ext1 <;> simp [basis, linearEquiv, toProd]

theorem basis_inr (i : ι) : basis b (.inr i) = ⟨0, b.coord i⟩ := by
  ext1 <;> simp [basis, linearEquiv, toProd]

theorem pairing_inl_inl (i j : ι) : pairing 𝔤 (basis b (.inl i)) (basis b (.inl j)) = 0 := by
  simp [basis_inl, pairing_apply]

theorem pairing_inr_inr (i j : ι) : pairing 𝔤 (basis b (.inr i)) (basis b (.inr j)) = 0 := by
  simp [basis_inr, pairing_apply]

theorem pairing_inl_inr (i j : ι) :
    pairing 𝔤 (basis b (.inl i)) (basis b (.inr j)) = if i = j then 1 else 0 := by
  simp [basis_inl, basis_inr, pairing_apply, Finsupp.single_apply]

/-- The bracket of three vectors of the basis. -/
theorem pairing_lie_basis (p q r : ι ⊕ ι) :
    pairing 𝔤 (basis b p) ⁅basis b q, basis b r⁆ =
      match p, q, r with
      | .inr a, .inl j, .inl k => b.repr ⁅b j, b k⁆ a
      | .inl j, .inr a, .inl k => -b.repr ⁅b j, b k⁆ a
      | .inl j, .inl k, .inr a => b.repr ⁅b j, b k⁆ a
      | _, _, _ => 0 := by
  have h : ∀ a j k, b.repr ⁅b j, b k⁆ a = -b.repr ⁅b k, b j⁆ a := fun a j k => by
    rw [← lie_skew, map_neg, Finsupp.neg_apply]
  rcases p with p | p <;> rcases q with q | q <;> rcases r with r | r <;>
    simp [basis_inl, basis_inr, pairing_apply, ← h]

/-- The cubic form of the sum of a Lie algebra and its dual, at anticommuting elements. -/
theorem sum_pairing_lie_basis {A : Type*} [Ring A] [Algebra ℝ A] (θ : ι ⊕ ι → A)
    (hθ : ∀ p q, θ p * θ q = -(θ q * θ p)) :
    ∑ p, ∑ q, ∑ r, (6⁻¹ * pairing 𝔤 (basis b p) ⁅basis b q, basis b r⁆) • (θ p * (θ q * θ r)) =
      ∑ a, ∑ j, ∑ k, (2⁻¹ * b.repr ⁅b j, b k⁆ a) •
        (θ (.inr a) * (θ (.inl j) * θ (.inl k))) := by
  simp only [pairing_lie_basis, Fintype.sum_sum_type, mul_zero, zero_smul, Finset.sum_const_zero,
    add_zero, zero_add, Finset.sum_add_distrib]
  have h1 : ∀ a j k, θ (.inl j) * (θ (.inr a) * θ (.inl k)) =
      -(θ (.inr a) * (θ (.inl j) * θ (.inl k))) := fun a j k => by
    rw [← mul_assoc, hθ, neg_mul, mul_assoc]
  have h2 : ∀ a j k, θ (.inl j) * (θ (.inl k) * θ (.inr a)) =
      θ (.inr a) * (θ (.inl j) * θ (.inl k)) := fun a j k => by
    rw [hθ (.inl k), mul_neg, h1, neg_neg]
  simp only [h1, h2]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j a => ∑ k, (6⁻¹ * -(b.repr ⁅b j, b k⁆) a) •
      -(θ (.inr a) * (θ (.inl j) * θ (.inl k))))]
  have h3 : ∑ j, ∑ k, ∑ a, (6⁻¹ * (b.repr ⁅b j, b k⁆) a) •
      (θ (.inr a) * (θ (.inl j) * θ (.inl k))) = ∑ a, ∑ j, ∑ k, (6⁻¹ * (b.repr ⁅b j, b k⁆) a) •
        (θ (.inr a) * (θ (.inl j) * θ (.inl k))) :=
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_neg, neg_smul_neg, ← add_smul, ← add_smul]
  congr 1
  ring

end Cotangent

open ExteriorAlgebra in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The cubic form `½ ⟨B, [A, A]⟩` of a Lie algebra may change when `A` and `B` are exchanged: for
two by two matrices, it is not zero at `A = E₀₀ θ₁ + E₀₁ θ₂` and `B = E₀₁ θ₀`. -/
theorem exists_sum_ne_sum_swap :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (𝔤 : Type) (_ : LieRing 𝔤)
      (_ : LieAlgebra ℝ 𝔤) (b : Module.Basis ι ℝ 𝔤) (A : Type) (_ : Ring A) (_ : Algebra ℝ A)
      (θ : ι ⊕ ι → A), (∀ p q, θ p * θ q = -(θ q * θ p)) ∧
        ∑ a, ∑ j, ∑ k, (2⁻¹ * b.repr ⁅b j, b k⁆ a) • (θ (.inr a) * (θ (.inl j) * θ (.inl k))) ≠
          ∑ a, ∑ j, ∑ k, (2⁻¹ * b.repr ⁅b j, b k⁆ a) •
            (θ (.inl a) * (θ (.inr j) * θ (.inr k))) := by
  let w : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → Fin 3 → ℝ :=
    Sum.elim
      (fun p => if p = (0, 0) then Pi.single 1 1 else if p = (0, 1) then Pi.single 2 1 else 0)
      (fun p => if p = (0, 1) then Pi.single 0 1 else 0)
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, Matrix (Fin 2) (Fin 2) ℝ, inferInstance,
    inferInstance, Matrix.stdBasis ℝ (Fin 2) (Fin 2), ExteriorAlgebra ℝ (Fin 3 → ℝ),
    inferInstance, inferInstance, fun p => ι ℝ (w p),
    fun p q => eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _), ?_⟩
  have h : ⁅Matrix.stdBasis ℝ (Fin 2) (Fin 2) (0, 0), Matrix.stdBasis ℝ (Fin 2) (Fin 2) (0, 1)⁆ =
      Matrix.stdBasis ℝ (Fin 2) (Fin 2) (0, 1) := by
    simp [Matrix.stdBasis_eq_single, LieRing.of_associative_ring_bracket]
  have h' := (lie_skew _ _).symm.trans (congrArg (-·) h)
  have hs : ι ℝ (Pi.single 2 1 : Fin 3 → ℝ) * ι ℝ (Pi.single 1 1) =
      -(ι ℝ (Pi.single 1 1) * ι ℝ (Pi.single 2 1)) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have hd := liftAlternating_apply_ιMulti (R := ℝ) (N := ℝ)
    (Function.update 0 3 (Matrix.detRowAlternating (n := Fin 3))) fun i => Pi.single i 1
  intro h0
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, w] at h0
  simp [h, h', hs, ← add_smul] at h0
  rw [ιMulti_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hd
  have h1 : Matrix.detRowAlternating (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) = 1 :=
    (congrArg Matrix.det (Matrix.ext fun i j => by
      rw [Matrix.one_apply, Pi.single_apply]; simp [eq_comm])).trans Matrix.det_one
  simp [h0, h1] at hd

end FurtherNotions.BVBFVTests

end
