/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Translation invariant spaces of functions on a compact group

A finite-dimensional space of continuous functions on a compact group that the translations
`φ ↦ φ(· g)` preserve has a basis that is orthonormal for the invariant probability measure, and
the translations act on it by unitary matrices.

## Main definitions

* `FurtherNotions.CrossedProduct.InvariantSpace`: these spaces of functions.
* `FurtherNotions.CrossedProduct.InvariantSpace.basis`: an orthonormal basis.
* `FurtherNotions.CrossedProduct.InvariantSpace.rep`: the matrices of the translations.
-/

open MeasureTheory KTheory KTheory.AlgAction
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.CrossedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The translate `t ↦ φ(t g)` of a continuous function on the group. -/
def translate (g : G) (φ : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun t => φ (t * g), φ.continuous.comp (continuous_mul_const g)⟩

/-- The values of a translate. -/
@[simp]
theorem translate_apply (g t : G) (φ : C(G, ℂ)) : translate g φ t = φ (t * g) := rfl

variable (G) in
/-- The finite-dimensional spaces of continuous functions on the group that the translations
`φ ↦ φ(· g)` preserve. -/
abbrev InvariantSpace : Type _ :=
  {V : Submodule ℂ C(G, ℂ) // FiniteDimensional ℂ V ∧ ∀ g, ∀ φ ∈ V, translate g φ ∈ V}

namespace InvariantSpace

instance (V : InvariantSpace G) : FiniteDimensional ℂ V.1 := V.2.1

/-- Two invariant spaces lie in one. -/
theorem directed (V V' : InvariantSpace G) : ∃ U : InvariantSpace G, V ≤ U ∧ V' ≤ U := by
  refine ⟨⟨V.1 ⊔ V'.1, inferInstance, fun g φ hφ => ?_⟩, le_sup_left (a := V.1),
    le_sup_right (b := V'.1)⟩
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hφ
  exact Submodule.add_mem_sup (V.2.2 g v hv) (V'.2.2 g v' hv')

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (V : InvariantSpace G)

/-- An invariant space has an orthonormal basis for the invariant probability measure. -/
theorem exists_basis : ∃ (n : ℕ) (e : Fin n → C(G, ℂ)), (∀ i, e i ∈ V.1) ∧
    (∀ i j, ∫ t, conj (e i t) * e j t ∂probHaar G = if i = j then 1 else 0) ∧
    ∀ φ ∈ V.1, ∀ t, φ t = ∑ i, (∫ s, conj (e i s) * φ s ∂probHaar G) * e i t := by
  let L : C(G, ℂ) →L[ℂ] Lp ℂ 2 (probHaar G) := ContinuousMap.toLp 2 (probHaar G) ℂ
  have hL : Function.Injective L := ContinuousMap.toLp_injective _
  have hin : ∀ φ ψ : C(G, ℂ), inner ℂ (L φ) (L ψ) = ∫ t, conj (φ t) * ψ t ∂probHaar G :=
    fun φ ψ => (ContinuousMap.inner_toLp (probHaar G) φ ψ).trans
      (integral_congr_ae (.of_forall fun t => mul_comm _ _))
  let b := stdOrthonormalBasis ℂ (V.1.map (L : C(G, ℂ) →ₗ[ℂ] Lp ℂ 2 (probHaar G)))
  choose e he hb using fun i => (b i).2
  have hb' : ∀ i, L (e i) = b i := hb
  refine ⟨_, e, he, fun i j => ?_, fun φ hφ t => ?_⟩
  · rw [← hin, hb', hb', ← Submodule.coe_inner, b.inner_eq_ite]
  · have h := congrArg Subtype.val (b.sum_repr' ⟨L φ, φ, hφ, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, ← hb', hin,
      ← map_smul, ← map_sum] at h
    simpa using (DFunLike.congr_fun (hL h) t).symm

/-- The dimension of an invariant space. -/
def dim : ℕ := V.exists_basis.choose

/-- An orthonormal basis of an invariant space. -/
def basis : Fin V.dim → C(G, ℂ) := V.exists_basis.choose_spec.choose

/-- The functions of the basis lie in the space. -/
theorem basis_mem (i : Fin V.dim) : V.basis i ∈ V.1 :=
  V.exists_basis.choose_spec.choose_spec.1 i

/-- The basis is orthonormal. -/
theorem integral_basis (i j : Fin V.dim) :
    ∫ t, conj (V.basis i t) * V.basis j t ∂probHaar G = if i = j then 1 else 0 :=
  V.exists_basis.choose_spec.choose_spec.2.1 i j

/-- A function in the space is the combination of the basis with its inner products. -/
theorem apply_eq_sum {φ : C(G, ℂ)} (hφ : φ ∈ V.1) (t : G) :
    φ t = ∑ i, (∫ s, conj (V.basis i s) * φ s ∂probHaar G) * V.basis i t :=
  V.exists_basis.choose_spec.choose_spec.2.2 φ hφ t

/-- The matrix of the translation by `g` in the basis. -/
def repMatrix (g : G) : Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  Matrix.of fun i j => ∫ t, conj (V.basis i t) * V.basis j (t * g) ∂probHaar G

/-- The translates of the basis are combinations of the basis. -/
theorem basis_mul (j : Fin V.dim) (t g : G) :
    V.basis j (t * g) = ∑ i, V.repMatrix g i j * V.basis i t :=
  V.apply_eq_sum (V.2.2 g _ (V.basis_mem j)) t

/-- A matrix is determined by the values of its combinations of the basis. -/
theorem eq_of_sum_basis {c d : Fin V.dim → ℂ}
    (h : ∀ t, ∑ i, c i * V.basis i t = ∑ i, d i * V.basis i t) : c = d := by
  have key : ∀ (c : Fin V.dim → ℂ) (k : Fin V.dim),
      c k = ∫ t, conj (V.basis k t) * ∑ i, c i * V.basis i t ∂probHaar G := fun c k => by
    have hc : ∀ i, Integrable (fun t => conj (V.basis k t) * (c i * V.basis i t)) (probHaar G) :=
      fun i => integrable_of_continuous (by fun_prop)
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hc i]
    simp only [mul_left_comm _ (c _), integral_const_mul, integral_basis]
    simp
  funext k
  rw [key c, key d]
  simp only [h]

/-- The representation of the group by the matrices of the translations. -/
def rep : G →* Matrix (Fin V.dim) (Fin V.dim) ℂ where
  toFun := V.repMatrix
  map_one' := by
    ext i j
    simp only [repMatrix, Matrix.of_apply, mul_one, integral_basis, Matrix.one_apply]
  map_mul' g h := by
    refine Matrix.ext fun i j => congrFun (V.eq_of_sum_basis (c := fun i => V.repMatrix (g * h) i j)
      (d := fun i => (V.repMatrix g * V.repMatrix h) i j) fun t => ?_) i
    rw [← V.basis_mul, ← mul_assoc, V.basis_mul]
    simp only [V.basis_mul _ t g, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The entries of the representation. -/
theorem rep_apply (g : G) (i j : Fin V.dim) :
    V.rep g i j = ∫ t, conj (V.basis i t) * V.basis j (t * g) ∂probHaar G := rfl

/-- The translates of the basis in terms of the representation. -/
theorem basis_mul_eq (j : Fin V.dim) (t g : G) :
    V.basis j (t * g) = ∑ i, V.basis i t * V.rep g i j :=
  (V.basis_mul j t g).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The representation is continuous. -/
theorem continuous_rep : Continuous V.rep :=
  continuous_matrix fun i j => continuous_integral_left
    (F := fun q : G × G => conj (V.basis i q.2) * V.basis j (q.2 * q.1)) (by fun_prop)

/-- The representation is unitary. -/
theorem rep_inv (g : G) : V.rep g⁻¹ = (V.rep g).conjTranspose := by
  ext i j
  rw [rep_apply, ← integral_mul_right_eq_self _ g, Matrix.conjTranspose_apply, rep_apply,
    Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [mul_comm]

end InvariantSpace

end FurtherNotions.CrossedProduct
