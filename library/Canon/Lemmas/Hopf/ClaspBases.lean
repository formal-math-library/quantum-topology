/-
Non-degenerate two-tensors as sums over two bases, and the clasp form of the group of order
three.
-/
import Canon.Lemmas.Hopf.Clasp
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.GroupSum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Non-degenerate two-tensors and bases

A two-tensor `t` of a finite-dimensional vector space `V` whose contraction
`f ↦ (f ⊗ id)(t)`, from the dual of `V` to `V`, is injective is a sum `∑ i, c' i ⊗ c'' i` over
two bases of `V` (`Hopf.exists_bases_of_injective_lid_rTensor`).  Conversely two bases give a
bilinear form dual to them (`Hopf.basesForm`).  For the clasp element this reads: a clasp form
makes the algebra finite-dimensional (`Hopf.IsClaspForm.finite`) and the clasp element a sum
over two bases (`Hopf.IsClaspForm.exists_bases`).

For the group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ`, the
Drinfeld element is a ribbon element, the clasp element is a sum over two bases, and a linear
form that contracts the R-matrix to the generator `g` takes the values `1`, `ζ`, `ζ²` at `1`,
`g`, `g²`.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

section LinearAlgebra

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A two-tensor of a finite-dimensional vector space whose contraction with linear forms on the
first leg is injective is a sum `∑ i, c' i ⊗ c'' i` over two bases. -/
theorem exists_bases_of_injective_lid_rTensor [Module.Finite k V] (t : V ⊗[k] V)
    (ht : Function.Injective fun f : Module.Dual k V =>
      TensorProduct.lid k V (f.rTensor V t)) :
    ∃ (ι : Type) (_ : Fintype ι) (c' c'' : Module.Basis ι k V), t = ∑ i, c' i ⊗ₜ[k] c'' i := by
  classical
  let b := Module.finBasis k V
  have hexp : ∀ s : V ⊗[k] V,
      s = ∑ i, TensorProduct.rid k V ((b.coord i).lTensor V s) ⊗ₜ[k] b i := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
      conv_lhs => rw [← b.sum_repr y, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm
    | add s₁ s₂ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  have hcontr : ∀ f : Module.Dual k V, TensorProduct.lid k V (f.rTensor V t) =
      ∑ i, f (TensorProduct.rid k V ((b.coord i).lTensor V t)) • b i := by
    intro f
    conv_lhs => rw [hexp t]
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  have hspan : ⊤ ≤ Submodule.span k
      (Set.range fun i => TensorProduct.rid k V ((b.coord i).lTensor V t)) := by
    by_contra h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _
      (lt_top_iff_ne_top.2 fun e => h e.ge)
    refine hf0 (ht ?_)
    simp only [hcontr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : f (TensorProduct.rid k V ((b.coord i).lTensor V t)) = 0 :=
      hf (Submodule.subset_span ⟨i, rfl⟩)
    rw [h0, LinearMap.zero_apply]
  refine ⟨Fin (Module.finrank k V), inferInstance,
    basisOfTopLeSpanOfCardEqFinrank _ hspan (by simp), b, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hexp t

/-- The bilinear form dual to two bases `c'`, `c''` with the same finite index type:
`(x, y) ↦ ∑ i, c''ᵢ*(x) c'ᵢ*(y)`, so that `L (c'' j, c' i) = δ_ij`. -/
noncomputable def basesForm {ι : Type*} [Fintype ι] (c' c'' : Module.Basis ι k V) :
    V →ₗ[k] V →ₗ[k] k :=
  ∑ i, (c''.coord i).smulRight (c'.coord i)

/-- The value of the form dual to two bases. -/
theorem basesForm_apply {ι : Type*} [Fintype ι] (c' c'' : Module.Basis ι k V) (x y : V) :
    basesForm c' c'' x y = ∑ i, c''.repr x i * c'.repr y i := by
  simp [basesForm, LinearMap.sum_apply]

/-- The form dual to two bases contracts `∑ i, c' i ⊗ c'' i` to the identity on both sides. -/
theorem basesForm_contract {ι : Type*} [Fintype ι] (c' c'' : Module.Basis ι k V) (x : V) :
    TensorProduct.lid k V ((basesForm c' c'' x).rTensor V (∑ i, c' i ⊗ₜ[k] c'' i)) = x ∧
      TensorProduct.rid k V (((basesForm c' c'').flip x).lTensor V (∑ i, c' i ⊗ₜ[k] c'' i)) =
        x := by
  classical
  constructor
  · simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, basesForm_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact c''.sum_repr x
  · simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.flip_apply,
      basesForm_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact c'.sum_repr x

end LinearAlgebra

section Clasp

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A Hopf algebra with a clasp form is finite-dimensional: every `x` is the contraction
`(L (x, ·) ⊗ id)(c)`, which lies in the span of the second legs of the clasp element `c`. -/
theorem IsClaspForm.finite {R : A ⊗[k] A} {L : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L) :
    Module.Finite k A := by
  classical
  have key : ∀ t : A ⊗[k] A, ∃ s : Finset A, ∀ f : Module.Dual k A,
      TensorProduct.lid k A (f.rTensor A t) ∈ Submodule.span k (s : Set A) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun f => by simp⟩
    | tmul x y =>
      refine ⟨{y}, fun f => ?_⟩
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨s₁, h₁⟩ := h₁
      obtain ⟨s₂, h₂⟩ := h₂
      refine ⟨s₁ ∪ s₂, fun f => ?_⟩
      rw [map_add, map_add]
      exact Submodule.add_mem _ (Submodule.span_mono (by simp) (h₁ f))
        (Submodule.span_mono (by simp) (h₂ f))
  obtain ⟨s, hs⟩ := key (claspElement k R)
  refine ⟨⟨s, eq_top_iff.2 fun x _ => ?_⟩⟩
  have h := hs (L x)
  rwa [(hL x).1] at h

/-- A clasp form makes the clasp element a sum `∑ i, c' i ⊗ c'' i` over two bases. -/
theorem IsClaspForm.exists_bases {R : A ⊗[k] A} {L : A →ₗ[k] A →ₗ[k] k}
    (hL : IsClaspForm k R L) :
    ∃ (ι : Type) (_ : Fintype ι) (c' c'' : Module.Basis ι k A),
      claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i :=
  have := hL.finite
  exists_bases_of_injective_lid_rTensor _ hL.bijective.1

/-- If the clasp element is a sum over two bases, the form dual to them is a clasp form. -/
theorem isClaspForm_basesForm {R : A ⊗[k] A} {ι : Type*} [Fintype ι]
    (c' c'' : Module.Basis ι k A) (hc : claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i) :
    IsClaspForm k R (basesForm c' c'') := by
  intro x
  rw [hc]
  exact basesForm_contract c' c'' x

end Clasp

namespace CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- The Drinfeld element of the R-matrix of the group algebra of `ℤ/3` is a ribbon element. -/
theorem isRibbonElement_drinfeldElement_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k))) :=
  (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
    (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k))

/-- The group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity has a clasp
form. -/
theorem exists_isClaspForm_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ L : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k]
        MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k,
      IsClaspForm k (rMatrix k ζ (gen k)) L := by
  have hlam0 : coeffOne k (Multiplicative (ZMod 3)) ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h 1
    rw [coeffOne_apply] at h1
    simp at h1
  obtain ⟨-, -, -, L, hL, -⟩ := (isRibbonElement_drinfeldElement_rMatrix_gen hζ).exists_claspForm
    (isFactorizable_rMatrix_gen hζ) isLeftIntegralOn_coeffOne hlam0
  exact ⟨L, (hL L).mpr rfl⟩

/-- The clasp element of the group algebra of `ℤ/3` with the R-matrix of a primitive cube root
of unity is a sum over two bases. -/
theorem exists_bases_claspElement_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (ι : Type) (_ : Fintype ι)
      (c' c'' : Module.Basis ι k (MonoidAlgebra k (Multiplicative (ZMod 3)))),
      claspElement k (rMatrix k ζ (gen k)) = ∑ i, c' i ⊗ₜ[k] c'' i := by
  obtain ⟨L, hL⟩ := exists_isClaspForm_rMatrix_gen hζ
  exact hL.exists_bases

/-- A linear form that contracts the first leg of the R-matrix of the group algebra of `ℤ/3` to
the generator `g` takes the values `1`, `ζ`, `ζ²` at `1`, `g`, `g²`. -/
theorem apply_of_lid_rTensor_rMatrix_gen_eq_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (T : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k)
    (h : TensorProduct.lid k _ (T.rTensor _ (rMatrix k ζ (gen k))) = gen k) :
    T 1 = 1 ∧ T (gen k) = ζ ∧ T (gen k ^ 2) = ζ ^ 2 := by
  rw [lid_rTensor_rMatrix] at h
  have h' := congrArg (fun X => (3 : k) • X) h
  simp only [smul_smul, mul_invOf_self, one_smul] at h'
  have h'' : (T 1 + T (gen k) + T (gen k ^ 2)) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
      (T 1 + ζ ^ 2 * T (gen k) + ζ * T (gen k ^ 2)) • gen k +
      (T 1 + ζ * T (gen k) + ζ ^ 2 * T (gen k ^ 2)) • gen k ^ 2 =
      (0 : k) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) + (3 : k) • gen k +
        (0 : k) • gen k ^ 2 := by
    rw [h', zero_smul, zero_smul, zero_add, add_zero]
  obtain ⟨h0, h1, h2⟩ := coeff_eq_of_smul_add_eq k h''
  have h3 : (3 : k) ≠ 0 := Invertible.ne_zero (3 : k)
  have hz3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  refine ⟨mul_left_cancel₀ h3 ?_, mul_left_cancel₀ h3 ?_, mul_left_cancel₀ h3 ?_⟩
  · linear_combination h0 + h1 + h2 - (T (gen k) + T (gen k ^ 2)) * hζ
  · linear_combination h0 + ζ * h1 + ζ ^ 2 * h2 - T 1 * hζ - 2 * T (gen k) * hz3 -
      T (gen k ^ 2) * (ζ * hz3 + hζ)
  · linear_combination h0 + ζ ^ 2 * h1 + ζ * h2 - T 1 * hζ - T (gen k) * (ζ * hz3 + hζ) -
      2 * T (gen k ^ 2) * hz3

end CyclicThree

end Hopf
