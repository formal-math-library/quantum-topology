/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Canon.Lemmas.VonNeumann.EllTwoSplit
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order

/-!
# The symmetric Fock space of a real Hilbert space

The Fock space of `H` has a total family of exponential vectors, one for each element of `H`, and
the inner product of two of them is the exponential of the inner product in `H`. It is written as
the square-summable functions on a set, and the exponential vectors are real functions.

## Main definitions

* `FurtherNotions.FockNet.Fock`, `FurtherNotions.FockNet.exponential`: the space and its total family.

## Main results

* `FurtherNotions.FockNet.exists_factorisation`: the Fock space of an orthogonal sum is the tensor
  product of the Fock spaces.
-/

open Filter GroupVonNeumann Topology VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

section Kernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Gram matrix of any size is positive. -/
theorem posSemidef_inner {ι : Type*} (v : ι → H) :
    (Matrix.of fun i j => ⟪v i, v j⟫_ℝ).PosSemidef := by
  refine ⟨Matrix.ext fun i j => real_inner_comm _ _, fun f => ?_⟩
  have h : (f.sum fun i a => f.sum fun j b => star a * ⟪v i, v j⟫_ℝ * b) =
      ⟪f.sum fun i a => a • v i, f.sum fun i a => a • v i⟫_ℝ := by
    simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      star_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
    ring
  exact le_of_le_of_eq real_inner_self_nonneg h.symm

/-- The powers of the inner product are positive kernels. -/
theorem posSemidef_inner_pow (k : ℕ) : (Matrix.of fun x y : H => ⟪x, y⟫_ℝ ^ k).PosSemidef := by
  induction k with
  | zero =>
    convert posSemidef_inner fun _ : H => (1 : ℝ) using 5
    simp
  | succ k ih => exact ih.hadamard (posSemidef_inner (id : H → H))

/-- The exponential of the inner product is a positive kernel. -/
theorem sum_exp_inner_nonneg (f : H →₀ ℝ) :
    0 ≤ f.sum fun x a => f.sum fun y b => a * Real.exp ⟪x, y⟫_ℝ * b := by
  have h : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ *
      f.sum fun x a => f.sum fun y b => a * ⟪x, y⟫_ℝ ^ k * b)
      (f.sum fun x a => f.sum fun y b => a * Real.exp ⟪x, y⟫_ℝ * b) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    refine hasSum_sum fun x _ => hasSum_sum fun y _ => ?_
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ⟪x, y⟫_ℝ
    rw [← Real.exp_eq_exp_ℝ] at this
    refine ((this.mul_left (f x)).mul_right (f y)).congr_fun fun k => ?_
    ring
  exact h.nonneg fun k => mul_nonneg (by positivity) ((posSemidef_inner_pow k).2 f)

/-- The exponential of the inner product is the inner product of a total family of vectors of
a real Hilbert space. -/
theorem exists_real_exponential (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ (ι : Type) (c : H → lp (fun _ : ι => ℝ) 2), (∀ f g, ⟪c f, c g⟫_ℝ = Real.exp ⟪f, g⟫_ℝ) ∧
      Dense (Submodule.span ℝ (Set.range c) : Set (lp (fun _ : ι => ℝ) 2)) := by
  let K : Matrix H H (ℝ →L[ℝ] ℝ) := .of fun x y => Real.exp ⟪x, y⟫_ℝ • 1
  have hK : Fact K.PosSemidef := ⟨by
    refine ((RKHS.posSemidef_tfae (K := K)).out 0 2).2 ?_
    refine ⟨?_, fun f => (sum_exp_inner_nonneg f).trans_eq ?_⟩
    · ext x y
      simp [K, Matrix.conjTranspose_apply, real_inner_comm]
    · simp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [K, real_inner_comm]
      ring⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (RKHS.OfKernel K)
  refine ⟨w, fun x => b.repr (RKHS.kerFun (RKHS.OfKernel K) x 1), fun f g => ?_, ?_⟩
  · rw [b.repr.inner_map_map]
    refine (RKHS.kernel_inner (RKHS.OfKernel K) g f 1 1).symm.trans ?_
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [K, real_inner_comm]
  · have h := Submodule.dense_iff_topologicalClosure_eq_top.2 (RKHS.kerFun_dense (RKHS.OfKernel K))
    refine (b.repr.surjective.denseRange.dense_image b.repr.continuous h).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.span_induction (p := fun z _ => b.repr z ∈ Submodule.span ℝ
      (Set.range fun x => b.repr (RKHS.kerFun (RKHS.OfKernel K) x 1))) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, v, rfl⟩
      rw [← mul_one v, ← smul_eq_mul, map_smul, map_smul]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    · exact (map_zero b.repr).symm ▸ zero_mem _
    · exact fun x y _ _ hx hy => (map_add b.repr x y).symm ▸ add_mem hx hy
    · exact fun r x _ hx => (map_smul b.repr r x).symm ▸ Submodule.smul_mem _ r hx

end Kernel

/-- The real square-summable functions among the complex ones. -/
def ofRealFun (ι : Type) : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] GroupL2 ι where
  toFun c := ⟨fun i => (c i : ℂ), memℓp_gen <| by
    simpa using (lp.memℓp c).summable (by norm_num)⟩
  map_add' c d := lp.ext (funext fun i => Complex.ofReal_add (c i) (d i))
  map_smul' r c := lp.ext (funext fun i => (Complex.ofReal_mul r (c i)).trans rfl)
  norm_map' c := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    simp

/-- A real function that is read as a complex one keeps its values. -/
theorem ofRealFun_apply {ι : Type} (c : lp (fun _ : ι => ℝ) 2) (i : ι) :
    ofRealFun ι c i = (c i : ℂ) := rfl

/-- The inner product of two real functions does not change when they are read as complex ones. -/
theorem inner_ofRealFun {ι : Type} (c d : lp (fun _ : ι => ℝ) 2) :
    ⟪ofRealFun ι c, ofRealFun ι d⟫_ℂ = (⟪c, d⟫_ℝ : ℝ) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (ofRealFun ι c) (ofRealFun ι d)).unique ?_
  refine (Complex.hasSum_ofReal.2 (lp.hasSum_inner (𝕜 := ℝ) c d)).congr_fun fun i => ?_
  simp [ofRealFun_apply]

/-- A set with a total family of real functions on it whose inner products are the exponentials of
those in `H`. -/
theorem exists_exponential (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ (ι : Type) (ε : H → GroupL2 ι), (∀ f g, ⟪ε f, ε g⟫_ℂ = Real.exp ⟪f, g⟫_ℝ) ∧
      (∀ f, EllTwo.conj ι (ε f) = ε f) ∧
        Dense (Submodule.span ℂ (Set.range ε) : Set (GroupL2 ι)) := by
  classical
  obtain ⟨ι, c, hc, hd⟩ := exists_real_exponential H
  refine ⟨ι, fun f => ofRealFun ι (c f), fun f g => ?_, fun f => ?_, ?_⟩
  · rw [inner_ofRealFun, hc]
  · exact lp.ext (funext fun i => Complex.conj_ofReal _)
  set W := Submodule.span ℂ (Set.range fun f => ofRealFun ι (c f)) with hW
  have h : ∀ d, ofRealFun ι d ∈ W.topologicalClosure := fun d => by
    refine hd.induction (P := fun d => ofRealFun ι d ∈ W.topologicalClosure) (fun x hx => ?_)
      (W.isClosed_topologicalClosure.preimage (ofRealFun ι).continuous) d
    refine W.le_topologicalClosure ?_
    refine Submodule.span_induction (p := fun x _ => ofRealFun ι x ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨f, rfl⟩
    · exact (map_zero (ofRealFun ι)).symm ▸ zero_mem _
    · exact fun x y _ _ hx hy => (map_add (ofRealFun ι) x y).symm ▸ add_mem hx hy
    · exact fun r x _ hx => (map_smul (ofRealFun ι) r x).symm ▸ Submodule.smul_mem _ (r : ℂ) hx
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2 (top_le_iff.1 ?_))
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.1 (EllTwo.dense_span_delta (R := ι))]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    W.isClosed_topologicalClosure
  rintro _ ⟨i, rfl⟩
  have hi : delta i = ofRealFun ι (lp.single 2 i (1 : ℝ)) := lp.ext (funext fun j => by
    rw [ofRealFun_apply]
    by_cases hj : j = i
    · rw [hj, delta_apply_self, lp.single_apply_self, Complex.ofReal_one]
    · rw [delta_apply_ne hj, lp.single_apply_ne _ _ _ hj, Complex.ofReal_zero])
  exact hi ▸ h _

section Fock

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set that carries the Fock space of `H`. -/
def Index : Type := (exists_exponential H).choose

/-- The symmetric Fock space of the real Hilbert space `H`. -/
abbrev Fock : Type := GroupL2 (Index H)

variable {H}

/-- The exponential vector of an element of `H`. -/
def exponential : H → Fock H := (exists_exponential H).choose_spec.choose

/-- The inner product of two exponential vectors. -/
@[simp]
theorem inner_exponential (f g : H) :
    ⟪exponential f, exponential g⟫_ℂ = Real.exp ⟪f, g⟫_ℝ :=
  (exists_exponential H).choose_spec.choose_spec.1 f g

/-- The exponential vectors are real. -/
@[simp]
theorem conj_exponential (f : H) : EllTwo.conj (Index H) (exponential f) = exponential f :=
  (exists_exponential H).choose_spec.choose_spec.2.1 f

/-- The exponential vectors are total. -/
theorem dense_span_exponential :
    Dense (Submodule.span ℂ (Set.range (exponential : H → Fock H)) : Set (Fock H)) :=
  (exists_exponential H).choose_spec.choose_spec.2.2

/-- The squared norm of an exponential vector is the exponential of the inner product of its element
with itself. -/
theorem norm_exponential_sq (f : H) : ‖exponential f‖ ^ 2 = Real.exp ⟪f, f⟫_ℝ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (exponential f)
  rw [inner_exponential] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h.symm)

/-- The exponential vector depends continuously on the element. -/
theorem continuous_exponential : Continuous (exponential : H → Fock H) := by
  refine continuous_iff_continuousAt.2 fun f => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h : ∀ g : H, ‖exponential g - exponential f‖ =
      √(Real.exp ⟪g, g⟫_ℝ - 2 * Real.exp ⟪g, f⟫_ℝ + Real.exp ⟪f, f⟫_ℝ) := fun g => by
    rw [← Real.sqrt_sq (norm_nonneg (exponential g - exponential f)), norm_sub_sq (𝕜 := ℂ),
      norm_exponential_sq, norm_exponential_sq, inner_exponential]
    rfl
  have hc : Continuous fun g : H =>
      √(Real.exp ⟪g, g⟫_ℝ - 2 * Real.exp ⟪g, f⟫_ℝ + Real.exp ⟪f, f⟫_ℝ) := by fun_prop
  simpa [h, two_mul] using hc.tendsto f

/-- The Fock space of a separable space is separable. -/
instance [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace (Fock H) := by
  have h := ((TopologicalSpace.isSeparable_range continuous_exponential).span
    (R := ℂ) (M := Fock H)).closure
  rw [(dense_span_exponential (H := H)).closure_eq] at h
  exact TopologicalSpace.isSeparable_univ_iff.1 h

variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup L]
  [InnerProductSpace ℝ L]

/-- **The Fock space of an orthogonal sum is the tensor product of the Fock spaces.** -/
theorem exists_factorisation (V : H →ₗᵢ[ℝ] L) (W : K →ₗᵢ[ℝ] L) (h : ∀ f g, ⟪V f, W g⟫_ℝ = 0)
    (hs : ∀ l, ∃ f g, V f + W g = l) :
    ∃ U : HilbertTensor (Fock H) (Fock K) ≃ₗᵢ[ℂ] Fock L,
      ∀ f g, U (tensorVector (exponential f) (exponential g)) = exponential (V f + W g) := by
  have hd : (Submodule.span ℂ (Set.range fun p : H × K => tensorVector (exponential p.1)
      (exponential p.2))).topologicalClosure = ⊤ := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.1 ?_
    have := HilbertTensor.dense_span_of_dense (dense_span_exponential (H := H))
      (dense_span_exponential (H := K))
    rwa [Set.image2_range] at this
  obtain ⟨J, hJ⟩ := KTheory.exists_linearIsometry_of_inner_eq _
    (fun p : H × K => exponential (V p.1 + W p.2)) hd fun p q => by
      rw [HilbertTensor.inner_tensorVector, inner_exponential, inner_exponential,
        inner_exponential, inner_add_left, inner_add_right, inner_add_right, h,
        real_inner_comm (V q.1) (W p.2), h, V.inner_map_map, W.inner_map_map, add_zero, zero_add,
        Real.exp_add, Complex.ofReal_mul]
  have hJs : Function.Surjective J := KTheory.LinearIsometry.surjective_of_dense J exponential
    (Submodule.dense_iff_topologicalClosure_eq_top.1 dense_span_exponential) fun l => by
      obtain ⟨f, g, rfl⟩ := hs l
      exact ⟨_, hJ (f, g)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective J hJs, fun f g => hJ (f, g)⟩

end Fock

end FurtherNotions.FockNet
