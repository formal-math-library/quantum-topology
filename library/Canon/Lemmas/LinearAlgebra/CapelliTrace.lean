/-
Capelli polynomials and traces in algebras of matrix-valued functions.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Capelli polynomials and traces

The Capelli polynomial `∑ σ, sign σ • y₀ a_{σ 1} y₁ ⋯ a_{σ m} y_m` is alternating in `a`, so on
`n × n` matrices and for `m = n²` it is a determinant times a value, which can be any matrix unit.
It follows that an algebra of matrix-valued functions, all matrices among its values at a point,
contains some functions, one with any matrix unit as value there, that stay in it when multiplied
by the traces of its elements.

## Main definitions

* `capelliMap`: the Capelli polynomial as an alternating map.

## Main results

* `capelliMap_staircase`: a value equal to a matrix unit.
* `sum_det_update_eq_trace_mul_det`: a linear map applied to one argument at a time.
* `exists_trace_smul_mem`: the traces act on part of the algebra.
-/

noncomputable section

open Module Matrix

section Capelli

variable (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}

/-- The Capelli polynomial `∑ σ, sign σ • y₀ a_{σ 1} y₁ ⋯ a_{σ m} y_m`. -/
def capelliMap (y₀ : A) (y : Fin m → A) : A [⋀^Fin m]→ₗ[K] A :=
  MultilinearMap.alternatization <| (LinearMap.mulLeft K y₀).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin K m A).compLinearMap fun k => LinearMap.mulRight K (y k))

theorem capelliMap_apply (y₀ : A) (y a : Fin m → A) :
    capelliMap K y₀ y a = ∑ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • (y₀ * (List.ofFn fun k => a (σ k) * y k).prod) := by
  simp [capelliMap, MultilinearMap.alternatization_apply]

variable {K}

theorem map_capelliMap {B : Type*} [Ring B] [Algebra K B] (f : A →ₐ[K] B) (y₀ : A)
    (y a : Fin m → A) :
    f (capelliMap K y₀ y a) = capelliMap K (f y₀) (f ∘ y) (f ∘ a) := by
  simp [capelliMap_apply, map_list_prod, List.map_ofFn, Function.comp_def, Units.smul_def]

theorem capelliMap_mem (S : Subalgebra K A) {y₀ : A} {y a : Fin m → A} (h₀ : y₀ ∈ S)
    (hy : ∀ k, y k ∈ S) (ha : ∀ k, a k ∈ S) : capelliMap K y₀ y a ∈ S := by
  rw [capelliMap_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (mul_mem h₀ (Subalgebra.list_prod_mem S fun x hx => ?_)) _
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact mul_mem (ha _) (hy k)

end Capelli

section Matrices

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A product of matrix units along a path is a matrix unit or zero. -/
theorem single_mul_prod_single : ∀ {m : ℕ} (p : n) (r : Fin (m + 1) → n) (c : Fin m → n)
    (u : Fin m → n × n),
    single p (r 0) (1 : K) * (List.ofFn fun k : Fin m =>
      single (u k).1 (u k).2 1 * single (c k) (r k.succ) 1).prod =
      if ∀ k : Fin m, u k = (r k.castSucc, c k) then single p (r (Fin.last m)) 1 else 0
  | 0, p, r, c, u => by simp
  | m + 1, p, r, c, u => by
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ← mul_assoc]
    by_cases h0 : u 0 = (r 0, c 0)
    · have ih := single_mul_prod_single p (fun k => r k.succ) (fun k => c k.succ) fun k => u k.succ
      rw [h0, single_mul_single_same, single_mul_single_same, mul_one, mul_one, ih]
      exact if_congr
        (by simp [Fin.forall_fin_succ, h0, ← Fin.succ_castSucc, -Fin.castSucc_succ])
        (by simp [Fin.succ_last]) rfl
    · rw [if_neg fun h => h0 (h 0)]
      by_cases h1 : r 0 = (u 0).1
      · have h2 : (u 0).2 ≠ c 0 := fun h => h0 (Prod.ext h1.symm h)
        rw [h1, single_mul_single_same, single_mul_single_of_ne _ _ (u 0).2 _ h2, zero_mul]
      · rw [single_mul_single_of_ne 1 p (r 0) _ h1, zero_mul, zero_mul]

/-- **The staircase**: the Capelli polynomial takes a prescribed matrix unit as a value on the
standard basis. -/
theorem capelliMap_staircase {m : ℕ} (e : Fin m ≃ n × n) (p q : n) :
    ∃ (y₀ : Matrix n n K) (y : Fin m → Matrix n n K),
      capelliMap K y₀ y (fun k => single (e k).1 (e k).2 1) = single p q 1 := by
  let r : Fin (m + 1) → n := Fin.lastCases q fun k => (e k).1
  refine ⟨single p (r 0) 1, fun k => single (e k).2 (r k.succ) 1, ?_⟩
  rw [capelliMap_apply]
  simp only [fun σ : Equiv.Perm (Fin m) =>
    single_mul_prod_single (K := K) p r (fun k => (e k).2) fun k => e (σ k)]
  rw [Finset.sum_eq_single 1]
  · simp [r]
  · intro σ _ hσ
    rw [if_neg fun h => hσ (Equiv.ext fun k => e.injective ?_), smul_zero]
    simpa [r] using h k
  · simp

/-- An alternating map on a space with as many arguments as dimensions is a determinant times
its value on a basis. -/
theorem AlternatingMap.apply_eq_det_smul {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (b : Basis ι K M)
    (f : M [⋀^ι]→ₗ[K] N) (a : ι → M) : f a = b.det a • f b := by
  refine (Module.forall_dual_apply_eq_zero_iff K (f a - b.det a • f b)).1 (fun φ => ?_) |>
    sub_eq_zero.1
  have := congrArg (fun g : M [⋀^ι]→ₗ[K] K => g a)
    ((φ.compAlternatingMap f).eq_smul_basis_det b)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at this
  simp [this, mul_comm]

/-- Applying a linear map to one argument of a determinant at a time gives the trace. -/
theorem sum_det_update_eq_trace_mul_det {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] (b : Basis ι K M) (L : M →ₗ[K] M) (a : ι → M) :
    ∑ i, b.det (Function.update a i (L (a i))) = LinearMap.trace K M L * b.det a := by
  have hL : ∀ i, b.repr (L (a i)) = fun j => (LinearMap.toMatrix b b L * b.toMatrix a) j i :=
    fun i => funext fun j => by
      rw [Matrix.mul_apply, ← LinearMap.toMatrix_mulVec_repr b b L (a i)]
      rfl
  simp only [Basis.det_apply, Basis.toMatrix_update, hL, ← Matrix.cramer_apply,
    cramer_eq_adjugate_mulVec]
  rw [LinearMap.trace_eq_matrix_trace K b]
  calc ∑ i, ((b.toMatrix a).adjugate *ᵥ
        fun j => (LinearMap.toMatrix b b L * b.toMatrix a) j i) i
      = Matrix.trace ((b.toMatrix a).adjugate * (LinearMap.toMatrix b b L * b.toMatrix a)) := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = Matrix.trace (LinearMap.toMatrix b b L) * (b.toMatrix a).det := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Left multiplication by a matrix has trace `card n` times that of the matrix. -/
theorem trace_mulLeft_matrix (x : Matrix n n K) :
    LinearMap.trace K _ (LinearMap.mulLeft K x) = (Fintype.card n : K) * Matrix.trace x := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K n n), Matrix.trace,
    Fintype.sum_prod_type]
  simp only [diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single,
    LinearMap.mulLeft_apply]
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single_apply]

/-- **Traces act**: in an algebra of matrix-valued functions with all matrices among its values
at `x₀`, some function with value `e_pq` at `x₀` stays in it when multiplied by the traces of
the elements of the algebra and their products. -/
theorem exists_trace_smul_mem [CharZero K] {X : Type*}
    (S : Subalgebra K (X → Matrix n n K)) (x₀ : X) (hS : ∀ M, ∃ f ∈ S, f x₀ = M) (p q : n) :
    ∃ Φ ∈ S, Φ x₀ = single p q 1 ∧
      ∀ τ ∈ Algebra.adjoin K
          (Set.range fun f : S => fun x => Matrix.trace ((f : X → Matrix n n K) x)),
        (fun x => τ x • Φ x) ∈ S := by
  have : Nonempty n := ⟨p⟩
  set m := Fintype.card (n × n)
  let e : Fin m ≃ n × n := (Fintype.equivFin (n × n)).symm
  let b : Basis (Fin m) K (Matrix n n K) := (Matrix.stdBasis K n n).reindex e.symm
  have hb : ∀ k, b k = single (e k).1 (e k).2 1 := fun k => by
    simp [b, Basis.reindex_apply, ← Matrix.stdBasis_eq_single]
  choose lift hlift hlift₀ using hS
  obtain ⟨y₀, y, hy⟩ := capelliMap_staircase (K := K) e p q
  let Ψ := capelliMap K (lift y₀) fun k => lift (y k)
  have hΨ : ∀ a x, Ψ a x = b.det (fun k => a k x) •
      capelliMap K (lift y₀ x) (fun k => lift (y k) x) b := fun a x => by
    rw [show Ψ a x = Pi.evalAlgHom K _ x (Ψ a) from rfl, map_capelliMap,
      AlternatingMap.apply_eq_det_smul b]
    rfl
  let V : Submodule K (X → Matrix n n K) :=
    Submodule.span K {f | ∃ a : Fin m → X → Matrix n n K, (∀ k, a k ∈ S) ∧ Ψ a = f}
  have hVS : V ≤ Subalgebra.toSubmodule S := Submodule.span_le.2 <| by
    rintro _ ⟨a, ha, rfl⟩
    exact capelliMap_mem S (hlift _) (fun k => hlift _) ha
  have htr : ∀ f ∈ S, ∀ v ∈ V, (fun x => Matrix.trace (f x) • v x) ∈ V := by
    intro f hf v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, rfl⟩ := hv
      have key : (fun x => Matrix.trace (f x) • Ψ a x) =
          (Fintype.card n : K)⁻¹ • ∑ i, Ψ (Function.update a i (f * a i)) := by
        funext x
        have hupd : ∀ i, (fun k => Function.update a i (f * a i) k x) =
            Function.update (fun k => a k x) i (LinearMap.mulLeft K (f x) (a i x)) := fun i =>
          funext fun k => by by_cases h : k = i <;> simp [Function.update, h]
        simp only [Pi.smul_apply, Finset.sum_apply, hΨ, hupd, ← Finset.sum_smul,
          sum_det_update_eq_trace_mul_det, trace_mulLeft_matrix, smul_smul]
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
          one_mul]
      rw [key]
      refine V.smul_mem _ (sum_mem fun i _ => Submodule.subset_span ⟨_, fun k => ?_, rfl⟩)
      by_cases h : k = i
      · subst h; simpa using mul_mem hf (ha k)
      · simpa [h] using ha k
    | zero => convert V.zero_mem using 1; funext x; simp
    | add v w _ _ hv hw => convert V.add_mem hv hw using 1; funext x; simp
    | smul c v _ hv => convert V.smul_mem c hv using 1; funext x; simp [smul_comm c]
  let a : Fin m → X → Matrix n n K := fun k => lift (b k)
  have hΦV : Ψ a ∈ V := Submodule.subset_span ⟨a, fun k => hlift _, rfl⟩
  refine ⟨Ψ a, hVS hΦV, ?_, fun τ hτ => hVS ?_⟩
  · rw [hΨ]
    simp only [a, hlift₀, Basis.det_self, one_smul]
    rw [← hy]
    congr 1
    exact funext hb
  · suffices ∀ v ∈ V, (fun x => τ x • v x) ∈ V from this _ hΦV
    induction hτ using Algebra.adjoin_induction with
    | mem τ hτ =>
      obtain ⟨f, rfl⟩ := hτ
      exact htr f f.2
    | algebraMap c => exact fun v hv => V.smul_mem c hv
    | add τ τ' _ _ h h' =>
      intro v hv
      convert V.add_mem (h v hv) (h' v hv) using 1
      funext x
      simp [add_smul]
    | mul τ τ' _ _ h h' =>
      intro v hv
      convert h _ (h' v hv) using 1
      funext x
      simp [mul_smul]

end Matrices
