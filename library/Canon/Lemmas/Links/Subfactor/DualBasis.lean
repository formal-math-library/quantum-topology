/-
Finite dual bases of finitely generated projective modules.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Finite dual bases

A finite dual basis of a module `V` over a ring `N` consists of elements `y i` of `V` and linear
forms `φ i` on `V` with `v = ∑ i, φ i v • y i` for every `v`. It exists exactly if `V` is finitely
generated and projective. If `τ` is a trace on `N`, the sum `∑ i, τ (φ i (y i))` is the same for all
finite dual bases, and it is the sum of the traces of the diagonal entries of every idempotent
matrix over `N` whose range is isomorphic to `V`.
-/

namespace Published.Subfactor

variable {N A : Type*} [Ring N] [AddCommGroup A]

/-- A module with a finite dual basis is finitely generated. -/
theorem finite_of_dualBasis {V ι : Type*} [AddCommGroup V] [Module N V] [Fintype ι] {y : ι → V}
    {φ : ι → V →ₗ[N] N} (h : ∀ v, ∑ i, φ i v • y i = v) : Module.Finite N V := by
  refine Module.Finite.of_surjective (Fintype.linearCombination N y) fun v => ⟨fun i => φ i v, ?_⟩
  rw [Fintype.linearCombination_apply, h]

/-- A module with a finite dual basis is projective. -/
theorem projective_of_dualBasis {V ι : Type*} [AddCommGroup V] [Module N V] [Fintype ι] {y : ι → V}
    {φ : ι → V →ₗ[N] N} (h : ∀ v, ∑ i, φ i v • y i = v) : Module.Projective N V := by
  refine Module.Projective.of_split (LinearMap.pi φ) (Fintype.linearCombination N y) ?_
  ext v
  simp [Fintype.linearCombination_apply, h]

/-- A finitely generated projective module has a finite dual basis. -/
theorem exists_dualBasis (N V : Type*) [Ring N] [AddCommGroup V] [Module N V] [Module.Finite N V]
    [Module.Projective N V] :
    ∃ (n : ℕ) (y : Fin n → V) (φ : Fin n → V →ₗ[N] N), ∀ v, ∑ i, φ i v • y i = v := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective N V
  refine ⟨n, fun i => f (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ g, fun v => ?_⟩
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply, LinearMap.proj_apply, ← Pi.single_smul,
    smul_eq_mul, mul_one, Finset.univ_sum_single]
  exact LinearMap.congr_fun h v

/-- If a module `V` is a direct summand of the free module of rank `n` by maps `f` and `g` with
`f ∘ g = id`, the sum of the traces of the diagonal entries of the idempotent matrix of `g ∘ f` is
`∑ i, τ (φ i (y i))` for every finite dual basis `(y, φ)` of `V`. -/
theorem sum_diagonal_eq_sum (τ : N →+ A) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {V ι : Type*}
    [AddCommGroup V] [Module N V] [Fintype ι] {y : ι → V} {φ : ι → V →ₗ[N] N}
    (h : ∀ v, ∑ i, φ i v • y i = v) {n : ℕ} (f : (Fin n → N) →ₗ[N] V) (g : V →ₗ[N] Fin n → N)
    (hfg : f ∘ₗ g = .id) :
    ∑ k, τ (LinearMap.toMatrixRight' (g ∘ₗ f) k k) = ∑ i, τ (φ i (y i)) := by
  have hf (c : Fin n → N) : ∑ k, c k • f (Pi.single k 1) = f c := by
    simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have h1 (k : Fin n) : LinearMap.toMatrixRight' (g ∘ₗ f) k k =
      ∑ i, φ i (f (Pi.single k 1)) * g (y i) k := by
    trans g (f (Pi.single k 1)) k
    · rfl
    conv_lhs => rw [← h (f (Pi.single k 1))]
    simp
  have h2 (i : ι) : φ i (y i) = ∑ k, g (y i) k * φ i (f (Pi.single k 1)) := by
    conv_lhs => rw [← LinearMap.id_apply (R := N) (y i), ← hfg, LinearMap.comp_apply, ← hf]
    simp
  simp_rw [h1, h2, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hτ _ _

end Published.Subfactor
