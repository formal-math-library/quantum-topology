import Canon.RingTheory.AdicCompletion.DerivedComplete
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Pi

/-!
# Derived complete modules

A module `M` is derived complete with respect to an element `a` of the ring if every sequence `y` in
`M` has exactly one sequence of sums `y n + a • y (n + 1) + a ^ 2 • y (n + 2) + ⋯`. This property
passes to products, kernels and images, and it implies the lemma of Nakayama without any condition
of finiteness.

## Main results

* `HasAdicSums.eq_zero_of_forall_exists`: an `a`-divisible set of elements is zero.
* `HasAdicSums.surjective`: a homomorphism is surjective if it is so modulo `a`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {a : R}

/-- A module `M` is derived complete with respect to `a` if every sequence `y` in `M` has exactly
one sequence of sums `y n + a • y (n + 1) + a ^ 2 • y (n + 2) + ⋯`. -/
def HasAdicSums (a : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Function.Bijective (Module.rlimTowerMap (M := M) a)

/-- The definition in terms of sequences. -/
theorem hasAdicSums_iff : HasAdicSums a M ↔
    ∀ y : ℕ → M, ∃! x : ℕ → M, ∀ n, x n = y n + a • x (n + 1) := by
  refine (Function.bijective_iff_existsUnique _).trans (forall_congr' fun y ↦ ?_)
  simp only [funext_iff, Module.rlimTowerMap_apply, sub_eq_iff_eq_add]

namespace HasAdicSums

/-- A sequence in which every member is `a` times the next one is zero. -/
theorem eq_zero (hM : HasAdicSums a M) {x : ℕ → M} (hx : ∀ n, x n = a • x (n + 1)) (n : ℕ) :
    x n = 0 :=
  congrFun ((hasAdicSums_iff.1 hM 0).unique (y₁ := x) (y₂ := 0) (fun n ↦ by simpa using hx n)
    fun n ↦ by simp) n

/-- If every element with a property `p` is `a` times another one with this property, then only zero
has it. -/
theorem eq_zero_of_forall_exists (hM : HasAdicSums a M) {p : M → Prop}
    (hp : ∀ x, p x → ∃ y, p y ∧ x = a • y) {x : M} (hx : p x) : x = 0 := by
  choose! f hf hf' using hp
  have h (n : ℕ) : p (f^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact Function.iterate_succ_apply' f n x ▸ hf _ ih
  exact hM.eq_zero (x := fun n ↦ f^[n] x)
    (fun n ↦ (hf' _ (h n)).trans (by rw [Function.iterate_succ_apply'])) 0

/-- A homomorphism of derived complete modules is surjective if it is so modulo `a`. -/
theorem surjective (hM : HasAdicSums a M) (hN : HasAdicSums a N) {f : M →ₗ[R] N}
    (hf : ∀ z, ∃ x z', z = f x + a • z') : Function.Surjective f := by
  intro z
  choose g s hs using hf
  obtain ⟨x, hx, -⟩ := hasAdicSums_iff.1 hM fun n ↦ g (s^[n] z)
  refine ⟨x 0, (sub_eq_zero.1 (hN.eq_zero (x := fun n ↦ s^[n] z - f (x n)) (fun n ↦ ?_) 0)).symm⟩
  refine (congrArg (· - f (x n)) (hs (s^[n] z))).trans ?_
  rw [hx n, Function.iterate_succ_apply', map_add, map_smul, smul_sub, add_sub_add_left_eq_sub]

/-- The image of a homomorphism of derived complete modules is derived complete. -/
theorem range (hM : HasAdicSums a M) (hN : HasAdicSums a N) (f : M →ₗ[R] N) :
    HasAdicSums a (LinearMap.range f) := by
  refine hasAdicSums_iff.2 fun y ↦ ?_
  choose z hz using fun n ↦ (y n).2
  obtain ⟨x, hx, -⟩ := hasAdicSums_iff.1 hM z
  refine ⟨fun n ↦ ⟨f (x n), x n, rfl⟩, fun n ↦ Subtype.ext ?_, fun x' hx' ↦ funext fun n ↦
    Subtype.ext ?_⟩
  · change f (x n) = y n + a • f (x (n + 1))
    rw [hx, map_add, hz, map_smul]
  · refine congrFun ((hasAdicSums_iff.1 hN fun n ↦ y n).unique (y₁ := fun n ↦ x' n)
      (y₂ := fun n ↦ f (x n)) (fun n ↦ congrArg Subtype.val (hx' n)) fun n ↦ ?_) n
    rw [hx, map_add, hz, map_smul]

/-- Products of derived complete modules are derived complete. -/
theorem pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, HasAdicSums a (M i)) : HasAdicSums a (∀ i, M i) := by
  refine hasAdicSums_iff.2 fun y ↦ ?_
  choose x hx hx' using fun i ↦ hasAdicSums_iff.1 (hM i) fun n ↦ y n i
  exact ⟨fun n i ↦ x i n, fun n ↦ funext fun i ↦ hx i n, fun x' h ↦ funext fun n ↦ funext fun i ↦
    congrFun (hx' i (fun n ↦ x' n i) fun n ↦ congrFun (h n) i) n⟩

end HasAdicSums

end ComparisonTheorems.GeometricCanonicalBasis
