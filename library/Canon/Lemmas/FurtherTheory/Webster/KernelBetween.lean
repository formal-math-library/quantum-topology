import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Elements of a line between two copies of an element

Let `L * S * L = L` in an algebra `A` over a field, where all elements `L * a * L` are multiples of
`L`. The elements that are zero between two copies of `L` form a left ideal, and the quotient by it
is the only simple quotient of the projective module of the idempotent `L * S`. An involution that
fixes `L` gives a form on `A` with this ideal as its radical.

## Main definitions

* `FurtherTheory.Webster.kernelBetween`: the left ideal.

## Main results

* `FurtherTheory.Webster.isCoatom_iff_eq_kernelBetween`: the only simple quotient.
* `FurtherTheory.Webster.exists_form_of_line`: the form.
-/

namespace FurtherTheory.Webster

section Ring

variable {A : Type*} [Ring A] {L S : A}

/-- The left ideal of the elements that are zero between two copies of `L`. -/
def kernelBetween (L : A) : Submodule A A where
  carrier := {z | ∀ p, L * p * z * L = 0}
  zero_mem' p := by rw [mul_zero, zero_mul]
  add_mem' hx hy p := by rw [mul_add, add_mul, hx, hy, add_zero]
  smul_mem' a z hz p := by rw [smul_eq_mul, ← mul_assoc, mul_assoc L, hz]

/-- A sum of elements through `L` is zero on this ideal. -/
theorem sum_mul_mul_eq_zero {ι : Type*} [Fintype ι] {E z : A} {u v : ι → A}
    (hE : ∑ j, u j * L * v j = E) (hz : z ∈ kernelBetween L) : E * z * L = 0 := by
  rw [← hE, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_assoc (u j), mul_assoc (u j), mul_assoc (u j), hz, mul_zero]

/-- The ideal is proper. -/
theorem kernelBetween_ne_top (h : L * S * L = L) (hL : L ≠ 0) : kernelBetween L ≠ ⊤ := fun h1 =>
  hL (by simpa [h] using (h1 ▸ Submodule.mem_top : (1 : A) ∈ kernelBetween L) S)

/-- A module killed by an element that fixes `L` is killed by all elements through `L`. -/
theorem mul_mul_smul_eq_zero {N : Type*} [AddCommGroup N] [Module A N] {e : A} (he : e * L = L)
    (hN : ∀ x : N, e • x = 0) (a b : A) (x : N) : (a * L * b) • x = 0 := by
  rw [mul_smul, mul_smul, ← he, mul_smul, hN, smul_zero]

/-- A simple module with a vector that an idempotent `e` does not kill is the quotient by the only
maximal left ideal that contains `1 - e`. -/
theorem nonempty_equiv_quotient {N : Type*} [AddCommGroup N] [Module A N] [IsSimpleModule A N]
    {K : Submodule A A} {e : A} (hee : e * e = e)
    (hK : ∀ M : Submodule A A, 1 - e ∈ M → IsCoatom M → M = K) {x : N} (hx : e • x ≠ 0) :
    Nonempty (N ≃ₗ[A] A ⧸ K) := by
  let g := LinearMap.toSpanSingleton A N (e • x)
  have hg : Function.Surjective g := IsSimpleModule.toSpanSingleton_surjective _ hx
  have hker : LinearMap.ker g = K := hK _ (LinearMap.mem_ker.2 (by
    rw [LinearMap.toSpanSingleton_apply, ← mul_smul, sub_mul, one_mul, hee, sub_self, zero_smul]))
      (LinearMap.isCoatom_ker_of_surjective hg)
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans (g.quotKerEquivOfSurjective hg)).symm⟩

end Ring

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {L S : A}
  (hline : ∀ a, ∃ r : k, L * a * L = r • L)

include hline

/-- A proper left ideal that contains the complement of the idempotent `L * S` is in the ideal. -/
theorem le_kernelBetween {M : Submodule A A} (hM : 1 - L * S ∈ M) (hne : M ≠ ⊤) :
    M ≤ kernelBetween L := fun z hz p => by
  obtain ⟨r, hr⟩ := hline (p * z)
  rw [← mul_assoc] at hr
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [hr, zero_smul]
  refine absurd ((Ideal.eq_top_iff_one M).2 ?_) hne
  have h1 : r • (L * S) ∈ M := by
    have h2 := M.sub_mem (M.smul_mem (L * p) hz) (M.smul_mem (L * p * z) hM)
    rwa [smul_eq_mul, smul_eq_mul, mul_sub, mul_one, sub_sub_cancel, ← mul_assoc, hr,
      smul_mul_assoc] at h2
  have h3 := M.smul_mem (algebraMap k A r⁻¹) h1
  rw [smul_eq_mul, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hr0, one_smul] at h3
  simpa using M.add_mem hM h3

/-- **The only simple quotient** of the projective module of the idempotent `L * S`: the ideal is
the only maximal left ideal that contains `1 - L * S`. -/
theorem isCoatom_iff_eq_kernelBetween (h : L * S * L = L) (hL : L ≠ 0) {M : Submodule A A}
    (hM : 1 - L * S ∈ M) : IsCoatom M ↔ M = kernelBetween L := by
  constructor
  · intro hM'
    exact (hM'.le_iff.1 (le_kernelBetween hline hM hM'.1)).resolve_left
      (kernelBetween_ne_top h hL) |>.symm
  · rintro rfl
    refine ⟨kernelBetween_ne_top h hL, fun M' hM' => ?_⟩
    by_contra hne
    exact hM'.not_ge (le_kernelBetween hline (hM'.le hM) hne)

/-- **A basis of the quotient** by the ideal: the elements `u j` of a family with
`L * v j * u l * L = δ_jl L` for which the `u j * L * v j` sum to an element that acts as `1`. -/
theorem linearIndependent_and_span_eq_top {M ι : Type*} [AddCommGroup M] [Module k M] [Fintype ι]
    [DecidableEq ι] (hL : L ≠ 0) {π : A →ₗ[k] M} (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x ∈ kernelBetween L) {u v : ι → A} {E : A}
    (huv : ∀ j l, L * v j * u l * L = if j = l then L else 0) (hE : ∑ j, u j * L * v j = E)
    (hπE : ∀ x, π (E * x) = π x) (hπS : ∀ x, π (x * (L * S)) = π x) :
    LinearIndependent k (fun j => π (u j)) ∧ Submodule.span k (Set.range fun j => π (u j)) = ⊤ := by
  refine ⟨Fintype.linearIndependent_iff.2 fun r hr l => ?_, eq_top_iff.2 fun y _ => ?_⟩
  · have h1 : π (∑ j, r j • u j) = 0 := by rw [map_sum, ← hr]; simp
    have h2 := (hker _).1 h1 (v l)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l (fun j _ hj => by
        rw [mul_smul_comm, smul_mul_assoc, huv, if_neg hj.symm, smul_zero])
      fun h => absurd (Finset.mem_univ l) h, mul_smul_comm, smul_mul_assoc, huv, if_pos rfl] at h2
    exact (smul_eq_zero_iff_left hL).1 h2
  · obtain ⟨x, rfl⟩ := hπ y
    choose r hr using fun j => hline (v j * x)
    have h1 : E * x * (L * S) = ∑ j, r j • (u j * (L * S)) := by
      rw [← hE, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc (u j), ← smul_mul_assoc, ← mul_smul_comm, ← hr]
      simp only [mul_assoc]
    rw [← hπE, ← hπS, h1, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul, hπS]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **The form of an involution** that reverses products and fixes `L`: the adjoint of a
multiplication is that with the reflected element, and the radical is the ideal. -/
theorem exists_form_of_line (φ : A →ₗ[k] A) (hmul : ∀ x y, φ (x * y) = φ y * φ x)
    (hinv : ∀ x, φ (φ x) = x) (hφ : φ L = L) (hL : L ≠ 0) :
    ∃ B : A →ₗ[k] A →ₗ[k] k, (∀ x y, L * φ x * y * L = B x y • L) ∧
      (∀ b x y, B (b * x) y = B x (φ b * y)) ∧
      (∀ y, (∀ x, B x y = 0) ↔ y ∈ kernelBetween L) ∧
      ∀ x, (∀ y, B x y = 0) ↔ x ∈ kernelBetween L := by
  obtain ⟨χ, hχ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k A L)
    (LinearMap.ker_toSpanSingleton k hL)
  let B : A →ₗ[k] A →ₗ[k] k := ((LinearMap.mul k A).compl₁₂ φ LinearMap.id).compr₂
    (χ ∘ₗ LinearMap.mulLeft k L ∘ₗ LinearMap.mulRight k L)
  have hB : ∀ x y, L * φ x * y * L = B x y • L := fun x y => by
    obtain ⟨r, hr⟩ := hline (φ x * y)
    have h1 : χ (r • L) = r := LinearMap.congr_fun hχ r
    have h2 : L * (φ x * y * L) = r • L := by rw [← mul_assoc, hr]
    rw [← mul_assoc] at hr
    rw [hr]
    exact congrArg (· • L) (h1.symm.trans (congrArg χ h2.symm))
  have hB0 : ∀ x y, B x y = 0 ↔ L * φ x * y * L = 0 := fun x y => by
    rw [hB, smul_eq_zero_iff_left hL]
  refine ⟨B, hB, fun b x y => ?_, fun y => ?_, fun x => ?_⟩
  · refine smul_left_injective k hL ?_
    show B (b * x) y • L = B x (φ b * y) • L
    rw [← hB, ← hB, hmul]
    simp only [mul_assoc]
  · simp only [hB0]
    exact ⟨fun h p => by simpa [hinv] using h (φ p), fun h x => h (φ x)⟩
  · simp only [hB0]
    have h1 : ∀ y, φ (L * φ x * y * L) = L * φ y * x * L := fun y => by
      rw [hmul, hmul, hmul, hinv, hφ]
      simp only [mul_assoc]
    refine ⟨fun h p => ?_, fun h y => ?_⟩
    · have h2 := congrArg φ (h (φ p))
      rwa [h1, hinv, map_zero] at h2
    · have h2 := congrArg φ (h (φ y))
      rwa [hmul, hmul, hmul, hinv, hφ, map_zero, ← mul_assoc, ← mul_assoc] at h2

omit hline in
/-- The form pairs complementary degrees. -/
theorem form_eq_zero_of_mem {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {φ : A →ₗ[k] A}
    (hφ : ∀ n x, x ∈ 𝒜 n → φ x ∈ 𝒜 n) {B : A →ₗ[k] A →ₗ[k] k}
    (hB : ∀ x y, L * φ x * y * L = B x y • L) (hL : L ≠ 0) {m : ℤ} (hm : L ∈ 𝒜 (-m)) {i j : ℤ}
    (hij : i + j ≠ m) {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : B x y = 0 := by
  have h1 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded hm (hφ i x hx))
    hy) hm
  rw [hB] at h1
  by_contra h
  have h2 : B x y • L ∈ 𝒜 (-m) := Submodule.smul_mem _ _ hm
  refine smul_ne_zero h hL ?_
  rw [← DirectSum.decompose_of_mem_same 𝒜 h2, DirectSum.decompose_of_mem_ne 𝒜 h1 (by omega)]

omit hline in
/-- A form on a vector space descends to a perfect pairing on a finite-dimensional quotient by its
radical. -/
theorem exists_bijective_of_form {V M : Type*} [AddCommMonoid V] [Module k V] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] (π : V →ₗ[k] M) (hπ : Function.Surjective π)
    (B : V →ₗ[k] V →ₗ[k] k) (h1 : ∀ x, (∀ y, B x y = 0) ↔ π x = 0)
    (h2 : ∀ y, π y = 0 → ∀ x, B x y = 0) :
    ∃ δ : M →ₗ[k] M →ₗ[k] k, Function.Bijective δ ∧ ∀ x y, δ (π x) (π y) = B x y := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ x, π (s x) = x := LinearMap.congr_fun hs
  have hker : ∀ x, π (s (π x) - x) = 0 := fun x => by rw [map_sub, hs', sub_self]
  have hδ : ∀ x y, B.compl₁₂ s s (π x) (π y) = B x y := fun x y => by
    have h3 := (h1 _).2 (hker x) (s (π y))
    have h4 := h2 _ (hker y) x
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
    rw [map_sub, sub_eq_zero] at h4
    exact h3.trans h4
  have hinj : Function.Injective (B.compl₁₂ s s) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := hπ z
    exact (h1 x).1 fun y => by rw [← hδ, hz, LinearMap.zero_apply]
  exact ⟨_, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := M)).symm).1 hinj⟩, hδ⟩

end FurtherTheory.Webster
