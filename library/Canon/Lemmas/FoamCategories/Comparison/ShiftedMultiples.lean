/-
Cancellation of a graded multiplicity space.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cancellation of a graded multiplicity space

Two graded vector spaces, finite in each degree, the first zero in large degrees, whose tensor
products with one non-zero finite graded space are isomorphic, are isomorphic.

* `FoamCat.nonempty_linearEquiv_of_pi_shift`: the cancellation, the space given by the degrees
  of a basis.
-/

universe u v v'

namespace FoamCat

/-- A function that vanishes at large integers and whose translates by a finite non-empty family
add up to zero is zero. -/
theorem eq_zero_of_sum_translate {B : Type*} [Fintype B] [Nonempty B] (d : B → ℤ) {h : ℤ → ℤ}
    {N : ℤ} (hN : ∀ j, N < j → h j = 0) (hsum : ∀ j, ∑ b, h (j - d b) = 0) (j : ℤ) : h j = 0 := by
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  suffices H : ∀ t : ℕ, ∀ j, N - t < j → h j = 0 from H ((N - j).toNat + 1) j (by omega)
  intro t
  induction t with
  | zero => exact fun j hj => hN j (by simpa using hj)
  | succ t ih =>
    intro j hj
    by_cases hlt : N - t < j
    · exact ih j hlt
    have hterm : ∀ b, h (j + d b₀ - d b) = if d b = d b₀ then h j else 0 := fun b => by
      split
      · next e => rw [e, add_sub_cancel_right]
      · next e =>
        have := lt_of_le_of_ne (hb₀ b (Finset.mem_univ b)) e
        exact ih _ (by omega)
    have key := hsum (j + d b₀)
    simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at key
    refine (mul_eq_zero.1 key).resolve_left ?_
    exact_mod_cast Finset.card_ne_zero.2 ⟨b₀, by simp⟩

variable {k : Type u} [Field k] {f : ℤ → ModuleCat.{v} k} {g : ℤ → ModuleCat.{v'} k}

/-- **Cancellation of shifts.**  If in each degree the sums of translates of two graded spaces by
one finite non-empty family are isomorphic, the first being finite-dimensional and zero in large
degrees, then the spaces are isomorphic. -/
theorem nonempty_linearEquiv_of_pi_shift {B : Type} [Fintype B] [Nonempty B] (d : B → ℤ)
    [∀ j, Module.Finite k (f j)] {N : ℤ} (hN : ∀ j, N < j → Subsingleton (f j))
    (e : ∀ j, Nonempty ((∀ b, f (j - d b)) ≃ₗ[k] ∀ b, g (j - d b))) (j : ℤ) :
    Nonempty (f j ≃ₗ[k] g j) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hfin : ∀ j, Module.Finite k (g j) := fun j => by
    obtain ⟨e⟩ := e (j + d b₀)
    have : Module.Finite k (∀ b, g (j + d b₀ - d b)) := Module.Finite.equiv e
    have hj := Module.Finite.of_surjective
      (LinearMap.proj b₀ : (∀ b, g (j + d b₀ - d b)) →ₗ[k] g (j + d b₀ - d b₀))
      (LinearMap.proj_surjective _)
    rwa [add_sub_cancel_right] at hj
  have hrank : ∀ j, ∑ b, (Module.finrank k (f (j - d b)) : ℤ) =
      ∑ b, (Module.finrank k (g (j - d b)) : ℤ) := fun j => by
    obtain ⟨e⟩ := e j
    have he := e.finrank_eq
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at he
    exact_mod_cast he
  have hf0 : ∀ j, N < j → Module.finrank k (f j) = 0 := fun j hj =>
    haveI := hN j hj
    Module.finrank_zero_of_subsingleton
  obtain ⟨bmin, -, hbmin⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  obtain ⟨bmax, -, hbmax⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hg0 : ∀ j, N + d bmax - d bmin < j → Module.finrank k (g j) = 0 := fun j hj => by
    have h := hrank (j + d bmin)
    rw [Finset.sum_eq_zero (s := Finset.univ) fun b _ => by
      rw [hf0 _ (by have := hbmax b (Finset.mem_univ b); omega), Nat.cast_zero]] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Int.natCast_nonneg _).1 h.symm bmin
      (Finset.mem_univ _)
    rw [add_sub_cancel_right] at this
    exact_mod_cast this
  have hdiff := eq_zero_of_sum_translate d
    (h := fun j => (Module.finrank k (f j) : ℤ) - Module.finrank k (g j))
    (N := max N (N + d bmax - d bmin))
    (fun j hj => by rw [hf0 j (by omega), hg0 j (by omega), sub_self])
    (fun j => by rw [Finset.sum_sub_distrib, hrank j, sub_self]) j
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩

end FoamCat
