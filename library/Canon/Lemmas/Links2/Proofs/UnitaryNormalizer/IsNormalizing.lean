import Canon.Lemmas.Subfactor.Normalizer.Basic
import Canon.Published2.UnitaryNormalizer

/-!
# Unitaries that normalise the first level of a tower

`Subfactor.Normalizer.IsNormalizing T m` says that `m` is a unitary of `T 1` that conjugates `T 0`
into itself. The normaliser `Published2.unitaryNormalizer (T 0) (T 1)` asks that `T 0` is mapped onto
itself.

* `Published2.Links.UnitaryNormalizer.mem_iff_isNormalizing`: a unitary lies in the normaliser exactly
  when it and its inverse are normalising, for all subalgebras.
* `Published2.Links.UnitaryNormalizer.isNormalizing_iff`: in the tower of an irreducible inclusion the
  normalising elements are exactly the elements of the normaliser.
-/

namespace Published2.Links.UnitaryNormalizer

open Subfactor Subfactor.Normalizer

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B}

/-- For all subalgebras `T 0` and `T 1`, a unitary lies in the normaliser of `T 0` in `T 1` exactly
when the unitary and its inverse are normalising in the sense of the proofs. -/
theorem mem_iff_isNormalizing (u : unitary B) :
    u ∈ unitaryNormalizer (T 0) (T 1) ↔ IsNormalizing T (u : B) ∧ IsNormalizing T (star (u : B)) := by
  have hu : star (u : B) * u = 1 := Unitary.coe_star_mul_self u
  have hu' : (u : B) * star (u : B) = 1 := Unitary.coe_mul_star_self u
  constructor
  · intro h
    refine ⟨⟨h.1, hu, hu', fun n hn => (h.2 _).1 ?_⟩,
      ⟨star_mem h.1, by rwa [star_star], by rwa [star_star], fun n hn => ?_⟩⟩
    · rw [Unitary.conjStarAlgAut_apply]
      have : (u : B) * (star (u : B) * n * u) * star (u : B) = n := by
        rw [mul_assoc (star (u : B)), ← mul_assoc, hu', one_mul, mul_assoc, hu', mul_one]
      rwa [this]
    · rw [star_star]
      exact (h.2 n).2 hn
  · rintro ⟨h, h'⟩
    refine ⟨h.mem, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have := h.conj_mem _ hx
      rw [Unitary.conjStarAlgAut_apply] at this
      have e : star (u : B) * (u * x * star (u : B)) * u = x := by
        rw [mul_assoc (u : B), ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
      rwa [e] at this
    · have := h'.conj_mem _ hx
      rwa [star_star] at this

/-- In the algebraic Jones tower of an irreducible inclusion `T 0 ⊆ T 1`, the normalising elements of
the proofs are exactly the elements of the normaliser of `T 0` in `T 1`. -/
theorem isNormalizing_iff {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (h : IsAlgebraicJonesTower T e tr)
    (hirr : ∀ x ∈ T 1, (∀ n ∈ T 0, n * x = x * n) → ∃ c : ℂ, x = c • (1 : B)) (m : B) :
    IsNormalizing T m ↔ ∃ u ∈ unitaryNormalizer (T 0) (T 1), (u : B) = m := by
  constructor
  · intro hm
    exact ⟨⟨m, hm.isometry, hm.coisometry⟩, (mem_iff_isNormalizing _).2 ⟨hm, hm.inv h hirr⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ((mem_iff_isNormalizing u).1 hu).1

end Published2.Links.UnitaryNormalizer
