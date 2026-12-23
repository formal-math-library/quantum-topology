import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.RingTheory.Idempotents

/-!
# Positive frames of graded algebras

A positive frame of a graded algebra is a decomposition of the unit into orthogonal idempotents
`e i` of degree `0`, with integers `t i`, such that the corners `e i A e i` are scalars in degree
`0` and a non-zero element of `e i A e j` of degree `n` has `0 ≤ n + t j - t i`, with equality
only for invertible elements. In terms of the projective modules `A e i`, suitably shifted: there
are no maps of negative degree, and in degree `0` only isomorphisms and scalars.

* `Submodule.HasPositiveFrame`: there is a positive frame.
* `Submodule.HasPositiveFrame.map`: a positive frame descends along a homomorphism that is onto
  in every degree.
-/

universe u v w

namespace Submodule

variable {k : Type u} [CommSemiring k] {A : Type v} [Semiring A] [Algebra k A]

/-- The graded algebra has a positive frame: finitely many orthogonal idempotents of degree `0`
with sum `1` and with shifts, scalar in degree `0` on the diagonal, with no elements of negative
shifted degree between them and only invertible ones in shifted degree `0`. -/
def HasPositiveFrame (𝒜 : ℤ → Submodule k A) : Prop :=
  ∃ (r : ℕ) (e : Fin r → A) (t : Fin r → ℤ),
    CompleteOrthogonalIdempotents e ∧ (∀ i, e i ∈ 𝒜 0) ∧
    (∀ i, ∀ a ∈ 𝒜 0, ∃ z : k, e i * a * e i = z • e i) ∧
    ∀ i j n, ∀ a ∈ 𝒜 n, e i * a * e j ≠ 0 → 0 ≤ n + t j - t i ∧
      (n + t j - t i = 0 → ∃ b ∈ 𝒜 (-n),
        e i * a * e j * (e j * b * e i) = e i ∧ e j * b * e i * (e i * a * e j) = e j)

/-- A positive frame descends along a homomorphism that is onto in every degree. -/
theorem HasPositiveFrame.map {B : Type w} [Semiring B] [Algebra k B] {𝒜 : ℤ → Submodule k A}
    {ℬ : ℤ → Submodule k B} (h : HasPositiveFrame 𝒜) (φ : A →ₐ[k] B)
    (hφ : ∀ n, (𝒜 n).map φ.toLinearMap = ℬ n) : HasPositiveFrame ℬ := by
  obtain ⟨r, e, t, he, h0, hs, hp⟩ := h
  have hmem : ∀ n, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, φ a = b := fun n b hb => by
    rw [← hφ n] at hb
    exact Submodule.mem_map.1 hb
  have himg : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n := fun n a ha => by
    rw [← hφ n]
    exact Submodule.mem_map_of_mem (f := φ.toLinearMap) ha
  refine ⟨r, fun i => φ (e i), t, he.map φ.toRingHom,
    fun i => himg 0 _ (h0 i), fun i b hb => ?_, fun i j n b hb hne => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hmem 0 b hb
    obtain ⟨z, hz⟩ := hs i a ha
    exact ⟨z, by rw [← map_mul, ← map_mul, hz, map_smul]⟩
  · obtain ⟨a, ha, rfl⟩ := hmem n b hb
    rw [← map_mul, ← map_mul] at hne
    obtain ⟨h1, h2⟩ := hp i j n a ha fun h' => hne (by rw [h', map_zero])
    refine ⟨h1, fun hn => ?_⟩
    obtain ⟨b, hb', h3, h4⟩ := h2 hn
    exact ⟨φ b, himg _ _ hb', by simp only [← map_mul, h3], by simp only [← map_mul, h4]⟩

end Submodule
