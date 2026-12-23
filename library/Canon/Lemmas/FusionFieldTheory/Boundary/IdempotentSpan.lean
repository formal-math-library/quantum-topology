/-
Spanning a ring by the products of two split semisimple algebras.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Products of two semisimple algebras inside a third

Over an algebraically closed field a finite-dimensional semisimple algebra has matrix units. A
pairing of two such algebras into a third which respects products and sends pairs of non-zero
idempotents to non-zero elements sends the pairs of matrix units to independent elements, linearity
playing no role. So if the third algebra is no bigger than their tensor product, the pairing spans
it.

* `FusionFieldTheory.Boundary.span_range_eq_top_of_idempotents`: **the span.**
-/

open Module

noncomputable section

namespace FusionFieldTheory.Boundary

variable {k : Type*} [Field k] {E E' R : Type*} [Ring E] [Ring E'] [Ring R] [Algebra k R]

/-- Matrix units of a semisimple algebra over an algebraically closed field: as many as the
dimension, each cut out from all of them by two corners and dividing a non-zero idempotent. -/
theorem exists_corners [IsAlgClosed k] [Algebra k E] [FiniteDimensional k E]
    [IsSemisimpleRing E] :
    ∃ (ι : Type) (_ : Fintype ι) (u r p q : ι → E),
      Fintype.card ι = finrank k E ∧ (∀ α β, β ≠ α → p α * u β * q α = 0) ∧
      (∀ α, p α * u α * q α = u α) ∧ (∀ α, u α * r α = p α) ∧
      ∀ α, IsIdempotentElem (p α) ∧ p α ≠ 0 := by
  classical
  obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k E
  let M := Π i, Matrix (Fin (d i)) (Fin (d i)) k
  let s (i : Fin n) (a b : Fin (d i)) : M := Pi.single i (Matrix.single a b 1)
  have hne : ∀ (i : Fin n) (a b : Fin (d i)), s i a b ≠ 0 := fun i a b h => by
    have h1 := congrFun (congrFun (congrFun h i) a) b
    simp [s] at h1
    exact one_ne_zero h1
  have hmul : ∀ (i : Fin n) (a b c : Fin (d i)), s i a b * s i b c = s i a c := fun i a b c => by
    change Pi.single i _ * Pi.single i _ = _
    rw [← Pi.single_mul, Matrix.single_mul_single_same, one_mul]
  refine ⟨Σ i, Fin (d i) × Fin (d i), inferInstance, fun x => e.symm (s x.1 x.2.1 x.2.2),
    fun x => e.symm (s x.1 x.2.2 x.2.1), fun x => e.symm (s x.1 x.2.1 x.2.1),
    fun x => e.symm (s x.1 x.2.2 x.2.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_eq]
    simp [finrank_pi_fintype, finrank_matrix]
  · rintro ⟨i, a, b⟩ ⟨j, c, c'⟩ h
    rw [← map_mul, ← map_mul, EmbeddingLike.map_eq_zero_iff]
    funext m
    simp only [s, Pi.mul_apply]
    rcases eq_or_ne m i with rfl | hm
    · rcases eq_or_ne m j with rfl | hj
      · have : a ≠ c ∨ c' ≠ b := by
          by_contra! h'
          exact h (by rw [h'.1, h'.2])
        simp only [Pi.single_eq_same]
        rcases this with h' | h'
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ h', zero_mul]; rfl
        · rw [mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h', mul_zero]; rfl
      · simp [Pi.single_eq_of_ne hj]
    · simp [Pi.single_eq_of_ne hm]
  · intro x
    rw [← map_mul, ← map_mul, hmul, hmul]
  · intro x
    rw [← map_mul, hmul]
  · exact fun x => ⟨(map_mul e.symm _ _).symm.trans (congrArg e.symm (hmul _ _ _ _)),
      fun h => hne _ _ _ ((EmbeddingLike.map_eq_zero_iff).1 h)⟩

/-- **The span.** A pairing of two semisimple algebras over an algebraically closed field which
respects products and sends pairs of non-zero idempotents to non-zero elements spans an algebra of
at most the product of their dimensions. -/
theorem span_range_eq_top_of_idempotents [IsAlgClosed k] [Algebra k E] [FiniteDimensional k E]
    [IsSemisimpleRing E] [Algebra k E'] [FiniteDimensional k E'] [IsSemisimpleRing E']
    [FiniteDimensional k R] (Φ : E → E' → R) (h₀ : ∀ f, Φ 0 f = 0) (h₀' : ∀ e, Φ e 0 = 0)
    (hmul : ∀ e f e' f', Φ e f * Φ e' f' = Φ (e * e') (f * f'))
    (hne : ∀ e f, IsIdempotentElem e → IsIdempotentElem f → e ≠ 0 → f ≠ 0 → Φ e f ≠ 0)
    (hdim : finrank k R ≤ finrank k E * finrank k E') :
    Submodule.span k (Set.range fun x : E × E' => Φ x.1 x.2) = ⊤ := by
  classical
  obtain ⟨ι, _, u, r, p, q, hcard, hzero, hcorner, hr, hp⟩ := exists_corners (k := k) (E := E)
  obtain ⟨ι', _, u', r', p', q', hcard', hzero', hcorner', hr', hp'⟩ :=
    exists_corners (k := k) (E := E')
  have hind : LinearIndependent k fun x : ι × ι' => Φ (u x.1) (u' x.2) := by
    refine Fintype.linearIndependent_iff.2 fun c hc α => ?_
    have h := congrArg (fun z => Φ (p α.1) (p' α.2) * z * Φ (q α.1) (q' α.2)) hc
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hmul, mul_zero,
      zero_mul] at h
    rw [Finset.sum_eq_single α, hcorner, hcorner'] at h
    · have h' := congrArg (· * Φ (r α.1) (r' α.2)) h
      simp only [smul_mul_assoc, hmul, hr, hr', zero_mul] at h'
      exact (smul_eq_zero.1 h').resolve_right
        (hne _ _ (hp _).1 (hp' _).1 (hp _).2 (hp' _).2)
    · rintro β - hβ
      rcases ne_or_eq β.1 α.1 with h₁ | h₁
      · rw [hzero _ _ h₁, h₀, smul_zero]
      · rw [hzero' _ _ fun h₂ => hβ (Prod.ext h₁ h₂), h₀', smul_zero]
    · simp
  refine top_unique (le_of_eq_of_le (hind.span_eq_top_of_card_eq_finrank' ?_).symm
    (Submodule.span_mono ?_))
  · refine le_antisymm hind.fintype_card_le_finrank ?_
    rwa [Fintype.card_prod, hcard, hcard']
  · rintro _ ⟨x, rfl⟩
    exact ⟨(u x.1, u' x.2), rfl⟩

end FusionFieldTheory.Boundary
