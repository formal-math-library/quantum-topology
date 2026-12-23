/-
The Arf invariant by symplectic bases is the one by the majority of the values.
-/
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Canon.Lemmas.QuadraticForm.SignedCount
import Canon.FurtherNotions.Agreement.ArfInvariant
import Canon.QuadraticForm.Arf

/-!
# The two definitions of the Arf invariant agree

`QuadraticForm.arfInvariant` reads the Arf invariant of a quadratic form over `ZMod 2` off the
majority of its values.  `FurtherNotions.IsArfInvariant` computes it in a symplectic basis of the
quotient by the radical of the polar form.  On finite spaces the two are the same.

## Main results

* `LinearMap.BilinForm.exists_isSymplecticBasis`: symplectic bases exist.
* `FurtherNotions.isArfInvariant_iff`: the two definitions agree.
-/

open QuadraticMap Module

/-- **Symplectic bases exist** for each nondegenerate alternating form on a space of finite
dimension. -/
theorem LinearMap.BilinForm.exists_isSymplecticBasis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ω : LinearMap.BilinForm K V) (hω : ∀ v, ω v v = 0)
    (h : ∀ v, (∀ w, ω v w = 0) → v = 0) :
    ∃ (n : ℕ) (B : Basis (Fin n ⊕ Fin n) K V), ω.IsSymplecticBasis B := by
  obtain ⟨⟨n, hn⟩, b, hb⟩ := LinearMap.exists_symplectic_family ω hω h
  -- the vectors with an even index come first, those with an odd index come last
  let f : Fin n ⊕ Fin n → Fin (finrank K V) :=
    Sum.elim (fun i => ⟨2 * i, by omega⟩) fun i => ⟨2 * i + 1, by omega⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, by simp [hn]⟩
    rintro (i | i) (j | j) hij <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hij
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  refine ⟨n, b.reindex (Equiv.ofBijective f hf).symm, fun x y => ?_⟩
  rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, hb, Matrix.pairsMatrix_apply]
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [f, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | omega | simp

namespace FurtherNotions

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

/-- The majority of the values of a form is the sum of the products `Q (a i) * Q (b i)` over a
symplectic basis. -/
theorem arfInvariant_eq_sum {n : ℕ} {B : Basis (Fin n ⊕ Fin n) (ZMod 2) V}
    (hB : LinearMap.BilinForm.IsSymplecticBasis Q.polarBilin B) : QuadraticForm.arfInvariant Q =
      ((∑ i, Q (B (.inl i)) * Q (B (.inr i)) : ZMod 2) : WithTop (ZMod 2)) := by
  refine (QuadraticForm.majority_eq_signClass Q).trans ?_
  rw [QuadraticForm.signedCount_of_symplecticBasis Q B
    (fun i j => by simpa using hB (.inl i) (.inl j))
    (fun i j => by simpa using hB (.inr i) (.inr j))
    fun i j => by simpa [Matrix.one_apply] using hB (.inl i) (.inr j)]
  exact QuadraticForm.signClass_pos_mul_zmodTwoSign (by positivity) _

/-- **The two definitions of the Arf invariant agree.** -/
theorem isArfInvariant_iff {r : WithTop (ZMod 2)} :
    IsArfInvariant Q r ↔ r = QuadraticForm.arfInvariant Q := by
  have := Fintype.ofFinite (V ⧸ LinearMap.ker Q.polarBilin)
  by_cases h : ∀ x ∈ LinearMap.ker Q.polarBilin, Q x = 0
  · set q := Q.lift (LinearMap.ker Q.polarBilin) fun x hx => ⟨h x hx, hx⟩ with hq
    have h1 : QuadraticForm.arfInvariant q = QuadraticForm.arfInvariant Q := by
      refine (QuadraticForm.majority_eq_signClass _).trans
        (Eq.trans ?_ (QuadraticForm.majority_eq_signClass Q).symm)
      rw [QuadraticForm.signedCount_lift Q _ fun x hx => ⟨h x hx, hx⟩]
      exact (QuadraticForm.signClass_pos_mul (by exact_mod_cast Nat.card_pos) _).symm
    constructor
    · rintro (⟨_, n, B, hB, rfl⟩ | ⟨⟨x, hx, hx'⟩, -⟩)
      · exact (arfInvariant_eq_sum hB).symm.trans h1
      · exact absurd (h x hx) hx'
    · rintro rfl
      obtain ⟨n, B, hB⟩ := LinearMap.BilinForm.exists_isSymplecticBasis q.polarBilin
        (fun v => QuadraticForm.polar_self_zmodTwo q v) fun u hu => by
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
          exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.ext fun v =>
            hu (Submodule.Quotient.mk v))
      exact .inl ⟨h, n, B, hB, h1.symm.trans (arfInvariant_eq_sum hB)⟩
  · push Not at h
    obtain ⟨x, hx, hQx⟩ := h
    have h1 : QuadraticForm.arfInvariant Q = ⊤ :=
      (QuadraticForm.majority_eq_signClass Q).trans (QuadraticForm.signClass_eq_top_iff.2
        ((QuadraticForm.signedCount_eq_zero_iff Q).2
          ⟨x, fun v => LinearMap.congr_fun hx v, Fin.eq_one_of_ne_zero _ hQx⟩))
    rw [h1]
    exact ⟨Or.rec (fun ⟨h, _⟩ => absurd (h x hx) hQx) And.right, fun h => .inr ⟨⟨x, hx, hQx⟩, h⟩⟩

end FurtherNotions
