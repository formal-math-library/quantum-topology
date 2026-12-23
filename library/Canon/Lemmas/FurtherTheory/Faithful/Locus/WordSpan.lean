/-
The short words in an irreducible family of matrices span all matrices.
-/
import Canon.Lemmas.StatementNotions.GenusOne.AbsolutelySimple

/-!
# Short words in an irreducible family of matrices

Over an algebraically closed field the products of at most `n ^ 2` members of an irreducible family
of matrices of size `n` span all matrices.

## Main result

* `FurtherTheory.Faithful.span_words_eq_top`
-/

open Matrix Module

namespace FurtherTheory.Faithful

variable {K X : Type*} [Field K] {n : ℕ} (a : X → Matrix (Fin n) (Fin n) K)

/-- The matrices that are combinations of products of at most `k` members of the family `a`. -/
def wordSpan (k : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K ((fun l : List X => (l.map a).prod) '' {l | l.length ≤ k})

variable {a}

theorem prod_mem_wordSpan {k : ℕ} {l : List X} (hl : l.length ≤ k) :
    (l.map a).prod ∈ wordSpan a k :=
  Submodule.subset_span ⟨l, hl, rfl⟩

theorem wordSpan_mono {k m : ℕ} (h : k ≤ m) : wordSpan a k ≤ wordSpan a m :=
  Submodule.span_mono (Set.image_mono fun _ hl => le_trans hl h)

theorem mul_mem_wordSpan {k : ℕ} (x : X) {B : Matrix (Fin n) (Fin n) K} (hB : B ∈ wordSpan a k) :
    a x * B ∈ wordSpan a (k + 1) := by
  refine (Submodule.span_le (p := (wordSpan a (k + 1)).comap (LinearMap.mulLeft K (a x)))).2 ?_ hB
  rintro _ ⟨l, hl, rfl⟩
  have h : ((x :: l).map a).prod ∈ wordSpan a (k + 1) :=
    prod_mem_wordSpan (Nat.succ_le_succ hl)
  simpa using h

/-- The products of at most `k` members contain the algebra of the family when they are closed under
multiplication with its members. -/
theorem adjoin_le_wordSpan {k : ℕ} (h : wordSpan a (k + 1) ≤ wordSpan a k) :
    Subalgebra.toSubmodule (Algebra.adjoin K (Set.range a)) ≤ wordSpan a k := fun A hA => by
  have h1 : ∀ B ∈ wordSpan a k, A * B ∈ wordSpan a k := by
    induction hA using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      exact fun B hB => h (mul_mem_wordSpan x hB)
    | algebraMap r =>
      intro B hB
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hB
    | add A A' _ _ hA hA' =>
      intro B hB
      rw [add_mul]
      exact add_mem (hA B hB) (hA' B hB)
    | mul A A' _ _ hA hA' =>
      intro B hB
      rw [mul_assoc]
      exact hA _ (hA' B hB)
  simpa using h1 1 (by simpa using prod_mem_wordSpan (a := a) (l := []) (Nat.zero_le k))

/-- **The short words in an irreducible family** of matrices span all matrices. -/
theorem wordSpan_eq_top [IsAlgClosed K] (hn : 0 < n) (ha : ∀ W : Submodule K (Fin n → K),
    (∀ x, ∀ v ∈ W, a x *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) : wordSpan a (n * n) = ⊤ := by
  obtain ⟨k, hk, h⟩ : ∃ k ≤ n * n, wordSpan a (k + 1) ≤ wordSpan a k := by
    by_contra! h
    have h1 : ∀ k ≤ n * n + 1, k ≤ finrank K (wordSpan a k) := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih => exact fun hk => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          ((wordSpan_mono k.le_succ).lt_of_not_ge (h k (by omega))))
    have h2 := (h1 _ le_rfl).trans (Submodule.finrank_le _)
    simp [finrank_matrix] at h2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := Algebra.adjoin K (Set.range a)
  have h1 := StatementNotions.GenusOne.span_range_eq_top (E := K) (M := Fin n → K)
    (σ := (toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toRingEquiv.toRingHom.comp
      A.val.toRingHom) fun N hN h => (ha N fun x v hv =>
        h ⟨a x, Algebra.subset_adjoin ⟨x, rfl⟩⟩ v hv).resolve_left hN
  refine top_unique fun B _ => wordSpan_mono hk (adjoin_le_wordSpan h ?_)
  have h2 : toLinAlgEquiv' B ∈ Submodule.span K (Set.range fun C : A => toLinAlgEquiv' C.1) :=
    h1 ▸ Submodule.mem_top
  have h3 : Submodule.span K (Set.range fun C : A => toLinAlgEquiv' C.1) ≤
      (Subalgebra.toSubmodule A).map
        (toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toLinearEquiv.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨C, rfl⟩; exact ⟨C.1, C.2, rfl⟩)
  obtain ⟨C, hC, h4⟩ := h3 h2
  exact toLinAlgEquiv'.injective h4 ▸ hC

end FurtherTheory.Faithful
