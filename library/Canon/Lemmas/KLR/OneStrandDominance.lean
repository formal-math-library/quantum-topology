import Canon.KLR.StendhalDominance
import Canon.Lemmas.KLR.OneStrandNonzero

/-!
# One red strand and one black strand: the dominance preorder

For one red strand and one black strand with label `i`, there are two Stendhal triples: the
black strand is on the right of the red strand (`oneRight lam i`) or on its left
(`oneLeft lam i`).

* `StendhalTriple.oneRight_le_oneLeft`, `oneLeft_le_oneRight_iff`, `oneRight_lt_oneLeft`: the
  first triple is below the second in the dominance preorder, and strictly below unless `-α i`
  is a sum of simple roots.
* `StendhalTriple.not_oneLeft_lt`, `not_lt_oneRight`: nothing is strictly above the second
  triple or strictly below the first.
* `StendhalAlgebra.idem_mul_dot_pow_ne_zero_of_one`: the straight diagrams with dots are not
  zero in `T̃^λ`.
-/

universe u v w

namespace KLR

namespace StendhalTriple

variable {I : Type u} {X : Type w} [AddCommGroup X] (α : I → X) (lam : Fin 1 → I → ℕ) (i : I)

variable {lam i} in
/-- For one red strand and one black strand, a triple whose black strand is on the left of the
red strand is `oneLeft lam i`. -/
theorem eq_oneLeft {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 ≠ 0) :
    s = oneLeft lam i := by
  have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine ext (Subsingleton.elim _ _) (OrderHom.ext _ _ (funext fun m => ?_))
  rw [Subsingleton.elim m 0]
  have h1 := (s.kappa 0).2
  have h2 : ((s.kappa 0 : Fin _) : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
  simp only [Multiset.card_singleton] at h1
  exact Fin.ext (show ((s.kappa 0 : Fin _) : ℕ) = 1 by omega)

/-- There is only one black strand. -/
theorem strand_eq_of_one (a b : Fin (Multiset.card ({i} : Multiset I))) : a = b :=
  Fin.ext (by
    have h1 := a.2
    have h2 := b.2
    simp only [Multiset.card_singleton] at h1 h2
    omega)

/-- With the black strand on the right of the red strand, no simple root is counted. -/
theorem leftRootSum_oneRight (m : Fin 1) : (oneRight lam i).leftRootSum α m = 0 :=
  Finset.sum_eq_zero fun _ ha => absurd (Finset.mem_filter.1 ha).2 (Fin.not_lt_zero _)

/-- With the black strand on the left of the red strand, its simple root is counted. -/
theorem leftRootSum_oneLeft (m : Fin 1) : (oneLeft lam i).leftRootSum α m = α i := by
  have h : ∀ a : Fin (Multiset.card ({i} : Multiset I)),
      a.castSucc < (oneLeft lam i).kappa m := fun a => by
    have h1 := a.2
    simp only [Multiset.card_singleton] at h1
    show (a : ℕ) < 1
    omega
  rw [leftRootSum, Finset.filter_true_of_mem fun a _ => h a]
  exact Fintype.sum_eq_single (oneRight_step (lam := lam) (i := i)).strand
    fun a ha => absurd (strand_eq_of_one i a _) ha

/-- The triple with the black strand on the right of the red strand is below the triple with
the black strand on its left. -/
theorem oneRight_le_oneLeft :
    (dominancePreorder α lam).le ⟨{i}, oneRight lam i⟩ ⟨{i}, oneLeft lam i⟩ := fun m => by
  show (oneLeft lam i).leftRootSum α m - (oneRight lam i).leftRootSum α m ∈ _
  rw [leftRootSum_oneLeft, leftRootSum_oneRight, sub_zero]
  exact AddSubmonoid.subset_closure (Set.mem_range_self i)

/-- The triple with the black strand on the left of the red strand is below the triple with the
black strand on its right exactly when `-α i` is a sum of simple roots. -/
theorem oneLeft_le_oneRight_iff :
    (dominancePreorder α lam).le ⟨{i}, oneLeft lam i⟩ ⟨{i}, oneRight lam i⟩ ↔
      -α i ∈ AddSubmonoid.closure (Set.range α) := by
  have h : ∀ m : Fin 1,
      (oneRight lam i).leftRootSum α m - (oneLeft lam i).leftRootSum α m = -α i := fun m => by
    rw [leftRootSum_oneLeft, leftRootSum_oneRight, zero_sub]
  exact ⟨fun h' => h 0 ▸ h' 0, fun h' m => (h m).symm ▸ h'⟩

/-- When `-α i` is not a sum of simple roots, the triple with the black strand on the left of
the red strand is strictly above the triple with the black strand on its right. -/
theorem oneRight_lt_oneLeft (hα : -α i ∉ AddSubmonoid.closure (Set.range α)) :
    (dominancePreorder α lam).lt ⟨{i}, oneRight lam i⟩ ⟨{i}, oneLeft lam i⟩ :=
  ⟨oneRight_le_oneLeft α lam i, fun h => hα ((oneLeft_le_oneRight_iff α lam i).1 h)⟩

/-- No triple is strictly above the triple with the black strand on the left of the red
strand. -/
theorem not_oneLeft_lt (t : StendhalTriple lam ({i} : Multiset I)) :
    ¬ (dominancePreorder α lam).lt ⟨{i}, oneLeft lam i⟩ ⟨{i}, t⟩ := by
  intro h
  by_cases ht : t.kappa 0 = 0
  · rw [eq_oneRight ht] at h
    exact h.2 (oneRight_le_oneLeft α lam i)
  · rw [eq_oneLeft ht] at h
    exact h.2 h.1

/-- When `-α i` is a sum of simple roots, no triple is strictly above the triple with the black
strand on the right of the red strand. -/
theorem not_oneRight_lt (hα : -α i ∈ AddSubmonoid.closure (Set.range α))
    (t : StendhalTriple lam ({i} : Multiset I)) :
    ¬ (dominancePreorder α lam).lt ⟨{i}, oneRight lam i⟩ ⟨{i}, t⟩ := by
  intro h
  by_cases ht : t.kappa 0 = 0
  · rw [eq_oneRight ht] at h
    exact h.2 h.1
  · rw [eq_oneLeft ht] at h
    exact h.2 ((oneLeft_le_oneRight_iff α lam i).2 hα)

/-- No triple is strictly below the triple with the black strand on the right of the red
strand. -/
theorem not_lt_oneRight (t : StendhalTriple lam ({i} : Multiset I)) :
    ¬ (dominancePreorder α lam).lt ⟨{i}, t⟩ ⟨{i}, oneRight lam i⟩ := by
  intro h
  by_cases ht : t.kappa 0 = 0
  · rw [eq_oneRight ht] at h
    exact h.2 h.1
  · rw [eq_oneLeft ht] at h
    exact h.2 (oneRight_le_oneLeft α lam i)

end StendhalTriple

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) (i : I)

/-- For one red strand and one black strand, over a nontrivial ring, the straight diagram with
`n` dots is not zero in `T̃^λ`. -/
theorem idem_mul_dot_pow_ne_zero_of_one [Nontrivial k]
    (a : Fin (Multiset.card ({i} : Multiset I))) (s : StendhalTriple lam ({i} : Multiset I))
    (n : ℕ) : idem Q lam s * dot Q lam a s ^ n ≠ 0 := by
  have h : ∀ n : ℕ, matrixRep Q lam (KLRAlgebra.toPolynomial Q i)
      (idem Q lam s * dot Q lam a s ^ n) =
        Matrix.single (s.kappa 0) (s.kappa 0) (Polynomial.X ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, matrixRep_idem, toPolynomial_idem, pow_zero]
    | succ n ih =>
      have hd : KLRAlgebra.toPolynomial Q i (KLRAlgebra.dot Q a s.seq) = Polynomial.X := by
        simp [KLRAlgebra.toPolynomial]
      rw [pow_succ, ← mul_assoc, map_mul, ih, matrixRep_dot, hd,
        Matrix.single_mul_single_same, pow_succ]
  intro h0
  have h1 := congrArg (fun x => matrixRep Q lam (KLRAlgebra.toPolynomial Q i) x
    (s.kappa 0) (s.kappa 0)) h0
  simp only [h n, Matrix.single_apply_same, map_zero, Matrix.zero_apply] at h1
  exact (Polynomial.monic_X_pow n).ne_zero h1

end StendhalAlgebra

end KLR
