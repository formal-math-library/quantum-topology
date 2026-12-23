/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.UpperClusterAlgebra.Isolated
import Canon.Lemmas.Surface.DartPattern.SurfaceType

/-!
# Muller's criterion for seeds with coefficients in a semifield

If the exchange matrix has a source or sink with a neighbour, the two variables generate the unit
ideal, so an element lies in the cluster algebra as soon as it does after freezing either of them.
By induction on the number of unfrozen labels the elements that are Laurent polynomials in every
cluster lie in the cluster algebra. In contrast to `Cluster.QuantumSeed` there is no compatible pair
and hence no condition on the rank.

## Main results

* `FurtherTheorems.UpperClusterAlgebra.mem_frozenAlgebra_of_criterion`
-/

namespace FurtherTheorems.UpperClusterAlgebra

open ClusterAlgebra Cluster Cluster.SemifieldSeed

universe u

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}
  {S T : SemifieldSeed P F ι}

/-- A chain of mutations of the part of the exchange matrix at the labels in `s` is followed by
mutations of the seed. -/
theorem exists_reachableIn_submatrix (S : SemifieldSeed P F ι) {A : Matrix s s ℤ}
    (h : Relation.ReflTransGen (fun X Y : Matrix s s ℤ => ∃ i, Y = matrixMutation id X i)
      (S.B.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))) A) :
    ∃ T, ReachableIn s S T ∧ T.B.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) = A := by
  induction h with
  | refl => exact ⟨S, .refl s S, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    obtain ⟨T, hT, rfl⟩ := ih
    refine ⟨T.mutate i, hT.trans (reachableIn_mutate T i.2), ?_⟩
    exact Surface.DartPattern.matrixMutation_submatrix (p := fun l : ι => l ∈ s) T.B i

/-- **Muller's criterion.**  Let every non-zero matrix of a class `C` have the exchange type of a
matrix with a source or sink `i` and a neighbour `j`, from which the row and column of `i`, or of
`j`, may be removed within the class.  If the part of the exchange matrix at the labels in `s` has
the exchange type of a matrix of the class, then the elements that are Laurent polynomials in every
seed reached by mutations in `s` lie in the frozen algebra. -/
theorem mem_frozenAlgebra_of_criterion
    (C : ∀ (n : Type u) [Fintype n] [DecidableEq n], Matrix n n ℤ → Prop)
    (hC : ∀ (n : Type u) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ), C n A → A ≠ 0 →
      ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m) (A' : Matrix m m ℤ) (i j : m),
        SameExchangeType A A' ∧ A' i j ≠ 0 ∧
        ((∀ l, 0 ≤ A' l i) ∨ (∀ l, A' l i ≤ 0)) ∧
        C {l // l ≠ i} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))) ∧
        C {l // l ≠ j} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))))
    {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ} (hA : C n A)
    (s : Finset ι) (S : SemifieldSeed P F ι)
    (hS : SameExchangeType A (S.B.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)))) {z : F}
    (hz : ∀ T, ReachableIn s S T → z ∈ T.laurentRing) : z ∈ frozenAlgebra s S := by
  induction hN : s.card using Nat.strong_induction_on generalizing s S n A with
  | _ N ih =>
    subst hN
    by_cases hA0 : A = 0
    · have h0 := hS.eq_zero hA0
      exact mem_frozenAlgebra_of_isolated s S
        (fun i hi j hj => congrFun (congrFun h0 ⟨i, hi⟩) ⟨j, hj⟩) hz
    obtain ⟨m, _, _, A', i, j, hAA', hij, hsink, hCi, hCj⟩ := hC n A hA hA0
    obtain ⟨e, he⟩ := hS.symm.trans hAA'
    have h1 := reflTransGen_matrixMutation_reindex e.symm he
    rw [show Matrix.reindex e.symm e.symm (Matrix.reindex e e
      (S.B.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)))) =
        S.B.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι)) by ext a b; simp] at h1
    obtain ⟨T, hT, hTB⟩ := exists_reachableIn_submatrix S h1
    have hB : ∀ a b : s, T.B a b = A' (e a) (e b) := fun a b => congrFun (congrFun hTB a) b
    refine hT.frozenAlgebra_le ?_
    have hz' : ∀ U, ReachableIn s T U → z ∈ U.laurentRing := fun U hU => hz U (hT.trans hU)
    -- one label less
    have key : ∀ k : m, C {l // l ≠ k} (A'.submatrix (fun l => (l : m)) (fun l => (l : m))) →
        ∃ N : ℕ, T.x (e.symm k) ^ N * z ∈ frozenAlgebra s T := fun k hk => by
      refine exists_pow_mul_mem_frozenAlgebra (ih _
        (Finset.card_erase_lt_of_mem (e.symm k).2) hk (s.erase (e.symm k)) T ?_
        (fun U hU => hz' U (hU.mono (Finset.erase_subset _ _))) rfl)
      refine Surface.DartPattern.sameExchangeType_of_bijective
        (fun l => ⟨(e.symm l.1 : ι), Finset.mem_erase.2
          ⟨fun h => l.2 (e.symm.injective (Subtype.ext h)), (e.symm l.1).2⟩⟩) ⟨?_, ?_⟩ _ _ ?_
      · intro a b hab
        exact Subtype.ext (e.symm.injective (Subtype.ext (Subtype.mk.inj hab)))
      · rintro ⟨a, ha⟩
        obtain ⟨hne, ha⟩ := Finset.mem_erase.1 ha
        exact ⟨⟨e ⟨a, ha⟩, fun h => hne (by simp [← h])⟩, by simp⟩
      · intro a b
        simp [hB]
    obtain ⟨a, ha⟩ := key i hCi
    obtain ⟨b, hb⟩ := key j hCj
    have hx : ∀ l, T.x l ∈ frozenAlgebra s T := fun l => (ReachableIn.refl s T).x_mem l
    obtain ⟨u, hu, w, hw, huw⟩ := exists_mul_add_mul_eq_one T (e.symm i).2
      (j := e.symm j) (fun h => hij (by simpa [hB] using B_eq_zero_comm T h))
      (hsink.imp (fun h l hl => by rw [hB ⟨l, hl⟩ (e.symm i)]; simpa using h _)
        fun h l hl => by rw [hB ⟨l, hl⟩ (e.symm i)]; simpa using h _) (e.symm j).2
    have hcop : IsCoprime (⟨_, hx (e.symm i)⟩ : frozenAlgebra s T) ⟨_, hx (e.symm j)⟩ :=
      ⟨⟨u, hu⟩, ⟨w, hw⟩, Subtype.ext huw⟩
    obtain ⟨u', w', h2⟩ := hcop.pow (m := a) (n := b)
    have h3 : (u' : F) * T.x (e.symm i) ^ a + w' * T.x (e.symm j) ^ b = 1 :=
      congrArg Subtype.val h2
    rw [← one_mul z, ← h3, add_mul, mul_assoc, mul_assoc]
    exact add_mem (mul_mem u'.2 ha) (mul_mem w'.2 hb)

end FurtherTheorems.UpperClusterAlgebra
