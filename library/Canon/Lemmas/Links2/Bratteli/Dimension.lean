/-
The dimensions of the algebras of a tower, read off its Bratteli diagram.
-/
import Canon.Lemmas.Subfactor.BratteliVectors
import Canon.Published2.Bratteli.PathCount

/-!
# Path counts are dimensions

In a tower of finite-dimensional semisimple algebras that starts with the scalars, the simple
summand of a vertex of the Bratteli diagram is a matrix algebra whose size is the number of
ascending paths from the root to the vertex.

## Main results

* `Published2.Bratteli.exists_size_eq_pathCount`: the sizes in a tower are the path counts.
* `Published2.Bratteli.finrank_eq_finsum_sq`: the dimensions of the algebras of the tower.
-/

open Module Subfactor

namespace Published2.Bratteli

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- A sum over all points is the sum over the values of an injection if nothing else contributes. -/
theorem finsum_eq_sum_of_injective {ι : Type*} {k : ℕ} {x : Fin k → ι} (hx : Function.Injective x)
    {f : ι → ℕ} (hf : ∀ z, z ∉ Set.range x → f z = 0) : ∑ᶠ z, f z = ∑ i, f (x i) := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range hx, finsum_mem_def, Set.indicator_eq_self.2]
  exact fun z hz => by_contra fun h => hz (hf z h)

/-- There are no paths to a point that is not a vertex of the level. -/
theorem pathCount_of_notMem {ι : Type*} {V : ℕ → Set ι} (mult : ι → ι → ℕ) {n : ℕ} {y : ι}
    (hy : y ∉ V n) : pathCount V mult n y = 0 := by
  cases n <;> exact Set.indicator_of_notMem hy _

/-- In a tower that starts with the scalars, the summand of a vertex of the Bratteli diagram is a
matrix algebra whose size is the number of ascending paths to the vertex. -/
theorem exists_size_eq_pathCount [Nontrivial B] {ι : Type*} {A : ℕ → Subalgebra ℂ B}
    {V : ℕ → Set ι} {mult : ι → ι → ℕ} (h : IsBratteliDiagram A V mult) (h0 : A 0 = ⊥) (n : ℕ) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (x : Fin k → ι),
      Nonempty (A n ≃ₐ[ℂ] Π i, Matrix (Fin (a i)) (Fin (a i)) ℂ) ∧ Function.Injective x ∧
        Set.range x = V n ∧ ∀ i, a i = pathCount V mult n (x i) := by
  obtain ⟨hle, hfin, p, hp, hinj, honto, hmult⟩ := h
  -- the induction also keeps the labels of the summands
  suffices H : ∃ (k : ℕ) (a : Fin k → ℕ) (x : Fin k → ι)
      (E : A n ≃ₐ[ℂ] Π i, Matrix (Fin (a i)) (Fin (a i)) ℂ), Function.Injective x ∧
        Set.range x = V n ∧ (∀ i, p n (x i) = summandUnit E i) ∧
          ∀ i, a i = pathCount V mult n (x i) by
    obtain ⟨k, a, x, E, h1, h2, -, h3⟩ := H
    exact ⟨k, a, x, ⟨E⟩, h1, h2, h3⟩
  have labels : ∀ n, ∃ (k : ℕ) (a : Fin k → ℕ) (x : Fin k → ι)
      (E : A n ≃ₐ[ℂ] Π i, Matrix (Fin (a i)) (Fin (a i)) ℂ), Function.Injective x ∧
        Set.range x = V n ∧ (∀ i, p n (x i) = summandUnit E i) ∧ ∀ i, a i ≠ 0 := fun n => by
    have := (hfin n).1
    have := (hfin n).2
    obtain ⟨k, a, ha, ⟨E⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (A n)
    choose x hx hpx using fun i => honto n _ (isPrimitiveCentralIdempotent_summandUnit E i)
    refine ⟨k, a, x, E, fun i i' e => summandUnit_injective E ((hpx i).symm.trans
      ((congrArg (p n) e).trans (hpx i'))), ?_, hpx, fun i => (ha i).out⟩
    refine Set.Subset.antisymm (Set.range_subset_iff.2 hx) fun z hz => ?_
    obtain ⟨i, hi⟩ := exists_summandUnit_eq E (hp n z hz)
    exact ⟨i, hinj n (hx i) hz ((hpx i).trans hi)⟩
  induction n with
  | zero =>
    obtain ⟨k, a, x, E, hx, hr, hpx, ha⟩ := labels 0
    refine ⟨k, a, x, E, hx, hr, hpx, fun i => ?_⟩
    have h1 : ∑ i, a i ^ 2 = 1 := by
      rw [← finrank_eq_sum_sq E, h0, Subalgebra.finrank_bot]
    have h2 : a i ^ 2 ≤ 1 := h1 ▸ Finset.single_le_sum (f := fun i => a i ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : x i ∈ V 0 := hr ▸ Set.mem_range_self i
    rw [pathCount, Set.indicator_of_mem h3, Pi.one_apply]
    have h4 := ha i
    have h5 : a i < 2 := by nlinarith
    omega
  | succ n ih =>
    obtain ⟨k, a, x, E, hx, hr, hpx, ha⟩ := ih
    obtain ⟨l, b, y, F, hy, hs, hpy, -⟩ := labels (n + 1)
    refine ⟨l, b, y, F, hy, hs, hpy, fun j => ?_⟩
    have hyj : y j ∈ V (n + 1) := hs ▸ Set.mem_range_self j
    have h1 := size_eq_sum E (hle n) F (m := fun i j => mult (x i) (y j)) (fun i j e he hei => by
      rw [← hpy]
      exact hmult n (x i) (hr ▸ Set.mem_range_self i) (y j) (hs ▸ Set.mem_range_self j) e he
        (by rw [hpx, hei])) j
    rw [pathCount, Set.indicator_of_mem hyj, finsum_eq_sum_of_injective hx fun z hz => ?_, h1]
    · exact Finset.sum_congr rfl fun i _ => by rw [ha]
    · rw [pathCount_of_notMem mult (hr ▸ hz), zero_mul]

/-- The dimension of the algebra of level `n` in a tower that starts with the scalars is the sum of
the squares of the numbers of ascending paths to the vertices of the level. -/
theorem finrank_eq_finsum_sq [Nontrivial B] {ι : Type*} {A : ℕ → Subalgebra ℂ B} {V : ℕ → Set ι}
    {mult : ι → ι → ℕ} (h : IsBratteliDiagram A V mult) (h0 : A 0 = ⊥) (n : ℕ) :
    finrank ℂ (A n) = ∑ᶠ x, pathCount V mult n x ^ 2 := by
  obtain ⟨k, a, x, ⟨E⟩, hx, hr, ha⟩ := exists_size_eq_pathCount h h0 n
  rw [finrank_eq_sum_sq E, finsum_eq_sum_of_injective hx fun z hz => ?_]
  · exact Finset.sum_congr rfl fun i _ => by rw [ha]
  · rw [pathCount_of_notMem mult (hr ▸ hz), zero_pow two_ne_zero]

end Published2.Bratteli
