import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ElementsSegal

/-!
# Completeness of the k-fold bar construction

Let `A` be an additive commutative monoid in which a sum is zero only if its first summand is.
Then every slice of the k-fold bar construction of `A` in one direction is a complete Segal
space: it is the nerve of a monoid, a power of `A`, in which only zero is invertible.  So the
bar construction is a complete k-fold Segal space, a model of the k-fold delooping of `A` as
an `(∞, k)`-category.

## Main results

* `HigherCat.isCompleteSegalSpace_bar_slice`: the slices are complete Segal spaces.
* `HigherCat.bar_isCompleteNFoldSegal`: the bar construction is a complete k-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ} {A : Type u} [AddCommMonoid A]

/-- At place `i` the slice functor sends a face map of the `2`-simplex to itself. -/
theorem sliceFunctor_map_δ_val_self (i : Fin k) (m : Fin k → SimplexCategory) (a : Fin 3)
    (v : Fin (((sliceFunctor i m).obj ⦋1⦌ i).len + 1)) (x : Fin 2) (hx : (v : ℕ) = x) :
    ((((sliceFunctor i m).map (SimplexCategory.δ a)) i).toOrderHom v : ℕ) =
      ((SimplexCategory.δ a).toOrderHom x : ℕ) := by
  have hv : (v : ℕ) < (⦋1⦌ : SimplexCategory).len + 1 := hx ▸ x.2
  rw [sliceFunctor_map_val_self i m _ v hv]
  have e : (⟨v, hv⟩ : Fin ((⦋1⦌ : SimplexCategory).len + 1)) = x := Fin.ext hx
  rw [e]

/-- If a sum in `A` is zero only if its first summand is, every slice of the bar construction
of `A` in one direction is a complete Segal space: a `2`-simplex whose long edge is labelled
by zero has its two short edges labelled by zero. -/
theorem isCompleteSegalSpace_bar_slice (hA : ∀ a b : A, a + b = 0 → a = 0) (i : Fin k)
    (m : Fin k → SimplexCategory) : IsCompleteSegalSpace ((bar k A).slice i m) := by
  have hS := barSet_slice_isStrictSegal A i m
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ
    ((sliceFunctor i m).op ⋙ barSet k A : SSet.{u}) fun t ⟨v, hv⟩ => ⟨v, ?_⟩
  apply Subtype.ext
  funext p q
  refine (barSet_slice_σ_apply i m v p q).trans (Eq.symm ?_)
  have hl1 : ((sliceFunctor i m).obj ⦋1⦌ i).len = 1 := by
    rw [sliceFunctor_len, if_pos rfl]
  have hl2 : ((sliceFunctor i m).obj ⦋2⦌ i).len = 2 := by
    rw [sliceFunctor_len, if_pos rfl]
  have hv' : ∀ p q, t.1
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) = 0 :=
    fun p q => (congrArg
      (fun z : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋1⦌) => z.1 p q) hv).symm.trans
        (barSet_slice_σ_apply i m v p q)
  show t.1 (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p)
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q) = 0
  by_cases hdeg : q i ≤ p i
  · exact t.2.1 _ _
      ⟨i, (((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) i).toOrderHom.monotone hdeg⟩
  · have hlt : (p i : ℕ) < q i := not_le.1 hdeg
    have hq2 : (q i : ℕ) < 1 + 1 := lt_of_lt_of_eq (q i).2 (congrArg (· + 1) hl1)
    have hp0 : (p i : ℕ) = ((0 : Fin 2) : ℕ) := by
      show (p i : ℕ) = 0
      omega
    have hq1 : (q i : ℕ) = ((1 : Fin 2) : ℕ) := by
      show (q i : ℕ) = 1
      omega
    let z : Fin (((sliceFunctor i m).obj ⦋2⦌ i).len + 1) := ⟨1, by omega⟩
    have e1 : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p =
        GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p := by
      funext j
      apply Fin.ext
      by_cases hj : j = i
      · subst hj
        exact (sliceFunctor_map_δ_val_self j m 2 (p j) 0 hp0).trans
          (sliceFunctor_map_δ_val_self j m 1 (p j) 0 hp0).symm
      · exact (sliceFunctor_map_val_of_ne i m _ hj _).trans
          (sliceFunctor_map_val_of_ne i m _ hj _).symm
    have e2 : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q =
        Function.update
          (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) i z := by
      funext j
      apply Fin.ext
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact sliceFunctor_map_δ_val_self j m 2 (q j) 1 hq1
      · rw [Function.update_of_ne hj]
        exact (sliceFunctor_map_val_of_ne i m _ hj _).trans
          (sliceFunctor_map_val_of_ne i m _ hj _).symm
    have hpz : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p i ≤ z := by
      have := sliceFunctor_map_δ_val_self i m 1 (p i) 0 hp0
      show (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p i : ℕ) ≤ 1
      exact this.le.trans (Nat.zero_le 1)
    have hzq : z ≤ GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q i := by
      have := sliceFunctor_map_δ_val_self i m 1 (q i) 1 hq1
      show 1 ≤ (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q i : ℕ)
      exact (Nat.le_succ 1).trans this.ge
    rw [e1, e2]
    exact hA _ _ ((t.2.2 i _ _ z hpz hzq).symm.trans (hv' p q))

/-- If a sum in `A` is zero only if its first summand is, the k-fold bar construction of `A`
is a complete k-fold Segal space. -/
theorem bar_isCompleteNFoldSegal (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsCompleteNFoldSegal (bar k A) :=
  ⟨bar_isNFoldSegal A, bar_kanComplex A, fun i _ => isCompleteSegalSpace_bar_slice hA i _⟩

end HigherCat
