/-
Lemmas only: homotopies for all truncations give one homotopy over a finite field.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Convolve
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# One homotopy from those of the truncations

The rectangles that wind at most `N` times about the basepoint need their own family for each `N`.
So the counts give, for each `N`, a null homotopy in the multiplicities up to `N`.  Over finite
coefficients these have a limit along an ultrafilter, a null homotopy in every multiplicity, with
no more entries than they had.

## Main results

* `FloerTheory.SignedRectangles.exists_homotopy_of_truncations`: the limit.
* `FloerTheory.SignedRectangles.finrank_folded_le_add_of_truncations`: the inequality.
-/

open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels Filter Module

noncomputable section

namespace FloerTheory.SignedRectangles

variable {K : Type*} [Field K] [Finite K] {A B C : Type*}
  {cA : A → A → ℤ → K} {cB : B → B → ℤ → K} {cC : C → C → ℤ → K}

/-- **The limit of the homotopies.**  A property of one entry that all of them have is kept. -/
theorem exists_homotopy_of_truncations [Finite A] [Finite C] {f : A → B → ℤ → K} {g : B → C → ℤ → K}
    (h : ℕ → A → C → ℤ → K)
    (hh : ∀ (N : ℕ) x y (n : ℤ), 0 ≤ n → n ≤ N →
      convolve f g x y n = convolve (h N) cC x y n + convolve cA (h N) x y n) :
    ∃ h' : A → C → ℤ → K, (∀ x y n, ∃ N, h' x y n = h N x y n) ∧
      ∀ x y n, 0 ≤ n → convolve f g x y n = convolve h' cC x y n + convolve cA h' x y n := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ u : A × C × ℤ, ∃ a, ∀ᶠ N in U, h N u.1 u.2.1 u.2.2 = a := fun u => by
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun N => h N u.1 u.2.1 u.2.2)
    refine ⟨a, ?_⟩
    have h' : {a} ∈ U.map fun N => h N u.1 u.2.1 u.2.2 := by rw [ha]; exact rfl
    exact h'
  choose a ha using hlim
  refine ⟨fun x y n => a (x, y, n), fun x y n => (ha (x, y, n)).exists.imp fun N hN => hN.symm,
    fun x y n hn => ?_⟩
  have hge : ∀ᶠ N : ℕ in U, n ≤ N := Filter.Eventually.filter_mono
    (Ultrafilter.of_le atTop) <| (eventually_ge_atTop n.toNat).mono fun N hN =>
      (Int.self_le_toNat n).trans (by exact_mod_cast hN)
  obtain ⟨N, hN, hA, hC⟩ := (hge.and ((eventually_all.2 fun p : A =>
      (Finset.Icc 0 n).eventually_all.2 fun k _ => ha (p, y, n - k)).and
    (eventually_all.2 fun p : C => (Finset.Icc 0 n).eventually_all.2 fun k _ => ha (x, p, k)))).exists
  rw [hh N x y n hn hN]
  simp only [convolve]
  congr 1
  · exact finsum_congr fun p => Finset.sum_congr rfl fun k hk => congrArg (· * _) (hC p k hk)
  · exact finsum_congr fun p => Finset.sum_congr rfl fun k hk => congrArg _ (hA p k hk)

/-- **The inequality from truncations**: chain maps, a homotopy up to each multiplicity and the
triangular shape at multiplicity zero bound the folded homology of the middle complex. -/
theorem finrank_folded_le_add_of_truncations [Fintype A] [Fintype B] [Fintype C]
    {MA : A → ℤ} {MB : B → ℤ} {MC : C → ℤ}
    (hA : IsGradedBy cA MA) (hB : IsGradedBy cB MB) (hC : IsGradedBy cC MC)
    (posA : ∀ x y n, n < 0 → cA x y n = 0) (posB : ∀ x y n, n < 0 → cB x y n = 0)
    (posC : ∀ x y n, n < 0 → cC x y n = 0)
    (sqA : ∀ v, foldedDifferential cA (foldedDifferential cA v) = 0)
    (sqB : ∀ v, foldedDifferential cB (foldedDifferential cB v) = 0)
    (f : A → B → ℤ → K) (g : B → C → ℤ → K) (h : ℕ → A → C → ℤ → K)
    (hf : ∀ x y n, 0 ≤ n → convolve f cB x y n = convolve cA f x y n)
    (hg : ∀ x y n, 0 ≤ n → convolve g cC x y n = convolve cB g x y n)
    (hh : ∀ (N : ℕ) x y (n : ℤ), 0 ≤ n → n ≤ N →
      convolve f g x y n = convolve (h N) cC x y n + convolve cA (h N) x y n)
    (e : A ⊕ C ≃ B) (r : A ⊕ C → A ⊕ C → Prop) [IsStrictOrder (A ⊕ C) r]
    (f_diag : ∀ x, f x (e (Sum.inl x)) 0 ≠ 0)
    (f_low : ∀ x z, z ≠ x → f x (e (Sum.inl z)) 0 ≠ 0 → r (Sum.inl z) (Sum.inl x))
    (g_diag : ∀ y, g (e (Sum.inr y)) y 0 ≠ 0)
    (g_low : ∀ y z, z ≠ y → g (e (Sum.inr y)) z 0 ≠ 0 → r (Sum.inr z) (Sum.inr y))
    (d_low : ∀ y x, cB (e (Sum.inr y)) (e (Sum.inl x)) 0 ≠ 0 → r (Sum.inl x) (Sum.inr y))
    (h_low : ∀ N x y, h N x y 0 ≠ 0 → r (Sum.inr y) (Sum.inl x)) :
    finrank K (LinearMap.ker (foldedDifferential cB)) +
        finrank K (LinearMap.range (foldedDifferential cA)) +
          finrank K (LinearMap.range (foldedDifferential cC)) ≤
      finrank K (LinearMap.ker (foldedDifferential cA)) +
        finrank K (LinearMap.ker (foldedDifferential cC)) +
          finrank K (LinearMap.range (foldedDifferential cB)) := by
  obtain ⟨h', hval, hnull⟩ := exists_homotopy_of_truncations h hh
  refine InfinityTriangle.finrank_folded_le_add_of_convolve hA hB hC posA posB posC sqA sqB f g h'
    hf hg hnull e r f_diag f_low g_diag g_low d_low fun x y hxy => ?_
  obtain ⟨N, hN⟩ := hval x y 0
  exact h_low N x y (hN ▸ hxy)

end FloerTheory.SignedRectangles

end
