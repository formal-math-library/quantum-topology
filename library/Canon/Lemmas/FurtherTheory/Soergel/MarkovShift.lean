import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Soergel.LinkInvariance

/-!
# The shift between the homologies of two words with one closure

The triply graded homologies of two braid words whose braids close to equivalent links agree up to
a shift of the three gradings.  The shift is found from the numbers of strands and the exponent
sums: only a positive stabilisation moves the first and the last grading.

## Main results

* `FurtherTheory.exists_tripleHomology_equiv_of_equivalent`.
-/

open scoped Manifold
open Soergel

namespace FurtherTheory

/-- **The shift between two words with one closure.**  If the braids of two words, on `n` and `n'`
strands with exponent sums `e` and `e'`, have equivalent closures, then `n' + e'` and `n + e` differ
by `2 c` and the triply graded homology in degree `(i, p, l)` of the first is that of the second in
degree `(i + c, p + n - n', l + c)`. -/
theorem exists_tripleHomology_equiv_of_equivalent (k : Type) [CommRing k] {n n' m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool)) (hn : 0 < n) (hn' : 0 < n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    ∃ c : ℤ, n' + Multiplicative.toAdd (Braid.BraidGroup.exponentSum n'
        (Braid.BraidGroup.mk n' (FreeGroup.mk w'))) =
      n + Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
        (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 2 * c ∧
      ∀ i p l : ℤ, Nonempty (tripleHomology (rouquierEH k n w) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k n' w') (i + c) (p + n - n') (l + c)) := by
  let e : (Σ n, List (Fin (n - 1) × Bool)) → ℤ := fun x =>
    x.1 + Multiplicative.toAdd (Braid.BraidGroup.exponentSum x.1
      (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2)))
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => ∃ c : ℤ, e y = e x + 2 * c ∧ ∀ i p l : ℤ,
      Nonempty (tripleHomology (rouquierEH k x.1 x.2) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k y.1 y.2) (i + c) (p + x.1 - y.1) (l + c))
  have hzero : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)), e ⟨n, w⟩ = e ⟨n, w'⟩ →
      (∀ i p l : ℤ, Nonempty (tripleHomology (rouquierEH k n w) i p l ≃ₗ[k]
        tripleHomology (rouquierEH k n w') i p l)) → R ⟨n, w⟩ ⟨n, w'⟩ := fun n w w' he hww' =>
    ⟨0, by rw [he, mul_zero, add_zero], fun i p l => by
      rw [add_zero, add_zero, add_sub_cancel_right]
      exact hww' i p l⟩
  have hR : Equivalence R := by
    refine ⟨fun x => hzero x.1 x.2 x.2 rfl fun i p l => ⟨LinearEquiv.refl _ _⟩, ?_, ?_⟩
    · rintro x y ⟨c, hc, hxy⟩
      refine ⟨-c, by rw [hc]; ring, fun i p l => ?_⟩
      have f := hxy (i + -c) (p + y.1 - x.1) (l + -c)
      rw [neg_add_cancel_right, neg_add_cancel_right, sub_add_cancel, add_sub_cancel_right] at f
      exact f.elim fun f => ⟨f.symm⟩
    · rintro x y z ⟨c, hc, hxy⟩ ⟨c', hc', hyz⟩
      refine ⟨c + c', by rw [hc', hc]; ring, fun i p l => ?_⟩
      obtain ⟨f₁⟩ := hxy i p l
      have f₂ := hyz (i + c) (p + x.1 - y.1) (l + c)
      rw [add_assoc i, add_assoc l, sub_add_cancel] at f₂
      exact f₂.elim fun f₂ => ⟨f₁.trans f₂⟩
  refine Braid.rel_of_markovEquiv R hR (fun n w w' hww' => hzero n w w' ?_ fun i p l =>
    BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
      (homotopyEquivalent_rouquierEH_of_mk_eq k n w w' hww') i p l)
    (fun n w₁ w₂ => hzero n _ _ ?_ fun i p l => tripleHomology_rouquierEH_append_comm w₁ w₂ i p l)
    (fun n hn w b => ?_) w w' (Braid.markovEquiv_of_equivalent_closures hn hn' hK hK' h)
  · simp only [e, hww']
  · simp only [e, Braid.BraidGroup.toAdd_exponentSum_mk, List.countP_append]
    push_cast
    ring
  · cases b
    · refine ⟨0, ?_, fun i p l => ?_⟩
      · simp only [e, Braid.BraidGroup.toAdd_exponentSum_mk, List.countP_cons, List.countP_map]
        simp [Function.comp_def]
        ring
      · rw [add_zero, add_zero, show p + ((n + 1 : ℕ) : ℤ) - n = p + 1 by push_cast; ring]
        exact nonempty_tripleHomology_rouquierEH_stabilisation_neg n hn w i p l
    · refine ⟨-1, ?_, fun i p l => ?_⟩
      · simp only [e, Braid.BraidGroup.toAdd_exponentSum_mk, List.countP_cons, List.countP_map]
        simp [Function.comp_def]
        ring
      · rw [show p + ((n + 1 : ℕ) : ℤ) - n = p + 1 by push_cast; ring]
        exact nonempty_tripleHomology_rouquierEH_stabilisation_pos n hn w i p l

end FurtherTheory
