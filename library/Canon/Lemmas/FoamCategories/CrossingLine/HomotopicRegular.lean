import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-!
# A regular sequence acting null-homotopically makes a complex exact

Let `D` raise by one the degree of the elements of a free module `ι → R` with a basis that has
degrees, `D ∘ D = 0`, and let `g₀, …, g_{d-1}` be a regular sequence of `R`, each member of which
acts null-homotopically. Then `D` is exact in the degrees less than `d`: if `D x` vanishes modulo
the first members, the next one times `x` is `D y` modulo them, so `y` is a cycle modulo one member
more, a boundary modulo it by induction on the degree, and the member cancels.

## Main results

* `FoamCat.Koszul.exists_eq_of_homotopic_regular`.
-/

namespace FoamCat

namespace Koszul

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (deg : ι → ℕ) {d : ℕ}

/-- A linear map keeps the vectors with entries in an ideal. -/
theorem apply_mem_of_forall_mem (I : Ideal R) (f : (ι → R) →ₗ[R] (ι → R)) {x : ι → R}
    (hx : ∀ j, x j ∈ I) (j : ι) : f x j ∈ I := by
  classical
  rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Submodule.sum_mem I fun l _ => ?_
  rw [← mul_one (x l), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (hx l)

/-- **Exactness below the length of a regular sequence that acts null-homotopically.** Modulo the
first `p` members of the sequence a cycle in a degree less than `d - p` is a boundary. -/
theorem exists_sub_mem_of_homotopic_regular (D : (ι → R) →ₗ[R] (ι → R))
    (hD : ∀ i x, (∀ j, deg j ≠ i → x j = 0) → ∀ j, deg j ≠ i + 1 → D x j = 0)
    (hDD : ∀ x, D (D x) = 0) (g : Fin d → R)
    (hreg : ∀ r a, g r * a ∈ Ideal.span (g '' {s | s < r}) → a ∈ Ideal.span (g '' {s | s < r}))
    (H : Fin d → (ι → R) →ₗ[R] (ι → R))
    (hH : ∀ r i x, (∀ j, deg j ≠ i → x j = 0) → ∀ j, deg j + 1 ≠ i → H r x j = 0)
    (hgH : ∀ r x, g r • x = H r (D x) + D (H r x)) :
    ∀ i p : ℕ, p + i < d → ∀ x : ι → R, (∀ j, deg j ≠ i → x j = 0) →
      (∀ j, D x j ∈ Ideal.span (g '' {s : Fin d | s.val < p})) →
      ∃ y : ι → R, (∀ j, deg j + 1 ≠ i → y j = 0) ∧
        ∀ j, x j - D y j ∈ Ideal.span (g '' {s : Fin d | s.val < p}) := by
  classical
  intro i
  induction i with
  | zero =>
    intro p hp x hx hDx
    refine ⟨0, fun j _ => rfl, fun j => ?_⟩
    rw [map_zero, Pi.zero_apply, sub_zero]
    have h0 : H ⟨p, by omega⟩ x = 0 := funext fun l => hH _ 0 x hx l (Nat.succ_ne_zero _)
    refine hreg ⟨p, by omega⟩ (x j) ?_
    have := congrFun (hgH ⟨p, by omega⟩ x) j
    rw [h0, map_zero, add_zero, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact apply_mem_of_forall_mem _ _ hDx j
  | succ i ih =>
    intro p hp x hx hDx
    set r : Fin d := ⟨p, by omega⟩
    set I := Ideal.span (g '' {s : Fin d | s.val < p})
    have hset : g '' {s : Fin d | s.val < p + 1} = insert (g r) (g '' {s : Fin d | s.val < p}) := by
      rw [← Set.image_insert_eq]
      refine congrArg (g '' ·) (Set.ext fun s => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, r, Fin.ext_iff]
      omega
    have hI : ∀ a, a ∈ Ideal.span (g '' {s : Fin d | s.val < p + 1}) ↔
        ∃ c, ∃ e ∈ I, a = c * g r + e := fun a => by
      rw [hset]
      exact Ideal.mem_span_insert
    -- the homotopy takes `x` to a cycle modulo one member more
    have hxy : ∀ j, g r * x j - D (H r x) j ∈ I := fun j => by
      have := congrFun (hgH r x) j
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
      rw [this, add_sub_cancel_right]
      exact apply_mem_of_forall_mem I _ hDx j
    obtain ⟨w, hw, hw'⟩ := ih (p + 1) (by omega) (H r x)
      (fun j hj => hH r (i + 1) x hx j (by omega)) fun j => by
        refine (hI _).mpr ⟨x j, -(g r * x j - D (H r x) j), neg_mem (hxy j), ?_⟩
        ring
    choose c e he hce using fun j => (hI _).mp (hw' j)
    let y : ι → R := fun j => if deg j = i then c j else 0
    have hy : ∀ j, deg j + 1 ≠ i + 1 → y j = 0 := fun j hj => if_neg (by omega)
    refine ⟨y, hy, fun j => ?_⟩
    -- `D (H x)` is the member times `D y`, modulo the others
    have hdiff : ∀ l, H r x l - D w l - g r * y l ∈ I := fun l => by
      by_cases hl : deg l = i
      · rw [show y l = c l from if_pos hl, hce l]
        ring_nf
        exact he l
      · rw [hH r (i + 1) x hx l (by omega), show y l = 0 from if_neg hl, mul_zero, sub_zero]
        rw [show D w l = 0 from ?_, sub_zero]
        · exact I.zero_mem
        cases i with
        | zero =>
          rw [show w = 0 from funext fun l' => hw l' (Nat.succ_ne_zero _), map_zero,
            Pi.zero_apply]
        | succ m => exact hD m w (fun l' hl' => hw l' (by omega)) l hl
    refine hreg r _ ?_
    have h1 := apply_mem_of_forall_mem I D (x := H r x - D w - g r • y) hdiff j
    rw [map_sub, map_sub, hDD, sub_zero, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := I.add_mem (hxy j) h1
    rwa [show g r * x j - D (H r x) j + (D (H r x) j - g r * D y j) =
      g r * (x j - D y j) by ring] at h2

/-- **A regular sequence of length `d` that acts null-homotopically** on a complex of free modules
makes it exact in the degrees less than `d`. -/
theorem exists_eq_of_homotopic_regular (D : (ι → R) →ₗ[R] (ι → R))
    (hD : ∀ i x, (∀ j, deg j ≠ i → x j = 0) → ∀ j, deg j ≠ i + 1 → D x j = 0)
    (hDD : ∀ x, D (D x) = 0) (g : Fin d → R)
    (hreg : ∀ r a, g r * a ∈ Ideal.span (g '' {s | s < r}) → a ∈ Ideal.span (g '' {s | s < r}))
    (H : Fin d → (ι → R) →ₗ[R] (ι → R))
    (hH : ∀ r i x, (∀ j, deg j ≠ i → x j = 0) → ∀ j, deg j + 1 ≠ i → H r x j = 0)
    (hgH : ∀ r x, g r • x = H r (D x) + D (H r x)) {i : ℕ} (hi : i < d) {x : ι → R}
    (hx : ∀ j, deg j ≠ i → x j = 0) (hDx : D x = 0) :
    ∃ y : ι → R, (∀ j, deg j + 1 ≠ i → y j = 0) ∧ D y = x := by
  obtain ⟨y, hy, h⟩ := exists_sub_mem_of_homotopic_regular deg D hD hDD g hreg H hH hgH i 0
    (by omega) x hx fun j => by simp [hDx]
  refine ⟨y, hy, funext fun j => ?_⟩
  have h' := h j
  simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Ideal.span_empty,
    Ideal.mem_bot] at h'
  exact (sub_eq_zero.mp h').symm

end Koszul

end FoamCat
