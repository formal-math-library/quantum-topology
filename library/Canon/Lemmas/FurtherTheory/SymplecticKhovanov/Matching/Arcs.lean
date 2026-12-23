import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.CollisionFold
import Canon.SymplecticKhovanov.Matching

/-!
# The arcs of a crossingless matching

The endpoints of the arcs of a crossingless matching are distinct, also while those of the first arc
come together along it.

## Main results

* `FurtherTheory.SymplecticKhovanov.injective_endpoints`
* `FurtherTheory.SymplecticKhovanov.injective_collision`
-/

open Set Function SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Topology

namespace SymplecticKhovanov.IsCrossinglessMatching

variable {n : ℕ} {δ : Fin n → ℝ → ℂ} (h : IsCrossinglessMatching δ)
include h

/-- The arcs are smooth. -/
theorem contDiff (k : Fin n) : ContDiff ℝ ∞ (δ k) :=
  (h.1 k).1

/-- The arcs do not meet themselves. -/
theorem injOn (k : Fin n) : InjOn (δ k) (Icc 0 1) :=
  (h.1 k).2.1

/-- Near their midpoints the arcs are straight. -/
theorem exists_straight (k : Fin n) :
    ∃ v : ℂ, ∀ᶠ s : ℝ in 𝓝 (1 / 2), δ k s = δ k (1 / 2) + (s - 1 / 2) * v :=
  (h.1 k).2.2.2

/-- The arcs do not meet each other. -/
theorem ne {k l : Fin n} (hkl : k ≠ l) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    δ k s ≠ δ l t := fun hst =>
  disjoint_left.1 (h.2 hkl) (mem_image_of_mem _ hs) (hst ▸ mem_image_of_mem _ ht)

end SymplecticKhovanov.IsCrossinglessMatching

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- Tuples with two more points in front have distinct members. -/
theorem injective_consPair {a b : ℂ} {ν : Fin (2 * n) → ℂ} (hab : a ≠ b) (ha : ∀ k, a ≠ ν k)
    (hb : ∀ k, b ≠ ν k) (hν : Injective ν) : Injective (consPair a b ν) := by
  refine (Fin.cons_injective_iff (n := 2 * n + 1)).2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, hν⟩⟩
  · rintro ⟨k, hk⟩
    exact Fin.cases
      (motive := fun k => (Fin.cons (α := fun _ => ℂ) b ν : Fin (2 * n + 1) → ℂ) k ≠ a)
      hab.symm (fun k => (ha k).symm) k hk
  · rintro ⟨k, hk⟩
    exact hb k hk.symm

/-- The endpoints of the first arc and of the others. -/
theorem endpoints_succ (δ : Fin (n + 1) → ℝ → ℂ) :
    endpoints δ = consPair (δ 0 0) (δ 0 1) (endpoints fun k => δ k.succ) := by
  have h : ∀ (k l : Fin (n + 1)) (a b : ℝ), k = l → a = b → δ k a = δ l b := by
    rintro k _ a _ rfl rfl
    rfl
  refine funext (Fin.cases (n := 2 * n + 1) ?_ (Fin.cases ?_ fun k => ?_))
  · exact h _ _ _ _ (Fin.ext (by simp)) (by simp)
  · exact h _ _ _ _ (Fin.ext (Nat.div_eq_of_lt (by simpa using Nat.mod_le 1 _))) (by simp)
  · exact h _ _ _ _ (Fin.ext (by simp; omega)) (by simp; omega)

/-- The points during the collision. -/
theorem collision_eq (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) : collision δ s =
    consPair (δ 0 (s / 2)) (δ 0 (1 - s / 2)) (endpoints fun k => δ k.succ) := by
  rw [collision, endpoints_succ]
  simp only [update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true, update_of_ne, zero_mul,
    add_zero, one_mul]
  congr 2
  ring

/-- The later arcs are a crossingless matching. -/
theorem isCrossinglessMatching_succ {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) :
    IsCrossinglessMatching fun k => δ k.succ :=
  ⟨fun k => h.1 k.succ, fun _ _ hkl => h.2 ((Fin.succ_injective n).ne hkl)⟩

/-- The endpoints of later arcs are not on the first one. -/
theorem ne_endpoints {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin (2 * n)) : δ 0 s ≠ endpoints (fun k => δ k.succ) k := by
  refine h.ne (Fin.succ_ne_zero _).symm hs ?_
  rcases Nat.mod_two_eq_zero_or_one k.val with h2 | h2 <;> simp [h2]

/-- **The endpoints are distinct.** -/
theorem injective_endpoints {δ : Fin n → ℝ → ℂ} (h : IsCrossinglessMatching δ) :
    Injective (endpoints δ) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [endpoints_succ]
    exact injective_consPair (fun h2 => zero_ne_one (h.injOn 0 h0 h1 h2)) (ne_endpoints h h0)
      (ne_endpoints h h1) (ih (isCrossinglessMatching_succ h))

/-- **The endpoints stay distinct** until those of the first arc collide. -/
theorem injective_collision {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Injective (collision δ s) := by
  have h0 : s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : 1 - s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [collision_eq]
  exact injective_consPair (fun h2 => by linarith [h.injOn 0 h0 h1 h2, hs.2]) (ne_endpoints h h0)
    (ne_endpoints h h1) (injective_endpoints (isCrossinglessMatching_succ h))

end FurtherTheory.SymplecticKhovanov
