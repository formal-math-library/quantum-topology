/-
The twists at several boxes of a link, each iterated.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Function.Iterate

/-!
# Twists at several boxes

Boxes with disjoint images may be twisted independently, each any number of times: this is a
bijection of the manifold which carries the link to a link, and a box that is not twisted is still
a box of the twisted link.

## Main definitions

* `Kirby.CrossingCircle.twistsMap`: the twists.

## Main results

* `Kirby.CrossingCircle.exists_twistsLink`: the twisted links.
* `Kirby.CrossingCircle.isBox_twistsLink`: their boxes.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

variable {ι : Type*} {M : Type*}

open Classical in
/-- The twist of each box `Φ j`, iterated `p j` times. -/
def twistsMap (Φ : ι → ℝ × ℂ → M) (p : ι → ℕ) (x : M) : M :=
  if h : ∃ j, x ∈ Φ j '' window then (twistMap (Φ h.choose))^[p h.choose] x else x

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {a b : ι → Fin n} {Φ : ι → ℝ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Out of the boxes nothing moves. -/
theorem twistsMap_of_notMem {p : ι → ℕ} {x : M} (hx : ∀ j, x ∉ Φ j '' window) :
    twistsMap Φ p x = x :=
  dif_neg fun ⟨j, hj⟩ => hx j hj

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- In a box the twist of that box alone acts. -/
theorem twistsMap_of_mem (hd : Pairwise (Disjoint on fun j => Φ j '' window)) (p : ι → ℕ) {x : M}
    {j : ι} (hx : x ∈ Φ j '' window) : twistsMap Φ p x = (twistMap (Φ j))^[p j] x := by
  have h : ∃ k, x ∈ Φ k '' window := ⟨j, hx⟩
  obtain rfl : h.choose = j :=
    by_contra fun hne => disjoint_left.1 (hd hne) h.choose_spec hx
  rw [twistsMap, dif_pos h]

variable (h : ∀ j, IsBox L (a j) (b j) (Φ j))
include h

/-- Iterated twists keep their box. -/
theorem iterate_twistMap_mem (j : ι) (m : ℕ) {x : M} (hx : x ∈ Φ j '' window) :
    (twistMap (Φ j))^[m] x ∈ Φ j '' window :=
  Nat.rec hx (fun m ih => by
    rw [iterate_succ_apply']
    exact (h j).twistMap_mem_image_window ih) m

variable (hd : Pairwise (Disjoint on fun j => Φ j '' window))
include hd

/-- A point is in a box exactly when its image is. -/
theorem twistsMap_mem_iff (p : ι → ℕ) (x : M) (j : ι) :
    twistsMap Φ p x ∈ Φ j '' window ↔ x ∈ Φ j '' window := by
  by_cases hx : ∃ k, x ∈ Φ k '' window
  · obtain ⟨k, hk⟩ := hx
    rw [twistsMap_of_mem hd p hk]
    have hk' := iterate_twistMap_mem h k (p k) hk
    rcases eq_or_ne j k with rfl | hne
    · exact iff_of_true hk' hk
    · exact iff_of_false (fun e => disjoint_left.1 (hd hne) e hk')
        fun e => disjoint_left.1 (hd hne) e hk
  · rw [twistsMap_of_notMem fun k hk => hx ⟨k, hk⟩]

/-- The twists are injective. -/
theorem twistsMap_injective (p : ι → ℕ) : Injective (twistsMap Φ p) := fun x y e => by
  by_cases hx : ∃ k, x ∈ Φ k '' window
  · obtain ⟨k, hk⟩ := hx
    have hy := (twistsMap_mem_iff h hd p y k).1 (e ▸ (twistsMap_mem_iff h hd p x k).2 hk)
    rw [twistsMap_of_mem hd p hk, twistsMap_of_mem hd p hy] at e
    exact (h k).bijective_twistMap.1.iterate _ e
  · have hy : ∀ k, y ∉ Φ k '' window := fun k hk =>
      hx ⟨k, (twistsMap_mem_iff h hd p x k).1 (e ▸ (twistsMap_mem_iff h hd p y k).2 hk)⟩
    rwa [twistsMap_of_notMem fun k hk => hx ⟨k, hk⟩, twistsMap_of_notMem hy] at e

/-- The crossing circles stay. -/
theorem twistsMap_of_mem_crossingCircle (p : ι → ℕ) {j : ι} {x : M}
    (hx : x ∈ Φ j '' crossingCircle) : twistsMap Φ p x = x := by
  rw [twistsMap_of_mem hd p (image_mono (crossingCircle_subset_core.trans core_subset_window) hx)]
  exact iterate_fixed ((h j).twistMap_of_mem_crossingCircle hx) _

/-- One more twist at a box. -/
theorem twistMap_twistsMap [DecidableEq ι] (p : ι → ℕ) (k : ι) (x : M) :
    twistMap (Φ k) (twistsMap Φ p x) = twistsMap Φ (update p k (p k + 1)) x := by
  by_cases hk : x ∈ Φ k '' window
  · rw [twistsMap_of_mem hd p hk, twistsMap_of_mem hd _ hk, update_self, iterate_succ_apply']
  rw [twistMap, if_neg fun e => hk ((twistsMap_mem_iff h hd p x k).1 e)]
  by_cases hx : ∃ j, x ∈ Φ j '' window
  · obtain ⟨j, hj⟩ := hx
    rw [twistsMap_of_mem hd p hj, twistsMap_of_mem hd _ hj,
      update_of_ne fun e : j = k => hk (e ▸ hj)]
  · rw [twistsMap_of_notMem fun j hj => hx ⟨j, hj⟩, twistsMap_of_notMem fun j hj => hx ⟨j, hj⟩]

/-- **The twists carry the link to a link.** -/
theorem exists_twistsLink [Finite ι] [T2Space M] (p : ι → ℕ) :
    ∃ L' : Knot.Link (𝓡 3) M n, ∀ c t, L' c t = twistsMap Φ p (L c t) := by
  classical
  have := Fintype.ofFinite ι
  induction hs : ∑ j, p j generalizing p with
  | zero =>
    refine ⟨L, fun c t => ?_⟩
    by_cases hx : ∃ j, L c t ∈ Φ j '' window
    · obtain ⟨j, hj⟩ := hx
      rw [twistsMap_of_mem hd p hj, Finset.sum_eq_zero_iff.1 hs j (Finset.mem_univ j)]
      rfl
    · exact (twistsMap_of_notMem fun j hj => hx ⟨j, hj⟩).symm
  | succ s ih =>
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne s.succ_ne_zero)
    set p' := update p k (p k - 1) with hp'
    obtain ⟨L₁, hL₁⟩ := ih p' (by
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ k) p (p k - 1)
      have h2 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
      rw [← Finset.erase_eq] at h1
      rw [hp', h1]
      omega)
    obtain ⟨L', hL'⟩ := (h k).exists_twistedLink_of_notMem (L₁ := L₁) fun c t e => by
      rw [hL₁] at e
      exact (h k).notMem_crossingCircle c t
        (twistsMap_injective h hd p' ((twistsMap_of_mem_crossingCircle h hd p' e).trans rfl) ▸ e)
    refine ⟨L', fun c t => ?_⟩
    rw [hL', hL₁, twistMap_twistsMap h hd]
    congr
    rw [hp', update_self, update_idem, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk),
      update_eq_self]

/-- **A box that the twists fix stays a box.** -/
theorem isBox_twistsLink {p : ι → ℕ} {L' : Knot.Link (𝓡 3) M n}
    (hL' : ∀ c t, L' c t = twistsMap Φ p (L c t)) {a' b' : Fin n} {Φ' : ℝ × ℂ → M}
    (h' : IsBox L a' b' Φ') (hfix : ∀ x ∈ Φ' '' window, twistsMap Φ p x = x) :
    IsBox L' a' b' Φ' := by
  refine ⟨h'.contMDiffOn, h'.injOn, h'.bijective, fun c t q hq e => ?_, ?_, ?_⟩
  · rw [hL', ← hfix _ (mem_image_of_mem _ hq)] at e
    exact h'.inter c t q hq (twistsMap_injective h hd p e)
  · obtain ⟨s, r, hr, e⟩ := h'.segment_one
    refine ⟨s, r, hr, fun u hu => ?_⟩
    rw [hL', ← e u hu, hfix _ (mem_image_of_mem _ ⟨hu, by simp⟩)]
  · obtain ⟨s, r, hr, e⟩ := h'.segment_neg_one
    refine ⟨s, r, hr, fun u hu => ?_⟩
    rw [hL', ← e u hu, hfix _ (mem_image_of_mem _ ⟨hu, by simp⟩)]

omit h [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A box which is not twisted is fixed. -/
theorem twistsMap_eq_self_of_zero {p : ι → ℕ} {k : ι} (hk : p k = 0) {x : M}
    (hx : x ∈ Φ k '' window) : twistsMap Φ p x = x := by
  rw [twistsMap_of_mem hd p hx, hk]
  rfl

omit hd h [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A box apart from all the others is fixed. -/
theorem twistsMap_eq_self_of_disjoint (p : ι → ℕ) {Φ' : ℝ × ℂ → M}
    (hΦ' : ∀ j, Disjoint (Φ j '' window) (Φ' '' window)) {x : M} (hx : x ∈ Φ' '' window) :
    twistsMap Φ p x = x :=
  twistsMap_of_notMem fun j hj => disjoint_left.1 (hΦ' j) hj hx

/-- A twist at a box apart from all the others commutes with the twists. -/
theorem twistMap_twistsMap_comm (p : ι → ℕ) {a' b' : Fin n} {Φ' : ℝ × ℂ → M}
    (h' : IsBox L a' b' Φ') (hΦ' : ∀ j, Disjoint (Φ j '' window) (Φ' '' window)) (x : M) :
    twistMap Φ' (twistsMap Φ p x) = twistsMap Φ p (twistMap Φ' x) := by
  by_cases hx : x ∈ Φ' '' window
  · rw [twistsMap_eq_self_of_disjoint p hΦ' hx,
      twistsMap_eq_self_of_disjoint p hΦ' (h'.twistMap_mem_image_window hx)]
  rw [show twistMap Φ' x = x from if_neg hx, twistMap, if_neg]
  intro e
  exact hx (twistsMap_injective h hd p (twistsMap_eq_self_of_disjoint p hΦ' e) ▸ e)

end Kirby.CrossingCircle

end
