/-
Arcs of a rose near a junction.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseEmbedded

/-!
# Arcs of a rose near a junction

An arc of a rose that passes through a junction cannot go further along a loop than its height
allows.

## Main results

* `FurtherProofs.ContactClass.rose_mem_of_forall_mem`: such an arc stays near the junction.
-/

open Set
open scoped Real

namespace FurtherProofs.ContactClass

/-- **A rose near a junction.**  An arc through a junction on which the height stays in the set `I`
lies in the set `U` if each loop leaves `I` before it leaves `U`, at both of its ends. -/
theorem rose_mem_of_forall_mem {X : Type*} {m : ℕ} [NeZero m] {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1 / 2) {w : X} {F : ZMod m → ℝ → X} {t : ZMod m → ℝ → ℝ}
    (h0 : ∀ i, F i 0 = w ∧ t i 0 = 0) (h1 : ∀ i, F i 1 = w ∧ t i 1 = 0) {U : Set X} {I : Set ℝ}
    (hx : ∀ i, ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo x 1, (∀ u ∈ Icc 0 x ∪ Icc x' 1, F i u ∈ U) ∧
      t i x ∉ I ∧ t i x' ∉ I) {a b : ℝ} {k : ℤ} (hk : 2 * π * k / m ∈ Icc a b)
    (hI : ∀ u ∈ Icc a b, rose r t u ∈ I) {u : ℝ} (hu : u ∈ Icc a b) : rose r F u ∈ U := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hg : Monotone fun y : ℝ => 2 * π * y / m := fun y z h => by
    have := Real.pi_pos
    dsimp only
    gcongr
  obtain ⟨y, rfl⟩ : ∃ y, 2 * π * y / m = u := ⟨m * u / (2 * π), by field_simp⟩
  have key (l : ℤ) (hl : y - l ∈ Icc (0 : ℝ) 1) :
      rose r F (2 * π * y / m) = F l (restTime r (y - l)) := by
    simpa using rose_apply hr hr' (fun i => (h0 i).1) (fun i => (h1 i).1) l hl
  have hnot (l : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxI : t l x ∉ I) :
      ∃ v ∈ Icc (0 : ℝ) 1, restTime r v = x ∧ 2 * π * (l + v) / m ∉ Icc a b := by
    obtain ⟨v, hv, rfl⟩ := exists_restTime_eq hr hr' hx
    refine ⟨v, hv, rfl, fun h => hxI ?_⟩
    rw [← rose_apply hr hr' (fun i => (h0 i).2) (fun i => (h1 i).2) l hv]
    exact hI _ h
  rcases le_total (k : ℝ) y with hky | hky
  · obtain ⟨x, hx0, x', -, hU, hxI, -⟩ := hx k
    obtain ⟨v, hv, rfl, hv'⟩ := hnot k (Ioo_subset_Icc_self hx0) hxI
    have h : y < k + v := by
      by_contra! h
      exact hv' ⟨hk.1.trans (hg (by linarith [hv.1])), (hg h).trans hu.2⟩
    rw [key k ⟨by linarith, by linarith [hv.2]⟩]
    exact hU _ (.inl ⟨(restTime_mem hr hr' _).1, monotone_restTime hr hr' (by linarith)⟩)
  · obtain ⟨x, hx0, x', hx1, hU, -, hxI⟩ := hx (k - 1 : ℤ)
    obtain ⟨v, hv, rfl, hv'⟩ := hnot (k - 1) ⟨(hx0.1.trans hx1.1).le, hx1.2.le⟩ hxI
    have h : (k - 1 : ℤ) + v < y := by
      by_contra! h
      exact hv' ⟨hu.1.trans (hg h), (hg (by push_cast; linarith [hv.2])).trans hk.2⟩
    push_cast at h
    rw [key (k - 1) ⟨by push_cast; linarith [hv.1], by push_cast; linarith⟩]
    exact hU _ (.inr ⟨monotone_restTime hr hr' (by push_cast; linarith), (restTime_mem hr hr' _).2⟩)

end FurtherProofs.ContactClass
