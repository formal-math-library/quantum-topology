/-
Graded complexes with one tower and the cycles at its top.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.OneTowerMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.TowerTop

/-!
# Cycles at the top of a tower

In a graded complex whose homology is one tower up to torsion the homogeneous cycles of the highest
degree among those that are not torsion span the homology modulo torsion and multiples of the
variable.

## Main definitions

* `FurtherProofs.FloerNaturality.IsTowerTop`: the cycles at the top.

## Main results

* `FurtherProofs.FloerNaturality.exists_isTowerTop`: their degree is the correction term.
* `FurtherProofs.FloerNaturality.IsTowerTop.exists_sub_smul_mem`: they span the top.
-/

open FloerAnalysis HeegaardFloer HeegaardFloer.Involutive HeegaardFloer.Involutive.LocalMap
open HeegaardFloer.InvolutiveCone HeegaardFloer.PolynomialHomology FloerTheory.InvolutiveCobordism
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {k l : ℤ}
  {a b : B →₀ ZMod 2}

variable (U δ gr k a) in
/-- The cycle `a` of degree `k` is at the top of a tower. -/
structure IsTowerTop : Prop where
  /-- It is a cycle. -/
  cycle : δ a = 0
  /-- It has the degree `k`. -/
  mem : a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}
  /-- No power of the variable makes it a boundary. -/
  notMem (n : ℕ) : (U ^ n) a ∉ LinearMap.range δ
  /-- There is none of a higher degree. -/
  le {l : ℤ} {b : B →₀ ZMod 2} : δ b = 0 → b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = l} →
    (∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ) → l ≤ k

/-- **The correction term** is the degree of the cycles at the top. -/
theorem exists_isTowerTop (h : Commute U δ) {c d : ℚ} (hd : IsCorrectionTerm U δ gr c d) :
    ∃ (k : ℤ) (a : B →₀ ZMod 2), IsTowerTop U δ gr k a ∧ d = k + c := by
  have hiff : ∀ {b : B →₀ ZMod 2} {hb : δ b = 0}, (∀ n : ℕ, (Polynomial.X ^ n : Polynomial (ZMod 2))
      • cycleClass h b hb ≠ 0) ↔ ∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ := fun {b hb} =>
    forall_congr' fun n => by rw [pow_smul_cycleClass, Ne, cycleClass_eq_zero]
  obtain ⟨⟨k, v, hv, hn, rfl⟩, hmax⟩ := hd
  obtain ⟨a, ha, hak, rfl⟩ := exists_of_mem_piece h hv
  refine ⟨k, a, ⟨ha, hak, hiff.1 hn, fun {l b} hb hbs hn => ?_⟩, rfl⟩
  exact_mod_cast (add_le_add_iff_right c).1
    (hmax ⟨l, cycleClass h b hb, cycleClass_mem_piece h hbs, hiff.2 hn, rfl⟩)

/-- Low cycles when the variable commutes with the differential. -/
theorem mem_lowCycles_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {U δ : Module.End (ZMod 2) M} (h : Commute U δ) {v : M} :
    v ∈ lowCycles U δ ↔ δ v = 0 ∧ ∃ (n : ℕ) (w : M), δ w = 0 ∧
      (U ^ n) (v - U w) ∈ LinearMap.range δ := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span hv⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact hv
  | zero => exact ⟨map_zero δ, 0, 0, map_zero δ, by simp⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨h0, n, w, hw, hv⟩ := hv
    obtain ⟨h0', n', w', hw', hv'⟩ := hv'
    refine ⟨by rw [map_add, h0, h0', add_zero], n + n', w + w', by rw [map_add, hw, hw', add_zero],
      ?_⟩
    rw [map_add U, add_sub_add_comm, map_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, Module.End.mul_apply]
      exact pow_apply_mem_range h n' hv
    · rw [pow_add, Module.End.mul_apply]
      exact pow_apply_mem_range h n hv'
  | smul r v _ hv =>
    obtain ⟨h0, n, w, hw, hv⟩ := hv
    refine ⟨by rw [map_smul, h0, smul_zero], n, r • w, by rw [map_smul, hw, smul_zero], ?_⟩
    rw [map_smul U, ← smul_sub, map_smul]
    exact Submodule.smul_mem _ r hv

/-- Cycles that a power of the variable makes boundaries are low. -/
theorem mem_lowCycles_of_pow_mem {n : ℕ} (hn : (U ^ n) b ∈ LinearMap.range δ) (hb : δ b = 0) :
    b ∈ lowCycles U δ :=
  Submodule.subset_span ⟨hb, n, 0, map_zero δ, by rwa [map_zero, sub_zero]⟩

open Classical in
/-- A homogeneous element is its part of that degree. -/
theorem filter_eq_self (ha : a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) :
    (a.filter fun x => gr x = k) = a :=
  (Finsupp.filter_eq_self_iff _ _).2 fun _ hx => ha (Finsupp.mem_support_iff.2 hx)

open Classical in
/-- The part of one degree is homogeneous. -/
theorem filter_mem_supported (a : B →₀ ZMod 2) (k : ℤ) :
    (a.filter fun x => gr x = k) ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k} :=
  (Finsupp.mem_supported' _ _).2 fun _ hx => Finsupp.filter_apply_neg _ _ hx

open Classical in
/-- The part of another degree of a homogeneous element is zero. -/
theorem filter_eq_zero (ha : a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) (h : k ≠ l) :
    (a.filter fun x => gr x = l) = 0 :=
  (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => by
    by_contra hx0
    exact h ((ha (Finsupp.mem_support_iff.2 hx0)).symm.trans hx)

open Classical in
/-- Powers of the variable carry the part of one degree to that of a lower one. -/
theorem filter_pow (hU : IsHomogeneous gr gr (-2) U) (n : ℕ) (v : B →₀ ZMod 2) (k : ℤ) :
    ((U ^ n) v).filter (fun x => gr x = k - 2 * n) = (U ^ n) (v.filter fun x => gr x = k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, filter_map hU]
    simp only [Nat.cast_add, Nat.cast_one, show k - 2 * (n : ℤ) + -2 = k - 2 * (n + 1) by ring]

namespace IsTowerTop

variable (ha : IsTowerTop U δ gr k a) (h : Commute U δ) (hU : IsHomogeneous gr gr (-2) U)
  (hd : IsHomogeneous gr gr (-1) δ)
include ha h hU hd

/-- **Cycles at the top** are no multiples of the variable. -/
theorem exists_pow_mem (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k})
    (hlow : b ∈ lowCycles U δ) : ∃ n : ℕ, (U ^ n) b ∈ LinearMap.range δ := by
  classical
  obtain ⟨-, n, w, hw, u, hu⟩ := (mem_lowCycles_iff h).1 hlow
  -- the part of `w` of the degree above the top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (U ^ m) (w.filter fun x => gr x = k + 2) ∈ LinearMap.range δ := by
    by_contra! hno
    have := ha.le (by rw [filter_map hd, hw, Finsupp.filter_zero]) (filter_mem_supported w _) hno
    omega
  have e : δ (u.filter fun x => gr x = k - 2 * n + 1) =
      (U ^ n) b - (U ^ (n + 1)) (w.filter fun x => gr x = k + 2) := by
    rw [filter_map hd, hu, add_neg_cancel_right, map_sub, Finsupp.filter_sub, filter_pow hU,
      filter_eq_self hb, ← filter_pow hU, Nat.cast_add, Nat.cast_one,
      show k + 2 - 2 * ((n : ℤ) + 1) = k - 2 * n by ring, pow_succ, Module.End.mul_apply]
  refine ⟨m + n, ?_⟩
  have h₁ := pow_apply_mem_range h m ⟨_, e⟩
  have h₂ := pow_apply_mem_range h (n + 1) hm
  rw [map_sub, ← Module.End.mul_apply, ← pow_add] at h₁
  rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply] at h₂
  exact (Submodule.sub_mem_iff_left _ h₂).1 h₁

variable (he : HasOneTower U δ)
include he

/-- Every homogeneous cycle that is not torsion is, up to torsion, a power of the variable times the
one at the top. -/
theorem exists_pow_sub_mem (hb : δ b = 0)
    (hbs : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = l})
    (hn : ∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ) :
    ∃ i t : ℕ, l = k - 2 * t ∧ (U ^ i) (b - (U ^ t) a) ∈ LinearMap.range δ := by
  classical
  obtain ⟨i, j, u, hu⟩ := exists_pow_sub_mem_range he h hU hd hb ha.cycle hbs ha.mem hn ha.notMem
  -- the degrees agree
  have e : k - 2 * j = l - 2 * i := by
    by_contra hne
    refine hn i ⟨u.filter fun x => gr x = l - 2 * i + 1, ?_⟩
    rw [filter_map hd, hu, add_neg_cancel_right, Finsupp.filter_sub, filter_pow hU,
      filter_eq_self hbs, filter_eq_zero (pow_mem_supported hU ha.mem j) hne, sub_zero]
  have := ha.le hb hbs hn
  obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
  exact ⟨i, t, by omega, u, by rw [hu, map_sub, pow_add, Module.End.mul_apply]⟩

/-- **Cycles below the top** are multiples of the variable up to torsion. -/
theorem mem_lowCycles (hb : δ b = 0)
    (hbs : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = l}) (hl : l ≠ k) :
    b ∈ lowCycles U δ := by
  by_cases! hn : ∀ n : ℕ, (U ^ n) b ∉ LinearMap.range δ
  · obtain ⟨i, t, e, hi⟩ := ha.exists_pow_sub_mem h hU hd he hb hbs hn
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact Submodule.subset_span ⟨hb, i, (U ^ t) a, pow_apply_cycle h ha.cycle t, by
      rwa [← Module.End.mul_apply U, ← pow_succ']⟩
  · exact mem_lowCycles_of_pow_mem hn.choose_spec hb

open Classical in
/-- The part of the degree of the top determines a cycle up to low ones. -/
theorem sub_filter_mem_lowCycles (hb : δ b = 0) :
    b - b.filter (fun x => gr x = k) ∈ lowCycles U δ := by
  refine induction_homogeneous hd (fun b => b - b.filter (fun x => gr x = k) ∈ lowCycles U δ)
    (by rw [Finsupp.filter_zero, sub_zero]; exact zero_mem _) (fun u v _ _ hu hv => ?_)
    (fun l b hb hbs => ?_) hb
  · rw [Finsupp.filter_add, add_sub_add_comm]
    exact add_mem hu hv
  · obtain rfl | hl := eq_or_ne l k
    · rw [filter_eq_self hbs, sub_self]
      exact zero_mem _
    · rw [filter_eq_zero hbs hl, sub_zero]
      exact ha.mem_lowCycles h hU hd he hb hbs hl

/-- **The cycles at the top** span the homology modulo torsion and multiples of the variable. -/
theorem exists_sub_smul_mem (hb : δ b = 0) : ∃ c : ZMod 2, b - c • a ∈ lowCycles U δ := by
  classical
  have h1 := ha.sub_filter_mem_lowCycles h hU hd he hb
  have hk : δ (b.filter fun x => gr x = k) = 0 := by rw [filter_map hd, hb, Finsupp.filter_zero]
  by_cases! hn : ∀ n : ℕ, (U ^ n) (b.filter fun x => gr x = k) ∉ LinearMap.range δ
  · obtain ⟨i, t, e, hi⟩ := ha.exists_pow_sub_mem h hU hd he hk (filter_mem_supported b k) hn
    obtain rfl : t = 0 := by omega
    refine ⟨1, ?_⟩
    rw [one_smul, ← sub_add_sub_cancel b (b.filter fun x => gr x = k)]
    exact add_mem h1 (mem_lowCycles_of_pow_mem hi (by rw [map_sub, hk, ha.cycle, sub_zero]))
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← sub_add_sub_cancel b (b.filter fun x => gr x = k), sub_zero]
    exact add_mem h1 (mem_lowCycles_of_pow_mem hn.choose_spec hk)

end IsTowerTop

end FurtherProofs.FloerNaturality
