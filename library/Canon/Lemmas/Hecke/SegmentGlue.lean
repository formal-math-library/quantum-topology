/-
Monotonicity glued along finitely many monotone curves.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Gluing monotonicity along monotone curves

Let `g` be continuous on a strip, with zero set covered by finitely many monotone curves on which
it vanishes.  A function which does not decrease along every monotone path on which `g` keeps one
sign then does not decrease along any monotone path: on a horizontal or vertical segment the zero
set consists of finitely many intervals, and between them the sign is constant.

## Main results

* `unitInterval.le_of_signed_intervals`: the statement on an interval.
* `unitInterval.le_of_signed_paths`: the statement on the strip.
-/

open Set unitInterval

namespace unitInterval

/-- A function that does not decrease on every interval on which `g` keeps one sign does not
decrease, if the zeros of `g` are covered by finitely many intervals on which `g` vanishes. -/
theorem le_of_signed_intervals {α : Type*} [Preorder α] {g : ℝ → ℝ} (hg : Continuous g)
    {f : ℝ → α} {a b : ℝ}
    (one : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      ((∀ t ∈ Icc x y, g t ≤ 0) ∨ ∀ t ∈ Icc x y, 0 ≤ g t) → f x ≤ f y)
    {ι : Type*} (K : ι → Set ℝ) (hcl : ∀ i, IsClosed (K i)) (hord : ∀ i, (K i).OrdConnected)
    (hzero : ∀ i, ∀ t ∈ K i, t ∈ Icc a b → g t = 0) (s : Finset ι) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ Ioo x y, g t = 0 → ∃ i ∈ s, t ∈ K i) → f x ≤ f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y hx hxy hy hz
    refine one x y hx hxy hy ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp, hp0⟩, q, hq, hq0⟩ := hcon
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hg.continuousOn
      (show (0 : ℝ) ∈ uIcc (g p) (g q) from mem_uIcc.2 (Or.inr ⟨hq0.le, hp0.le⟩))
    have hrp : r ≠ p := fun e => hp0.ne' (e ▸ hr0)
    have hrq : r ≠ q := fun e => hq0.ne (e ▸ hr0)
    have hr' : r ∈ Icc x y := (uIcc_subset_Icc hp hq) hr
    have h1 : x < r := lt_of_le_of_ne hr'.1 fun e => by
      rcases mem_uIcc.1 hr with h | h
      · exact hrp (le_antisymm (e ▸ hp.1) h.1)
      · exact hrq (le_antisymm (e ▸ hq.1) h.1)
    have h2 : r < y := lt_of_le_of_ne hr'.2 fun e => by
      rcases mem_uIcc.1 hr with h | h
      · exact hrq (le_antisymm h.2 (e ▸ hq.2))
      · exact hrp (le_antisymm h.2 (e ▸ hp.2))
    obtain ⟨i, hi, -⟩ := hz r ⟨h1, h2⟩ hr0
    exact Finset.notMem_empty i hi
  | insert i s hi ih =>
    intro x y hx hxy hy hz
    by_cases hne : (K i ∩ Icc x y).Nonempty
    · have hcpt : IsCompact (K i ∩ Icc x y) := isCompact_Icc.inter_left (hcl i)
      obtain ⟨k, ⟨hkK, hk⟩, hkmin⟩ := hcpt.exists_isLeast hne
      obtain ⟨l, ⟨hlK, hl⟩, hlmax⟩ := hcpt.exists_isGreatest hne
      have hkl : k ≤ l := hkmin ⟨hlK, hl⟩
      have e1 : f x ≤ f k := ih x k hx hk.1 (hk.2.trans hy) fun t ht h0 => by
        obtain ⟨j, hj, hjK⟩ := hz t ⟨ht.1, ht.2.trans_le hk.2⟩ h0
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd (hkmin ⟨hjK, ht.1.le, ht.2.le.trans hk.2⟩) (not_le.2 ht.2)
        · exact ⟨j, hj, hjK⟩
      have e2 : f k ≤ f l := one k l (hx.trans hk.1) hkl (hl.2.trans hy) <| Or.inl fun t ht =>
        (hzero i t ((hord i).out hkK hlK ht)
          ⟨hx.trans (hk.1.trans ht.1), (ht.2.trans hl.2).trans hy⟩).le
      have e3 : f l ≤ f y := ih l y (hx.trans hl.1) hl.2 hy fun t ht h0 => by
        obtain ⟨j, hj, hjK⟩ := hz t ⟨hl.1.trans_lt ht.1, ht.2⟩ h0
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd (hlmax ⟨hjK, hl.1.trans ht.1.le, ht.2.le⟩) (not_le.2 ht.1)
        · exact ⟨j, hj, hjK⟩
      exact e1.trans (e2.trans e3)
    · refine ih x y hx hxy hy fun t ht h0 => ?_
      obtain ⟨j, hj, hjK⟩ := hz t ht h0
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd ⟨t, hjK, ht.1.le, ht.2.le⟩ hne
      · exact ⟨j, hj, hjK⟩

/-- A monotone curve in the strip meets a horizontal line in an interval. -/
theorem ordConnected_slice_fst {c : C(I, ℝ × I)} (hc : Monotone c) (s₀ : I) :
    {θ : ℝ | (θ, s₀) ∈ range c}.OrdConnected := by
  refine ordConnected_iff.2 fun x ⟨u, hu⟩ y ⟨v, hv⟩ _ t ht => ?_
  obtain ⟨r, hr, hr1⟩ := intermediate_value_uIcc
    (continuous_fst.comp c.continuous).continuousOn
    (show t ∈ uIcc ((Prod.fst ∘ c) u) ((Prod.fst ∘ c) v) from
      mem_uIcc.2 (Or.inl (by simpa [hu, hv] using ht)))
  refine ⟨r, Prod.ext hr1 (le_antisymm ?_ ?_)⟩
  all_goals rcases mem_uIcc.1 hr with ⟨h, h'⟩ | ⟨h, h'⟩
  · simpa [hv] using (hc h').2
  · simpa [hu] using (hc h').2
  · simpa [hu] using (hc h).2
  · simpa [hv] using (hc h).2

/-- A monotone curve in the strip meets a vertical line in an interval. -/
theorem ordConnected_slice_snd {c : C(I, ℝ × I)} (hc : Monotone c) (θ₀ : ℝ) :
    {s : I | (θ₀, s) ∈ range c}.OrdConnected := by
  refine ordConnected_iff.2 fun x ⟨u, hu⟩ y ⟨v, hv⟩ _ t ht => ?_
  obtain ⟨r, hr, hr1⟩ := intermediate_value_uIcc
    (continuous_snd.comp c.continuous).continuousOn
    (show t ∈ uIcc ((Prod.snd ∘ c) u) ((Prod.snd ∘ c) v) from
      mem_uIcc.2 (Or.inl (by simpa [hu, hv] using ht)))
  refine ⟨r, Prod.ext (le_antisymm ?_ ?_) hr1⟩
  all_goals rcases mem_uIcc.1 hr with ⟨h, h'⟩ | ⟨h, h'⟩
  · simpa [hv] using (hc h').1
  · simpa [hu] using (hc h').1
  · simpa [hu] using (hc h).1
  · simpa [hv] using (hc h).1

/-- A function on a strip that does not decrease along monotone paths on which `g` keeps one
sign does not decrease at all, if finitely many monotone curves on which `g` vanishes cover the
zeros of `g`. -/
theorem le_of_signed_paths {α : Type*} [Preorder α] {g : ℝ × I → ℝ} (hg : Continuous g)
    {T : ℝ × I → α} {a b : ℝ} {ι : Type*} [Finite ι] (c : ι → C(I, ℝ × I))
    (hc : ∀ i, Monotone (c i)) (hzero : ∀ i u, (c i u).1 ∈ Icc a b → g (c i u) = 0)
    (cover : ∀ p : ℝ × I, p.1 ∈ Icc a b → g p = 0 → ∃ i, p ∈ range (c i))
    (one : ∀ γ : C(I, ℝ × I), Monotone γ → (∀ u, (γ u).1 ∈ Icc a b) →
      ((∀ u, g (γ u) ≤ 0) ∨ ∀ u, 0 ≤ g (γ u)) → T (γ 0) ≤ T (γ 1))
    {p q : ℝ × I} (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) (hpq : p ≤ q) : T p ≤ T q := by
  have := Fintype.ofFinite ι
  have hor : T p ≤ T (q.1, p.2) := by
    refine le_of_signed_intervals (g := fun θ => g (θ, p.2)) (f := fun θ => T (θ, p.2))
      (hg.comp (continuous_id.prodMk continuous_const)) (fun x y hx hxy hy hs => ?_)
      (fun i => {θ : ℝ | (θ, p.2) ∈ range (c i)})
      (fun i => (isCompact_range (c i).continuous).isClosed.preimage
        (continuous_id.prodMk continuous_const))
      (fun i => ordConnected_slice_fst (hc i) p.2)
      (fun i t ⟨u, hu⟩ ht => by rw [← hu]; exact hzero i u (by rw [hu]; exact ht))
      Finset.univ p.1 q.1 hp.1 hpq.1 hq.2 (fun t ht h0 => ?_)
    · let γ : C(I, ℝ × I) := ⟨fun u => (x + (u : ℝ) * (y - x), p.2), by fun_prop⟩
      have hγ : ∀ u : I, (γ u).1 ∈ Icc x y := fun u => by
        show x + (u : ℝ) * (y - x) ∈ Icc x y
        constructor <;> nlinarith [u.2.1, u.2.2]
      have h := one γ (fun u v huv => ⟨by
          show x + (u : ℝ) * (y - x) ≤ x + (v : ℝ) * (y - x)
          nlinarith [show (u : ℝ) ≤ v from huv], le_rfl⟩)
        (fun u => ⟨hx.trans (hγ u).1, (hγ u).2.trans hy⟩)
        (hs.imp (fun h u => h _ (hγ u)) fun h u => h _ (hγ u))
      simpa [γ] using h
    · obtain ⟨i, hi⟩ := cover (t, p.2) ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩ h0
      exact ⟨i, Finset.mem_univ i, hi⟩
  have hver : T (q.1, p.2) ≤ T q := by
    have h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        T (q.1, projIcc 0 1 zero_le_one x) ≤ T (q.1, projIcc 0 1 zero_le_one y) := by
      intro x₀ y₀ hx₀ hxy₀ hy₀
      refine le_of_signed_intervals (g := fun t => g (q.1, projIcc 0 1 zero_le_one t))
        (f := fun t => T (q.1, projIcc 0 1 zero_le_one t))
        (hg.comp (continuous_const.prodMk continuous_projIcc)) (fun x y hx hxy hy hs => ?_)
        (fun i => {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (q.1, projIcc 0 1 zero_le_one t) ∈ range (c i)})
        (fun i => isClosed_Icc.inter ((isCompact_range (c i).continuous).isClosed.preimage
          (continuous_const.prodMk continuous_projIcc)))
        (fun i => ?_)
        (fun i t ⟨_, u, hu⟩ _ => by rw [← hu]; exact hzero i u (by rw [hu]; exact hq))
        Finset.univ x₀ y₀ hx₀ hxy₀ hy₀ (fun t ht h0 => ?_)
      · let γ : C(I, ℝ × I) :=
          ⟨fun u => (q.1, projIcc 0 1 zero_le_one (x + (u : ℝ) * (y - x))), by fun_prop⟩
        have hγ : ∀ u : I, x + (u : ℝ) * (y - x) ∈ Icc x y := fun u => by
          constructor <;> nlinarith [u.2.1, u.2.2]
        have h := one γ (fun u v huv => ⟨le_rfl, monotone_projIcc zero_le_one (by
            nlinarith [show (u : ℝ) ≤ v from huv])⟩)
          (fun _ => hq) (hs.imp (fun h u => h _ (hγ u)) fun h u => h _ (hγ u))
        simpa [γ] using h
      · refine ordConnected_iff.2 fun x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ _ t ht => ⟨⟨hx.1.trans ht.1,
          ht.2.trans hy.2⟩, (ordConnected_slice_snd (hc i) q.1).out hx' hy'
            ⟨monotone_projIcc _ ht.1, monotone_projIcc _ ht.2⟩⟩
      · obtain ⟨i, hi⟩ := cover (q.1, projIcc 0 1 zero_le_one t) hq h0
        exact ⟨i, Finset.mem_univ i, ⟨hx₀.trans ht.1.le, ht.2.le.trans hy₀⟩, hi⟩
    have := h p.2 q.2 p.2.2.1 hpq.2 q.2.2.2
    rwa [projIcc_val, projIcc_val] at this
  exact hor.trans hver

end unitInterval
