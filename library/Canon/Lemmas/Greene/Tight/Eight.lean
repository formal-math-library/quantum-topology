/-
A vector of norm at least three below the tight index.
-/
import Canon.Lemmas.Greene.Tight.Segment
import Canon.Lemmas.Greene.DecomposableStructure
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Norm at least three below the tight index

If some vector of index below the tight index `t` has norm at least three, the vectors below `t`
are built by expansions from the empty basis and the tight vector is the last one (Greene,
Lemma 8.1 and Proposition 8.2).

## Main statements

* `Greene.Tight.IsTightGraph.isExpandedFrom_of_heavy`: the vectors below `t`.
* `Greene.Tight.IsTightGraph.eq_of_heavy`: nothing follows `t`.
* `Greene.Tight.IsTightGraph.isEightShape`: both together.
-/

namespace Greene.Tight

open Finset Gappy JustRight

variable {supp : ℕ → Finset ℕ} {t n : ℕ} {Adj : ℕ → ℕ → Prop} {In : ℕ → Prop}

namespace IsTightGraph

variable (G : IsTightGraph supp t n Adj In)
include G

/-- The index `1`, when below `t`, is an end of the tight interval. -/
theorem adj_one (ht : 1 < t) : Adj t 1 ∧ supp 1 = Ico 0 1 ∧ tightPairing supp t 1 = 1 := by
  have h1 : Other t n 1 := ⟨le_rfl, by have := G.le; omega, by omega⟩
  have hs : supp 1 = {0} := eq_singleton_iff_unique_mem.2
    ⟨G.pred_mem 1 h1, fun x hx => by have := G.lt_of_mem 1 h1 x hx; omega⟩
  have hv := tightPairing_of_lt (supp := supp) (t := t) hs le_rfl ht
  rw [if_pos rfl] at hv
  exact ⟨(G.adj_tight 1 h1 (G.not_inside_of_small hs)).1.2 (by omega), by rw [hs]; simp, hv⟩

/-- Norm two below the first vector of norm at least three, as intervals. -/
theorem supp_below {s : ℕ} (hst : s ≤ t) (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) {j : ℕ}
    (hj : 1 ≤ j) (hjs : j < s) : supp j = {j - 1} ∧ supp j = Ico (j - 1) j := by
  have h := (G.small_or_heavy ⟨hj, by have := G.le; omega, by omega⟩).resolve_right (hbelow j hj hjs)
  refine ⟨h, ?_⟩
  rw [h]
  ext x
  simp only [mem_singleton, mem_Ico]
  omega

/-- The first vector of norm at least three below `t` has support `[0, s)` and shares an end with
the tight interval. -/
theorem first_of_heavy {s : ℕ} (hst : s < t) (hs : Heavy supp s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) :
    supp s = Ico 0 s ∧ In s ∧ Adj t s ∧ tightPairing supp t s = s ∧ ¬ Adj 1 s := by
  have hn := G.le
  have hso : Other t n s := ⟨by omega, by omega, by omega⟩
  obtain ⟨ht1, h11, hp1⟩ := G.adj_one (by omega : 1 < t)
  have h1o : Other t n 1 := ⟨le_rfl, by omega, by omega⟩
  obtain ⟨hls, hmin, he | ⟨k, -, hk, -, -, e | e⟩⟩ := G.eq_Ico_or_gap hso
  rotate_left
  · omega
  · exact absurd e (hbelow _ (by omega) (by omega))
  set l := firstSupport supp s with hl
  have hcard := (heavy_iff_of_eq_Ico he).1 hs
  -- `l ≤ 1`
  have hl1 : l ≤ 1 := by
    by_contra hl1
    obtain ⟨-, el⟩ := G.supp_below (by omega) hbelow (j := l) (by omega) (by omega)
    obtain ⟨-, ep⟩ := G.supp_below (by omega) hbelow (j := l - 1) (by omega) (by omega)
    obtain ⟨-, eq⟩ := G.supp_below (by omega) hbelow (j := l + 1) (by omega) (by omega)
    have ol : Other t n l := ⟨by omega, by omega, by omega⟩
    have op : Other t n (l - 1) := ⟨by omega, by omega, by omega⟩
    have oq : Other t n (l + 1) := ⟨by omega, by omega, by omega⟩
    have a1 := (G.adj_iff_Ico op ol (by omega) ep el).1.2 (by split_ifs <;> omega)
    have a2 := (G.adj_iff_Ico ol oq (by omega) el eq).1.2 (by split_ifs <;> omega)
    have a3 := (G.adj_iff_Ico ol hso (by omega) el he).1.2 (by split_ifs <;> omega)
    rcases G.no_claw l (l - 1) (l + 1) s (by omega) (by omega) (by omega) (G.symm _ _ a1) a2 a3
      with e | e | e
    · have := (G.adj_iff_Ico op oq (by omega) ep eq).1.1 e
      split_ifs at this <;> omega
    · have := (G.adj_iff_Ico op hso (by omega) ep he).1.1 e
      split_ifs at this <;> omega
    · have := (G.adj_iff_Ico oq hso (by omega) eq he).1.1 e
      split_ifs at this <;> omega
  have hv := tightPairing_Ico (supp := supp) (t := t) he hls
  rw [if_pos (Or.inl hst), min_eq_left hst.le] at hv
  have hc : (supp s).card = s - l := by rw [he, Nat.card_Ico]
  -- `l ≠ 1`
  obtain hl0 : l = 0 := by
    by_contra hl0
    obtain hl1 : l = 1 := by omega
    rw [hl1] at hv hc he hcard
    rw [if_neg one_ne_zero] at hv
    obtain ⟨-, e2⟩ := G.supp_below (by omega) hbelow (j := 2) (by omega) (by omega)
    have o2 : Other t n 2 := ⟨by omega, by omega, by omega⟩
    have a2 := (G.adj_iff_Ico h1o o2 (by omega) h11 e2).1.2 (by split_ifs <;> omega)
    have a3 := (G.adj_iff_Ico h1o hso (by omega) h11 he).1.2 (by split_ifs <;> omega)
    by_cases hts : Adj t s
    · -- a negative triangle
      have hp : tightPairing supp t s = 1 := by
        by_cases hI : In s
        · obtain ⟨-, -, ⟨-, e⟩ | ⟨e, -⟩⟩ := G.of_inside s hI
          · omega
          · exact absurd hts e
        · have := abs_le.1 (G.adj_tight s hso hI).2
          omega
      have := G.pair_triangle 1 s t a3 (G.symm _ _ ht1) (G.symm _ _ hts)
      rw [pair_of_lt h1o.2.2 hso.2.2 (by omega), pairing_Ico h11 he (by omega),
        pair_comm (i := s) (j := t) (by omega), pair_self_left, pair_self_left, hp, hp1,
        if_pos le_rfl] at this
      omega
    · rcases G.no_claw 1 2 s t (by omega) (by omega) (by omega) a2 a3 (G.symm _ _ ht1)
        with e | e | e
      · have := (G.adj_iff_Ico o2 hso (by omega) e2 he).1.1 e
        split_ifs at this <;> omega
      · have := (G.adj_tight 2 o2 (G.not_inside_of_small (by rw [e2]; simp))).1.1 (G.symm _ _ e)
        rw [tightPairing_Ico e2 (by omega)] at this
        split_ifs at this <;> omega
      · exact hts (G.symm _ _ e)
  rw [hl0] at he hv hc
  rw [if_pos rfl] at hv
  have hI : In s := by
    by_contra hI
    have := abs_le.1 (G.adj_tight s hso hI).2
    omega
  refine ⟨he, hI, ?_, by omega, fun e => ?_⟩
  · obtain ⟨-, -, ⟨e, -⟩ | ⟨-, e⟩⟩ := G.of_inside s hI
    · exact e
    · omega
  · have := (G.adj_iff_Ico h1o hso (by omega) h11 he).1.1 e
    split_ifs at this <;> omega

/-- Below `t` every index reaches `1` or the first of norm at least three through smaller ones. -/
theorem chain_root {s : ℕ} (hst : s < t) (hs0 : supp s = Ico 0 s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) :
    ∀ i, 1 ≤ i → i < t → ∃ r, (r = 1 ∨ r = s) ∧ Chain Adj (fun x => x ≤ i) i r := by
  have hn := G.le
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hit
    by_cases h1 : i = 1
    · exact ⟨1, Or.inl rfl, h1 ▸ .refl⟩
    by_cases h2 : i = s
    · exact ⟨s, Or.inr rfl, h2 ▸ .refl⟩
    have hio : Other t n i := ⟨hi, by omega, by omega⟩
    obtain ⟨hli, hmin, -⟩ := G.eq_Ico_or_gap hio
    set l := firstSupport supp i with hl
    have hlm : l ∈ supp i := by
      rw [hl, firstSupport, dif_pos ⟨_, G.pred_mem i hio⟩]
      exact min'_mem _ _
    by_cases hl0 : l = 0
    · have his : s < i := by
        by_contra hle
        have e := (G.supp_below (by omega) hbelow hi (by omega)).1
        rw [e, mem_singleton] at hlm
        omega
      refine ⟨s, Or.inr rfl, .single (G.symm _ _ ?_) le_rfl his.le⟩
      have hso : Other t n s := ⟨by omega, by omega, by omega⟩
      refine (G.adj_iff s i hso hio (by omega)).1.2 ?_
      rw [pair_of_lt hso.2.2 hio.2.2 his, pairing]
      have hsub : Ico 0 s ⊆ supp s ∩ supp i := fun x hx => mem_inter.2 ⟨hs0.symm ▸ hx,
        G.Ico_subset hio (hl0 ▸ hlm) his.le (fun y hy hys => ⟨by omega,
          (G.supp_below (by omega) hbelow (by omega) hys).1⟩) hx⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      split_ifs <;> omega
    · have hlo : Other t n l := ⟨by omega, by omega, by omega⟩
      have hadj : Adj i l := by
        refine G.symm _ _ ((G.adj_iff l i hlo hio (by omega)).1.2 ?_)
        have h0 : supp l ∩ supp i = ∅ := by
          ext x
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hx hxi
          have := G.lt_of_mem l hlo x hx
          have := hmin x hxi
          omega
        rw [pair_of_lt hlo.2.2 hio.2.2 hli, pairing, h0, if_pos hlm, card_empty]
        decide
      obtain ⟨r, hr, hc⟩ := ih l hli (by omega) (by omega)
      exact ⟨r, hr, (Chain.single (P := fun x => x ≤ i) hadj le_rfl hli.le).trans (hc.mono fun x hx => by omega)⟩

/-- Below `t` the indices `1` and `s` are not connected. -/
theorem not_chain_one {s : ℕ} (hst : s < t) (hts : Adj t s) (h1s : ¬ Adj 1 s) (hs : 2 ≤ s) :
    ¬ Chain Adj (fun x => x < t) 1 s := fun h =>
  h1s (G.adj_of_chain t 1 s (G.adj_one (by omega)).1 hts (by omega) (h.mono fun x hx => by omega))

/-- The vectors below `t` are just right. -/
theorem eq_Ico_of_heavy {s : ℕ} (hst : s < t) (hs : Heavy supp s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) :
    ∀ i, 1 ≤ i → i < t → firstSupport supp i < i ∧ supp i = Ico (firstSupport supp i) i := by
  obtain ⟨hs0, -, hts, -, h1s⟩ := G.first_of_heavy hst hs hs2 hbelow
  have hn := G.le
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hit
    have hio : Other t n i := ⟨hi, by omega, by omega⟩
    obtain ⟨hli, hmin, he | ⟨k, hlk, hki, hmem, hgap, hnext⟩⟩ := G.eq_Ico_or_gap hio
    · exact ⟨hli, he⟩
    obtain ⟨hlt, hek⟩ := ih (k + 1) hki (by omega) (by omega)
    have hbig := (heavy_iff_of_eq_Ico hek).1 (hnext.resolve_left (by omega))
    refine (G.false_of_gap hio (fun e => absurd e (by omega)) hlk hmem hmin hki hgap
      (Or.inr ⟨hek, by omega⟩) fun hk => ?_).elim
    obtain ⟨r, hr, hc⟩ := G.chain_root hst hs0 hs2 hbelow k hk (by omega)
    obtain ⟨r', hr', hc'⟩ := G.chain_root hst hs0 hs2 hbelow (k + 1) (by omega) (by omega)
    by_cases hrr : r = r'
    · exact (hc.mono fun x hx => show x ≠ i by omega).trans
        (G.chain_symm (hrr ▸ hc'.mono fun x hx => show x ≠ i by omega))
    exfalso
    -- otherwise `i` joins `1` to `s`
    have hadj : ∀ y, 1 ≤ y → y < i → pair supp t y i ≠ 0 → Chain Adj (fun x => x < t) y i :=
      fun y hy hyi hp => .single ((G.adj_iff y i ⟨hy, by omega, by omega⟩ hio hyi.ne).1.2 hp)
        (by omega) hit
    have hlk' : firstSupport supp i = k := by
      have h := (G.adj_iff (k + 1) i ⟨by omega, by omega, by omega⟩ hio (by omega)).2
      rw [pair_of_lt (by omega) hio.2.2 hki, pairing, if_neg hgap, abs_le] at h
      have hsub : Ico (max (firstSupport supp (k + 1)) (firstSupport supp i)) (k + 1) ⊆
          supp (k + 1) ∩ supp i := fun x hx => by
        rw [mem_Ico] at hx
        exact mem_inter.2 ⟨hek.symm ▸ mem_Ico.2 ⟨by omega, hx.2⟩,
          hmem (mem_Ico.2 ⟨by omega, hx.2⟩)⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have h1 : pair supp t k i ≠ 0 := by
      have h0 : supp k ∩ supp i = ∅ := by
        ext x
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hx hxi
        have := G.lt_of_mem k ⟨hk, by omega, by omega⟩ x hx
        have := hmin x hxi
        omega
      rw [pair_of_lt (by omega) hio.2.2 (by omega), pairing, h0,
        if_pos (hmem (mem_Ico.2 ⟨hlk, lt_add_one k⟩)), card_empty]
      decide
    have h2 : pair supp t (k + 1) i ≠ 0 := by
      have : 1 ≤ (supp (k + 1) ∩ supp i).card := card_pos.2 ⟨k, mem_inter.2
        ⟨hek.symm ▸ mem_Ico.2 ⟨by omega, lt_add_one k⟩, hmem (mem_Ico.2 ⟨hlk, lt_add_one k⟩)⟩⟩
      rw [pair_of_lt (by omega) hio.2.2 hki, pairing, if_neg hgap]
      omega
    have hj : Chain Adj (fun x => x < t) r r' :=
      ((G.chain_symm (hc.mono fun x hx => show x < t by omega)).trans
        ((hadj k hk (by omega) h1).trans (G.chain_symm (hadj (k + 1) (by omega) hki h2)))).trans
        (hc'.mono fun x hx => show x < t by omega)
    refine G.not_chain_one hst hts h1s hs2 ?_
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
    · exact absurd rfl hrr
    · exact hj
    · exact G.chain_symm hj
    · exact absurd rfl hrr

/-- Adjacency below `t` for just right vectors. -/
theorem adj_iff_justRight {m : ℕ} (hmt : m < t)
    (hjr : ∀ i, 1 ≤ i → i ≤ m → firstSupport supp i < i ∧ supp i = Ico (firstSupport supp i) i)
    {i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    Adj i j ↔ JustRight.Adj (firstSupport supp) i j := by
  have hn := G.le
  have key : ∀ a b, 1 ≤ a → a < b → b ≤ m →
      (Adj a b ↔ JustRight.AdjLt (firstSupport supp) a b) := by
    intro a b ha hab hb
    obtain ⟨hla, hsa⟩ := hjr a ha (by omega)
    obtain ⟨hlb, hsb⟩ := hjr b (by omega) hb
    rw [(G.adj_iff_Ico ⟨ha, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hab hsa hsb).1,
      JustRight.AdjLt]
    split_ifs <;> omega
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · rw [key i j hi hlt hjm, JustRight.Adj]
    exact ⟨Or.inl, fun e => e.resolve_right fun e' => absurd e'.1 (by omega)⟩
  · exact ⟨fun e => absurd rfl (G.dom _ _ e).2.2,
      fun e => e.elim (fun e => absurd e.1 (by omega)) fun e => absurd e.1 (by omega)⟩
  · rw [JustRight.Adj]
    exact ⟨fun e => Or.inr ((key j i hj hgt him).1 (G.symm _ _ e)), fun e => G.symm _ _
      ((key j i hj hgt him).2 (e.resolve_left fun e' => absurd e'.1 (by omega)))⟩

/-- The graph below `t` is an intersection graph. -/
theorem isIntersectionGraph {m : ℕ} (hmt : m < t)
    (hjr : ∀ i, 1 ≤ i → i ≤ m → firstSupport supp i < i ∧ supp i = Ico (firstSupport supp i) i) :
    IsIntersectionGraph (firstSupport supp) m := by
  have hn := G.le
  have hA := fun {i j : ℕ} => G.adj_iff_justRight hmt hjr (i := i) (j := j)
  have hH : ∀ {i}, 1 ≤ i → i ≤ m → Big (firstSupport supp) i → i = t ∨ Heavy supp i :=
    fun hi him hb => Or.inr ((heavy_iff_of_eq_Ico (hjr _ hi him).2).2 hb)
  have hC : ∀ {l a b : ℕ}, l ≤ m → JustRight.Reach (firstSupport supp) l a b →
      Chain Adj (fun x => x ≤ l) a b := by
    intro l a b hl hr
    induction hr with
    | refl => exact .refl
    | tail _ e ih =>
      exact .tail ih ⟨(hA e.1 (e.2.1.trans hl) e.2.2.1 (e.2.2.2.1.trans hl)).2 e.2.2.2.2, e.2.1,
        e.2.2.2.1⟩
  constructor
  · exact fun j hj hjm => (hjr j hj hjm).1
  · intro i j hi hij hjm h1 h2
    obtain ⟨hli, hsi⟩ := hjr i hi (by omega)
    obtain ⟨hlj, hsj⟩ := hjr j (by omega) hjm
    have := (G.adj_iff_Ico ⟨hi, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hij hsi hsj).2
    rw [if_pos (by omega : firstSupport supp j ≤ i), abs_le] at this
    omega
  · intro c a b d hc ha hb hd hab had hbd h1 h2 h3
    have := G.no_claw c a b d hab had hbd ((hA hc.1 hc.2 ha.1 ha.2).2 h1)
      ((hA hc.1 hc.2 hb.1 hb.2).2 h2) ((hA hc.1 hc.2 hd.1 hd.2).2 h3)
    rwa [hA ha.1 ha.2 hb.1 hb.2, hA ha.1 ha.2 hd.1 hd.2, hA hb.1 hb.2 hd.1 hd.2] at this
  · intro a b c ha hab hbc hcm g1 g2 g3 e1 e2 e3
    refine G.no_triple (fun x => x ≠ t) (Or.inl fun _ hx => hx) a b c hab.ne (by omega) hbc.ne
      (by omega) (by omega) (by omega) (hH ha (by omega) g1) (hH (by omega) (by omega) g2)
      (hH (by omega) hcm g3) ?_ ?_ ?_
    · exact .single ((hA ha (by omega) (by omega) (by omega)).2 e1) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · exact .single ((hA ha (by omega) (by omega) hcm).2 e2) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · exact .single ((hA (by omega) (by omega) (by omega) hcm).2 e3) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
  · intro p q b₁ b₂ b₃ hp hpq hqm hrun h12 h13 h23 k₁ k₂ k₃
    obtain ⟨v₁, g₁, x₁, p₁, q₁, a₁⟩ := k₁
    obtain ⟨v₂, g₂, x₂, p₂, q₂, a₂⟩ := k₂
    obtain ⟨v₃, g₃, x₃, p₃, q₃, a₃⟩ := k₃
    have one : ∀ {b}, Big (firstSupport supp) b → 1 ≤ b := fun hb => by
      simp only [Big] at hb
      omega
    have up : ∀ c, Big (firstSupport supp) c → ∀ x, p ≤ x → x ≤ q →
        Chain Adj (fun z => z ≠ t ∧ z ≠ c) x p := by
      intro c hc x
      induction x with
      | zero => intro hx _; omega
      | succ x ih =>
        intro hx hxq
        rcases hx.eq_or_lt with e | hlt
        · exact e ▸ .refl
        · have hr := hrun (x + 1) (by omega) hxq
          have hne : ∀ z, p ≤ z → z ≤ q → z ≠ c := fun z h1 h2 e => by
            have := hrun z h1 h2
            simp only [Big, ← e] at hc
            omega
          refine .head ⟨?_, ⟨by omega, hne _ (by omega) hxq⟩, ⟨by omega, hne x (by omega) (by omega)⟩⟩
            (ih (by omega) (by omega))
          exact (hA (by omega) (by omega) (by omega) (by omega)).2
            (adj_of_lt (lt_add_one x) (Or.inl (by omega))).symm
    have step : ∀ {a b c x y}, a ≤ m → b ≤ m → a ≠ c → b ≠ c → Big (firstSupport supp) a →
        Big (firstSupport supp) b → Big (firstSupport supp) c → p ≤ x → x ≤ q → p ≤ y → y ≤ q →
        JustRight.Adj (firstSupport supp) x a → JustRight.Adj (firstSupport supp) y b →
        Chain Adj (fun z => z ≠ t ∧ z ≠ c) a b := by
      intro a b c x y ha hb hac hbc ga gb gc hx1 hx2 hy1 hy2 hxa hyb
      have hne : ∀ z, p ≤ z → z ≤ q → z ≠ c := fun z h1 h2 e => by
        have := hrun z h1 h2
        simp only [Big, ← e] at gc
        omega
      exact (((Chain.single (G.symm _ _ ((hA (by omega) (by omega) (one ga) ha).2 hxa))
        ⟨by omega, hac⟩ ⟨by omega, hne x hx1 hx2⟩).trans (up c gc x hx1 hx2)).trans
        (G.chain_symm (up c gc y hy1 hy2))).trans
        (.single ((hA (by omega) (by omega) (one gb) hb).2 hyb) ⟨by omega, hne y hy1 hy2⟩
          ⟨by omega, hbc⟩)
    exact G.no_triple (fun x => x ≠ t) (Or.inl fun _ hx => hx) b₁ b₂ b₃ h12 h13 h23
      (by omega) (by omega) (by omega) (hH (one g₁) v₁ g₁) (hH (one g₂) v₂ g₂) (hH (one g₃) v₃ g₃)
      (step v₁ v₂ h13 h23 g₁ g₂ g₃ p₁ q₁ p₂ q₂ a₁ a₂)
      (step v₁ v₃ h12 h23.symm g₁ g₃ g₂ p₁ q₁ p₃ q₃ a₁ a₃)
      (step v₂ v₃ h12.symm h13.symm g₂ g₃ g₁ p₂ q₂ p₃ q₃ a₂ a₃)
  · intro l a b hlm ha hal hb hbl hab h1 h2 hr
    refine (hA ha (by omega) hb (by omega)).1 (G.adj_of_chain l a b
      ((hA (by omega) hlm ha (by omega)).2 h1) ((hA (by omega) hlm hb (by omega)).2 h2) hab ?_)
    exact (hC (by omega) hr).mono fun x hx => show x ≠ l by omega

/-- **Greene, Lemma 8.1.** The vectors below `t` are built by expansions from the empty basis. -/
theorem isExpandedFrom_of_heavy {s : ℕ} (hst : s < t) (hs : Heavy supp s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) :
    SmallBelow (firstSupport supp) s ∧ firstSupport supp s = 0 ∧
      IsExpandedFrom (firstSupport supp) s (t - 1) := by
  obtain ⟨hs0, hIs, hts, -, h1s⟩ := G.first_of_heavy hst hs hs2 hbelow
  have hn := G.le
  have hJ := G.eq_Ico_of_heavy hst hs hs2 hbelow
  have hG := G.isIntersectionGraph (m := t - 1) (by omega) fun i hi him => hJ i hi (by omega)
  have hsb : SmallBelow (firstSupport supp) s := fun j hj hjs => by
    rw [firstSupport_eq (G.supp_below (by omega) hbelow hj hjs).2 (by omega)]
    omega
  have hz : firstSupport supp s = 0 := firstSupport_eq hs0 (by omega)
  refine ⟨hsb, hz, ?_⟩
  obtain ⟨s', hs'2, hs't, hsb', hz', hcase⟩ := hG.isDecomposableShape fun hall => by
    refine G.not_chain_one hst hts h1s hs2 ?_
    have key : ∀ {a b}, JustRight.Reach (firstSupport supp) (t - 1) a b →
        Chain Adj (fun x => x < t) a b := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | tail _ e ih =>
        exact .tail ih ⟨(G.adj_iff_justRight (m := t - 1) (by omega)
          (fun i hi him => hJ i hi (by omega)) e.1 e.2.1 e.2.2.1 e.2.2.2.1).2 e.2.2.2.2,
          by have := e.2.1; omega, by have := e.2.2.2.1; omega⟩
    exact key (hall 1 s le_rfl (by omega) (by omega) (by omega))
  obtain rfl : s' = s := by
    rcases Nat.lt_trichotomy s' s with h | h | h
    · have := hsb s' (by omega) h
      omega
    · exact h
    · have := hsb' s (by omega) h
      omega
  rcases hcase with h | ⟨m, hmt, hbase, -⟩
  · exact h
  exfalso
  obtain ⟨hlm, hem⟩ := hJ m (by rcases hbase with ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩ <;> omega) (by omega)
  have h1o : Other t n 1 := ⟨le_rfl, by omega, by omega⟩
  obtain ⟨ht1, h11, hp1⟩ := G.adj_one (by omega : 1 < t)
  rcases hbase with ⟨hsm, -, e1, em, -⟩ | ⟨rfl, hsm, -, em, -⟩ | ⟨hsm, -, em, hrun⟩
  · -- the base `A`
    obtain ⟨hl1, he1⟩ := hJ (s' + 1) (by omega) (by omega)
    have o1 : Other t n (s' + 1) := ⟨by omega, by omega, by omega⟩
    have om : Other t n m := ⟨by omega, by omega, by omega⟩
    have oc : Other t n (s' - 1) := ⟨by omega, by omega, by omega⟩
    obtain ⟨-, ec⟩ := G.supp_below (by omega) hbelow (j := s' - 1) (by omega) (by omega)
    have hv1 : tightPairing supp t (s' + 1) = 1 := by
      rw [tightPairing_Ico he1 hl1]
      split_ifs <;> omega
    have hvm := tightPairing_Ico (supp := supp) (t := t) hem hlm
    have a1 : Adj (s' + 1) (s' - 1) :=
      G.symm _ _ ((G.adj_iff_Ico oc o1 (by omega) ec he1).1.2 (by split_ifs <;> omega))
    have am : Adj m (s' - 1) :=
      G.symm _ _ ((G.adj_iff_Ico oc om (by omega) ec hem).1.2 (by split_ifs <;> omega))
    have a1m : Adj (s' + 1) m :=
      (G.adj_iff_Ico o1 om (by omega) he1 hem).1.2 (by split_ifs <;> omega)
    have hI1 : In (s' + 1) := by
      by_contra hI
      have hadj := (G.adj_tight _ o1 hI).1.2 (by omega)
      by_cases hc2 : s' - 1 = 1
      · -- a negative triangle
        have := G.pair_triangle 1 (s' + 1) t (by have h := G.symm _ _ a1; rwa [hc2] at h) (G.symm _ _ ht1)
          (G.symm _ _ hadj)
        rw [pair_of_lt h1o.2.2 o1.2.2 (by omega), pairing_Ico h11 he1 (by omega),
          pair_comm (i := s' + 1) (j := t) (by omega), pair_self_left, pair_self_left, hp1, hv1]
          at this
        split_ifs at this <;> omega
      · have hrun : ∀ x, 1 ≤ x → x ≤ s' - 1 → Chain Adj (fun z => z ≠ s' + 1) x 1 := by
          intro x
          induction x with
          | zero => intro h _; omega
          | succ x ih =>
            intro hx hxs
            rcases hx.eq_or_lt with e | hlt
            · exact e ▸ .refl
            obtain ⟨-, ea⟩ := G.supp_below (by omega) hbelow (j := x) (by omega) (by omega)
            obtain ⟨-, eb⟩ := G.supp_below (by omega) hbelow (j := x + 1) (by omega) (by omega)
            exact .head ⟨G.symm _ _ ((G.adj_iff_Ico ⟨by omega, by omega, by omega⟩
              ⟨by omega, by omega, by omega⟩ (lt_add_one x) ea eb).1.2 (by split_ifs <;> omega)),
              by omega, by omega⟩ (ih (by omega) (by omega))
        have h := G.adj_of_chain (s' + 1) (s' - 1) t a1 (G.symm _ _ hadj) (by omega)
          ((hrun (s' - 1) (by omega) le_rfl).trans
            (.single (G.symm _ _ ht1) (by omega) (by omega)))
        have := (G.adj_tight _ oc (G.not_inside_of_small
          (G.supp_below (by omega) hbelow (by omega) (by omega)).1)).1.1 (G.symm _ _ h)
        rw [tightPairing_Ico ec (by omega)] at this
        split_ifs at this <;> omega
    have hIm : In m := by
      by_contra hI
      have := abs_le.1 (G.adj_tight m om hI).2
      split_ifs at hvm <;> omega
    refine G.between (s' + 1) m (s' - 1) 1 (fun x => x ≤ s' - 1) hI1 hIm a1m a1 am
      (fun x hx => ⟨by omega, fun hI => ?_⟩) (show (1 : ℕ) ≤ _ by omega) le_rfl ?_ ht1
    · obtain ⟨ho, hh, -⟩ := G.of_inside x hI
      exact hbelow x ho.1 (by omega) hh
    · have hrun : ∀ x, 1 ≤ x → x ≤ s' - 1 → Chain Adj (fun z => z ≤ s' - 1) 1 x := by
        intro x
        induction x with
        | zero => intro h _; omega
        | succ x ih =>
          intro hx hxs
          rcases hx.eq_or_lt with e | hlt
          · exact e ▸ .refl
          obtain ⟨-, ea⟩ := G.supp_below (by omega) hbelow (j := x) (by omega) (by omega)
          obtain ⟨-, eb⟩ := G.supp_below (by omega) hbelow (j := x + 1) (by omega) (by omega)
          exact .tail (ih (by omega) (by omega)) ⟨(G.adj_iff_Ico ⟨by omega, by omega, by omega⟩
              ⟨by omega, by omega, by omega⟩ (lt_add_one x) ea eb).1.2 (by split_ifs <;> omega),
            by omega, by omega⟩
      exact hrun (s' - 1) (by omega) le_rfl
  · -- the base `B`
    obtain ⟨-, hIs, hts, -, -⟩ := G.first_of_heavy hst hs hs2 hbelow
    have om : Other t n m := ⟨by omega, by omega, by omega⟩
    have hvm := tightPairing_Ico (supp := supp) (t := t) hem hlm
    rw [if_pos (by omega : firstSupport supp m = 0), if_pos (Or.inl (by omega : m < t))] at hvm
    have hcard : (supp m).card = m := by rw [hem, Nat.card_Ico, em]; omega
    have hIm : In m := by
      by_contra hI
      have := abs_le.1 (G.adj_tight m om hI).2
      omega
    obtain ⟨-, -, ⟨htm, -⟩ | ⟨-, e⟩⟩ := G.of_inside m hIm
    · refine G.not_adj_ends 2 m hIs hIm hts htm ?_
      exact (G.adj_iff_Ico ⟨by omega, by omega, by omega⟩ om hsm hs0 hem).1.2
        (by split_ifs <;> omega)
    · omega
  · -- the base `C`
    obtain ⟨hl1, he1⟩ := hJ (s' + 1) (by omega) (by omega)
    have el1 := hrun (s' + 1) (by omega) (by omega)
    have o1 : Other t n (s' + 1) := ⟨by omega, by omega, by omega⟩
    have om : Other t n m := ⟨by omega, by omega, by omega⟩
    have os : Other t n s' := ⟨by omega, by omega, by omega⟩
    have hvm := tightPairing_Ico (supp := supp) (t := t) hem hlm
    rw [if_neg (by omega : firstSupport supp m ≠ 0), if_pos (Or.inl (by omega : m < t))] at hvm
    have hcard : (supp m).card = m - s' := by rw [hem, Nat.card_Ico, em]
    have hI1 : ¬ In (s' + 1) := fun hI => by
      have := (G.of_inside _ hI).2.1
      rw [Heavy, he1, Nat.card_Ico] at this
      omega
    have a1 : Adj s' (s' + 1) :=
      (G.adj_iff_Ico os o1 (by omega) hs0 he1).1.2 (by split_ifs <;> omega)
    have am : Adj s' m := (G.adj_iff_Ico os om (by omega) hs0 hem).1.2 (by split_ifs <;> omega)
    rcases G.no_claw s' (s' + 1) m t (by omega) (by omega) (by omega) a1 am (G.symm _ _ hts)
      with e | e | e
    · have := (G.adj_iff_Ico o1 om (by omega) he1 hem).1.1 e
      split_ifs at this <;> omega
    · have := (G.adj_tight _ o1 hI1).1.1 (G.symm _ _ e)
      rw [tightPairing_Ico he1 hl1] at this
      split_ifs at this <;> omega
    · have hIm : ¬ In m := fun hI => by
        obtain ⟨-, -, ⟨-, e'⟩ | ⟨e', -⟩⟩ := G.of_inside m hI
        · omega
        · exact e' (G.symm _ _ e)
      have := abs_le.1 (G.adj_tight m om hIm).2
      have hneg := G.pair_triangle s' m t am (G.symm _ _ hts) e
      rw [pair_of_lt os.2.2 om.2.2 (by omega), pairing_Ico hs0 hem (by omega),
        pair_comm (i := m) (j := t) (by omega), pair_self_left, pair_self_left,
        (G.first_of_heavy hst hs hs2 hbelow).2.2.2.1, if_pos (by omega : firstSupport supp m ≤ s'),
        show (s' - max 0 (firstSupport supp m) : ℕ) = 0 by omega,
        show tightPairing supp t m = 1 by omega] at hneg
      omega

/-- In a chain of expansions the excesses of the vectors up to one of norm at least three sum to
less than its index. -/
theorem sum_excess_lt {s : ℕ} (hst : s < t) (hs : Heavy supp s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) :
    ∀ u, u < t → ∑ x ∈ Ico 1 (u + 1), ((supp x).card - 1) ≤ u - 1 := by
  obtain ⟨hsb, hz, hexp⟩ := G.isExpandedFrom_of_heavy hst hs hs2 hbelow
  have hJ := G.eq_Ico_of_heavy hst hs hs2 hbelow
  have hc : ∀ x, 1 ≤ x → x < t → (supp x).card - 1 = x - firstSupport supp x - 1 := fun x h1 h2 => by
    obtain ⟨-, e⟩ := hJ x h1 h2
    conv_lhs => rw [e, Nat.card_Ico]
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ u), hc u hu0 hu]
    rcases Nat.lt_or_ge u s with hlt | hge
    · have := ih (u - 1) (by omega) (by omega)
      rw [show u - 1 + 1 = u by omega] at this
      have := hsb u hu0 hlt
      omega
    have hzero : ∀ a b, a ≤ b → (∀ x, a ≤ x → x < b → 1 ≤ x ∧ x < t ∧ firstSupport supp x + 1 = x) →
        ∑ x ∈ Ico a b, ((supp x).card - 1) = 0 := fun a b _ h => sum_eq_zero fun x hx => by
      rw [mem_Ico] at hx
      obtain ⟨h1, h2, h3⟩ := h x hx.1 hx.2
      rw [hc x h1 h2]
      omega
    rcases hge.eq_or_lt with e | hlt
    · rw [hzero 1 u hu0 fun x h1 h2 => ⟨h1, by omega, hsb x h1 (by omega)⟩, ← e, hz]
      omega
    rcases hexp u hlt (by omega) with e | ⟨hb, -, hrun⟩
    · have := ih (u - 1) (by omega) (by omega)
      rw [show u - 1 + 1 = u by omega] at this
      omega
    · simp only [Big] at hb
      rw [← sum_Ico_consecutive _ (show 1 ≤ firstSupport supp u + 1 + 1 by omega)
        (show firstSupport supp u + 1 + 1 ≤ u by omega), hzero _ u (by omega) fun x h1 h2 =>
          ⟨by omega, by omega, hrun x (by omega) h2⟩]
      have := ih (firstSupport supp u + 1) (by omega) (by omega)
      omega

/-- **Greene, Proposition 8.2.** Nothing follows the tight vector. -/
theorem eq_of_heavy {s : ℕ} (hst : s < t) (hs : Heavy supp s) (hs2 : 2 ≤ s)
    (hbelow : ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j) : n = t := by
  obtain ⟨hs0, hIs, hts, hps, h1s⟩ := G.first_of_heavy hst hs hs2 hbelow
  obtain ⟨hsb, hz, hexp⟩ := G.isExpandedFrom_of_heavy hst hs hs2 hbelow
  have hJ := G.eq_Ico_of_heavy hst hs hs2 hbelow
  have hn := G.le
  obtain ⟨ht1, h11, hp1⟩ := G.adj_one (by omega : 1 < t)
  by_contra hne
  set j := t + 1 with hj
  have hjo : Other t n j := ⟨by omega, by omega, by omega⟩
  have hroot : ∀ x, 1 ≤ x → x < t → Chain Adj (fun z => z ≠ j) x t := by
    intro x hx hxt
    obtain ⟨r, hr, hc⟩ := G.chain_root hst hs0 hs2 hbelow x hx hxt
    refine (hc.mono fun z hz => show z ≠ j by omega).trans (.single ?_ ?_ (by omega))
    · rcases hr with rfl | rfl
      · exact G.symm _ _ ht1
      · exact G.symm _ _ hts
    · rcases hr with rfl | rfl <;> omega
  -- `v_{t+1}` is just right
  obtain ⟨hlj, hmin, hej | ⟨k, hlk, hkj, hmem, hgap, hnext⟩⟩ := G.eq_Ico_or_gap hjo
  rotate_left
  · have hkt : k + 1 < t := by
      by_contra hle
      exact hgap ((show k + 1 = j - 1 by omega) ▸ G.pred_mem j hjo)
    obtain ⟨hlt, hek⟩ := hJ (k + 1) (by omega) hkt
    have hbig := (heavy_iff_of_eq_Ico hek).1 (hnext.resolve_left (by omega))
    exact G.false_of_gap hjo (fun e => absurd e (by omega)) hlk hmem hmin hkj hgap
      (Or.inr ⟨hek, by omega⟩) fun hk =>
        (hroot k hk (by omega)).trans (G.chain_symm (hroot (k + 1) (by omega) hkt))
  set k := firstSupport supp j with hk
  have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by
    have := (G.not_inside_succ (by omega) (by rw [← hj, hej, e, range_eq_Ico])).1
    omega
  have hv := tightPairing_Ico (supp := supp) (t := t) hej hlj
  rw [if_neg (by omega : k ≠ 0), if_pos (Or.inr ⟨by omega, by omega⟩ : _ ∨ _),
    min_eq_right (by omega : t ≤ j)] at hv
  have hI : ¬ In j := fun hI => by
    have hcard : (supp j).card = j - k := by rw [hej, Nat.card_Ico]
    obtain ⟨-, -, ⟨-, e⟩ | ⟨-, e | ⟨e, e'⟩⟩⟩ := G.of_inside j hI <;> omega
  obtain ⟨hadj, habs⟩ := G.adj_tight j hjo hI
  rw [abs_le] at habs
  have os : Other t n s := ⟨by omega, by omega, by omega⟩
  have o1 : Other t n 1 := ⟨le_rfl, by omega, by omega⟩
  have hsj := G.adj_iff_Ico os hjo (by omega) hs0 hej
  have h1j := G.adj_iff_Ico o1 hjo (by omega) h11 hej
  by_cases hc2 : k + 1 = t
  · -- `v_{t+1}` has norm three: the interval of `v_t` would be covered
    have htail : ∀ b, (∀ x, b ≤ x → x < t → firstSupport supp x + 1 = x) → 1 ≤ b → b ≤ t - 1 →
        Chain Adj (fun z => ¬ In z ∧ (z = j ∨ (b ≤ z ∧ z < t))) b j := by
      intro b hb hb1 hbt
      have hnI : ∀ z, b ≤ z → z < t → ¬ In z := fun z h1 h2 hIz => by
        obtain ⟨-, e⟩ := hJ z (by omega) h2
        have := (G.of_inside z hIz).2.1
        rw [heavy_iff_of_eq_Ico e] at this
        have := hb z h1 h2
        omega
      have up : ∀ d, b + d < t →
          Chain Adj (fun z => ¬ In z ∧ (z = j ∨ (b ≤ z ∧ z < t))) b (b + d) := by
        intro d
        induction d with
        | zero => intro _; exact .refl
        | succ d ih =>
          intro hd
          obtain ⟨l1, e1⟩ := hJ (b + d) (by omega) (by omega)
          obtain ⟨l2, e2⟩ := hJ (b + (d + 1)) (by omega) hd
          refine .tail (ih (by omega)) ⟨?_, ⟨hnI _ (by omega) (by omega),
            Or.inr ⟨by omega, by omega⟩⟩, ⟨hnI _ (by omega) hd, Or.inr ⟨by omega, hd⟩⟩⟩
          have := hb (b + (d + 1)) (by omega) hd
          refine (G.adj_iff_Ico ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
            (by omega) e1 e2).1.2 ?_
          split_ifs <;> omega
      have hup := up (t - 1 - b) (by omega)
      rw [show b + (t - 1 - b) = t - 1 by omega] at hup
      obtain ⟨l1, e1⟩ := hJ (t - 1) (by omega) (by omega)
      refine .tail hup ⟨?_, ⟨hnI _ hbt (by omega), Or.inr ⟨hbt, by omega⟩⟩, ⟨hI, Or.inl rfl⟩⟩
      refine (G.adj_iff_Ico ⟨by omega, by omega, by omega⟩ hjo (by omega) e1 hej).1.2 ?_
      split_ifs <;> omega
    obtain ⟨m, ⟨hm1, hmt, hmh⟩, hlast⟩ : ∃ m, (s ≤ m ∧ m < t ∧ Heavy supp m) ∧
        ∀ x, m < x → x < t → firstSupport supp x + 1 = x := by
      classical
      have hex : ∃ d, d < t ∧ Heavy supp (t - 1 - d) :=
        ⟨t - 1 - s, by omega, by rwa [show t - 1 - (t - 1 - s) = s by omega]⟩
      obtain ⟨d, ⟨hd, hdh⟩, hmn⟩ : ∃ d, (d < t ∧ Heavy supp (t - 1 - d)) ∧
          ∀ x, x < d → ¬ (x < t ∧ Heavy supp (t - 1 - x)) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun x => Nat.find_min hex⟩
      have hds : d ≤ t - 1 - s := by
        by_contra hgt
        exact hmn (t - 1 - s) (by omega)
          ⟨by omega, by rwa [show t - 1 - (t - 1 - s) = s by omega]⟩
      refine ⟨t - 1 - d, ⟨by omega, by omega, hdh⟩, fun x h1 h2 => ?_⟩
      have hnh := hmn (t - 1 - x) (by omega)
      rw [show t - 1 - (t - 1 - x) = x by omega] at hnh
      obtain ⟨hlx, e⟩ := hJ x (by omega) h2
      have := (heavy_iff_of_eq_Ico e).not.1 fun hh => hnh ⟨by omega, hh⟩
      omega
    obtain ⟨hlm, hem⟩ := hJ m (by omega) hmt
    have om : Other t n m := ⟨by omega, by omega, by omega⟩
    -- the first step from `m` towards `j`
    obtain ⟨b, hbj, hmb, hbt, hbs⟩ : ∃ b,
        Chain Adj (fun z => ¬ In z ∧ (z = j ∨ (m + 1 ≤ z ∧ z < t))) b j ∧ Adj m b ∧
          ¬ Adj t b ∧ (b = j ∨ (b = m + 1 ∧ m + 1 < t)) := by
      by_cases hmt' : m + 1 = t
      · refine ⟨j, .refl, (G.adj_iff_Ico om hjo (by omega) hem hej).1.2 ?_, fun e => ?_,
          Or.inl rfl⟩
        · split_ifs <;> omega
        · have := hadj.1 e
          omega
      · obtain ⟨l1, e1⟩ := hJ (m + 1) (by omega) (by omega)
        have el := hlast (m + 1) (by omega) (by omega)
        have o1' : Other t n (m + 1) := ⟨by omega, by omega, by omega⟩
        refine ⟨m + 1, htail (m + 1) (fun x h1 h2 => hlast x (by omega) h2) (by omega) (by omega),
          (G.adj_iff_Ico om o1' (lt_add_one m) hem e1).1.2 ?_, fun e => ?_,
          Or.inr ⟨rfl, by omega⟩⟩
        · split_ifs <;> omega
        · have hni : ¬ In (m + 1) := fun hI' => by
            have := (G.of_inside _ hI').2.1
            rw [heavy_iff_of_eq_Ico e1] at this
            omega
          have := (G.adj_tight _ o1' hni).1.1 e
          rw [tightPairing_Ico e1 l1] at this
          split_ifs at this <;> omega
    have hjh : Heavy supp j := (heavy_iff_of_eq_Ico hej).2 (by omega)
    by_cases hms : m = s
    · subst hms
      have hIb : ¬ In b := fun h => by
        rcases hbs with rfl | ⟨rfl, h'⟩
        · exact hI h
        · obtain ⟨l1, e1⟩ := hJ (m + 1) (by omega) h'
          have := (G.of_inside _ h).2.1
          rw [heavy_iff_of_eq_Ico e1] at this
          have := hlast (m + 1) (by omega) h'
          omega
      have hcard : (supp m).card = m := by rw [hs0, Nat.card_Ico]; omega
      have := G.engulf m b j hIs hts hmb (by omega) hbt (hbj.mono fun z hz => ⟨by
        rcases hz.2 with rfl | h <;> omega, hz.1⟩) hIb (by omega) hjh
      omega
    rcases hexp m (by omega) (by omega) with e | ⟨hbm, hbig, -⟩
    · have := (heavy_iff_of_eq_Ico hem).1 hmh
      omega
    set a := firstSupport supp m with ha
    have ha0 : 1 ≤ a := Nat.pos_of_ne_zero fun e => by
      have := hsb 1 le_rfl (by omega)
      simp only [Big, e] at hbig
      omega
    obtain ⟨hla, hea⟩ := hJ a ha0 (by omega)
    obtain ⟨r, hr, hc⟩ := G.chain_root hst hs0 hs2 hbelow a ha0 (by omega)
    have oa : Other t n a := ⟨ha0, by omega, by omega⟩
    have hma : Adj m a := G.symm _ _ ((G.adj_iff_Ico oa om hlm hea hem).1.2 (by
      rw [if_pos le_rfl]
      omega))
    have hab : ¬ Adj a b := fun e => by
      rcases hbs with rfl | ⟨rfl, h'⟩
      · have := (G.adj_iff_Ico oa hjo (by omega) hea hej).1.1 e
        rw [if_neg (by omega : ¬ k ≤ a)] at this
        omega
      · obtain ⟨l1, e1⟩ := hJ (m + 1) (by omega) h'
        have el := hlast (m + 1) (by omega) h'
        have := (G.adj_iff_Ico oa ⟨by omega, by omega, by omega⟩ (by omega) hea e1).1.1 e
        rw [if_neg (by omega : ¬ firstSupport supp (m + 1) ≤ a)] at this
        omega
    have hIm : In m := by
      have hvm := tightPairing_Ico (supp := supp) (t := t) hem hlm
      rw [if_pos (Or.inl hmt : _ ∨ _), if_neg (by omega : a ≠ 0), min_eq_left hmt.le] at hvm
      by_contra hIm
      have h := G.adj_tight m om hIm
      have := abs_le.1 h.2
      simp only [Big] at hbm
      -- then `v_a` would pair negatively with `v_t`
      obtain ⟨-, hpos⟩ := G.pair_pos_of_chain hma (G.symm _ _ (h.1.2 (by omega)))
        (show a ≠ t by omega) ((hc.mono fun z hz => show z ≠ m by omega).trans (.single
          (by rcases hr with rfl | rfl
              · exact G.symm _ _ ht1
              · exact G.symm _ _ hts)
          (by rcases hr with rfl | rfl <;> omega) (by omega)))
      rw [pair_comm (i := a) (j := t) (by omega), pair_self_left, pair_self_left,
        pair_comm (by omega : m ≠ a), pair_of_lt oa.2.2 om.2.2 hlm, pairing_Ico hea hem hlm,
        if_pos le_rfl, show (a - max (firstSupport supp a) a : ℕ) = 0 by omega,
        show tightPairing supp t m = 1 by omega, tightPairing_Ico hea hla] at hpos
      split_ifs at hpos <;> omega
    have hcov := G.crossing m a b r j (Ico 1 t) (fun z => z ≠ t ∧ z ≠ m ∧ (z = j ∨ z < t)) hIm
      (mem_Ico.2 ⟨by omega, hmt⟩)
      (fun z hz => ⟨hz.1, hz.2.1, fun h => mem_Ico.2 ⟨(G.of_inside z h).1.1, hz.2.2.resolve_left
        fun e => hI (e ▸ h)⟩⟩)
      (by rcases hr with rfl | rfl <;> assumption) hma hmb (by rcases hbs with h | h <;> omega) hab
      (by rcases hr with rfl | rfl <;> exact ⟨by omega, by omega, Or.inr (by omega)⟩)
      (by rcases hbs with rfl | ⟨rfl, h⟩
          · exact ⟨by omega, by omega, Or.inl rfl⟩
          · exact ⟨by omega, by omega, Or.inr h⟩)
      hI hjh
      (G.chain_symm (hc.mono fun z hz => show z ≠ t ∧ z ≠ m ∧ (z = j ∨ z < t) from
        ⟨by omega, by omega, Or.inr (by omega)⟩))
      (hbj.mono fun z hz => show z ≠ t ∧ z ≠ m ∧ (z = j ∨ z < t) from
        ⟨by rcases hz.2 with rfl | h <;> omega, by rcases hz.2 with rfl | h <;> omega,
          hz.2.imp_right fun h => h.2⟩)
    have := G.sum_excess_lt hst hs hs2 hbelow (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    omega
  · -- norm two or four: a claw at `t` or a negative triangle
    have hne' : ¬ Adj 1 j ∧ ¬ Adj s j := by
      have h1 : ∀ r, Adj t r → Adj r j → 0 < pair supp t t r * pair supp t r j * pair supp t j t :=
        fun r a b => G.pair_triangle t r j a (hadj.2 (by omega)) b
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have hp := h1 1 ht1 e
        rw [pair_of_lt o1.2.2 hjo.2.2 (by omega), pairing_Ico h11 hej (by omega),
          pair_comm (i := j) (j := t) (by omega), pair_self_left, pair_self_left, hp1] at hp
        have he := h1j.1.1 e
        rcases (by omega : k = t ∨ k + 2 = t) with hkt | hk2
        · rw [if_neg (by omega : ¬ k ≤ 1)] at he
          omega
        · rw [show tightPairing supp t j = 1 by omega, one_mul, mul_one] at hp
          split_ifs at he hp <;> omega
      · have hp := h1 s hts e
        rw [pair_of_lt os.2.2 hjo.2.2 (by omega), pairing_Ico hs0 hej (by omega),
          pair_comm (i := j) (j := t) (by omega), pair_self_left, pair_self_left, hps] at hp
        have he := hsj.1.1 e
        rcases (by omega : k = t ∨ k + 2 = t) with hkt | hk2
        · rw [if_neg (by omega : ¬ k ≤ s)] at he
          omega
        · rw [show tightPairing supp t j = 1 by omega, mul_one] at hp
          have := pos_of_mul_pos_right hp (by omega)
          split_ifs at this he <;> omega
    rcases G.no_claw t 1 s j (by omega) (by omega) (by omega) ht1 hts (hadj.2 (by omega))
      with e | e | e
    · exact h1s e
    · exact hne'.1 e
    · exact hne'.2 e

/-- **Greene, Proposition 8.2**, as a shape. -/
theorem isEightShape (hex : ∃ i, 1 ≤ i ∧ i < t ∧ Heavy supp i) : IsEightShape supp t n := by
  classical
  obtain ⟨s, ⟨hs1, hst, hs⟩, hbelow⟩ : ∃ s, (1 ≤ s ∧ s < t ∧ Heavy supp s) ∧
      ∀ j, 1 ≤ j → j < s → ¬ Heavy supp j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj hjs hh => Nat.find_min hex hjs
      ⟨hj, hjs.trans (Nat.find_spec hex).2.1, hh⟩⟩
  have hs2 : 2 ≤ s := by
    by_contra h
    obtain rfl : s = 1 := by omega
    rw [Heavy, (G.adj_one hst).2.1, Nat.card_Ico] at hs
    omega
  obtain ⟨hsb, hz, hexp⟩ := G.isExpandedFrom_of_heavy hst hs hs2 hbelow
  have hnt := G.eq_of_heavy hst hs hs2 hbelow
  exact ⟨firstSupport supp, s, hs2, hst, hnt, hsb, hz, hexp,
    fun i hi hin hit => G.eq_Ico_of_heavy hst hs hs2 hbelow i hi (by omega)⟩

end IsTightGraph

end Greene.Tight
