/-
The vectors after those inside a breakable tight interval.
-/
import Canon.Lemmas.Greene.Tight.Segment

/-!
# After the vectors inside the tight interval

What Propositions 8.6-8.8 of Greene's paper on the lens space realisation problem share: besides
the first vector `g` with a vertex inside the tight interval there is at most `g + 1`, and after
them at most one vector has norm at least three, with support an interval starting below `g`.

## Main statements

* `Greene.Tight.IsTightGraph.eq_succ_of_inside`: the vectors inside.
* `Greene.Tight.IsTightGraph.false_of_two`, `false_of_run`, `false_of_claw_low`.
* `Greene.Tight.IsTightGraph.exists_tail`: the vectors after them.
-/

namespace Greene.Tight

open Finset Gappy

variable {supp : ℕ → Finset ℕ} {t n : ℕ} {Adj : ℕ → ℕ → Prop} {In : ℕ → Prop}

namespace IsTightGraph

variable (G : IsTightGraph supp t n Adj In)
include G

/-- Adjacency of two vectors that are not tight is their pairing, of absolute value one. -/
theorem adj_pairing {i j : ℕ} (hi : Other t n i) (hj : Other t n j) (hij : i < j) :
    (Adj i j ↔ pairing supp i j ≠ 0) ∧ -1 ≤ pairing supp i j ∧ pairing supp i j ≤ 1 := by
  obtain ⟨h1, h2⟩ := G.adj_iff i j hi hj hij.ne
  rw [pair_of_lt hi.2.2 hj.2.2 hij] at h1 h2
  exact ⟨h1, abs_le.1 h2⟩

/-- Any two indices below `m > t` are connected avoiding `m`. -/
theorem chain_avoid (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {i j m : ℕ} (htm : t < m)
    (hi : 1 ≤ i) (him : i < m) (hj : 1 ≤ j) (hjm : j < m) (hmn : m ≤ n) :
    Chain Adj (fun x => x ≠ m) i j :=
  ((G.chain_max i hi (by omega) fun x h1 h2 _ => hsmall x h1 h2).mono fun x hx => by omega).trans
    (G.chain_symm
      ((G.chain_max j hj (by omega) fun x h1 h2 _ => hsmall x h1 h2).mono fun x hx => by omega))

/-- A pairing with a vector whose support lies above the smaller index vanishes. -/
theorem not_adj_of_lt_low {x y l : ℕ} (hx : 1 ≤ x) (hxl : x < l) (hy : Other t n y)
    (hyI : ¬ In y) (hly : l < y) (hsupp : ∀ z ∈ supp y, l ≤ z) : ¬ Adj x y := by
  intro h
  by_cases hxt : x = t
  · refine (G.adj_tight y hy hyI).1.1 (hxt ▸ h) ?_
    have h0 : supp y ∩ range t = ∅ := by
      ext z
      simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
      intro hz
      have := hsupp z hz
      omega
    have h2 : ¬(y < t ∨ t ∈ supp y) := fun h => h.elim (by omega) fun h => by
      have := hsupp t h
      omega
    rw [tightPairing, h0, if_neg (fun h => by have := hsupp 0 h; omega), if_neg h2, card_empty]
    rfl
  · have hxo : Other t n x := ⟨hx, by have := hy.2.1; omega, hxt⟩
    refine (G.adj_pairing hxo hy (by omega)).1.1 h ?_
    have h0 : supp x ∩ supp y = ∅ := by
      ext z
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hz hzy
      have := G.lt_of_mem x hxo z hz
      have := hsupp z hzy
      omega
    rw [pairing, h0, if_neg (fun h => by have := hsupp x h; omega), card_empty]
    rfl

/-- The end piece `g` and another vector inside the tight interval have neighbouring indices. -/
theorem eq_succ_of_inside (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {g h : ℕ} (hg : In g)
    (hgP : supp g = insert (g - 1) (range t)) (htg : Adj t g) (hh : In h) (hgh : g < h) :
    h = g + 1 ∧ (supp h = {t - 1, g}) ∧ (2 ≤ t → ¬ Adj t h) := by
  obtain ⟨hgo, -, -⟩ := G.of_inside g hg
  obtain ⟨hho, -, -⟩ := G.of_inside h hh
  obtain ⟨hg2, -⟩ := G.inside_cases hsmall hg
  obtain ⟨hh2, hcase⟩ := G.inside_cases hsmall hh
  obtain ⟨hadj, hlo, hhi⟩ := G.adj_pairing hgo hho hgh
  have ht1 := G.one_le
  rcases hcase with ⟨hhP, hth⟩ | ⟨ht, hhQ, hth⟩
  · have hv : pairing supp g h = (t : ℤ) - if g = h - 1 then 1 else 0 := by
      have h0 : supp g ∩ supp h = range t := by
        rw [hgP, hhP]
        ext x
        simp only [mem_inter, mem_insert, mem_range]
        omega
      rw [pairing, h0, card_range, if_congr (show g ∈ supp h ↔ g = h - 1 by
        rw [hhP]; simp only [mem_insert, mem_range]; omega) rfl rfl]
    have hna : ¬ Adj g h := G.not_adj_ends g h hg hh htg hth
    have hz : pairing supp g h = 0 := by
      by_contra hne
      exact hna (hadj.2 hne)
    rw [hv] at hz
    have ht : t = 1 := by split_ifs at hz <;> omega
    have hh' : g = h - 1 := by
      by_contra hne
      rw [if_neg hne] at hz
      omega
    refine ⟨by omega, ?_, fun h2 => by omega⟩
    rw [hhP, ← hh', ht]
    exact Finset.pair_comm _ _
  · have hh' : h = g + 1 := by
      by_contra hne
      have hv : pairing supp g h = 1 := by
        have h0 : supp g ∩ supp h = {t - 1} := by
          rw [hgP, hhQ]
          ext x
          simp only [mem_inter, mem_insert, mem_range, mem_singleton]
          omega
        rw [pairing, h0, card_singleton, if_neg (by rw [hhQ]; simp; omega)]
        rfl
      have ho : Other t n (t - 1) := ⟨by omega, by have := G.le; omega, by omega⟩
      have hta : Adj (t - 1) h := G.adj_first hho (by omega) (by rw [hhQ]; simp)
        (fun x hx => by rw [hhQ] at hx; simp at hx; omega) (fun e => absurd e (by omega))
      have := G.adj_of_chain h g (t - 1) (G.symm _ _ (hadj.2 (by omega))) (G.symm _ _ hta)
        (by omega) (G.chain_avoid hsmall (by omega) hgo.1 hgh (by omega) (by omega) hho.2.1)
      refine (G.adj_pairing ho hgo (by omega)).1.1 (G.symm _ _ this) ?_
      have h0 : supp (t - 1) ∩ supp g = {t - 2} := by
        rw [hsmall (t - 1) (by omega) (by omega), hgP]
        ext x
        simp only [mem_inter, mem_insert, mem_range, mem_singleton]
        omega
      rw [pairing, h0, card_singleton, if_pos (by rw [hgP]; simp; omega)]
      rfl
    exact ⟨hh', by rw [hhQ, hh', Nat.add_sub_cancel], fun _ => hth⟩

/-- A support outside the tight interval with a gap has one before a vector inside it. -/
theorem eq_Ico_or_gap_inside (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {j : ℕ}
    (hjo : Other t n j) (htj : t < j) (hI : ¬ In j)
    (hprev : ∀ x, 1 ≤ x → x < j → x ≠ t → ¬ In x → supp x = Ico (firstSupport supp x) x) :
    supp j = Ico (firstSupport supp j) j ∨
      ∃ k, firstSupport supp j ≤ k ∧ k + 1 < j ∧ Ico (firstSupport supp j) (k + 1) ⊆ supp j ∧
        k + 1 ∉ supp j ∧ In (k + 1) := by
  obtain ⟨-, hmin, he | ⟨k, hlk, hkj, hmem, hgap, hnext⟩⟩ := G.eq_Ico_or_gap hjo
  · exact Or.inl he
  refine Or.inr ⟨k, hlk, hkj, hmem, hgap, ?_⟩
  by_contra hkI
  have hjn := hjo.2.1
  refine G.false_of_gap (a := firstSupport supp (k + 1)) hjo (fun _ => hI) hlk hmem hmin hkj hgap
    ?_ fun hk => G.chain_avoid hsmall htj hk (by omega) (by omega) hkj hjn
  by_cases hkt : k + 1 = t
  · exact Or.inl hkt
  have he := hprev (k + 1) (by omega) hkj hkt hkI
  have := (heavy_iff_of_eq_Ico he).1 (hnext.resolve_left hkt)
  exact Or.inr ⟨he, by omega⟩

/-- Two vectors of norm at least three outside the tight interval do not start below it. -/
theorem false_of_two (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {m j a b : ℕ}
    (hm : Other t n m) (hj : Other t n j) (hmI : ¬ In m) (hjI : ¬ In j) (hmj : m < j)
    (ha : supp m = Ico a m) (hb : supp j = Ico b j) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ham : a + 2 ≤ m) (hbm : b + 2 ≤ m) (htm : t < m)
    (hIn : ∀ x, x ≤ max a b → ¬ In x) : False := by
  have hjn := hj.2.1
  have hadj : Adj m j := (G.adj_pairing hm hj hmj).1.2 (by
    rw [pairing_Ico ha hb hmj, if_pos (by omega)]
    omega)
  have to_t : ∀ y c avoid, Other t n y → ¬ In y → supp y = Ico c y → 1 ≤ c → c ≤ max a b →
      c + 2 ≤ y → m ≤ avoid → y ≠ avoid →
      Chain Adj (fun x => ¬ In x ∧ x ≠ avoid) t y := fun y c avoid hy hyI hey hc hcm hcy hma hya =>
    (G.chain_symm ((G.chain_max c hc (by omega) fun x h1 h2 _ => hsmall x h1 h2).mono
      fun x hx => ⟨by
        rcases hx with hx | rfl
        · exact hIn x (by omega)
        · exact G.not_inside_self, by omega⟩)).trans
    (.single (G.adj_first hy hc (hey ▸ mem_Ico.2 ⟨le_rfl, by omega⟩)
      (fun x hx => by rw [hey, mem_Ico] at hx; exact hx.1) fun _ => hyI)
      ⟨hIn c hcm, by omega⟩ ⟨hyI, hya⟩)
  exact G.no_triple (fun x => ¬ In x) (Or.inr fun _ hx => hx) t m j htm.ne (by omega) hmj.ne
    G.not_inside_self hmI hjI (Or.inl rfl) (Or.inr ((heavy_iff_of_eq_Ico ha).2 ham))
    (Or.inr ((heavy_iff_of_eq_Ico hb).2 (by omega)))
    (to_t m a j hm hmI ha ha1 (le_max_left _ _) ham hmj.le hmj.ne)
    (to_t j b m hj hjI hb hb1 (le_max_right _ _) (by omega) le_rfl hmj.ne')
    (.single hadj ⟨hmI, by omega⟩ ⟨hjI, by omega⟩)

/-- No run of norm two leads from a vector inside the tight interval to one of norm at least
three outside (Greene, Lemma 8.5). -/
theorem false_of_run (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {i l j : ℕ} (hi : In i)
    (hil : i ≤ l) (hlj : l + 2 ≤ j) (hj : Other t n j) (hjI : ¬ In j) (hej : supp j = Ico l j)
    (hrun : ∀ x, i < x → x ≤ l → supp x = {x - 1}) : False := by
  obtain ⟨hio, -, -⟩ := G.of_inside i hi
  obtain ⟨hi2, hcase⟩ := G.inside_cases hsmall hi
  have hjn := hj.2.1
  have ht1 := G.one_le
  have hother : ∀ x, i ≤ x → x ≤ l → Other t n x := fun x h1 h2 => ⟨by omega, by omega, by omega⟩
  have hlj' : Adj l j := G.adj_first hj (by omega) (hej ▸ mem_Ico.2 ⟨le_rfl, by omega⟩)
    (fun x hx => by rw [hej, mem_Ico] at hx; exact hx.1) (fun e => absurd e (by omega))
  have hstep : ∀ x, i ≤ x → x < l → Adj x (x + 1) := fun x h1 h2 => by
    have hs := hrun (x + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    exact G.adj_first (hother (x + 1) (by omega) (by omega)) (by omega) (by rw [hs]; simp)
      (fun z hz => by rw [hs, mem_singleton] at hz; omega) (fun e => absurd e (by omega))
  have hP : ∀ x, i < x → x ≤ l → x ≠ t ∧ ¬ In x := fun x h1 h2 =>
    ⟨by omega, G.not_inside_of_small (hrun x h1 h2)⟩
  obtain ⟨b, hib, hbj, hbt, hb⟩ : ∃ b, Adj i b ∧ Chain Adj (fun x => x ≠ t ∧ ¬ In x) b j ∧
      b ≠ t ∧ i < b ∧ ¬ In b ∧ ∃ c, supp b = Ico c b ∧ i ≤ c ∧ c < b := by
    rcases hil.eq_or_lt with e | hlt
    · exact ⟨j, e ▸ hlj', .refl, hj.2.2, by omega, hjI, l, hej, hil, by omega⟩
    · have hs := hrun (i + 1) (by omega) hlt
      refine ⟨i + 1, hstep i le_rfl hlt, ?_, by omega, by omega, G.not_inside_of_small hs, i, ?_,
        le_rfl, by omega⟩
      · have key : ∀ x, i + 1 ≤ x → x ≤ l → Chain Adj (fun x => x ≠ t ∧ ¬ In x) (i + 1) x := by
          intro x
          induction x with
          | zero => intro h; omega
          | succ x ih =>
            intro h1 h2
            rcases h1.eq_or_lt with e | hlt'
            · exact e ▸ .refl
            · exact .tail (ih (by omega) (by omega)) ⟨hstep x (by omega) (by omega),
                hP x (by omega) (by omega), hP (x + 1) (by omega) h2⟩
        exact .tail (key l hlt le_rfl) ⟨hlj', hP l hlt le_rfl, hj.2.2, hjI⟩
      · rw [hs, Nat.add_sub_cancel]
        simp
  obtain ⟨hib', hbI, c, hec, hic, hcb⟩ := hb
  have hjh : Heavy supp j := (heavy_iff_of_eq_Ico hej).2 hlj
  have hbn : b ≤ n := (G.dom b i (G.symm _ _ hib)).2.1
  have hbo : Other t n b := ⟨by omega, hbn, hbt⟩
  have hlow : ∀ x, 1 ≤ x → x < c → ¬ Adj x b := fun x h1 h2 => G.not_adj_of_lt_low h1 h2
    hbo hbI hcb fun z hz => by rw [hec, mem_Ico] at hz; exact hz.1
  rcases hcase with ⟨hP', hti⟩ | ⟨ht2, hQ, hti⟩
  · have := G.engulf i b j hi hti hib hbt (hlow t ht1 (by omega)) hbj hbI hj.2.2 hjh
    have : (supp i).card ≤ t + 1 := by
      rw [hP']
      exact (card_insert_le _ _).trans (by rw [card_range])
    omega
  · have hrun1 : ∀ x, 1 ≤ x → x < t → Chain Adj (fun z => z < t) 1 x := by
      intro x
      induction x with
      | zero => intro h; omega
      | succ x ih =>
        intro h1 h2
        rcases h1.eq_or_lt with e | hlt'
        · exact e ▸ .refl
        · have hs := hsmall (x + 1) h1 h2
          rw [Nat.add_sub_cancel] at hs
          exact .tail (ih (by omega) (by omega)) ⟨G.adj_first
            ⟨h1, by have := G.le; omega, by omega⟩ (by omega) (by rw [hs]; simp)
            (fun z hz => by rw [hs, mem_singleton] at hz; omega) (fun e => absurd e (by omega)),
            by omega, h2⟩
    have hta : Adj i (t - 1) := G.symm _ _ (G.adj_first hio (by omega) (by rw [hQ]; simp)
      (fun x hx => by rw [hQ] at hx; simp at hx; omega) (fun e => absurd e (by omega)))
    have hs1 := hsmall 1 le_rfl (by omega)
    have hnI : ∀ z, z < t → ¬ In z := fun z hz hIz => by
      have := (G.inside_cases hsmall hIz).1
      omega
    have ht1' : Adj t 1 := (G.adj_tight 1 ⟨le_rfl, by have := G.le; omega, by omega⟩
      (G.not_inside_of_small hs1)).1.2 (by
        rw [tightPairing_of_lt hs1 le_rfl (by omega), if_pos rfl]; omega)
    have := G.crossing i (t - 1) b 1 j {i} (fun z => z ≠ t ∧ z ≠ i ∧ ¬ In z) hi
      (mem_singleton_self i) (fun z hz => ⟨hz.1, hz.2.1, fun e => absurd e hz.2.2⟩) ht1' hta hib
      (by omega) (hlow (t - 1) (by omega) (by omega))
      ⟨by omega, by omega, hnI 1 (by omega)⟩ ⟨hbt, by omega, hbI⟩ hjI hjh
      ((hrun1 (t - 1) (by omega) (by omega)).mono fun z hz => ⟨by omega, by omega, hnI z hz⟩)
      (hbj.mono fun z hz => ⟨hz.1, fun e => hz.2 (e ▸ hi), hz.2⟩)
    rw [sum_singleton, hQ, card_pair (by omega)] at this
    omega

/-- No claw: a vector of norm at least three does not start at an index from which one of norm
two follows and to which a smaller neighbour leads. -/
theorem false_of_claw_low {l j a : ℕ} (htl : t < l) (hlj : l + 2 ≤ j) (hj : Other t n j)
    (hjI : ¬ In j) (hej : supp j = Ico l j) (hs : supp (l + 1) = {l}) (hlI : ¬ In l)
    (ha : 1 ≤ a) (hel : supp l = Ico a l) (hal : a < l) : False := by
  have hjn := hj.2.1
  have hlo : Other t n l := ⟨by omega, by omega, by omega⟩
  have hl1o : Other t n (l + 1) := ⟨by omega, by omega, by omega⟩
  have h1I : ¬ In (l + 1) := G.not_inside_of_small (by rw [hs, Nat.add_sub_cancel])
  have a1 : Adj l (l + 1) := G.adj_first hl1o (by omega) (by rw [hs]; simp)
    (fun z hz => by rw [hs, mem_singleton] at hz; omega) (fun e => absurd e (by omega))
  have a2 : Adj l j := G.adj_first hj (by omega) (hej ▸ mem_Ico.2 ⟨le_rfl, by omega⟩)
    (fun x hx => by rw [hej, mem_Ico] at hx; exact hx.1) (fun e => absurd e (by omega))
  have a3 : Adj a l := G.adj_first hlo ha (hel ▸ mem_Ico.2 ⟨le_rfl, hal⟩)
    (fun x hx => by rw [hel, mem_Ico] at hx; exact hx.1) fun _ => hlI
  rcases G.no_claw l a (l + 1) j (by omega) (by omega) (by omega) (G.symm _ _ a3) a1 a2
    with h | h | h
  · exact G.not_adj_of_lt_low ha hal hl1o h1I (by omega)
      (fun z hz => by rw [hs, mem_singleton] at hz; omega) h
  · exact G.not_adj_of_lt_low ha hal hj hjI (by omega)
      (fun z hz => by rw [hej, mem_Ico] at hz; exact hz.1) h
  · refine (G.adj_pairing hl1o hj (by omega)).1.1 h ?_
    rw [pairing, hs, hej, if_pos (mem_Ico.2 ⟨by omega, by omega⟩),
      inter_eq_left.2 (singleton_subset_iff.2 (mem_Ico.2 ⟨le_rfl, by omega⟩)), card_singleton]
    rfl

/-- **After the vectors inside the tight interval**: all have norm two but for at most one, whose
support is an interval from an allowed first index, below the first index inside. -/
theorem exists_tail (hsmall : ∀ x, 1 ≤ x → x < t → supp x = {x - 1}) {g top k₀ : ℕ}
    {K : ℕ → Prop} (hK₀ : K k₀) (hgtop : g = top ∨ g + 1 = top) (hg : In g) (htop : In top)
    (honly : ∀ x, In x → x = g ∨ x = top)
    (hseg : ∀ x, 1 ≤ x → x < g → x ≠ t → supp x = Ico (firstSupport supp x) x)
    (hgap : ∀ j k, top < j → Other t n j → firstSupport supp j ≤ k →
      Ico (firstSupport supp j) (k + 1) ⊆ supp j → k + 1 ∉ supp j → In (k + 1) → False)
    (hlow : ∀ j l, top < j → Other t n j → supp j = Ico l j → l + 2 ≤ j → l < g → K l ∧ 1 ≤ l) :
    ∃ k, K k ∧ HasTail supp n k top := by
  have hgt : t + 2 ≤ g := (G.inside_cases hsmall hg).1
  have hgn : g ≤ n := (G.of_inside g hg).1.2.1
  have hnI : ∀ x, x ≠ g → x ≠ top → ¬ In x := fun x h1 h2 hI => (honly x hI).elim h1 h2
  have main : ∀ j, top < j → j ≤ n → supp j = {j - 1} ∨
      ∃ l, supp j = Ico l j ∧ l + 2 ≤ j ∧ K l ∧ 1 ≤ l ∧ l < g ∧
        ∀ x, top < x → x < j → supp x = {x - 1} := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjn
      have hjo : Other t n j := ⟨by omega, hjn, by omega⟩
      have hjI : ¬ In j := hnI j (by omega) (by omega)
      rcases G.small_or_heavy hjo with hs | hjh
      · exact Or.inl hs
      have hint : ∀ x, 1 ≤ x → x < j → x ≠ t → ¬ In x →
          firstSupport supp x < x ∧ supp x = Ico (firstSupport supp x) x := fun x h1 h2 h3 h4 => by
        have he : ∃ a, a < x ∧ supp x = Ico a x := by
          by_cases hxg : x < g
          · exact ⟨_, (G.eq_Ico_or_gap ⟨h1, by omega, h3⟩).1, hseg x h1 hxg h3⟩
          have hx : top < x := by
            have : x ≠ g := fun e => h4 (e ▸ hg)
            have : x ≠ top := fun e => h4 (e ▸ htop)
            omega
          rcases ih x h2 hx (by omega) with hs | ⟨l, hl, hlx, -⟩
          · exact ⟨x - 1, by omega, by rw [hs]; ext; simp; omega⟩
          · exact ⟨l, by omega, hl⟩
        obtain ⟨a, ha, hea⟩ := he
        rw [firstSupport_eq hea ha]
        exact ⟨ha, hea⟩
      rcases G.eq_Ico_or_gap_inside hsmall hjo (by omega) hjI fun x h1 h2 h3 h4 =>
          (hint x h1 h2 h3 h4).2 with hej | ⟨k, hlk, -, hmem, hgap', hkI⟩
      swap
      · exact (hgap j k hj hjo hlk hmem hgap' hkI).elim
      set l := firstSupport supp j
      have hlj := (heavy_iff_of_eq_Ico hej).1 hjh
      refine Or.inr ⟨l, hej, hlj, ?_⟩
      -- an earlier vector of norm at least three
      have prior : ∀ m, top < m → m < j → supp m ≠ {m - 1} →
          ∃ a, supp m = Ico a m ∧ a + 2 ≤ m ∧ 1 ≤ a ∧ a < g ∧
            ∀ x, top < x → x < j → x ≠ m → supp x = {x - 1} := fun m h1 h2 hm => by
        obtain ⟨a, ha, ham, -, ha1, hag, hbelow⟩ := (ih m h2 h1 (by omega)).resolve_left hm
        refine ⟨a, ha, ham, ha1, hag, fun x hx hxj hxm => ?_⟩
        by_contra hxs
        rcases Nat.lt_or_gt_of_ne hxm with hlt | hgt'
        · exact hxs (hbelow x hx hlt)
        · obtain ⟨b, -, -, -, -, -, hb⟩ := (ih x hxj hx (by omega)).resolve_left hxs
          exact hm (hb m h1 hgt')
      by_cases hlg : l < g
      · obtain ⟨hK, hl1⟩ := hlow j l hj hjo hej hlj hlg
        refine ⟨hK, hl1, hlg, fun m h1 h2 => ?_⟩
        by_contra hm
        obtain ⟨a, ha, ham, ha1, hag, -⟩ := prior m h1 h2 hm
        exact G.false_of_two hsmall ⟨by omega, by omega, by omega⟩ hjo
          (hnI m (by omega) (by omega)) hjI h2 ha hej ha1 hl1 ham (by omega) (by omega)
          fun x hx => hnI x (by omega) (by omega)
      exfalso
      -- otherwise it starts on a run from a vertex inside, or next to a smaller one
      by_cases hlt : l < top
      · exact G.false_of_run hsmall hg (by omega) hlj hjo hjI hej fun x h1 h2 => by omega
      by_cases hm : ∃ m, top < m ∧ m ≤ l ∧ supp m ≠ {m - 1}
      swap
      · exact G.false_of_run hsmall htop (by omega) hlj hjo hjI hej fun x h1 h2 => by
          by_contra hx
          exact hm ⟨x, h1, h2, hx⟩
      obtain ⟨m, hm1, hm2, hm3⟩ := hm
      obtain ⟨a, ha, ham, ha1, hag, huniq⟩ := prior m hm1 (by omega) hm3
      have hs : supp (l + 1) = {l} := by
        rw [huniq (l + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
      by_cases hlm : l = m
      · exact G.false_of_claw_low (by omega) hlj hjo hjI hej hs (hnI l (by omega) (by omega)) ha1
          (hlm ▸ ha) (by omega)
      · have hsl := huniq l (by omega) (by omega) hlm
        refine G.false_of_claw_low (a := l - 1) (by omega) hlj hjo hjI hej hs
          (G.not_inside_of_small hsl) (by omega) ?_ (by omega)
        rw [hsl]
        ext
        simp
        omega
  by_cases hex : ∃ m, top < m ∧ m ≤ n ∧ supp m ≠ {m - 1}
  · obtain ⟨m, hm1, hm2, hm3⟩ := hex
    obtain ⟨k, hk, -, hK, -, -, hbelow⟩ := (main m hm1 hm2).resolve_left hm3
    refine ⟨k, hK, m, fun i hi hin => ?_⟩
    rcases Nat.lt_trichotomy i m with h | rfl | h
    · exact Or.inl (hbelow i hi h)
    · exact Or.inr ⟨rfl, hk⟩
    · refine Or.inl ?_
      by_contra hne
      obtain ⟨b, -, -, -, -, -, hb⟩ := (main i hi hin).resolve_left hne
      exact hm3 (hb m hm1 h)
  · exact ⟨k₀, hK₀, 0, fun i hi hin => Or.inl (by
      by_contra hne
      exact hex ⟨i, hi, hin, hne⟩)⟩

end IsTightGraph

end Greene.Tight
