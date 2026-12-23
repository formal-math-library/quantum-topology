import Canon.Lemmas.Greene.IntersectionGraph.Graph

/-!
# Triangles and the first vector of norm at least three

Vectors of norm two form paths in the intersection graph, a triangle of unbreakable vectors has
exactly one of them (Greene, Lemma 4.13), and the first vector of norm at least three is just
right with support starting at `0` or `1` (Lemma 4.16).

## Main statements

* `Greene.LinearModel.norm_eq_two_of_triangle`: the vectors of a triangle.
* `Greene.LinearModel.norm_eq_two_below_triangle`: below a triangle with non-gappy top.
* `Greene.LinearModel.mem_maxSet_of_first`: the first vector of norm at least three.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace IsChangemaker

/-- A standard vector of norm two is not tight. -/
theorem not_isTightAt_of_norm_eq_two {j : Fin (n + 1)} (hj : j ≠ 0)
    (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2) : ¬ IsTightAt σ j := fun ht => by
  rw [dotProduct_self_of_isTightAt hj ht] at h2
  omega

/-- The index before a non-zero one. -/
theorem exists_pred {j : Fin (n + 1)} (hj : j ≠ 0) : ∃ i : Fin (n + 1), (i : ℕ) + 1 = j :=
  ⟨⟨(j : ℕ) - 1, by omega⟩, by
    have := Fin.pos_iff_ne_zero.2 hj
    rw [Fin.lt_def] at this
    simp only [Fin.val_zero] at this
    simp; omega⟩

end IsChangemaker

namespace LinearModel

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- A norm-two vector pairs with an earlier one only if that is its predecessor. -/
theorem val_succ_of_dotProduct_ne_zero (h : IsChangemaker σ) {i j : Idx n}
    (hij : (i : Fin (n + 1)) < j) (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2)
    (hne : standardVector σ j ⬝ᵥ standardVector σ i ≠ 0) :
    ((i : Fin (n + 1)) : ℕ) + 1 = (j : Fin (n + 1)) := by
  obtain ⟨p, hp⟩ := IsChangemaker.exists_pred j.2
  rw [h.dotProduct_of_norm_eq_two hp h2, standardVector_of_gt hij, sub_zero] at hne
  have hle : p ≤ (i : Fin (n + 1)) := not_lt.1 fun hlt => hne (standardVector_of_gt hlt)
  rw [Fin.le_def] at hle
  rw [Fin.lt_def] at hij
  omega

/-- Consecutive indices of which the larger has norm two are adjacent. -/
theorem adj_succ {i j : Idx n} (hij : ((i : Fin (n + 1)) : ℕ) + 1 = (j : Fin (n + 1)))
    (hi : h.Unbreakable i) (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2) :
    (M.graph h).Adj i j := by
  have hlt : (i : Fin (n + 1)) < j := by rw [Fin.lt_def]; omega
  rw [M.adj_iff h (fun e => hlt.ne (by rw [e])) hi
    (h.unbreakable_of_not_isTightAt (IsChangemaker.not_isTightAt_of_norm_eq_two j.2 h2)),
    dotProduct_comm, h.dotProduct_of_norm_eq_two hij h2, standardVector_self,
    standardVector_of_gt hlt]
  norm_num

/-- A chain of vectors of norm two above an unbreakable one connects it to its last index. -/
theorem connects_of_run {P : Idx n → Prop} {l i : Idx n}
    (hli : ((l : Fin (n + 1)) : ℕ) ≤ (i : Fin (n + 1))) (hl : h.Unbreakable l)
    (hP : ∀ x : Idx n, ((l : Fin (n + 1)) : ℕ) ≤ (x : Fin (n + 1)) →
      ((x : Fin (n + 1)) : ℕ) ≤ (i : Fin (n + 1)) → P x)
    (hrun : ∀ x : Idx n, ((l : Fin (n + 1)) : ℕ) < (x : Fin (n + 1)) →
      ((x : Fin (n + 1)) : ℕ) ≤ (i : Fin (n + 1)) →
      standardVector σ x ⬝ᵥ standardVector σ x = 2) :
    M.Connects h P l i := by
  suffices key : ∀ d, ∀ x : Idx n, ((x : Fin (n + 1)) : ℕ) = (l : Fin (n + 1)) + d →
      ((x : Fin (n + 1)) : ℕ) ≤ (i : Fin (n + 1)) → M.Connects h P l x from
    key ((i : Fin (n + 1)) - (l : Fin (n + 1)) : ℕ) i (by omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro x hx _
    rw [show x = l from Subtype.ext (Fin.ext (by simpa using hx))]
    exact .refl
  | succ d ih =>
    intro x hx hxi
    obtain ⟨p, hp⟩ := IsChangemaker.exists_pred x.2
    have hp0 : p ≠ 0 := fun e => by
      have := Fin.pos_iff_ne_zero.2 l.2
      rw [Fin.lt_def] at this
      simp [e] at hp this
      omega
    have hpu : h.Unbreakable ⟨p, hp0⟩ := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [show (⟨p, hp0⟩ : Idx n) = l from Subtype.ext (Fin.ext (by simp; omega))]
        exact hl
      · exact h.unbreakable_of_not_isTightAt (IsChangemaker.not_isTightAt_of_norm_eq_two hp0
          (hrun ⟨p, hp0⟩ (by simp; omega) (by simp; omega)))
    exact .tail (ih ⟨p, hp0⟩ (by simp; omega) (by simp; omega))
      ⟨M.adj_succ h hp hpu (hrun x (by omega) hxi), hP _ (by simp; omega) (by simp; omega),
        hP _ (by omega) hxi⟩

/-- Two vectors of norm two and a third unbreakable one do not span a triangle. -/
theorem not_triangle_of_two_norm_two {a b c : Idx n} (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) (hcu : h.Unbreakable c)
    (ha2 : standardVector σ a ⬝ᵥ standardVector σ a = 2)
    (hb2 : standardVector σ b ⬝ᵥ standardVector σ b = 2) : False := by
  wlog hlt : (a : Fin (n + 1)) < b generalizing a b with key
  · exact key hab.symm hbc hac hb2 ha2
      ((not_lt.1 hlt).lt_of_ne fun e => hab.ne (Subtype.ext e).symm)
  have hau := h.unbreakable_of_not_isTightAt (IsChangemaker.not_isTightAt_of_norm_eq_two a.2 ha2)
  have hbu := h.unbreakable_of_not_isTightAt (IsChangemaker.not_isTightAt_of_norm_eq_two b.2 hb2)
  have hab' := (M.adj_iff h hab.ne hau hbu).1 hab
  rw [dotProduct_comm] at hab'
  have hsucc := val_succ_of_dotProduct_ne_zero h hlt hb2 hab'
  obtain ⟨p, hp⟩ := IsChangemaker.exists_pred a.2
  have h1 := (M.adj_iff h hac.ne hau hcu).1 hac
  have h2 := (M.adj_iff h hbc.ne hbu hcu).1 hbc
  rw [h.dotProduct_of_norm_eq_two hp ha2] at h1
  rw [h.dotProduct_of_norm_eq_two hsucc hb2] at h2
  have hca : (c : Fin (n + 1)) ≠ a := fun e => hac.ne (Subtype.ext e.symm)
  have hcb : (c : Fin (n + 1)) ≠ b := fun e => hbc.ne (Subtype.ext e.symm)
  -- `c` lies above `b`
  have hbc' : (b : Fin (n + 1)) < c := by
    rcases lt_or_gt_of_ne hcb with hlt' | hgt
    · exfalso
      have hca' : (c : Fin (n + 1)) < a := by
        rw [Fin.lt_def] at hlt' ⊢
        rw [Ne, Fin.ext_iff] at hca
        omega
      rw [standardVector_of_gt hca', standardVector_of_gt hlt'] at h2
      exact h2 rfl
    · exact hgt
  have hac' : (a : Fin (n + 1)) < c := hlt.trans hbc'
  by_cases ht : IsTightAt σ c
  · rw [standardVector_of_isTightAt ht, standardVector_of_isTightAt ht, if_neg hac'.ne,
      if_neg hbc'.ne, if_neg a.2, if_neg b.2, if_pos hac', if_pos hbc'] at h2
    exact h2 (by norm_num)
  · have hpc : p < (c : Fin (n + 1)) := by rw [Fin.lt_def] at hac' ⊢; omega
    rw [standardVector_of_not_isTightAt ht, standardVector_of_not_isTightAt ht, if_neg hpc.ne,
      if_neg hac'.ne] at h1
    rw [standardVector_of_not_isTightAt ht, standardVector_of_not_isTightAt ht, if_neg hac'.ne,
      if_neg hbc'.ne] at h2
    by_cases hm : (a : Fin (n + 1)) ∈ maxSet σ c
    · rw [if_pos hm] at h2
      have hbm : (b : Fin (n + 1)) ∉ maxSet σ c := fun e => h2 (by simp [e])
      have := h.three_le_dotProduct_self_of_gappy ht hm hsucc hbc' hbm
      omega
    · rw [if_neg hm] at h1
      have hpm : p ∈ maxSet σ c := by
        by_contra e
        exact h1 (by simp [e])
      have := h.three_le_dotProduct_self_of_gappy ht hpm hp hac' hm
      omega

/-- **A triangle of unbreakable vectors has exactly one vector of norm two** (Greene, Lemma
4.13). -/
theorem norm_eq_two_of_triangle {a b c : Idx n} (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) (hau : h.Unbreakable a)
    (hbu : h.Unbreakable b) (hcu : h.Unbreakable c) :
    (standardVector σ a ⬝ᵥ standardVector σ a = 2 ∧
        3 ≤ standardVector σ b ⬝ᵥ standardVector σ b ∧
        3 ≤ standardVector σ c ⬝ᵥ standardVector σ c) ∨
      (3 ≤ standardVector σ a ⬝ᵥ standardVector σ a ∧
        standardVector σ b ⬝ᵥ standardVector σ b = 2 ∧
        3 ≤ standardVector σ c ⬝ᵥ standardVector σ c) ∨
      (3 ≤ standardVector σ a ⬝ᵥ standardVector σ a ∧
        3 ≤ standardVector σ b ⬝ᵥ standardVector σ b ∧
        standardVector σ c ⬝ᵥ standardVector σ c = 2) := by
  have := h.two_le_dotProduct_self a.2
  have := h.two_le_dotProduct_self b.2
  have := h.two_le_dotProduct_self c.2
  by_cases ha : standardVector σ a ⬝ᵥ standardVector σ a = 2 <;>
    by_cases hb : standardVector σ b ⬝ᵥ standardVector σ b = 2 <;>
    by_cases hc : standardVector σ c ⬝ᵥ standardVector σ c = 2
  all_goals first
    | omega
    | exact (M.not_triangle_of_two_norm_two h hab hac hbc hcu ha hb).elim
    | exact (M.not_triangle_of_two_norm_two h hac hab hbc.symm hbu ha hc).elim
    | exact (M.not_triangle_of_two_norm_two h hbc hab.symm hac.symm hau hb hc).elim
    | exact (M.not_heavy_triangle h hau hbu hcu (by omega) (by omega) (by omega) hab hac hbc).elim

/-- **Below a triangle `i < j < k` of unbreakable vectors with `v_k` tight or not gappy**, `v_i`
has norm two, and so has every earlier vector down to the last breakable one (Greene, Lemma
4.13). -/
theorem norm_eq_two_below_triangle {i j k : Idx n} (hij : (i : Fin (n + 1)) < j)
    (hjk : (j : Fin (n + 1)) < k) (hadjij : (M.graph h).Adj i j) (hadjik : (M.graph h).Adj i k)
    (hadjjk : (M.graph h).Adj j k) (hiu : h.Unbreakable i) (hju : h.Unbreakable j)
    (hku : h.Unbreakable k)
    (hgap : IsTightAt σ k ∨ ∀ x y : Fin (n + 1), x ∈ maxSet σ k → (x : ℕ) + 1 = y →
      y < (k : Fin (n + 1)) → y ∈ maxSet σ k)
    {l : Idx n} (hli : (l : Fin (n + 1)) ≤ i) :
    standardVector σ l ⬝ᵥ standardVector σ l = 2 ∨
      ∃ t : Idx n, (l : Fin (n + 1)) ≤ t ∧ (t : Fin (n + 1)) ≤ i ∧ ¬ h.Unbreakable t := by
  have hik := (M.adj_iff h hadjik.ne hiu hku).1 hadjik
  have hjk' := (M.adj_iff h hadjjk.ne hju hku).1 hadjjk
  have hk3 : standardVector σ k ⬝ᵥ standardVector σ k ≠ 2 := fun hk2 => by
    rw [dotProduct_comm] at hik
    have := val_succ_of_dotProduct_ne_zero h (hij.trans hjk) hk2 hik
    simp only [Fin.lt_def] at hij hjk
    omega
  have hj3 : standardVector σ j ⬝ᵥ standardVector σ j ≠ 2 := fun hj2 => by
    have hij' := (M.adj_iff h hadjij.ne hiu hju).1 hadjij
    rw [dotProduct_comm] at hij'
    have hs := val_succ_of_dotProduct_ne_zero h hij hj2 hij'
    rw [h.dotProduct_of_norm_eq_two hs hj2] at hjk'
    have hik' := hij.trans hjk
    by_cases ht : IsTightAt σ k
    · rw [standardVector_of_isTightAt ht, standardVector_of_isTightAt ht, if_neg hik'.ne,
        if_neg hjk.ne, if_neg i.2, if_neg j.2, if_pos hik', if_pos hjk] at hjk'
      exact hjk' (by norm_num)
    · have hg := hgap.resolve_left ht
      rw [standardVector_of_not_isTightAt ht, standardVector_of_not_isTightAt ht, if_neg hik'.ne,
        if_neg hjk.ne] at hjk'
      have him : (i : Fin (n + 1)) ∉ maxSet σ k := fun e =>
        hjk' (by simp [e, hg _ _ e hs hjk])
      -- the support of `v_k` starts at `j`, so it misses that of `v_i`
      rw [dotProduct_comm, IsChangemaker.dotProduct_standardVector_of_not_isTightAt ht,
        standardVector_of_gt hik', neg_zero, zero_add] at hik
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_sum_ne_zero hik
      have hxi : x ≤ (i : Fin (n + 1)) := not_lt.1 fun hlt => hx0 (standardVector_of_gt hlt)
      -- climb from `x` to `i` inside the support
      have hup : ∀ d : ℕ, ∀ y : Fin (n + 1), (y : ℕ) = x + d → y ≤ (i : Fin (n + 1)) →
          y ∈ maxSet σ k := by
        intro d
        induction d with
        | zero => intro y hy _; rwa [show y = x from Fin.ext (by simpa using hy)]
        | succ d ih =>
          intro y hy hyi
          exact hg ⟨(x : ℕ) + d, by omega⟩ y (ih _ rfl (by rw [Fin.le_def] at hyi ⊢; simp; omega))
            (by simp; omega) (hyi.trans_lt hik')
      exact him (hup ((i : ℕ) - (x : ℕ)) i (by rw [Fin.le_def] at hxi; omega) le_rfl)
  have := h.two_le_dotProduct_self j.2
  have := h.two_le_dotProduct_self k.2
  obtain ⟨hi2, -, -⟩ | ⟨-, hj2, -⟩ | ⟨-, -, hk2⟩ :=
    M.norm_eq_two_of_triangle h hadjij hadjik hadjjk hiu hju hku
  rotate_left
  · exact absurd hj2 hj3
  · exact absurd hk2 hk3
  by_contra hc
  simp only [not_or, not_exists, not_and, not_not] at hc
  obtain ⟨hl2, hub⟩ := hc
  -- the last index from `l` to `i` of norm at least three
  have hne : (univ.filter fun x : Idx n => (l : Fin (n + 1)) ≤ x ∧ (x : Fin (n + 1)) ≤ i ∧
      standardVector σ x ⬝ᵥ standardVector σ x ≠ 2).Nonempty :=
    ⟨l, mem_filter.2 ⟨mem_univ _, le_rfl, hli, hl2⟩⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image _ (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) hne
  simp only [mem_filter, mem_univ, true_and] at hm hmax
  have hmu := hub m hm.1 hm.2.1
  have hm3 : 3 ≤ standardVector σ m ⬝ᵥ standardVector σ m := by
    have := h.two_le_dotProduct_self m.2
    have := hm.2.2
    omega
  have hchain : ∀ e : Idx n, (i : Fin (n + 1)) < e → M.Connects h
      (fun x => h.Unbreakable x ∧ x ≠ e) m i := fun e he =>
    M.connects_of_run h hm.2.1 hmu
      (fun x hx1 hx2 => ⟨hub x (le_trans hm.1 hx1) hx2, fun hxe => by
        rw [hxe] at hx2
        exact absurd he (not_lt.2 hx2)⟩)
      (fun x hx1 hx2 => by
        by_contra hx
        exact absurd (hmax x ⟨le_trans hm.1 hx1.le, hx2, hx⟩) (not_le.2 hx1))
  have hmj : m ≠ j := fun e => absurd hij (not_lt.2 (e ▸ hm.2.1))
  have hmk : m ≠ k := fun e => absurd (hij.trans hjk) (not_lt.2 (e ▸ hm.2.1))
  exact M.not_heavyTriple h hmj hmk hadjjk.ne hmu hju hku hm3 (by omega) (by omega)
    ((hchain k (hij.trans hjk)).tail ⟨hadjij, ⟨hiu, hadjik.ne⟩, hju, hadjjk.ne⟩)
    ((hchain j hij).tail ⟨hadjik, ⟨hiu, hadjij.ne⟩, hku, hadjjk.ne'⟩)
    (.single M h hadjjk ⟨hju, hmj.symm⟩ ⟨hku, hmk.symm⟩)

/-- A vector that is `0` below some `m ≥ 2` and `1` from `m` up to below its index, all vectors
before it being of norm two, gives a claw at `m`. -/
theorem first_support_le_one (M : LinearModel σ) (h : IsChangemaker σ) {s : Idx n}
    (ht : ¬ IsTightAt σ s)
    (hbelow : ∀ x : Idx n, (x : Fin (n + 1)) < s →
      standardVector σ x ⬝ᵥ standardVector σ x = 2)
    {m : Fin (n + 1)} (hms : m < (s : Fin (n + 1))) (hm2 : (m : ℕ) + 2 ≤ (s : Fin (n + 1)))
    (hva : ∀ y : Fin (n + 1), (y : ℕ) < m → standardVector σ s y = 0)
    (hvb : ∀ y : Fin (n + 1), (m : ℕ) ≤ y → y < (s : Fin (n + 1)) → standardVector σ s y = 1) :
    (m : ℕ) ≤ 1 := by
  by_contra hm1
  have hxm' : 1 < (m : ℕ) := not_le.1 hm1
  have hsn := (s : Fin (n + 1)).isLt
  let a : Idx n := ⟨⟨(m : ℕ) - 1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  let b : Idx n := ⟨⟨(m : ℕ) + 1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this⟩
  let c : Idx n := ⟨m, fun e => by simp [e] at hxm'⟩
  have hc2 := hbelow c hms
  have ha2 := hbelow a (by rw [Fin.lt_def]; simp [a]; omega)
  have hb2 := hbelow b (by rw [Fin.lt_def]; simp [b]; omega)
  have hu : ∀ y : Idx n, standardVector σ y ⬝ᵥ standardVector σ y = 2 → h.Unbreakable y :=
    fun y hy => h.unbreakable_of_not_isTightAt (IsChangemaker.not_isTightAt_of_norm_eq_two y.2 hy)
  have hsu := h.unbreakable_of_not_isTightAt ht
  obtain ⟨q, hq⟩ := IsChangemaker.exists_pred a.2
  have hca : (M.graph h).Adj c a :=
    (M.adj_succ h (i := a) (j := c) (by simp [a, c]; omega) (hu a ha2) hc2).symm
  have hcb : (M.graph h).Adj c b :=
    M.adj_succ h (i := c) (j := b) (by simp [b, c]) (hu c hc2) hb2
  have hcs : (M.graph h).Adj c s := by
    rw [M.adj_iff h (fun e => hms.ne (congrArg Subtype.val e)) (hu c hc2) hsu,
      h.dotProduct_of_norm_eq_two (i := (a : Fin (n + 1))) (by simp [a, c]; omega) hc2,
      hva _ (show (m : ℕ) - 1 < m by omega), hvb _ (by simp [c]) hms]
    norm_num
  have hab : a ≠ b := fun e => by simp [a, b, Fin.ext_iff] at e
  have has : a ≠ s := fun e => by
    have := congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e
    simp [a] at this
    omega
  have hbs : b ≠ s := fun e => by
    have := congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e
    simp [b] at this
    omega
  rcases M.not_claw h hab has hbs hca hcb hcs with he | he | he
  · have := (M.adj_iff h hab (hu a ha2) (hu b hb2)).1 he
    rw [dotProduct_comm] at this
    have := val_succ_of_dotProduct_ne_zero h (i := a) (j := b)
      (by rw [Fin.lt_def]; simp [a, b]) hb2 this
    simp [a, b] at this
    omega
  · have := (M.adj_iff h has (hu a ha2) hsu).1 he
    rw [h.dotProduct_of_norm_eq_two hq ha2, hva _ (by simp [a] at hq ⊢; omega),
      hva _ (show (m : ℕ) - 1 < m by omega), sub_zero] at this
    exact this rfl
  · have := (M.adj_iff h hbs (hu b hb2) hsu).1 he
    rw [h.dotProduct_of_norm_eq_two (i := (c : Fin (n + 1))) (by simp [b, c]) hb2,
      hvb _ (by simp [c]) hms, hvb _ (by simp [b]) (by rw [Fin.lt_def]; simp [b]; omega),
      sub_self] at this
    exact this rfl

/-- **The first vector of norm at least three**, if not tight, is just right with support
containing every index from `1` on (Greene, Lemma 4.16). -/
theorem mem_maxSet_of_first (M : LinearModel σ) (h : IsChangemaker σ) {s : Idx n}
    (ht : ¬ IsTightAt σ s) (hs : 3 ≤ standardVector σ s ⬝ᵥ standardVector σ s)
    (hbelow : ∀ x : Idx n, (x : Fin (n + 1)) < s →
      standardVector σ x ⬝ᵥ standardVector σ x = 2)
    {x : Fin (n + 1)} (hx0 : x ≠ 0) (hxs : x < (s : Fin (n + 1))) : x ∈ maxSet σ s := by
  have hup : ∀ a b : Fin (n + 1), a ∈ maxSet σ s → (a : ℕ) + 1 = b → b < (s : Fin (n + 1)) →
      b ∈ maxSet σ s := fun a b ha hab hbs => by
    by_contra hb
    have h3 := h.three_le_dotProduct_self_of_gappy ht ha hab hbs hb
    have hb0 : b ≠ 0 := fun e => by simp [e] at hab
    have := hbelow ⟨b, hb0⟩ hbs
    simp only at this
    omega
  have hclimb : ∀ d : ℕ, ∀ a b : Fin (n + 1), a ∈ maxSet σ s → (b : ℕ) = a + d →
      b < (s : Fin (n + 1)) → b ∈ maxSet σ s := by
    intro d
    induction d with
    | zero => intro a b ha hb _; rwa [show b = a from Fin.ext (by simpa using hb)]
    | succ d ih =>
      intro a b ha hb hbs
      exact hup ⟨(a : ℕ) + d, by omega⟩ b
        (ih a _ ha rfl (by rw [Fin.lt_def] at hbs ⊢; simp; omega)) (by simp; omega) hbs
  by_contra hxA
  have hA2 : 2 ≤ (maxSet σ s).card := by
    rw [IsChangemaker.dotProduct_self_of_not_isTightAt ht] at hs
    omega
  have hne : (maxSet σ s).Nonempty := card_pos.1 (by omega)
  set m := (maxSet σ s).min' hne with hm
  have hmA := min'_mem _ hne
  rw [← hm] at hmA
  have hms : m < (s : Fin (n + 1)) := lt_of_mem_maxSet hmA
  have hxm : x < m := by
    by_contra hle
    rw [not_lt, Fin.le_def] at hle
    exact hxA (hclimb ((x : ℕ) - m) m x hmA (by omega) hxs)
  have hm2 : (m : ℕ) + 2 ≤ (s : Fin (n + 1)) := by
    by_contra hlt
    have hsub : maxSet σ s ⊆ {m} := fun y hy => by
      have h1 := min'_le _ y hy
      rw [← hm, Fin.le_def] at h1
      have h2 := lt_of_mem_maxSet hy
      rw [Fin.lt_def] at h2
      exact mem_singleton.2 (Fin.ext (by omega))
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hx1 : 1 ≤ (x : ℕ) := Fin.pos_iff_ne_zero.2 hx0
  have hxm' : (x : ℕ) < m := hxm
  have := M.first_support_le_one h ht hbelow hms hm2
    (fun y hy => by
      have hys : y < (s : Fin (n + 1)) := by rw [Fin.lt_def]; omega
      rw [standardVector_of_not_isTightAt ht, if_neg hys.ne, if_neg]
      intro hmem
      have := min'_le _ y hmem
      rw [← hm, Fin.le_def] at this
      omega)
    (fun y hy hys =>
      IsChangemaker.standardVector_of_mem_maxSet ht (hclimb ((y : ℕ) - m) m y hmA (by omega) hys))
  omega

end LinearModel

end Greene
