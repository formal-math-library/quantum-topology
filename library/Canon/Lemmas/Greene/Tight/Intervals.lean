/-
Intervals at and inside the interval of a tight standard vector.
-/
import Canon.Lemmas.Greene.IntersectionGraph.Separated
import Canon.Lemmas.Greene.IntersectionGraph.Tight

/-!
# Geometry inside a tight interval

Statements about the intervals of standard vectors, one of them tight, on which Section 8 of
Greene's paper on the lens space realisation problem rests: a triangle is always positive, two end
pieces inside the tight interval do not abut, and a chain of intervals from an end of the tight one
to a vertex of norm at least three outside covers what lies between.

## Main statements

* `Greene.LinearModel.dotProduct_triangle_pos`: every triangle is positive.
* `Greene.LinearModel.not_adj_of_shared_ends`, `not_adj_of_between`.
* `Greene.LinearModel.heavy_subset_of_engulf`, `exists_mem_of_crossing`.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace LinearModel

open LinearLatticeData (Interval)

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- The pairings around a cycle of length three are those of the intervals. -/
theorem dotProduct_triangle_eq (a b c : Idx n) :
    (standardVector σ a ⬝ᵥ standardVector σ b) * (standardVector σ b ⬝ᵥ standardVector σ c) *
        (standardVector σ c ⬝ᵥ standardVector σ a) =
      M.data.form (M.interval h a).vec (M.interval h b).vec *
        M.data.form (M.interval h b).vec (M.interval h c).vec *
        M.data.form (M.interval h c).vec (M.interval h a).vec := by
  rw [M.dotProduct_eq h a b, M.dotProduct_eq h b c, M.dotProduct_eq h c a]
  generalize M.data.form (M.interval h a).vec (M.interval h b).vec = A
  generalize M.data.form (M.interval h b).vec (M.interval h c).vec = B
  generalize M.data.form (M.interval h c).vec (M.interval h a).vec = C
  linear_combination (A * B * C * M.sign h b * M.sign h b * M.sign h c * M.sign h c) *
      M.sign_mul_self h a + (A * B * C * M.sign h c * M.sign h c) * M.sign_mul_self h b +
      (A * B * C) * M.sign_mul_self h c

/-- **Every triangle is positive.** -/
theorem dotProduct_triangle_pos {a b c : Idx n} (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) :
    0 < (standardVector σ a ⬝ᵥ standardVector σ b) * (standardVector σ b ⬝ᵥ standardVector σ c) *
      (standardVector σ c ⬝ᵥ standardVector σ a) := by
  rcases hab.2 with h1 | h1
  · exact M.sign_of_triangle h hab hac hbc h1
  rcases hbc.2 with h2 | h2
  · have := M.sign_of_triangle h hbc hab.symm hac.symm h2
    linarith
  rcases hac.2 with h3 | h3
  · have h3' : (M.interval h c).Consecutive (M.interval h a) := h3.symm
    have := M.sign_of_triangle h hac.symm hbc.symm hab h3'
    linarith
  have pos : ∀ {T T' : M.data.Interval}, T ≠ T' → T.SharesEnd T' →
      0 < M.data.form T.vec T'.vec := fun {T T'} hne hs => by
    have := T.commonExcess_nonneg T'
    rcases Interval.relation_cases hne with h' | h' | h' | h'
    · exact absurd hs h'.2.1
    · omega
    · exact absurd hs h'.1.2
    · exact absurd hs h'.2.2.1
  rw [M.dotProduct_triangle_eq h]
  refine mul_pos (mul_pos (pos hab.1 h1) (pos hbc.1 h2)) (pos hac.symm.1 ?_)
  simp only [Interval.SharesEnd] at h3 ⊢
  omega

/-- An interval contains its vertices of norm at least three. -/
theorem mem_of_mem_heavy {T : M.data.Interval} {z : ℕ} (hz : z ∈ T.heavy) :
    T.left ≤ z ∧ z < T.right :=
  mem_Ico.1 (mem_filter.1 hz).1

/-- A vertex of norm at least three of the tight interval in another interval makes that one
inside. -/
theorem inside_of_mem {x t : Idx n} {z : ℕ} (hz : z ∈ (M.interval h t).heavy)
    (hin : (M.interval h x).left ≤ z ∧ z < (M.interval h x).right) : M.Inside h x t :=
  ⟨z, mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hz).2⟩, M.mem_of_mem_heavy hz⟩

/-- A chain avoiding a position stays on one side of it. -/
theorem side_eq_of_not_mem {P : Idx n → Prop} {z : ℕ}
    (hP : ∀ x, P x → ¬((M.interval h x).left ≤ z ∧ z < (M.interval h x).right)) {a b : Idx n}
    (hab : M.Connects h P a b) :
    (M.interval h a).right ≤ z ↔ (M.interval h b).right ≤ z := by
  induction hab with
  | refl => exact Iff.rfl
  | tail _ hl ih => exact ih.trans (M.side_of_abuts (hP _ hl.2.1) (hP _ hl.2.2) hl.1)

/-- The indices other than the tight one whose intervals have no vertex inside it, with the tight
one, form a separated set. -/
theorem separated_tight {t : Idx n} (ht : IsTightAt σ t) :
    M.Separated h fun x => x = t ∨ (x ≠ t ∧ ¬ M.Inside h x t) := by
  rintro i x hi hx hne ⟨z, hz, hin⟩
  rcases hi with rfl | ⟨hit, hi⟩
  · rcases hx with rfl | ⟨-, hx⟩
    · exact hne rfl
    · exact hx (M.inside_of_mem h hz hin)
  · rcases hx with rfl | ⟨hxt, -⟩
    · exact hi ⟨z, hz, hin⟩
    · exact M.separated_unbreakable h i x (M.unbreakable_of_ne h ht hit)
        (M.unbreakable_of_ne h ht hxt) hne ⟨z, hz, hin⟩

/-- Two end pieces inside the tight interval do not abut. -/
theorem not_adj_of_shared_ends {t i j : Idx n} (ht : IsTightAt σ t) (hit : i ≠ t) (hjt : j ≠ t)
    (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i)
    (hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j)
    (hti : (M.interval h t).SharesEnd (M.interval h i) ∧ (M.graph h).Adj t i)
    (htj : (M.interval h t).SharesEnd (M.interval h j) ∧ (M.graph h).Adj t j) :
    ¬ (M.graph h).Adj i j := by
  intro hij
  have hui := M.unbreakable_of_ne h ht hit
  have huj := M.unbreakable_of_ne h ht hjt
  have hc := (M.separated_unbreakable h).consecutive hui huj hi3 hj3 hij
  have hpos := M.dotProduct_triangle_pos h hti.2 htj.2 hij
  rw [M.dotProduct_triangle_eq h] at hpos
  have pos : ∀ x, (M.interval h t).SharesEnd (M.interval h x) → (M.graph h).Adj t x →
      0 < M.data.form (M.interval h t).vec (M.interval h x).vec := fun x hs ha => by
    have := (M.interval h t).commonExcess_nonneg (M.interval h x)
    rcases Interval.relation_cases ha.1 with h' | h' | h' | h'
    · exact absurd hs h'.2.1
    · omega
    · exact absurd hs h'.1.2
    · exact absurd hs h'.2.2.1
  have hneg : M.data.form (M.interval h i).vec (M.interval h j).vec = -1 := by
    rcases Interval.relation_cases hij.1 with h' | h' | h' | h'
    · exact h'.2.2
    all_goals exact absurd hc h'.2.1
  have h1 := pos i hti.1 hti.2
  have h2 := pos j htj.1 htj.2
  rw [M.data.form_comm (M.interval h j).vec (M.interval h t).vec, hneg] at hpos
  nlinarith

/-- What hangs between two abutting vertices of norm at least three inside the tight interval does
not reach an end of it. -/
theorem not_adj_of_between {t i j c r : Idx n} (ht : IsTightAt σ t) (hit : i ≠ t) (hjt : j ≠ t)
    (hi : M.Inside h i t) (hj : M.Inside h j t) (hij : (M.graph h).Adj i j)
    (hic : (M.graph h).Adj i c) (hjc : (M.graph h).Adj j c) {P : Idx n → Prop}
    (hP : ∀ x, P x → x ≠ t ∧ ¬ M.Inside h x t) (hPc : P c) (hr : M.Connects h P r c) :
    ¬ (M.graph h).Adj t r := by
  intro htr
  obtain ⟨zi, hzi, hini⟩ := hi
  obtain ⟨zj, hzj, hinj⟩ := hj
  have hui := M.unbreakable_of_ne h ht hit
  have huj := M.unbreakable_of_ne h ht hjt
  have big : ∀ {x : Idx n} {z : ℕ}, z ∈ (M.interval h x).heavy →
      3 ≤ standardVector σ x ⬝ᵥ standardVector σ x := fun {x z} hz => by
    rw [← M.form_interval_self h x, Interval.form_self]
    have hz' := mem_filter.1 hz
    have := single_le_sum (f := fun m => (M.data.excess m : ℤ))
      (fun m _ => Int.natCast_nonneg _) hz'.1
    simp only [Interval.commonExcess, max_self, min_self]
    omega
  have hcons := (M.separated_unbreakable h).consecutive hui huj (big hzi) (big hzj) hij
  have miss : ∀ x, P x → ¬((M.interval h x).left ≤ zi ∧ zi < (M.interval h x).right) ∧
      ¬((M.interval h x).left ≤ zj ∧ zj < (M.interval h x).right) := fun x hx =>
    ⟨fun hin => (hP x hx).2 ⟨zi, mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hzi).2⟩, hini⟩,
      fun hin => (hP x hx).2 ⟨zj, mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hzj).2⟩, hinj⟩⟩
  have hPr : P r := by
    cases Relation.ReflTransGen.cases_head hr with
    | inl e => exact e ▸ hPc
    | inr e => obtain ⟨x, hx, -⟩ := e; exact hx.2.1
  have := M.side_eq_of_not_mem h (fun x hx => (miss x hx).1) hr
  have := M.side_eq_of_not_mem h (fun x hx => (miss x hx).2) hr
  obtain ⟨p, p1, p2⟩ := Interval.Abuts.exists_end hic
  obtain ⟨q, q1, q2⟩ := Interval.Abuts.exists_end hjc
  obtain ⟨e, e1, e2⟩ := Interval.Abuts.exists_end htr
  have := M.mem_of_mem_heavy hzi
  have := M.mem_of_mem_heavy hzj
  have := (M.interval h c).left_lt_right
  have := (M.interval h r).left_lt_right
  have := miss c hPc
  have := miss r hPr
  simp only [Interval.HasEnd, Interval.Consecutive] at *
  omega

/-- **An end piece engulfs the tight interval** (Greene, Lemma 8.5): the tight interval has no
vertex of norm at least three but those of the end piece. -/
theorem heavy_subset_of_engulf {t i b m : Idx n} (hi : M.Inside h i t)
    (hsub : (M.interval h t).left ≤ (M.interval h i).left ∧
      (M.interval h i).right ≤ (M.interval h t).right)
    (hti : (M.interval h t).SharesEnd (M.interval h i)) (hib : (M.graph h).Adj i b) (hbt : b ≠ t)
    (htb : ¬ (M.graph h).Adj t b) {zi : ℕ} (hz : (M.interval h i).heavy = {zi})
    {P : Idx n → Prop} (hP : ∀ x, P x → ¬ M.Inside h x t) (hPb : ¬ M.Inside h b t)
    (hchain : M.Connects h P b m) (hm : ¬ M.Inside h m t)
    (hm3 : ∃ zm, zm ∈ (M.interval h m).heavy) :
    (M.interval h t).heavy ⊆ {zi} := by
  obtain ⟨z₀, hz₀, hin₀⟩ := hi
  rw [hz, mem_singleton] at hz₀
  subst hz₀
  obtain ⟨zm, hzm⟩ := hm3
  intro z hzt
  rw [mem_singleton]
  by_contra hne
  have hzmem : z₀ ∈ (M.interval h i).heavy := by rw [hz]; exact mem_singleton_self _
  have miss : ∀ x, ¬ M.Inside h x t → ¬((M.interval h x).left ≤ z ∧ z < (M.interval h x).right) ∧
      ¬((M.interval h x).left ≤ z₀ ∧ z₀ < (M.interval h x).right) := fun x hx =>
    ⟨fun hin => hx (M.inside_of_mem h hzt hin),
      fun hin => hx (M.inside_of_mem h
        (mem_filter.2 ⟨mem_Ico.2 hin₀, (mem_filter.1 hzmem).2⟩) hin)⟩
  have hni : ¬((M.interval h i).left ≤ z ∧ z < (M.interval h i).right) := fun hin => hne (by
    have h' : z ∈ (M.interval h i).heavy := mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hzt).2⟩
    rwa [hz, mem_singleton] at h')
  have hnot : ¬((M.interval h t).left ≤ zm ∧ zm < (M.interval h t).right) :=
    fun hin => hm ⟨zm, hzm, hin⟩
  have := M.side_eq_of_not_mem h (fun x hx => (miss x (hP x hx)).1) hchain
  have := M.side_eq_of_not_mem h (fun x hx => (miss x (hP x hx)).2) hchain
  obtain ⟨q, q1, q2⟩ := Interval.Abuts.exists_end hib
  have hb' : ∀ p, (M.interval h b).HasEnd p → ¬ (M.interval h t).HasEnd p := fun p hp hp' =>
    htb (Interval.abuts_of_hasEnd (M.interval_ne h (Ne.symm hbt)) hp' hp)
  have := hb' _ (Or.inl rfl)
  have := hb' _ (Or.inr rfl)
  have := M.mem_of_mem_heavy hzt
  have := M.mem_of_mem_heavy hzm
  have := M.mem_of_mem_heavy hzmem
  have := miss b hPb
  have := miss m hm
  have := (M.interval h b).left_lt_right
  simp only [Interval.HasEnd, Interval.SharesEnd] at *
  omega

/-- **A crossing covers the tight interval**: a chain from an end of the tight interval to a
vertex of norm at least three outside it, through a vertex `i` inside, meets every other vertex of
norm at least three inside. -/
theorem exists_mem_of_crossing {t i a b r m : Idx n} (ht : IsTightAt σ t) (hit : i ≠ t)
    (hi : M.Inside h i t) (hia : (M.graph h).Adj i a) (hib : (M.graph h).Adj i b) (hab : a ≠ b)
    (hnab : ¬ (M.graph h).Adj a b) (htr : (M.graph h).Adj t r) {P : Idx n → Prop}
    (hP : ∀ x, P x → x ≠ t ∧ x ≠ i) (hPr : P r) (hPb : P b) (hra : M.Connects h P r a)
    (hbm : M.Connects h P b m) (hm : ¬ M.Inside h m t)
    (hm3 : ∃ zm, zm ∈ (M.interval h m).heavy) {z : ℕ} (hz : z ∈ (M.interval h t).heavy) :
    z ∈ (M.interval h i).heavy ∨ ∃ x, P x ∧ z ∈ (M.interval h x).heavy := by
  by_contra hc
  simp only [not_or, not_exists, not_and] at hc
  obtain ⟨z₀, hz₀, hin₀⟩ := hi
  obtain ⟨zm, hzm⟩ := hm3
  have hui := M.unbreakable_of_ne h ht hit
  have missz : ∀ {x : Idx n}, P x → ¬((M.interval h x).left ≤ z ∧ z < (M.interval h x).right) :=
    fun {x} hx hin => hc.2 x hx (mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hz).2⟩)
  have miss0 : ∀ {x : Idx n}, P x →
      ¬((M.interval h x).left ≤ z₀ ∧ z₀ < (M.interval h x).right) := fun {x} hx hin =>
    M.separated_unbreakable h i x hui (M.unbreakable_of_ne h ht (hP x hx).1) (hP x hx).2.symm
      ⟨z₀, hz₀, hin⟩
  have hni : ¬((M.interval h i).left ≤ z ∧ z < (M.interval h i).right) := fun hin =>
    hc.1 (mem_filter.2 ⟨mem_Ico.2 hin, (mem_filter.1 hz).2⟩)
  have last : ∀ {u v : Idx n}, P u → M.Connects h P u v → P v := fun {u v} hu hc' => by
    induction hc' with
    | refl => exact hu
    | tail _ hl _ => exact hl.2.2
  have hPa := last hPr hra
  have hPm := last hPb hbm
  have hnot : ¬((M.interval h t).left ≤ zm ∧ zm < (M.interval h t).right) :=
    fun hin => hm ⟨zm, hzm, hin⟩
  have := M.side_eq_of_not_mem h (fun x hx => missz hx) hra
  have := M.side_eq_of_not_mem h (fun x hx => miss0 hx) hra
  have := M.side_eq_of_not_mem h (fun x hx => missz hx) hbm
  have := M.side_eq_of_not_mem h (fun x hx => miss0 hx) hbm
  have := M.side_of_abuts hni (missz hPa) hia
  have := M.side_of_abuts hni (missz hPb) hib
  obtain ⟨p, p1, p2⟩ := Interval.Abuts.exists_end hia
  obtain ⟨q, q1, q2⟩ := Interval.Abuts.exists_end hib
  obtain ⟨e, e1, e2⟩ := Interval.Abuts.exists_end htr
  have hpq : p ≠ q := fun e' =>
    hnab (Interval.abuts_of_hasEnd (M.interval_ne h hab) p2 (e' ▸ q2))
  have := M.mem_of_mem_heavy hz
  have := M.mem_of_mem_heavy hzm
  have := M.mem_of_mem_heavy hz₀
  have := missz hPr
  have := miss0 hPr
  have := miss0 hPa
  have := miss0 hPb
  have := missz hPm
  have := miss0 hPm
  have := (M.interval h r).left_lt_right
  have := (M.interval h a).left_lt_right
  have := (M.interval h b).left_lt_right
  have := (M.interval h i).left_lt_right
  simp only [Interval.HasEnd] at *
  omega

end LinearModel

end Greene
