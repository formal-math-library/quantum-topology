/-
Grid diagrams of two braids which differ by one crossing, related by a switch of two `X`s.
-/
import Canon.Lemmas.Grid.MarkovMoves

/-!
# A saddle as a switch of two `X`s

Two columns that follow each other and whose jumps make no crossing, one of the strand of rank
`p` downwards and one of the strand of rank `p + 1` upwards, make exactly one crossing, at the
position `p`, when their two `X`s are switched; the rows that carry a strand afterwards are the
same.  The order of the two columns gives the sign of the crossing.  So a labelled braid and the
braid with one letter more in front, two strands of the crossing having got a common label, are
the labelled braids of two grid diagrams with the same `O`s and with their `X`s switched in two
adjacent columns.

## Main result

* `Grid.Diagram.exists_saddleBlock`: the two diagrams.
-/

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H] {κ : Type*}

/-- The rank of the first of two rows of neighbouring ranks is smaller after the first has been
removed: the rank of the second is then that of the first. -/
private theorem rank_erase_of_succ {A : Finset H} {x y : H} (hx : x ∈ A) (hxy : x < y) {p : ℕ}
    (hy : rank A y = p + 1) : rank (A.erase x) y = p := by
  have h := rank_erase hx y
  rw [if_pos hxy, hy] at h
  omega

/-- Two jumps without crossing, of the strand of rank `p` downwards and then of the strand of
rank `p + 1` upwards: the order of the four heights and the two jumps with the two rows left
switched, which make one crossing. -/
private theorem switch_down_up {A : Finset H} {x₁ o₁ x₂ o₂ : H} {p : ℕ} (hx₁ : x₁ ∈ A)
    (ho₁ : o₁ ∉ A) (hx₂ : x₂ ∈ step A (x₁, o₁)) (ho₂ : o₂ ∉ step A (x₁, o₁))
    (h₁ : sym A (x₁, o₁) = (p, p, false))
    (h₂ : sym (step A (x₁, o₁)) (x₂, o₂) = (p + 1, p + 1, true)) :
    (o₁ < x₁ ∧ x₁ < x₂ ∧ x₂ < o₂) ∧ (x₂ ∈ A ∧ rank A x₁ = p ∧ rank A x₂ = p + 1) ∧
      o₁ ∉ A ∧ x₁ ∈ step A (x₂, o₁) ∧ o₂ ∉ step A (x₂, o₁) ∧
      sym A (x₂, o₁) = (p + 1, p, false) ∧
      sym (step A (x₂, o₁)) (x₁, o₂) = (p + 1, p + 1, true) ∧
      step (step A (x₂, o₁)) (x₁, o₂) = step (step A (x₁, o₁)) (x₂, o₂) := by
  have r₁ : rank A x₁ = p := congrArg Prod.fst h₁
  have r₁' : rank (A.erase x₁) o₁ = p := congrArg (fun t => t.2.1) h₁
  have r₂ : rank (step A (x₁, o₁)) x₂ = p + 1 := congrArg Prod.fst h₂
  have r₂' : rank ((step A (x₁, o₁)).erase x₂) o₂ = p + 1 := congrArg (fun t => t.2.1) h₂
  have hne₁ : o₁ ≠ x₁ := fun h => ho₁ (h ▸ hx₁)
  have d₁ : o₁ < x₁ := lt_of_le_of_ne (not_lt.1 (of_decide_eq_false
    (congrArg (fun t => t.2.2) h₁))) hne₁
  have d₂ : x₂ < o₂ := of_decide_eq_true (congrArg (fun t => t.2.2) h₂)
  have ho₁' : o₁ ∉ A.erase x₁ := fun h => ho₁ (Finset.mem_of_mem_erase h)
  have hx₂o : x₂ ≠ o₁ := by
    rintro rfl
    unfold step at r₂
    rw [rank_insert ho₁', if_neg (lt_irrefl _), r₁'] at r₂
    omega
  obtain ⟨hx₂x, hx₂A⟩ : x₂ ≠ x₁ ∧ x₂ ∈ A := by
    rcases Finset.mem_insert.1 hx₂ with h | h
    · exact absurd h hx₂o
    · exact Finset.mem_erase.1 h
  have he := rank_erase hx₁ x₂
  unfold step at r₂
  rw [rank_insert ho₁'] at r₂
  have d : x₁ < x₂ := by
    by_contra hle
    have hlt : x₂ < x₁ := lt_of_le_of_ne (not_lt.1 hle) hx₂x
    have := rank_lt_rank hx₂A hlt
    rw [if_neg hle] at he
    split_ifs at r₂ <;> omega
  have r₂A : rank A x₂ = p + 1 := by
    rw [if_pos d] at he
    rw [if_pos (d₁.trans d)] at r₂
    omega
  -- the switched jumps
  have hb : rank (A.erase x₂) o₁ = p := by
    have e₁ := rank_erase hx₂A o₁
    have e₂ := rank_erase hx₁ o₁
    rw [if_neg (not_lt_of_gt (d₁.trans d))] at e₁
    rw [if_neg (not_lt_of_gt d₁), r₁'] at e₂
    omega
  have ho₁₂ : o₁ ∉ A.erase x₂ := fun h => ho₁ (Finset.mem_of_mem_erase h)
  have hc : rank (insert o₁ (A.erase x₂)) x₁ = p + 1 := by
    rw [rank_insert ho₁₂, if_pos d₁]
    have e₁ := rank_erase hx₂A x₁
    rw [if_neg (not_lt_of_gt d), r₁] at e₁
    omega
  have hset : (insert o₁ (A.erase x₂)).erase x₁ = (insert o₁ (A.erase x₁)).erase x₂ := by
    rw [Finset.erase_insert_of_ne hne₁, Finset.erase_insert_of_ne hx₂o.symm,
      Finset.erase_right_comm]
  refine ⟨⟨d₁, d, d₂⟩, ⟨hx₂A, r₁, r₂A⟩, ho₁, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨d.ne, hx₁⟩)
  · intro hmem
    apply ho₂
    rcases Finset.mem_insert.1 hmem with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨(d.trans d₂).ne', (Finset.mem_erase.1 h).2⟩)
  · show (rank A x₂, rank (A.erase x₂) o₁, decide (x₂ < o₁)) = _
    rw [r₂A, hb, decide_eq_false (not_lt_of_gt (d₁.trans d))]
  · show (rank (insert o₁ (A.erase x₂)) x₁, rank ((insert o₁ (A.erase x₂)).erase x₁) o₂,
      decide (x₁ < o₂)) = _
    unfold step at r₂'
    rw [hc, hset, r₂', decide_eq_true (d.trans d₂)]
  · unfold step
    rw [hset]

/-- Two jumps without crossing, of the strand of rank `p + 1` upwards and then of the strand of
rank `p` downwards: the order of the four heights and the two jumps with the two rows left
switched, which make one crossing. -/
private theorem switch_up_down {A : Finset H} {x₁ o₁ x₂ o₂ : H} {p : ℕ} (hx₂ : x₂ ∈ A)
    (ho₂ : o₂ ∉ A) (hx₁ : x₁ ∈ step A (x₂, o₂)) (ho₁ : o₁ ∉ step A (x₂, o₂))
    (h₂ : sym A (x₂, o₂) = (p + 1, p + 1, true))
    (h₁ : sym (step A (x₂, o₂)) (x₁, o₁) = (p, p, false)) :
    (o₁ < x₁ ∧ x₁ < x₂ ∧ x₂ < o₂) ∧ (x₁ ∈ A ∧ rank A x₁ = p ∧ rank A x₂ = p + 1) ∧
      o₂ ∉ A ∧ x₂ ∈ step A (x₁, o₂) ∧ o₁ ∉ step A (x₁, o₂) ∧
      sym A (x₁, o₂) = (p, p + 1, true) ∧
      sym (step A (x₁, o₂)) (x₂, o₁) = (p, p, false) ∧
      step (step A (x₁, o₂)) (x₂, o₁) = step (step A (x₂, o₂)) (x₁, o₁) := by
  have r₂ : rank A x₂ = p + 1 := congrArg Prod.fst h₂
  have r₂' : rank (A.erase x₂) o₂ = p + 1 := congrArg (fun t => t.2.1) h₂
  have r₁ : rank (step A (x₂, o₂)) x₁ = p := congrArg Prod.fst h₁
  have r₁' : rank ((step A (x₂, o₂)).erase x₁) o₁ = p := congrArg (fun t => t.2.1) h₁
  have d₂ : x₂ < o₂ := of_decide_eq_true (congrArg (fun t => t.2.2) h₂)
  have hne₁ : o₁ ≠ x₁ := fun h => ho₁ (h ▸ hx₁)
  have d₁ : o₁ < x₁ := lt_of_le_of_ne (not_lt.1 (of_decide_eq_false
    (congrArg (fun t => t.2.2) h₁))) hne₁
  have ho₂' : o₂ ∉ A.erase x₂ := fun h => ho₂ (Finset.mem_of_mem_erase h)
  unfold step at r₁
  rw [rank_insert ho₂'] at r₁
  have hx₁o : x₁ ≠ o₂ := by
    rintro rfl
    rw [if_neg (lt_irrefl _), r₂'] at r₁
    omega
  obtain ⟨hx₁x, hx₁A⟩ : x₁ ≠ x₂ ∧ x₁ ∈ A := by
    rcases Finset.mem_insert.1 hx₁ with h | h
    · exact absurd h hx₁o
    · exact Finset.mem_erase.1 h
  have he := rank_erase hx₂ x₁
  have d : x₁ < x₂ := by
    by_contra hle
    have hlt : x₂ < x₁ := lt_of_le_of_ne (not_lt.1 hle) hx₁x.symm
    have := rank_lt_rank hx₂ hlt
    rw [if_pos hlt] at he
    split_ifs at r₁ <;> omega
  have r₁A : rank A x₁ = p := by
    rw [if_neg (not_lt_of_gt d)] at he
    rw [if_neg (not_lt_of_gt (d.trans d₂))] at r₁
    omega
  -- the switched jumps
  have hb : rank (A.erase x₁) o₂ = p + 1 := by
    have e₁ := rank_erase hx₁A o₂
    have e₂ := rank_erase hx₂ o₂
    rw [if_pos (d.trans d₂)] at e₁
    rw [if_pos d₂, r₂'] at e₂
    omega
  have ho₂₁ : o₂ ∉ A.erase x₁ := fun h => ho₂ (Finset.mem_of_mem_erase h)
  have hc : rank (insert o₂ (A.erase x₁)) x₂ = p := by
    rw [rank_insert ho₂₁, if_neg (not_lt_of_gt d₂), add_zero]
    exact rank_erase_of_succ hx₁A d r₂
  have hset : (insert o₂ (A.erase x₁)).erase x₂ = (insert o₂ (A.erase x₂)).erase x₁ := by
    rw [Finset.erase_insert_of_ne d₂.ne', Finset.erase_insert_of_ne hx₁o.symm,
      Finset.erase_right_comm]
  refine ⟨⟨d₁, d, d₂⟩, ⟨hx₁A, r₁A, r₂⟩, ho₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨d.ne', hx₂⟩)
  · intro hmem
    apply ho₁
    rcases Finset.mem_insert.1 hmem with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨(d₁.trans d).ne, (Finset.mem_erase.1 h).2⟩)
  · show (rank A x₁, rank (A.erase x₁) o₂, decide (x₁ < o₂)) = _
    rw [r₁A, hb, decide_eq_true (d.trans d₂)]
  · show (rank (insert o₂ (A.erase x₁)) x₂, rank ((insert o₂ (A.erase x₁)).erase x₂) o₁,
      decide (x₂ < o₁)) = _
    unfold step at r₁'
    rw [hc, hset, r₁', decide_eq_false (not_lt_of_gt (d₁.trans d))]
  · unfold step
    rw [hset]

/-- The crossings of a jump without crossing. -/
private theorem letters_self (p : ℕ) : letters p p = [] := by
  simp [letters]

/-- Two valid lists of events that differ by a switch of the rows left by their first two
events, for a crossing `(p, b)` and a valid coloured list whose jumps start with the two jumps
without crossing of the strands of the ranks `p` and `p + 1`: the switched list is coloured by
any colouring that identifies the colours of the two strands, and its word has the crossing in
front. -/
private theorem switch_front {χ : H → κ} {κ' : Type*} (π : κ → κ') {e f : H × H}
    {R : List (H × H)} {p : ℕ} {b : Bool} {J : List (ℕ × ℕ × Bool)}
    (hv : Valid (e :: f :: R)) (hcol : Coloured χ (e :: f :: R))
    (hj : jw (init (e :: f :: R)) (e :: f :: R) =
      (if b then [(p, p, false), (p + 1, p + 1, true)]
        else [(p + 1, p + 1, true), (p, p, false)]) ++ J)
    {c₁ c₂ : κ} (hc₁ : (labels χ (init (e :: f :: R)))[p]? = some c₁)
    (hc₂ : (labels χ (init (e :: f :: R)))[p + 1]? = some c₂) (hπ : π c₁ = π c₂) :
    (if b then e.2 < e.1 ∧ e.1 < f.1 ∧ f.1 < f.2 else f.2 < f.1 ∧ f.1 < e.1 ∧ e.1 < e.2) ∧
      Valid ((f.1, e.2) :: (e.1, f.2) :: R) ∧
      Coloured (π ∘ χ) ((f.1, e.2) :: (e.1, f.2) :: R) ∧
      init ((f.1, e.2) :: (e.1, f.2) :: R) = init (e :: f :: R) ∧
      word (e :: f :: R) = wordOf J ∧
      word ((f.1, e.2) :: (e.1, f.2) :: R) = (p, b) :: wordOf J := by
  set A := init (e :: f :: R) with hA
  obtain ⟨he₁, he₂, hf₁, hf₂, hR⟩ : Runs A (e :: f :: R) := hv.runs_init
  simp only [coloured_cons] at hcol
  obtain ⟨hce, hcf, hcR⟩ := hcol
  simp only [jw] at hj
  have hAsub : ∀ y ∈ A, y ∈ ((f.1, e.2) :: (e.1, f.2) :: R).map Prod.fst := by
    intro y hy
    have h := (Finset.mem_filter.1 hy).1
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at h
    simp only [List.map_cons, List.mem_cons]
    tauto
  have hperm : (((f.1, e.2) :: (e.1, f.2) :: R).map Prod.fst).Perm
      ((e :: f :: R).map Prod.fst) := List.Perm.swap _ _ _
  have key : ∀ x₁ x₂, (x₁ = e.1 ∧ x₂ = f.1 ∨ x₁ = f.1 ∧ x₂ = e.1) → x₁ < x₂ → x₁ ∈ A →
      x₂ ∈ A → rank A x₁ = p → rank A x₂ = p + 1 → e.2 ≠ f.1 → e.1 ≠ f.2 →
      Valid ((f.1, e.2) :: (e.1, f.2) :: R) ∧
        Coloured (π ∘ χ) ((f.1, e.2) :: (e.1, f.2) :: R) := by
    intro x₁ x₂ hor _ hx₁ hx₂ hr₁ hr₂ hn₁ hn₂
    have e₁ : χ x₁ = c₁ := by
      have := getElem?_labels (χ := χ) hx₁
      rw [hr₁, hc₁] at this
      exact (Option.some.inj this).symm
    have e₂ : χ x₂ = c₂ := by
      have := getElem?_labels (χ := χ) hx₂
      rw [hr₂, hc₂] at this
      exact (Option.some.inj this).symm
    have hef : π (χ e.1) = π (χ f.1) := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [e₁, e₂, hπ]
      · rw [e₁, e₂, hπ]
    refine ⟨⟨hperm.nodup_iff.2 hv.1, hv.2.1, fun y => ?_, fun g hg => ?_⟩, ?_⟩
    · rw [hperm.mem_iff]
      exact hv.2.2.1 y
    · simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · exact Ne.symm hn₁
      · exact hn₂
      · exact hv.2.2.2 g (by simp [hg])
    · simp only [coloured_cons, Function.comp_apply]
      exact ⟨by rw [← hef, hce], by rw [hef, hcf],
        fun g hg => congrArg π (hcR g hg)⟩
  cases b with
  | true =>
    simp only [if_true, List.cons_append, List.nil_append] at hj
    obtain ⟨hs₁, hj'⟩ := List.cons.inj hj
    obtain ⟨hs₂, hJ⟩ := List.cons.inj hj'
    obtain ⟨⟨d₁, d, d₂⟩, ⟨hfA, hr₁, hr₂⟩, k₁, k₂, k₃, k₄, k₅, k₆⟩ :=
      switch_down_up he₁ he₂ hf₁ hf₂ hs₁ hs₂
    obtain ⟨hv', hcol'⟩ := key e.1 f.1 (Or.inl ⟨rfl, rfl⟩) d he₁ hfA hr₁ hr₂
      (d₁.trans d).ne (d.trans d₂).ne
    have hinit : init ((f.1, e.2) :: (e.1, f.2) :: R) = A :=
      hv'.init_eq_of_runs ⟨hfA, k₁, k₂, k₃, by rw [k₆]; exact hR⟩ hAsub
    refine ⟨⟨d₁, d, d₂⟩, hv', hcol', hinit, ?_, ?_⟩
    · unfold word
      rw [← hA]
      simp only [jw, wordOf, List.flatMap_cons]
      rw [hs₁, hs₂, hJ]
      simp [letters_self]
    · unfold word
      rw [hinit]
      simp only [jw, wordOf, List.flatMap_cons]
      rw [k₄, k₅, k₆, hJ]
      simp [letters]
  | false =>
    simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append] at hj
    obtain ⟨hs₂, hj'⟩ := List.cons.inj hj
    obtain ⟨hs₁, hJ⟩ := List.cons.inj hj'
    obtain ⟨⟨d₁, d, d₂⟩, ⟨hfA, hr₁, hr₂⟩, k₁, k₂, k₃, k₄, k₅, k₆⟩ :=
      switch_up_down he₁ he₂ hf₁ hf₂ hs₂ hs₁
    obtain ⟨hv', hcol'⟩ := key f.1 e.1 (Or.inr ⟨rfl, rfl⟩) d hfA he₁ hr₁ hr₂
      (d.trans d₂).ne' (d₁.trans d).ne'
    have hinit : init ((f.1, e.2) :: (e.1, f.2) :: R) = A :=
      hv'.init_eq_of_runs ⟨hfA, k₁, k₂, k₃, by rw [k₆]; exact hR⟩ hAsub
    refine ⟨⟨d₁, d, d₂⟩, hv', hcol', hinit, ?_, ?_⟩
    · unfold word
      rw [← hA]
      simp only [jw, wordOf, List.flatMap_cons]
      rw [hs₂, hs₁, hJ]
      simp [letters_self]
    · unfold word
      rw [hinit]
      simp only [jw, wordOf, List.flatMap_cons]
      rw [k₄, k₅, k₆, hJ]
      simp [letters]

/-- The first jump of a valid list, a jump without crossing, may be made in two steps through a
new height `h` next to it, the second step standing first and the first one last: the jumps are
the old ones followed by one more without crossing, and the colours of the strands stay. -/
private theorem split_front {χ : H → κ} {x o h : H} {R : List (H × H)} {k : ℕ} {d : Bool}
    {J : List (ℕ × ℕ × Bool)} (hv : Valid ((x, o) :: R)) (hcol : Coloured χ ((x, o) :: R))
    (hj : jw (init ((x, o) :: R)) ((x, o) :: R) = (k, k, d) :: J)
    (hh : h ∉ ((x, o) :: R).map Prod.fst) (hχ : χ h = χ x)
    (hrank : rank ((init ((x, o) :: R)).erase x) h = k) (hd : decide (h < o) = d) :
    Valid ((h, o) :: (R ++ [(x, h)])) ∧ Coloured χ ((h, o) :: (R ++ [(x, h)])) ∧
      strands ((h, o) :: (R ++ [(x, h)])) = strands ((x, o) :: R) ∧
      labels χ (init ((h, o) :: (R ++ [(x, h)]))) = labels χ (init ((x, o) :: R)) ∧
      jw (init ((h, o) :: (R ++ [(x, h)]))) ((h, o) :: (R ++ [(x, h)])) =
        (k, k, d) :: (J ++ [(k, k, decide (x < h))]) := by
  set A := init ((x, o) :: R) with hA
  obtain ⟨hx, ho, hR⟩ : Runs A ((x, o) :: R) := hv.runs_init
  have hfst : ∀ y ∈ A, y ∈ ((x, o) :: R).map Prod.fst := fun y hy =>
    List.mem_toFinset.1 (Finset.mem_filter.1 hy).1
  have hhA : h ∉ A := fun hm => hh (hfst h hm)
  have hhA' : h ∉ A.erase x := fun hm => hhA (Finset.mem_of_mem_erase hm)
  have hoh : o ≠ h := fun e => hh (e ▸ (hv.2.2.1 o).2 (by simp))
  have hv' : Valid ((h, o) :: (R ++ [(x, h)])) :=
    Valid.rotate (L₁ := [(x, h)]) (L₂ := (h, o) :: R) (Valid.split_fwd (L₁ := []) hv hh)
  have hcol' : Coloured χ ((h, o) :: (R ++ [(x, h)])) := by
    obtain ⟨h₁, h₂⟩ := coloured_cons.1 hcol
    exact coloured_cons.2 ⟨hχ.trans h₁,
      coloured_append.2 ⟨h₂, coloured_cons.2 ⟨hχ.symm, coloured_nil χ⟩⟩⟩
  have hstep : step (insert h (A.erase x)) (h, o) = step A (x, o) := by
    unfold step
    rw [Finset.erase_insert hhA']
  have hafter : after (step A (x, o)) R = A := by
    rw [← after_cons]
    exact hv.after_init
  have hsym : sym A (x, o) = (k, k, d) ∧ jw (step A (x, o)) R = J := by
    simp only [jw] at hj
    exact ⟨(List.cons.inj hj).1, (List.cons.inj hj).2⟩
  obtain ⟨hsym, hJ⟩ := hsym
  have hr : Runs (insert h (A.erase x)) ((h, o) :: (R ++ [(x, h)])) := by
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨hoh, fun hm => ho (Finset.mem_of_mem_erase hm)⟩
    · rw [hstep, runs_append, hafter]
      exact ⟨hR, hx, hhA, trivial⟩
  have hinit : init ((h, o) :: (R ++ [(x, h)])) = insert h (A.erase x) := by
    refine hv'.init_eq_of_runs hr fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp
    · have hy' := hfst y (Finset.mem_of_mem_erase hy)
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append]
        at hy' ⊢
      tauto
  have hxh : sym A (x, h) = (k, k, decide (x < h)) := by
    show (rank A x, rank (A.erase x) h, decide (x < h)) = _
    rw [show rank A x = k from congrArg Prod.fst hsym, hrank]
  refine ⟨hv', hcol', ?_, ?_, ?_⟩
  · unfold strands
    rw [hinit, Finset.card_insert_of_notMem hhA', Finset.card_erase_add_one hx]
  · rw [hinit]
    have := labels_step (χ := χ) (e := (x, h)) hx hhA hχ.symm
    rw [hxh, labelStep_hop] at this
    exact this
  · rw [hinit]
    simp only [jw]
    rw [hstep, jw_append, hafter, hJ]
    simp only [jw]
    rw [hxh]
    congr 1
    show (rank (insert h (A.erase x)) h, rank ((insert h (A.erase x)).erase h) o,
      decide (h < o)) = _
    rw [rank_insert hhA', if_neg (lt_irrefl h), add_zero, hrank, Finset.erase_insert hhA', hd,
      show rank (A.erase x) o = k from congrArg (fun t => t.2.1) hsym]

/-- A word of generators of the braid group on `s` strands is recovered from the positions of its
letters. -/
theorem finWord_map_val (s : ℕ) (w : List (Fin (s - 1) × Bool)) :
    finWord s (w.map (Prod.map Fin.val id)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold finWord at ih ⊢
    rw [List.map_cons, List.filterMap_cons, dif_pos (by simp), ih]
    rfl

end Events

namespace Diagram

open Events

/-- The labelled braid of a diagram of a valid coloured list of events, read off the list. -/
theorem sigma_labelledBraid_of_isDiagOf {κ : Type*} {n : ℕ} {G : Diagram n} {χ : ℝ → κ}
    {β : Fin n → ℝ} (hβ : StrictMono β) (hcol : Coloured χ (G.eventsAt β)) {s : ℕ}
    {γ : Braid.BraidGroup s} {f : Fin s → κ} (hs : strands (G.eventsAt β) = s)
    (hw : Braid.BraidGroup.mk s (FreeGroup.mk (finWord s (word (G.eventsAt β)))) = γ)
    (hl : labels χ (init (G.eventsAt β)) = List.ofFn f) :
    (∀ c, χ (β (G.X (G.next c))) = χ (β (G.X c))) ∧
    (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord),
      G.strandLabel fun c => χ (β (G.X c))⟩ :
        (k : ℕ) × Braid.BraidGroup k × (Fin k → κ)) =
      ⟨s, γ, f⟩ := by
  have hcol' : ∀ c, χ (β (G.X c)) = χ (β (G.O c)) := fun c =>
    hcol _ (List.mem_ofFn.2 ⟨c, rfl⟩)
  refine ⟨fun c => ?_, ?_⟩
  · show χ (β (G.X (G.X.symm (G.O c)))) = χ (β (G.X c))
    rw [Equiv.apply_symm_apply, hcol']
  rw [G.sigma_labelledBraid_eq hβ (lab := fun c => χ (β (G.X c))) fun r => by
    show χ (β r) = χ (β (G.X (G.O.symm r)))
    rw [hcol', Equiv.apply_symm_apply]]
  subst hs
  rw [hw]
  rw [labels_eq_ofFn] at hl
  exact congrArg (fun g => (⟨_, _, g⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → κ)))
    (List.ofFn_inj.1 hl)

/-- **A saddle as a switch of two `X`s.**  For a labelled braid `w` on `s` strands, a letter
`(i, b)` and a map `π` of the labels that identifies those of the strands `i` and `i + 1`, there
are two grid diagrams with the same `O`s whose `X`s are switched in two adjacent columns `j`,
`j'`: the labelled braid of the first is `w`, that of the second, with the labels mapped by `π`,
is `(i, b) :: w`.  The two `X`s lie in adjacent rows, so in a block of four squares, and the `O`s
of the two columns outside it, each on the outer side of the `X` of its column. -/
theorem exists_saddleBlock {l l' : ℕ} (π : Fin l → Fin l') {s : ℕ}
    (w : List (Fin (s - 1) × Bool)) (f : Fin s → Fin l)
    (hf : ∀ k, f (Braid.strandPerm w k) = f k) (i : Fin (s - 1)) (b : Bool)
    (hi : π (f ⟨i, by omega⟩) = π (f ⟨i + 1, by omega⟩)) :
    ∃ (n : ℕ) (G G' : Diagram n) (lab : Fin n → Fin l) (j j' : Fin n),
      (j : ℕ) + 1 = j' ∧ G'.O = G.O ∧ G'.X = G.X * Equiv.swap j j' ∧
      (if b then G.O j < G.X j ∧ (G.X j : ℕ) + 1 = G.X j' ∧ G.X j' < G.O j'
        else G.O j' < G.X j' ∧ (G.X j' : ℕ) + 1 = G.X j ∧ G.X j < G.O j) ∧
      (∀ c, lab (G.next c) = lab c) ∧ (∀ c, π (lab (G'.next c)) = π (lab c)) ∧
      (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
          (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l)) =
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), f⟩ ∧
      (⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord),
        G'.strandLabel (π ∘ lab)⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l')) =
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk ((i, b) :: w)), π ∘ f⟩ := by
  have hil : (i : ℕ) + 1 < s := by omega
  obtain ⟨χ, hχ⟩ := exists_denseColours (f ⟨i, by omega⟩).pos
  have hw : ∀ x ∈ w.map (Prod.map Fin.val id), x.1 + 1 < s := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    have := a.1.isLt
    simp only [Prod.map_fst]
    omega
  obtain ⟨E₀, hv₀, hs₀, hcol₀, hl₀, hj₀⟩ := exists_valid_jw hχ s _ hw (List.ofFn f)
    List.length_ofFn ((labelsAfter_ofFn_eq_self_iff f w).2 hf)
  set J := (w.map (Prod.map Fin.val id)).map unitJump ++ closing s with hJ
  -- two jumps without crossing in front
  obtain ⟨E₂, hv₂, hs₂, hcol₂, hl₂, hj₂⟩ : ∃ E, Valid E ∧ strands E = s ∧ Coloured χ E ∧
      labels χ (init E) = List.ofFn f ∧ jw (init E) E =
        (if b then [((i : ℕ), (i : ℕ), false), ((i : ℕ) + 1, (i : ℕ) + 1, true)]
          else [((i : ℕ) + 1, (i : ℕ) + 1, true), ((i : ℕ), (i : ℕ), false)]) ++ J := by
    obtain ⟨E₁, hv₁, -, hs₁, hcol₁, hl₁, hj₁⟩ := exists_insert_hop hχ hv₀ hcol₀ (J₁ := [])
      (J₂ := J) (by simpa using hj₀) (p := if b then (i : ℕ) + 1 else i)
      (by rw [hs₀]; split_ifs <;> omega) b
    obtain ⟨E₂, hv₂, -, hs₂, hcol₂, hl₂, hj₂⟩ := exists_insert_hop hχ hv₁ hcol₁ (J₁ := [])
      (by simpa using hj₁) (p := if b then (i : ℕ) else i + 1)
      (by rw [hs₁, hs₀]; split_ifs <;> omega) (!b)
    refine ⟨E₂, hv₂, by rw [hs₂, hs₁, hs₀], hcol₂, by rw [hl₂, hl₁, hl₀], ?_⟩
    rw [hj₂]
    cases b <;> simp
  obtain ⟨e, g, R, rfl⟩ : ∃ e g R, E₂ = e :: g :: R := by
    rcases E₂ with _ | ⟨e, _ | ⟨g, R⟩⟩
    · cases b <;> simp [jw] at hj₂
    · cases b <;> simp [jw] at hj₂
    · exact ⟨e, g, R, rfl⟩
  have hget : ∀ k : Fin s, (labels χ (init (e :: g :: R)))[(k : ℕ)]? = some (f k) := fun k => by
    rw [hl₂, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  -- the first jump is made through a height next to the row that the second one leaves
  obtain ⟨e, R, k, hv₂, hs₂, hcol₂, hl₂, hj₂, hgap⟩ : ∃ e R k, Valid (e :: g :: R) ∧
      strands (e :: g :: R) = s ∧ Coloured χ (e :: g :: R) ∧
      labels χ (init (e :: g :: R)) = List.ofFn f ∧ jw (init (e :: g :: R)) (e :: g :: R) =
        (if b then [((i : ℕ), (i : ℕ), false), ((i : ℕ) + 1, (i : ℕ) + 1, true)]
          else [((i : ℕ) + 1, (i : ℕ) + 1, true), ((i : ℕ), (i : ℕ), false)]) ++ (J ++ [k]) ∧
      k.1 = k.2.1 ∧
      ∀ y ∈ (e :: g :: R).map Prod.fst, ¬ (e.1 < y ∧ y < g.1) ∧ ¬ (g.1 < y ∧ y < e.1) := by
    have hord := (switch_front π hv₂ hcol₂ hj₂ (hget ⟨i, by omega⟩) (hget ⟨(i : ℕ) + 1, hil⟩)
      hi).1
    obtain ⟨x, o⟩ := e
    obtain ⟨hx, ho, hg₁, hg₂, -⟩ := hv₂.runs_init
    change x ∈ init ((x, o) :: g :: R) at hx
    have hjs := hj₂
    simp only [jw] at hjs
    set S := (((x, o) :: g :: R).map Prod.fst).toFinset with hS
    cases b with
    | true =>
      simp only [if_true, List.cons_append, List.nil_append] at hord hj₂ hjs ⊢
      obtain ⟨hs₁, hjs⟩ := List.cons.inj hjs
      obtain ⟨hs₂', -⟩ := List.cons.inj hjs
      obtain ⟨-, ⟨hgA, hr₁, hr₂⟩, -⟩ := switch_down_up hx ho hg₁ hg₂ hs₁ hs₂'
      obtain ⟨h, hχh, hlt, hnear⟩ := exists_lt_forall_gt hχ (χ x) S g.1
      have hxh : x < h := hnear x (by simp [hS]) hord.2.1
      have hh : h ∉ ((x, o) :: g :: R).map Prod.fst := fun hm =>
        lt_irrefl _ (hnear h (List.mem_toFinset.2 hm) hlt)
      have hrank : rank ((init ((x, o) :: g :: R)).erase x) h = i := by
        have h₁ := rank_erase hx h
        have h₂ := rank_mono (init ((x, o) :: g :: R)) hlt.le
        have h₃ := rank_lt_rank hx hxh
        rw [if_pos hxh] at h₁
        omega
      obtain ⟨hv, hc, hst, hla, hjw⟩ := split_front hv₂ hcol₂ hj₂ hh hχh hrank
        (decide_eq_false (not_lt_of_gt ((hord.1.trans hxh))))
      refine ⟨(h, o), R ++ [(x, h)], _, hv, hst.trans hs₂, hc, hla.trans hl₂, hjw, rfl,
        fun y hy => ⟨fun hy' => ?_, fun hy' => lt_asymm hlt (hy'.1.trans hy'.2)⟩⟩
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact lt_irrefl _ hy'.1
      · exact lt_irrefl _ hy'.2
      · exact lt_asymm hy'.1 (hnear y (by simp [hS, hy]) hy'.2)
      · exact lt_asymm hy'.1 hxh
    | false =>
      simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        at hord hj₂ hjs ⊢
      obtain ⟨hs₁, hjs⟩ := List.cons.inj hjs
      obtain ⟨hs₂', -⟩ := List.cons.inj hjs
      obtain ⟨-, ⟨hgA, hr₁, hr₂⟩, -⟩ := switch_up_down hx ho hg₁ hg₂ hs₁ hs₂'
      obtain ⟨h, hχh, hlt, hnear⟩ := exists_gt_forall_lt hχ (χ x) S g.1
      have hhx : h < x := hnear x (by simp [hS]) hord.2.1
      have hh : h ∉ ((x, o) :: g :: R).map Prod.fst := fun hm =>
        lt_irrefl _ (hnear h (List.mem_toFinset.2 hm) hlt)
      have hrank : rank ((init ((x, o) :: g :: R)).erase x) h = (i : ℕ) + 1 := by
        have h₁ := rank_erase hx h
        have h₂ := rank_mono (init ((x, o) :: g :: R)) hhx.le
        have h₃ := rank_lt_rank hgA hlt
        rw [if_neg (not_lt_of_gt hhx)] at h₁
        omega
      obtain ⟨hv, hc, hst, hla, hjw⟩ := split_front hv₂ hcol₂ hj₂ hh hχh hrank
        (decide_eq_true (hhx.trans hord.2.2))
      refine ⟨(h, o), R ++ [(x, h)], _, hv, hst.trans hs₂, hc, hla.trans hl₂, hjw, rfl,
        fun y hy => ⟨fun hy' => lt_asymm hlt (hy'.1.trans hy'.2), fun hy' => ?_⟩⟩
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact lt_irrefl _ hy'.2
      · exact lt_irrefl _ hy'.1
      · exact lt_asymm hy'.2 (hnear y (by simp [hS, hy]) hy'.1)
      · exact lt_asymm hy'.2 hhx
  obtain ⟨hgap', hgap⟩ := hgap
  have hget : ∀ k : Fin s, (labels χ (init (e :: g :: R)))[(k : ℕ)]? = some (f k) := fun k => by
    rw [hl₂, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  obtain ⟨hord, hv', hcol', hinit, hw₂, hw'⟩ := switch_front π hv₂ hcol₂ hj₂
    (hget ⟨i, by omega⟩) (hget ⟨(i : ℕ) + 1, hil⟩) hi
  have hwJ : wordOf (J ++ [k]) = w.map (Prod.map Fin.val id) := by
    rw [wordOf_append, wordOf_map_unitJump_append_closing s _]
    simp [wordOf, hgap', letters]
  -- the two diagrams
  obtain ⟨D, β, hβ, hD⟩ := hv₂.exists_isDiagOf
  have h0 : 0 < (e :: g :: R).length := by simp
  have h1 : 1 < (e :: g :: R).length := by simp
  have e₀ : (β (D.X ⟨0, h0⟩), β (D.O ⟨0, h0⟩)) = e := by
    have := List.getElem_of_eq hD h0
    simpa using this.symm
  have e₁ : (β (D.X ⟨1, h1⟩), β (D.O ⟨1, h1⟩)) = g := by
    have := List.getElem_of_eq hD h1
    simpa using this.symm
  have hrow : ∀ r, β r ∈ (e :: g :: R).map Prod.fst := fun r => by
    rw [hD]
    exact List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨D.X.symm r, rfl⟩, by simp⟩
  have hord' : if b then D.O ⟨0, h0⟩ < D.X ⟨0, h0⟩ ∧ D.X ⟨0, h0⟩ < D.X ⟨1, h1⟩ ∧
        D.X ⟨1, h1⟩ < D.O ⟨1, h1⟩
      else D.O ⟨1, h1⟩ < D.X ⟨1, h1⟩ ∧ D.X ⟨1, h1⟩ < D.X ⟨0, h0⟩ ∧
        D.X ⟨0, h0⟩ < D.O ⟨0, h0⟩ := by
    rw [← e₀, ← e₁] at hord
    cases b <;> simpa [hβ.lt_iff_lt] using hord
  have hadj : if b then (D.X ⟨0, h0⟩ : ℕ) + 1 = D.X ⟨1, h1⟩
      else (D.X ⟨1, h1⟩ : ℕ) + 1 = D.X ⟨0, h0⟩ := by
    have key : ∀ r r', r < r' → (∀ y ∈ (e :: g :: R).map Prod.fst, ¬ (β r < y ∧ y < β r')) →
        (r : ℕ) + 1 = r' := by
      intro r r' hlt hno
      by_contra hne
      have h₁ : (r : ℕ) + 1 < (e :: g :: R).length := by omega
      exact hno _ (hrow ⟨r + 1, h₁⟩) ⟨hβ (Fin.lt_def.2 (by simp)),
        hβ (Fin.lt_def.2 (by simp only; omega))⟩
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hord' ⊢
    · exact key _ _ hord'.2.1 fun y hy hy' => (hgap y hy).2 (by rw [← e₀, ← e₁]; exact hy')
    · exact key _ _ hord'.2.1 fun y hy hy' => (hgap y hy).1 (by rw [← e₀, ← e₁]; exact hy')
  have hne : ∀ c, D.O c ≠ (D.X * Equiv.swap (⟨0, h0⟩ : Fin _) (⟨1, h1⟩ : Fin _)) c := by
    intro c
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs with k₀ k₁
    · subst k₀
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hord'
      · exact (hord'.2.1.trans hord'.2.2).ne'
      · exact (hord'.1.trans hord'.2.1).ne
    · subst k₁
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hord'
      · exact (hord'.1.trans hord'.2.1).ne
      · exact (hord'.2.1.trans hord'.2.2).ne'
    · exact D.O_ne_X c
  set D' : Diagram (e :: g :: R).length :=
    ⟨D.O, D.X * Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩, hne⟩ with hD'def
  have hD' : D'.eventsAt β = (g.1, e.2) :: (e.1, g.2) :: R := by
    refine List.ext_getElem (by simp [eventsAt]) fun k hk hk' => ?_
    simp only [eventsAt, List.getElem_ofFn, hD'def, Equiv.Perm.mul_apply]
    rcases k with _ | _ | k
    · simp [Equiv.swap_apply_left, ← e₀, ← e₁]
    · simp [Equiv.swap_apply_right, ← e₀, ← e₁]
    · have hk₂ : k + 2 < (e :: g :: R).length := by simpa [eventsAt] using hk
      have := List.getElem_of_eq hD hk₂
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      simpa using this.symm
  have hDe : D.eventsAt β = e :: g :: R := hD.symm
  have hlab' : labels (π ∘ χ) (init (D'.eventsAt β)) = List.ofFn (π ∘ f) := by
    rw [hD', hinit, ← List.map_ofFn, ← hl₂]
    simp [labels, List.map_map]
  obtain ⟨hn, hσ⟩ := D.sigma_labelledBraid_of_isDiagOf hβ (by rw [hDe]; exact hcol₂)
    (s := s) (γ := Braid.BraidGroup.mk s (FreeGroup.mk w)) (f := f) (by rw [hDe]; exact hs₂)
    (by rw [hDe, hw₂, hwJ, finWord_map_val])
    (by rw [hDe]; exact hl₂)
  obtain ⟨hn', hσ'⟩ := D'.sigma_labelledBraid_of_isDiagOf hβ (χ := π ∘ χ)
    (by rw [hD']; exact hcol') (s := s)
    (γ := Braid.BraidGroup.mk s (FreeGroup.mk ((i, b) :: w))) (f := π ∘ f)
    (by rw [hD']; unfold strands; rw [hinit]; exact hs₂)
    (by rw [hD', hw', hwJ, ← finWord_map_val s ((i, b) :: w)]; rfl) hlab'
  -- the labels of the columns of the second diagram
  have hcD : Coloured χ (D.eventsAt β) := by rw [hDe]; exact hcol₂
  have hcD' : Coloured (π ∘ χ) (D'.eventsAt β) := by rw [hD']; exact hcol'
  have hX : ∀ c, π (χ (β (D'.X c))) = π (χ (β (D.X c))) := by
    intro c
    have h₁ : π (χ (β (D'.X c))) = π (χ (β (D.O c))) :=
      hcD' (β (D'.X c), β (D'.O c)) (List.mem_ofFn.2 ⟨c, rfl⟩)
    have h₂ : χ (β (D.X c)) = χ (β (D.O c)) :=
      hcD (β (D.X c), β (D.O c)) (List.mem_ofFn.2 ⟨c, rfl⟩)
    rw [h₁, h₂]
  have hfun : (fun c => (π ∘ χ) (β (D'.X c))) = π ∘ fun c => χ (β (D.X c)) :=
    funext hX
  refine ⟨_, D, D', fun c => χ (β (D.X c)), ⟨0, h0⟩, ⟨1, h1⟩, rfl, rfl, rfl, ?_, hn,
    fun c => ?_, hσ, ?_⟩
  · cases b
    · exact ⟨hord'.1, hadj, hord'.2.2⟩
    · exact ⟨hord'.1, hadj, hord'.2.2⟩
  · rw [← hX, ← hX]
    exact hn' c
  · rw [← hfun]
    exact hσ'

end Diagram

end Grid
