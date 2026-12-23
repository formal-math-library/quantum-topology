/-
The skein-template walk that reaches its end without a fork.
-/
import Canon.Lemmas.Homfly.TemplateWalk

/-!
# The skein-template walk without a fork

A walk of the skein-template algorithm that never forks walks every arc once, component after
component.  This file reads off the order in which it does so.

## Main statements

* `LinkPoly.Template.Run.exists_blocks`: the arcs in the order in which a walk without a fork
  walks them are cut into blocks, each a cycle of the straight continuations; the walk has
  counted the blocks; and at every crossing the arc on the over strand comes first.
-/

namespace LinkPoly

namespace Template

variable {A K : Type*} [DecidableEq A] [DecidableEq K]

/-! ### The place of an arc in the walk -/

/-- The arc that was walked when the arcs in `v` had been walked has the place `v.length`. -/
theorem idxOf_reverse_eq_length {l u v : List A} {b : A} (h : l = u ++ b :: v) (hb : b ∉ v) :
    l.reverse.idxOf b = v.length := by
  subst h
  rw [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.idxOf_append_of_notMem (by simpa using hb)]
  simp

/-- An arc that is among the arcs in `v` walked first has a place below `v.length`. -/
theorem idxOf_reverse_lt_length {l u v : List A} {b : A} (h : l = u ++ v) (hb : b ∈ v) :
    l.reverse.idxOf b < v.length := by
  subst h
  have hb' : b ∈ v.reverse := by simpa using hb
  rw [List.reverse_append, List.idxOf_append_of_mem hb']
  simpa using List.idxOf_lt_length_of_mem hb'

/-- The places of the arcs in a walk that does not fork and never splices, from a point of the
walk on: the arcs walked before keep their place; all arcs of `ord` are walked; and an arc that
arrives on an under strand comes after another arc that ends at the same crossing. -/
theorem Run.idxOf_reverse (N : Net A K) (ord : List A) {vis : List K} {tr : List A} {d : A}
    {c : ℕ} {tr' : List A} {c' : ℕ} (h : Run N ord [] vis tr d c tr' c') :
    d ∉ tr → (∀ k ∈ vis, ∃ e ∈ tr, N.hit e = k) →
      (∃ u, tr' = u ++ d :: tr) ∧ (∀ a ∈ ord, a ∈ tr') ∧
      ∀ b, b ∉ tr → b ∈ tr' → N.isOver b = true ∨
        ∃ e, tr'.reverse.idxOf e < tr'.reverse.idxOf b ∧ N.hit e = N.hit b := by
  have hex : ∀ d, N.exit ([] : List K) d = N.str d := fun d => by simp [Net.exit]
  have hvis' : ∀ {vis : List K} {tr : List A} {d : A},
      (∀ k ∈ vis, ∃ e ∈ tr, N.hit e = k) →
      ∀ k ∈ N.hit d :: vis, ∃ e ∈ d :: tr, N.hit e = k := by
    intro vis tr d hvis k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨d, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, hk⟩ := hvis k hk
      exact ⟨e, List.mem_cons_of_mem _ he, hk⟩
  -- the arc `d` itself, once its place is known
  have hself : ∀ {vis : List K} {tr : List A} {d : A} {tr' u : List A},
      (N.hit d ∈ ([] : List K) ∨ N.hit d ∈ vis ∨ N.isOver d = true) →
      (∀ k ∈ vis, ∃ e ∈ tr, N.hit e = k) → tr' = u ++ d :: tr → d ∉ tr →
      N.isOver d = true ∨
        ∃ e, tr'.reverse.idxOf e < tr'.reverse.idxOf d ∧ N.hit e = N.hit d := by
    intro vis tr d tr' u h hvis hu hd
    rcases h with h | h | h
    · simp at h
    · obtain ⟨e, he, hk⟩ := hvis _ h
      refine Or.inr ⟨e, ?_, hk⟩
      rw [idxOf_reverse_eq_length hu hd]
      exact idxOf_reverse_lt_length (u := u ++ [d]) (by simp [hu]) he
    · exact Or.inl h
  induction h with
  | @next vis tr d c tr' c' h hn hr ih =>
    intro hd hvis
    rw [hex] at hn ih
    obtain ⟨⟨u, hu⟩, hall, hover⟩ := ih hn (hvis' hvis)
    have hsuf : tr' = (u ++ [N.str d]) ++ d :: tr := by simp [hu]
    refine ⟨⟨_, hsuf⟩, hall, fun b hb hb' => ?_⟩
    by_cases hbd : b = d
    · rw [hbd]
      exact hself h hvis hsuf hd
    · exact hover b (by simp [hbd, hb]) hb'
  | @close vis tr d c a tr' c' h hn ha hr ih =>
    intro hd hvis
    have ha' : a ∉ d :: tr := by simpa using List.find?_some ha
    obtain ⟨⟨u, hu⟩, hall, hover⟩ := ih ha' (hvis' hvis)
    have hsuf : tr' = (u ++ [a]) ++ d :: tr := by simp [hu]
    refine ⟨⟨_, hsuf⟩, hall, fun b hb hb' => ?_⟩
    by_cases hbd : b = d
    · rw [hbd]
      exact hself h hvis hsuf hd
    · exact hover b (by simp [hbd, hb]) hb'
  | @last vis tr d c h hn ha =>
    intro hd hvis
    refine ⟨⟨[], rfl⟩, fun a ha' => ?_, fun b hb hb' => ?_⟩
    · simpa [or_iff_not_imp_left] using List.find?_eq_none.mp ha a ha'
    · rw [(List.mem_cons.mp hb').resolve_right hb]
      exact hself h hvis (u := []) rfl hd

/-- Of two arcs that end at the same crossing, a walk from its start that does not fork walks
the one on the over strand first. -/
theorem Run.idxOf_reverse_lt (N : Net A K) (src : A → K) (hN : N.IsRegular src) (ord : List A)
    (hord : ∀ a, a ∈ ord) {a₀ : A} {c₀ c' : ℕ} {tr' : List A}
    (h : Run N ord [] [] [] a₀ c₀ tr' c') {a b : A} (hhit : N.hit a = N.hit b)
    (ha : N.isOver a = true) (hb : N.isOver b = false) :
    tr'.reverse.idxOf a < tr'.reverse.idxOf b := by
  obtain ⟨-, hall, hover⟩ := Run.idxOf_reverse N ord h (by simp) (by simp)
  rcases hover b (by simp) (hall b (hord b)) with h | ⟨e, he, hk⟩
  · rw [hb] at h
    exact absurd h (by simp)
  · rcases hN.eq_or_of_hit_eq a e (hhit.trans hk.symm) with rfl | ⟨h1, -⟩
    · exact he
    · exfalso
      rcases hN.eq_or_of_hit_eq a b hhit with rfl | ⟨h3, -⟩
      · rw [ha] at hb
        exact absurd hb (by simp)
      · have := hN.str_injective (h1.symm.trans h3)
        rw [this] at he
        exact lt_irrefl _ he

/-! ### The blocks of the walk -/

omit [DecidableEq A] [DecidableEq K] in
/-- The arc that continues a chain of walked arcs straight is the straight continuation of a
walked arc. -/
theorem exists_str_eq_of_isChain {N : Net A K} {ch tr : List A} {d : A}
    (hch : ∀ x ∈ ch, x ∈ tr) (hc : List.IsChain (fun u v => v = N.str u) (ch ++ [d]))
    (hne : ch ≠ []) : ∃ y ∈ tr, N.str y = d :=
  ⟨ch.getLast hne, hch _ (List.getLast_mem hne),
    ((List.isChain_append.mp hc).2.2 _ (List.getLast?_eq_some_getLast hne) d (by simp)).symm⟩

omit [DecidableEq A] [DecidableEq K] in
/-- If every walked arc other than the first arc of the chain `ch ++ [d]` is the straight
continuation of a walked arc, and the straight continuation of `d` has been walked, then it is
the first arc of the chain. -/
theorem head?_eq_of_str_mem {N : Net A K} (hinj : Function.Injective N.str) {ch tr : List A}
    {d : A} (hd : d ∉ tr) (hch : ∀ x ∈ ch, x ∈ tr)
    (hc : List.IsChain (fun u v => v = N.str u) (ch ++ [d]))
    (hpred : ∀ x ∈ tr, ch.head? = some x ∨ ∃ y ∈ tr, N.str y = x)
    (hn : N.str d ∈ d :: tr) : (ch ++ [d]).head? = some (N.str d) := by
  rcases List.mem_cons.mp hn with e | hm
  · by_cases hne : ch = []
    · subst hne
      simp [e]
    · obtain ⟨y, hy, hyd⟩ := exists_str_eq_of_isChain hch hc hne
      exact absurd (hinj (hyd.trans e.symm) ▸ hy) hd
  · rcases hpred _ hm with h | ⟨y, hy, hyd⟩
    · rw [List.head?_append, h]
      rfl
    · exact absurd (hinj hyd ▸ hy) hd

/-- The blocks of a walk that does not fork and never splices, from a point of the walk on, at
which the chain `ch` of the current component has been walked: the walk goes on with a list
`b₁` of arcs that closes the chain `ch` to a cycle of the straight continuations, and then with
the lists of `B`, each such a cycle; it counts one component for `b₁` and for every list of
`B`. -/
theorem Run.exists_chain (N : Net A K) (hinj : Function.Injective N.str) (ord : List A)
    {vis : List K} {tr : List A} {d : A} {c : ℕ} {tr' : List A} {c' : ℕ}
    (h : Run N ord [] vis tr d c tr' c') :
    ∀ ch : List A, d ∉ tr → tr.Nodup → (∀ x ∈ ch, x ∈ tr) →
      List.IsChain (fun u v => v = N.str u) (ch ++ [d]) →
      (∀ x ∈ tr, ch.head? = some x ∨ ∃ y ∈ tr, N.str y = x) →
      ∃ (b₁ : List A) (B : List (List A)), tr'.reverse = tr.reverse ++ b₁ ++ B.flatten ∧
        tr'.Nodup ∧ b₁ ≠ [] ∧ List.IsChain (fun u v => v = N.str u) (ch ++ b₁) ∧
        (∀ u ∈ b₁.getLast?, ∀ v ∈ (ch ++ b₁).head?, N.str u = v) ∧
        (∀ b ∈ B, b ≠ [] ∧ List.IsChain (fun u v => v = N.str u) b ∧
          ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, N.str u = v) ∧
        c' = c + 1 + B.length := by
  have hex : ∀ d, N.exit ([] : List K) d = N.str d := fun d => by simp [Net.exit]
  induction h with
  | @next vis tr d c tr' c' h hn hr ih =>
    intro ch hd hnd hch hc hpred
    rw [hex] at hn ih
    have hch' : ∀ x ∈ ch ++ [d], x ∈ d :: tr := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (hch x hx)
      · rw [List.mem_singleton.mp hx]
        exact List.mem_cons_self
    have hpred' : ∀ x ∈ d :: tr,
        (ch ++ [d]).head? = some x ∨ ∃ y ∈ d :: tr, N.str y = x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · by_cases hne : ch = []
        · left
          subst hne
          rfl
        · right
          obtain ⟨y, hy, hyd⟩ := exists_str_eq_of_isChain hch hc hne
          exact ⟨y, List.mem_cons_of_mem _ hy, hyd⟩
      · rcases hpred x hx with h | ⟨y, hy, hyd⟩
        · left
          rw [List.head?_append, h]
          rfl
        · right
          exact ⟨y, List.mem_cons_of_mem _ hy, hyd⟩
    obtain ⟨b₁, B, h1, h2, h3, h4, h5, h6, h7⟩ := ih (ch ++ [d]) hn
      (List.nodup_cons.mpr ⟨hd, hnd⟩) hch' (hc.append (List.isChain_singleton _) (by simp))
      hpred'
    refine ⟨d :: b₁, B, by simp [h1], h2, by simp, by simpa using h4, ?_, h6, h7⟩
    intro u hu v hv
    refine h5 u ?_ v (by simpa using hv)
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h3
    simpa using hu
  | @close vis tr d c a tr' c' h hn ha hr ih =>
    intro ch hd hnd hch hc hpred
    rw [hex] at hn
    have ha' : a ∉ d :: tr := by simpa using List.find?_some ha
    have hhead := head?_eq_of_str_mem hinj hd hch hc hpred hn
    have hpred' : ∀ x ∈ d :: tr,
        ([] : List A).head? = some x ∨ ∃ y ∈ d :: tr, N.str y = x := by
      intro x hx
      right
      rcases List.mem_cons.mp hx with rfl | hx
      · by_cases hne : ch = []
        · subst hne
          exact ⟨x, List.mem_cons_self, by simpa using hhead.symm⟩
        · obtain ⟨y, hy, hyd⟩ := exists_str_eq_of_isChain hch hc hne
          exact ⟨y, List.mem_cons_of_mem _ hy, hyd⟩
      · rcases hpred x hx with h | ⟨y, hy, hyd⟩
        · refine ⟨d, List.mem_cons_self, ?_⟩
          rw [List.head?_append, h] at hhead
          simpa using hhead.symm
        · exact ⟨y, List.mem_cons_of_mem _ hy, hyd⟩
    obtain ⟨b₁, B, h1, h2, h3, h4, h5, h6, h7⟩ := ih [] ha'
      (List.nodup_cons.mpr ⟨hd, hnd⟩) (by simp) (by simp) hpred'
    refine ⟨[d], b₁ :: B, by simp [h1], h2, by simp, hc, ?_, ?_, by simp [h7]; omega⟩
    · intro u hu v hv
      rw [hhead] at hv
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hu hv
      rw [← hu, hv]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨h3, by simpa using h4, by simpa using h5⟩
      · exact h6 b hb
  | @last vis tr d c h hn ha =>
    intro ch hd hnd hch hc hpred
    rw [hex] at hn
    have hhead := head?_eq_of_str_mem hinj hd hch hc hpred hn
    refine ⟨[d], [], by simp, List.nodup_cons.mpr ⟨hd, hnd⟩, by simp, hc, ?_, by simp,
      by simp⟩
    intro u hu v hv
    rw [hhead] at hv
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hu hv
    rw [← hu, hv]

/-- **The blocks of a walk without a fork.**  A walk from its start that reaches its end
without a fork walks every arc once, component after component: the arcs in the order walked
are cut into blocks, each a cycle of the straight continuations; the walk has counted the
blocks; and of two arcs that end at the same crossing the one on the over strand is walked
first. -/
theorem Run.exists_blocks (N : Net A K) (src : A → K) (hN : N.IsRegular src) (ord : List A)
    (hord : ∀ a, a ∈ ord) {a₀ : A} {c₀ c' : ℕ} {tr' : List A}
    (h : Run N ord [] [] [] a₀ c₀ tr' c') :
    ∃ blocks : List (List A), blocks.flatten.Nodup ∧ (∀ a, a ∈ blocks.flatten) ∧
      (∀ b ∈ blocks, b ≠ []) ∧
      (∀ b ∈ blocks, List.IsChain (fun u v => v = N.str u) b) ∧
      (∀ b ∈ blocks, ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, N.str u = v) ∧
      c' = c₀ + blocks.length ∧
      ∀ a b, N.hit a = N.hit b → N.isOver a = true → N.isOver b = false →
        blocks.flatten.idxOf a < blocks.flatten.idxOf b := by
  obtain ⟨b₁, B, h1, h2, h3, h4, h5, h6, h7⟩ := Run.exists_chain N hN.str_injective ord h []
    (by simp) List.nodup_nil (by simp) (by simp) (by simp)
  have hfl : (b₁ :: B).flatten = tr'.reverse := by simp [h1]
  refine ⟨b₁ :: B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfl]
    exact List.nodup_reverse.mpr h2
  · intro a
    rw [hfl]
    simpa using (Run.idxOf_reverse N ord h (by simp) (by simp)).2.1 a (hord a)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h3
    · exact (h6 b hb).1
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simpa using h4
    · exact (h6 b hb).2.1
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simpa using h5
    · exact (h6 b hb).2.2
  · rw [h7, List.length_cons]
    omega
  · intro a b hhit ha hb
    rw [hfl]
    exact Run.idxOf_reverse_lt N src hN ord hord h hhit ha hb

end Template

end LinkPoly
