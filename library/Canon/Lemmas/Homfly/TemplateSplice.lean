/-
The skein-template walk with a crossing spliced from the start.
-/
import Canon.Lemmas.Homfly.TemplateWalk

/-!
# Splicing a crossing of a system of arcs

For a system of arcs `N` (`LinkPoly.Template.Net`) and a crossing `x`, the walk of the skein
template that has `x` spliced from the start is compared with the walk through the system
`N.contract x` in which the crossing `x` is gone: its arcs are the arcs of `N` that do not end at
`x`, each of them standing for the chain of arcs through `x` that it ends.

## Main definitions

* `LinkPoly.Template.Net.last`: the last arc of the chain of arcs through `x` that begins with a
  given arc.
* `LinkPoly.Template.Net.contract`: the system of arcs with the crossing `x` spliced.
* `LinkPoly.Template.Net.loopCount`: the number of circles through `x` alone.

## Main result

* `LinkPoly.Template.Start_splice`: for a regular system of arcs and a numbering that lists every
  arc, the walk with `x` spliced from the start has the leaves of the walk through
  `N.contract x`, with `N.loopCount x` more components.

## Implementation notes

The two walks are compared state by state (`SimWalk`, `SimStart`), by induction on the number of
arcs not yet walked. The walk of `N` makes one or two silent steps along the arcs that end at
`x`; `Closed` and `Mid` record what is needed to know that a component closes where it started,
and `pend` counts the circles through `x` alone that are still to be walked.
-/

namespace LinkPoly

namespace Template

variable {A K : Type*} [DecidableEq K]

/-- The last arc of the chain of arcs through the spliced crossing `x` that begins with the arc
`d`: as long as the arc ends at `x`, at most twice, it is continued along the splice. -/
def Net.last (N : Net A K) (x : K) (d : A) : A :=
  if N.hit d = x then (if N.hit (N.turn d) = x then N.turn (N.turn d) else N.turn d) else d

/-- The system of arcs with the crossing `x` spliced, on the arcs that do not end at `x`: each of
them stands for the chain of arcs through `x` that it ends, and is continued by the last arc of
the chain that begins with its continuation. -/
def Net.contract (N : Net A K) (x : K) : Net A K where
  hit := N.hit
  str d := N.last x (N.str d)
  turn d := N.last x (N.turn d)
  isOver := N.isOver
  sign := N.sign

/-- The number of circles through the spliced crossing `x` alone: the arcs that end at `x` and are
continued by themselves along the splice, and the pairs of arcs that end at `x` and are continued
by each other. -/
def Net.loopCount [DecidableEq A] [Fintype A] (N : Net A K) (x : K) : ℕ :=
  (Finset.univ.filter fun a => N.hit a = x ∧ N.turn a = a).card +
    (Finset.univ.filter fun a => N.hit a = x ∧ N.turn a ≠ a ∧ N.hit (N.turn a) = x ∧
      N.turn (N.turn a) = a).card / 2

/-- The arc `a` lies on a circle through the spliced crossing `x` alone: the chain of arcs through
`x` that begins with `a` does not leave `x`. -/
def Net.IsLoopArc (N : Net A K) (x : K) (a : A) : Prop := N.hit (N.last x a) = x

instance (N : Net A K) (x : K) : DecidablePred (N.IsLoopArc x) := fun a => by
  unfold Net.IsLoopArc
  infer_instance

section Chains

variable {N : Net A K} {src : A → K} {x : K}

theorem Net.last_of_hit_ne {d : A} (h : N.hit d ≠ x) : N.last x d = d := if_neg h

theorem Net.isLoopArc_iff {a : A} : N.IsLoopArc x a ↔
    N.hit a = x ∧ N.hit (N.turn a) = x ∧ N.hit (N.turn (N.turn a)) = x := by
  unfold Net.IsLoopArc Net.last
  by_cases h1 : N.hit a = x
  · by_cases h2 : N.hit (N.turn a) = x
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem Net.hit_last {d : A} (h : ¬ N.IsLoopArc x d) : N.hit (N.last x d) ≠ x := h

/-- A circle through `x` alone consists of one arc or of two. -/
theorem Net.IsRegular.turn_of_isLoopArc (hN : N.IsRegular src) {a : A} (h : N.IsLoopArc x a) :
    N.turn a = a ∨ (N.turn a ≠ a ∧ N.turn (N.turn a) = a) := by
  obtain ⟨h1, h2, h3⟩ := Net.isLoopArc_iff.mp h
  by_cases e : N.turn a = a
  · exact Or.inl e
  · refine Or.inr ⟨e, ?_⟩
    rcases hN.eq_or_of_hit_eq (N.turn a) (N.turn (N.turn a)) (h2.trans h3.symm) with e1 | ⟨e1, e2⟩
    · exact absurd (hN.turn_injective e1).symm e
    · rcases hN.eq_or_of_hit_eq a (N.turn a) (h1.trans h2.symm) with e3 | ⟨e3, -⟩
      · exact absurd e3.symm e
      · rw [← e3] at e2
        exact (hN.turn_injective e2).symm

theorem Net.IsRegular.isLoopArc_turn (hN : N.IsRegular src) {a : A} (h : N.IsLoopArc x a) :
    N.IsLoopArc x (N.turn a) := by
  obtain ⟨h1, h2, h3⟩ := Net.isLoopArc_iff.mp h
  refine Net.isLoopArc_iff.mpr ⟨h2, h3, ?_⟩
  rcases hN.turn_of_isLoopArc h with e | ⟨-, e⟩
  · rw [e, e, e]; exact h1
  · rw [e]; exact h2

theorem Net.isLoopArc_of_turn {b : A} (hb : N.hit b = x) (h : N.IsLoopArc x (N.turn b)) :
    N.IsLoopArc x b := by
  obtain ⟨h1, h2, -⟩ := Net.isLoopArc_iff.mp h
  exact Net.isLoopArc_iff.mpr ⟨hb, h1, h2⟩

/-- The arcs of a circle through `x` alone start at `x`. -/
theorem Net.IsRegular.src_of_isLoopArc (hN : N.IsRegular src) {a : A} (h : N.IsLoopArc x a) :
    src a = x := by
  obtain ⟨h1, h2, -⟩ := Net.isLoopArc_iff.mp h
  rcases hN.turn_of_isLoopArc h with e | ⟨-, e⟩
  · rw [← e, hN.src_turn]; exact h1
  · rw [← e, hN.src_turn]; exact h2

theorem Net.last_turn {d : A} (hd : N.hit d = x) (h : ¬ N.IsLoopArc x d) :
    N.last x (N.turn d) = N.last x d := by
  unfold Net.last
  by_cases h2 : N.hit (N.turn d) = x
  · have h3 : N.hit (N.turn (N.turn d)) ≠ x := fun h3 => h (Net.isLoopArc_iff.mpr ⟨hd, h2, h3⟩)
    simp [hd, h2, h3]
  · simp [hd, h2]

/-- Two arcs with the same last arc lie on the same chain through `x`. -/
theorem Net.IsRegular.eq_of_last_eq (hN : N.IsRegular src) {b b' : A}
    (h : N.last x b = N.last x b') :
    b = b' ∨ (N.hit b = x ∧ b' = N.turn b) ∨
      (N.hit b = x ∧ N.hit (N.turn b) = x ∧ b' = N.turn (N.turn b)) ∨
      (N.hit b' = x ∧ b = N.turn b') ∨
      (N.hit b' = x ∧ N.hit (N.turn b') = x ∧ b = N.turn (N.turn b')) := by
  unfold Net.last at h
  by_cases h1 : N.hit b = x <;> by_cases h1' : N.hit b' = x
  · by_cases h2 : N.hit (N.turn b) = x <;> by_cases h2' : N.hit (N.turn b') = x
    · simp only [h1, h2, h1', h2', if_true] at h
      exact Or.inl (hN.turn_injective (hN.turn_injective h))
    · simp only [h1, h2, h1', h2', if_true, if_false] at h
      exact Or.inr (Or.inl ⟨h1, (hN.turn_injective h).symm⟩)
    · simp only [h1, h2, h1', h2', if_true, if_false] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', hN.turn_injective h⟩)))
    · simp only [h1, h2, h1', h2', if_true, if_false] at h
      exact Or.inl (hN.turn_injective h)
  · by_cases h2 : N.hit (N.turn b) = x
    · simp only [h1, h2, h1', if_true, if_false] at h
      exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h.symm⟩))
    · simp only [h1, h2, h1', if_true, if_false] at h
      exact Or.inr (Or.inl ⟨h1, h.symm⟩)
  · by_cases h2' : N.hit (N.turn b') = x
    · simp only [h1, h2', h1', if_true, if_false] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1', h2', h⟩)))
    · simp only [h1, h2', h1', if_true, if_false] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', h⟩)))
  · simp only [h1, h1', if_false] at h
    exact Or.inl h

theorem Net.exit_of_mem {sp : List K} {d : A} (h : N.hit d ∈ sp) : N.exit sp d = N.turn d :=
  if_pos h

theorem Net.exit_of_notMem {sp : List K} {d : A} (h : N.hit d ∉ sp) : N.exit sp d = N.str d :=
  if_neg h

theorem Net.IsRegular.src_exit (hN : N.IsRegular src) (sp : List K) (d : A) :
    src (N.exit sp d) = N.hit d := by
  unfold Net.exit
  split_ifs
  · exact hN.src_turn d
  · exact hN.src_str d

/-- The way out of a crossing already met does not change when a crossing not yet met is
spliced. -/
theorem Net.exit_cons {sp vis : List K} {b : A} {y : K} (hb : N.hit b ∈ vis ∨ N.hit b ∈ sp)
    (hy : y ∉ vis) (hy' : y ∉ sp) : N.exit (y :: sp) b = N.exit sp b := by
  have hne : N.hit b ≠ y := by
    rintro rfl
    exact hb.elim hy hy'
  unfold Net.exit
  simp [hne]

end Chains

/-! ### What a walk keeps true -/

section Invariants

variable {N : Net A K} {src : A → K} {x : K} {sp vis : List K} {tr T : List A} {d s : A}

/-- The state of a walk that splices `x`, between two components: every arc walked is the
continuation of an arc walked and is continued by an arc walked, and the crossings at the ends of
the arcs walked have been met. -/
structure Closed (N : Net A K) (x : K) (sp vis : List K) (T : List A) : Prop where
  /-- The crossing `x` is spliced. -/
  x_mem : x ∈ sp
  /-- Every arc walked continues an arc walked. -/
  pred : ∀ a ∈ T, ∃ b ∈ T, N.exit sp b = a
  /-- Every arc walked is continued by an arc walked. -/
  succ : ∀ b ∈ T, N.exit sp b ∈ T
  /-- The crossings at the ends of the arcs walked have been met. -/
  vis : ∀ b ∈ T, N.hit b ∈ vis ∨ N.hit b ∈ sp

/-- The state of a walk that splices `x`, inside the component that started with the arc `s` and
is about to walk the arc `d`. -/
structure Mid (N : Net A K) (x : K) (sp vis : List K) (tr : List A) (d s : A) : Prop where
  /-- The crossing `x` is spliced. -/
  x_mem : x ∈ sp
  /-- The arc about to be walked has not been walked. -/
  not_mem : d ∉ tr
  /-- The component has started. -/
  start_mem : s ∈ d :: tr
  /-- Every arc reached, other than the start of the component, continues an arc walked. -/
  pred : ∀ a ∈ d :: tr, a ≠ s → ∃ b ∈ tr, N.exit sp b = a
  /-- Every arc walked is continued by an arc walked or, for the last one, by the arc about to be
  walked. -/
  succ : ∀ b ∈ tr, N.exit sp b ∈ tr ∨ (N.exit sp b = d ∧ d ≠ s)
  /-- The crossings at the ends of the arcs walked have been met. -/
  vis : ∀ b ∈ tr, N.hit b ∈ vis ∨ N.hit b ∈ sp

theorem Closed.mid (h : Closed N x sp vis T) {a : A} (ha : a ∉ T) : Mid N x sp vis T a a where
  x_mem := h.x_mem
  not_mem := ha
  start_mem := List.mem_cons_self
  pred a' ha' hne := by
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact absurd rfl hne
    · exact h.pred a' ha'
  succ b hb := Or.inl (h.succ b hb)
  vis := h.vis

/-- Between two components, an arc that ends at `x` and whose continuation has been walked has
been walked. -/
theorem Closed.mem_of_turn_mem (hN : N.IsRegular src) (h : Closed N x sp vis T) {a : A}
    (ha : N.hit a = x) (ht : N.turn a ∈ T) : a ∈ T := by
  obtain ⟨b, hb, e⟩ := h.pred _ ht
  have hh : N.hit b = x := by
    rw [← hN.src_exit sp b, e, hN.src_turn, ha]
  rw [Net.exit_of_mem (hh ▸ h.x_mem)] at e
  exact hN.turn_injective e ▸ hb

theorem Closed.turn_mem (h : Closed N x sp vis T) {a : A} (ha : N.hit a = x) (hm : a ∈ T) :
    N.turn a ∈ T := by
  have := h.succ a hm
  rwa [Net.exit_of_mem (ha ▸ h.x_mem)] at this

/-- The list of spliced crossings after a step along `d`: unchanged, or with the crossing at the
end of `d`, not met before, added. -/
def Grow (N : Net A K) (sp vis : List K) (d : A) (sp' : List K) : Prop :=
  sp' = sp ∨ (sp' = N.hit d :: sp ∧ N.hit d ∉ vis ∧ N.hit d ∉ sp)

theorem Mid.exit_congr (h : Mid N x sp vis tr d s) {sp' : List K} (hg : Grow N sp vis d sp')
    {b : A} (hb : b ∈ tr) : N.exit sp' b = N.exit sp b := by
  rcases hg with rfl | ⟨rfl, h1, h2⟩
  · rfl
  · exact Net.exit_cons (h.vis b hb) h1 h2

theorem Mid.x_mem' (h : Mid N x sp vis tr d s) {sp' : List K} (hg : Grow N sp vis d sp') :
    x ∈ sp' := by
  rcases hg with rfl | ⟨rfl, -, -⟩
  · exact h.x_mem
  · exact List.mem_cons_of_mem _ h.x_mem

theorem Mid.vis' (h : Mid N x sp vis tr d s) {sp' : List K} (hg : Grow N sp vis d sp') :
    ∀ b ∈ d :: tr, N.hit b ∈ N.hit d :: vis ∨ N.hit b ∈ sp' := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inl List.mem_cons_self
  · rcases h.vis b hb with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · right
      rcases hg with rfl | ⟨rfl, -, -⟩
      · exact h1
      · exact List.mem_cons_of_mem _ h1

/-- A step of the walk that does not close the component. -/
theorem Mid.step (h : Mid N x sp vis tr d s) {sp' : List K} (hg : Grow N sp vis d sp')
    (hn : N.exit sp' d ∉ d :: tr) :
    Mid N x sp' (N.hit d :: vis) (d :: tr) (N.exit sp' d) s where
  x_mem := h.x_mem' hg
  not_mem := hn
  start_mem := List.mem_cons_of_mem _ h.start_mem
  pred a ha hne := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨d, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, e⟩ := h.pred a ha hne
      exact ⟨b, List.mem_cons_of_mem _ hb, (h.exit_congr hg hb).trans e⟩
  succ b hb := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr ⟨rfl, fun e => hn (e ▸ h.start_mem)⟩
    · left
      rw [h.exit_congr hg hb]
      rcases h.succ b hb with h1 | ⟨h1, -⟩
      · exact List.mem_cons_of_mem _ h1
      · rw [h1]
        exact List.mem_cons_self
  vis := h.vis' hg

/-- A walk returns to an arc already walked only at the start of its component. -/
theorem Mid.exit_eq_start (hN : N.IsRegular src) (h : Mid N x sp vis tr d s) {sp' : List K}
    (hg : Grow N sp vis d sp') (hm : N.exit sp' d ∈ d :: tr) : N.exit sp' d = s := by
  by_contra hne
  obtain ⟨b, hb, e⟩ := h.pred _ hm hne
  have hbd : b ≠ d := fun e' => h.not_mem (e' ▸ hb)
  have hh : N.hit b = N.hit d := by
    rw [← hN.src_exit sp b, e, hN.src_exit sp' d]
  have hsp : sp' = sp := by
    rcases hg with rfl | ⟨-, h1, h2⟩
    · rfl
    · rcases h.vis b hb with h3 | h3
      · exact absurd (hh ▸ h3) h1
      · exact absurd (hh ▸ h3) h2
  subst hsp
  unfold Net.exit at e
  rw [hh] at e
  split_ifs at e
  · exact hbd (hN.turn_injective e)
  · exact hbd (hN.str_injective e)

/-- A step of the walk that closes the component. -/
theorem Mid.closed (hN : N.IsRegular src) (h : Mid N x sp vis tr d s) {sp' : List K}
    (hg : Grow N sp vis d sp') (hm : N.exit sp' d ∈ d :: tr) :
    Closed N x sp' (N.hit d :: vis) (d :: tr) where
  x_mem := h.x_mem' hg
  pred a ha := by
    by_cases hs : a = s
    · exact ⟨d, List.mem_cons_self, (h.exit_eq_start hN hg hm).trans hs.symm⟩
    · obtain ⟨b, hb, e⟩ := h.pred a ha hs
      exact ⟨b, List.mem_cons_of_mem _ hb, (h.exit_congr hg hb).trans e⟩
  succ b hb := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hm
    · rw [h.exit_congr hg hb]
      rcases h.succ b hb with h1 | ⟨h1, -⟩
      · exact List.mem_cons_of_mem _ h1
      · rw [h1]
        exact List.mem_cons_self
  vis := h.vis' hg

end Invariants

/-! ### The circles through the spliced crossing alone -/

section Pending

variable [DecidableEq A] [Fintype A] {N : Net A K} {src : A → K} {x : K}

/-- The number of circles through the spliced crossing `x` alone that do not meet the list `T`
of arcs, when each of them lies in `T` or is disjoint from it. -/
def pend (N : Net A K) (x : K) (T : List A) : ℕ :=
  (Finset.univ.filter fun a => N.hit a = x ∧ N.turn a = a ∧ a ∉ T).card +
    (Finset.univ.filter fun a => N.hit a = x ∧ N.turn a ≠ a ∧ N.hit (N.turn a) = x ∧
      N.turn (N.turn a) = a ∧ a ∉ T).card / 2

theorem pend_nil : pend N x [] = N.loopCount x := by
  simp [pend, Net.loopCount]

theorem pend_cons_of_not_isLoopArc {a : A} (ha : ¬ N.IsLoopArc x a) (T : List A) :
    pend N x (a :: T) = pend N x T := by
  have key : ∀ a', N.IsLoopArc x a' → (a' ∉ a :: T ↔ a' ∉ T) := fun a' h' => by
    have : a' ≠ a := fun e => ha (e ▸ h')
    simp [this]
  have e1 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ a :: T) =
      Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ T := by
    refine Finset.filter_congr fun a' _ => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key a' (Net.isLoopArc_iff.mpr ⟨h1, by rw [h2]; exact h1,
        by rw [h2, h2]; exact h1⟩)).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key a' (Net.isLoopArc_iff.mpr ⟨h1, by rw [h2]; exact h1,
        by rw [h2, h2]; exact h1⟩)).mpr h3⟩
  have e2 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
      N.turn (N.turn a') = a' ∧ a' ∉ a :: T) =
      Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
        N.turn (N.turn a') = a' ∧ a' ∉ T := by
    refine Finset.filter_congr fun a' _ => ?_
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, (key a' (Net.isLoopArc_iff.mpr ⟨h1, h3, by rw [h4]; exact h1⟩)).mp h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, (key a' (Net.isLoopArc_iff.mpr ⟨h1, h3, by rw [h4]; exact h1⟩)).mpr h5⟩
  unfold pend
  rw [e1, e2]

/-- Walking a circle through `x` alone that consists of one arc. -/
theorem pend_cons_of_turn_eq {a : A} (h1 : N.hit a = x) (h2 : N.turn a = a) {T : List A}
    (ha : a ∉ T) : pend N x (a :: T) + 1 = pend N x T := by
  have e1 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ a :: T) =
      (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ T).erase a := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
      not_or]
    tauto
  have e2 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
      N.turn (N.turn a') = a' ∧ a' ∉ a :: T) =
      Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
        N.turn (N.turn a') = a' ∧ a' ∉ T := by
    refine Finset.filter_congr fun a' _ => ?_
    constructor
    · rintro ⟨k1, k2, k3, k4, k5⟩
      exact ⟨k1, k2, k3, k4, fun h => k5 (List.mem_cons_of_mem _ h)⟩
    · rintro ⟨k1, k2, k3, k4, k5⟩
      refine ⟨k1, k2, k3, k4, fun h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact k2 h2
      · exact k5 h
  have hm : a ∈ Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ T := by
    simp [h1, h2, ha]
  unfold pend
  rw [e1, e2, Finset.card_erase_of_mem hm]
  have := Finset.card_pos.mpr ⟨a, hm⟩
  omega

/-- Walking a circle through `x` alone that consists of two arcs. -/
theorem pend_cons_cons_of_turn_ne {a : A} (h1 : N.hit a = x) (h2 : N.turn a ≠ a)
    (h3 : N.hit (N.turn a) = x) (h4 : N.turn (N.turn a) = a) {T : List A} (ha : a ∉ T)
    (ha' : N.turn a ∉ T) : pend N x (N.turn a :: a :: T) + 1 = pend N x T := by
  have e1 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧
      a' ∉ N.turn a :: a :: T) =
      Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ T := by
    refine Finset.filter_congr fun a' _ => ?_
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact ⟨k1, k2, fun h => k3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
    · rintro ⟨k1, k2, k3⟩
      refine ⟨k1, k2, fun h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · rw [h4] at k2
        exact h2 k2.symm
      · rcases List.mem_cons.mp h with rfl | h
        · exact h2 k2
        · exact k3 h
  have e2 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
      N.turn (N.turn a') = a' ∧ a' ∉ N.turn a :: a :: T) =
      ((Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
        N.turn (N.turn a') = a' ∧ a' ∉ T).erase a).erase (N.turn a) := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
      not_or]
    tauto
  have hm : a ∈ Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧
      N.hit (N.turn a') = x ∧ N.turn (N.turn a') = a' ∧ a' ∉ T := by
    simp [h1, h2, h3, h4, ha]
  have hm' : N.turn a ∈ (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧
      N.hit (N.turn a') = x ∧ N.turn (N.turn a') = a' ∧ a' ∉ T).erase a := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h2, h3, ?_, ?_, ?_, ha'⟩
    · rw [h4]
      exact fun e => h2 e.symm
    · rw [h4]
      exact h1
    · rw [h4]
  unfold pend
  rw [e1, e2, Finset.card_erase_of_mem hm', Finset.card_erase_of_mem hm]
  have : 2 ≤ (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧
      N.hit (N.turn a') = x ∧ N.turn (N.turn a') = a' ∧ a' ∉ T).card := by
    have := Finset.card_pos.mpr ⟨_, hm'⟩
    rw [Finset.card_erase_of_mem hm] at this
    omega
  omega

/-- When every arc is in the list, no circle is left. -/
theorem pend_eq_zero {T : List A} (h : ∀ a, a ∈ T) : pend N x T = 0 := by
  have e1 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' = a' ∧ a' ∉ T) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun a' _ => ?_
    simp [h a']
  have e2 : (Finset.univ.filter fun a' => N.hit a' = x ∧ N.turn a' ≠ a' ∧ N.hit (N.turn a') = x ∧
      N.turn (N.turn a') = a' ∧ a' ∉ T) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun a' _ => ?_
    simp [h a']
  unfold pend
  rw [e1, e2]
  simp

end Pending

/-! ### The walk through the spliced system -/

section Simulation

variable {N : Net A K} {src : A → K} {x : K}

/-- The record of a walk with `k` more components. -/
def addCount (k : ℕ) (l : ℕ × ℕ × ℤ × ℕ) : ℕ × ℕ × ℤ × ℕ := (l.1, l.2.1, l.2.2.1, l.2.2.2 + k)

/-- The numbering of the arcs of the spliced system that a numbering of the arcs gives. -/
def spliceOrd (N : Net A K) (x : K) (ord : List A) : List A :=
  (ord.map (N.last x)).filter fun e => decide (N.hit e ≠ x)

/-- The arcs of the spliced system that stand for the arcs of the list `T`. -/
def spliceArcs (N : Net A K) (x : K) (T : List A) : List A :=
  (T.filter fun a => decide (¬ N.IsLoopArc x a)).map (N.last x)

theorem mem_spliceArcs {T : List A} {e : A} :
    e ∈ spliceArcs N x T ↔ ∃ b ∈ T, ¬ N.IsLoopArc x b ∧ N.last x b = e := by
  simp [spliceArcs, and_assoc]

theorem spliceArcs_cons_of_isLoopArc {a : A} (h : N.IsLoopArc x a) (T : List A) :
    spliceArcs N x (a :: T) = spliceArcs N x T := by
  simp [spliceArcs, h]

theorem spliceArcs_cons {a : A} (h : ¬ N.IsLoopArc x a) (T : List A) :
    spliceArcs N x (a :: T) = N.last x a :: spliceArcs N x T := by
  simp [spliceArcs, h]

theorem filter_ne_cons_self (vis : List K) : (x :: vis).filter (fun y => decide (y ≠ x)) =
    vis.filter fun y => decide (y ≠ x) := by
  simp

theorem filter_ne_cons {y : K} (h : y ≠ x) (vis : List K) :
    (y :: vis).filter (fun y => decide (y ≠ x)) = y :: vis.filter fun y => decide (y ≠ x) := by
  simp [h]

theorem addCount_bump (k : ℕ) (l : ℕ × ℕ × ℤ × ℕ) : addCount k (bump l) = bump (addCount k l) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  simp only [addCount, bump]
  omega

theorem addCount_bump' (k : ℕ) (l : ℕ × ℕ × ℤ × ℕ) : addCount k (bump l) = addCount (k + 1) l := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  simp only [addCount, bump]
  omega

variable [DecidableEq A] [Fintype A]

/-- One step of the walk through the spliced system. -/
theorem Walk_contract_eq (N : Net A K) (x : K) (ord : List A) (sp vis : List K) {tr : List A}
    {d : A} (l : ℕ × ℕ × ℤ × ℕ) (hd : d ∉ tr) :
    Walk (N.contract x) ord sp vis tr d l =
      if N.hit d ∈ sp then
        Cont (N.contract x) ord sp (N.hit d :: vis) (d :: tr) (N.last x (N.turn d)) l
      else if N.hit d ∈ vis ∨ N.isOver d = true then
        Cont (N.contract x) ord sp (N.hit d :: vis) (d :: tr) (N.last x (N.str d)) l
      else
        Cont (N.contract x) ord sp (N.hit d :: vis) (d :: tr) (N.last x (N.str d))
            (switchLeaf (N.sign (N.hit d)) l) ++
          Cont (N.contract x) ord (N.hit d :: sp) (N.hit d :: vis) (d :: tr)
            (N.last x (N.turn d)) (spliceLeaf (N.sign (N.hit d)) l) :=
  Walk_eq (N.contract x) ord sp vis l hd

/-- The walk of a system that splices `x`, before an arc that starts a chain through `x`, has the
leaves of the walk of the spliced system before the last arc of the chain: this is the statement
for the walks with at most `n` arcs left. -/
def SimWalk (N : Net A K) (src : A → K) (x : K) (ord : List A) (n : ℕ) : Prop :=
  ∀ (sp vis : List K) (tr : List A) (d s : A) (l : ℕ × ℕ × ℤ × ℕ),
    Fintype.card A - tr.toFinset.card ≤ n → Mid N x sp vis tr d s → (src d ≠ x ∨ d = s) →
    ¬ N.IsLoopArc x d →
    Walk N ord sp vis tr d l =
      Cont (N.contract x) (spliceOrd N x ord) sp (vis.filter fun y => decide (y ≠ x))
        (spliceArcs N x tr) (N.last x d) (addCount (pend N x tr) l)

/-- The same between two components. -/
def SimStart (N : Net A K) (x : K) (ord : List A) (n : ℕ) : Prop :=
  ∀ (sp vis : List K) (T : List A) (l : ℕ × ℕ × ℤ × ℕ),
    Fintype.card A - T.toFinset.card ≤ n → Closed N x sp vis T →
    Start N ord sp vis T l =
      Start (N.contract x) (spliceOrd N x ord) sp (vis.filter fun y => decide (y ≠ x))
        (spliceArcs N x T) (addCount (pend N x T) l)

/-- After a crossing other than `x` the two walks go on in the same way. -/
theorem cont_sim (hN : N.IsRegular src) {ord : List A} {n : ℕ} (hW : SimWalk N src x ord n)
    (hS : SimStart N x ord n) {sp vis : List K} {tr : List A} {e s : A}
    (h : Mid N x sp vis tr e s) (he : N.hit e ≠ x)
    (hn : Fintype.card A - (e :: tr).toFinset.card ≤ n) {sp' : List K}
    (hg : Grow N sp vis e sp') (l : ℕ × ℕ × ℤ × ℕ) :
    Cont N ord sp' (N.hit e :: vis) (e :: tr) (N.exit sp' e) l =
      Cont (N.contract x) (spliceOrd N x ord) sp'
        ((N.hit e :: vis).filter fun y => decide (y ≠ x)) (spliceArcs N x (e :: tr))
        (N.last x (N.exit sp' e)) (addCount (pend N x (e :: tr)) l) := by
  have hsrc : src (N.exit sp' e) ≠ x := by
    rw [hN.src_exit]
    exact he
  have hnl : ¬ N.IsLoopArc x (N.exit sp' e) := fun hl => hsrc (hN.src_of_isLoopArc hl)
  rw [Cont_eq]
  by_cases hm : N.exit sp' e ∈ e :: tr
  · rw [if_pos hm, hS sp' _ _ _ hn (h.closed hN hg hm), Cont_eq,
      if_pos (mem_spliceArcs.mpr ⟨_, hm, hnl, rfl⟩), addCount_bump]
  · rw [if_neg hm]
    exact hW sp' _ _ _ s l hn (h.step hg hm) (Or.inl hsrc) hnl

/-- A step of the two walks along an arc that does not end at `x`. -/
theorem real_step (hN : N.IsRegular src) {ord : List A} {n : ℕ} (hW : SimWalk N src x ord n)
    (hS : SimStart N x ord n) {sp vis : List K} {tr : List A} {e s : A}
    (h : Mid N x sp vis tr e s) (he : N.hit e ≠ x)
    (hn : Fintype.card A - (e :: tr).toFinset.card ≤ n) (V : List K) (T : List A) (k : ℕ)
    (hV : (N.hit e :: vis).filter (fun y => decide (y ≠ x)) = N.hit e :: V)
    (hy : N.hit e ∈ vis ↔ N.hit e ∈ V)
    (hT : ∀ a, a ∈ spliceArcs N x (e :: tr) ↔ a ∈ e :: T) (heT : e ∉ T)
    (hk : pend N x (e :: tr) = k) (l : ℕ × ℕ × ℤ × ℕ) :
    Walk N ord sp vis tr e l =
      Walk (N.contract x) (spliceOrd N x ord) sp V T e (addCount k l) := by
  have key : ∀ (sp' : List K), Grow N sp vis e sp' → ∀ l' : ℕ × ℕ × ℤ × ℕ,
      Cont N ord sp' (N.hit e :: vis) (e :: tr) (N.exit sp' e) l' =
        Cont (N.contract x) (spliceOrd N x ord) sp' (N.hit e :: V) (e :: T)
          (N.last x (N.exit sp' e)) (addCount k l') := by
    intro sp' hg l'
    rw [cont_sim hN hW hS h he hn hg l', hV, hk]
    exact Cont_congr_tr _ _ _ _ _ _ hT
  rw [Walk_eq N ord sp vis l h.not_mem, Walk_contract_eq N x _ sp V _ heT]
  by_cases c1 : N.hit e ∈ sp
  · rw [if_pos c1, if_pos c1]
    have := key sp (Or.inl rfl) l
    rwa [Net.exit_of_mem c1] at this
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : N.hit e ∈ vis ∨ N.isOver e = true
    · have c2' : N.hit e ∈ V ∨ N.isOver e = true := c2.imp hy.mp id
      rw [if_pos c2, if_pos c2']
      have := key sp (Or.inl rfl) l
      rwa [Net.exit_of_notMem c1] at this
    · have c2' : ¬ (N.hit e ∈ V ∨ N.isOver e = true) := fun c => c2 (c.imp hy.mpr id)
      rw [if_neg c2, if_neg c2']
      have k1 := key sp (Or.inl rfl) (switchLeaf (N.sign (N.hit e)) l)
      rw [Net.exit_of_notMem c1] at k1
      have k2 := key (N.hit e :: sp) (Or.inr ⟨rfl, fun c => c2 (Or.inl c), c1⟩)
        (spliceLeaf (N.sign (N.hit e)) l)
      rw [Net.exit_of_mem List.mem_cons_self] at k2
      rw [k1, k2]
      rfl

theorem simWalk_of_lt (hN : N.IsRegular src) (ord : List A) {n : ℕ}
    (ih : ∀ m < n, SimWalk N src x ord m ∧ SimStart N x ord m) : SimWalk N src x ord n := by
  intro sp vis tr d s l hn h hsync hd
  have hlt := card_toFinset_lt h.not_mem
  obtain ⟨hW', hS'⟩ := ih (n - 1) (by omega)
  have hn1 : Fintype.card A - (d :: tr).toFinset.card ≤ n - 1 := by
    rw [card_toFinset_cons h.not_mem]
    omega
  have hg : Grow N sp vis d sp := Or.inl rfl
  rw [Cont_eq]
  by_cases lag : N.last x d ∈ spliceArcs N x tr
  · -- the chain of `d` has been walked further on: the component closes
    rw [if_pos lag]
    obtain ⟨b, hb, -, e⟩ := mem_spliceArcs.mp lag
    have hcase : N.hit d = x ∧ (N.turn d ∈ tr ∨
        (N.turn d ∉ tr ∧ N.hit (N.turn d) = x ∧ N.turn (N.turn d) ∈ tr)) := by
      rcases hN.eq_of_last_eq e with rfl | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact absurd hb h.not_mem
      · exfalso
        have hs := h.succ b hb
        rw [Net.exit_of_mem (h1 ▸ h.x_mem)] at hs
        rcases hs with hs | ⟨-, hs⟩
        · exact h.not_mem hs
        · rcases hsync with h3 | h3
          · exact h3 ((hN.src_turn b).trans h1)
          · exact hs h3
      · exfalso
        have hs := h.succ b hb
        rw [Net.exit_of_mem (h1 ▸ h.x_mem)] at hs
        rcases hs with hs | ⟨hs, -⟩
        · have hs2 := h.succ _ hs
          rw [Net.exit_of_mem (h2 ▸ h.x_mem)] at hs2
          rcases hs2 with hs2 | ⟨-, hs2⟩
          · exact h.not_mem hs2
          · rcases hsync with h3 | h3
            · exact h3 ((hN.src_turn _).trans h2)
            · exact hs2 h3
        · have e1 : b = N.turn b := hN.turn_injective hs
          exact h.not_mem (by rw [← e1, ← e1]; exact hb)
      · exact ⟨h1, Or.inl hb⟩
      · by_cases ht : N.turn d ∈ tr
        · exact ⟨h1, Or.inl ht⟩
        · exact ⟨h1, Or.inr ⟨ht, h2, hb⟩⟩
    obtain ⟨hdx, hc⟩ := hcase
    have hxs : N.hit d ∈ sp := hdx ▸ h.x_mem
    have hex : N.exit sp d = N.turn d := Net.exit_of_mem hxs
    have hmem : ∀ a, a ∈ N.last x d :: spliceArcs N x tr ↔ a ∈ spliceArcs N x tr := fun a =>
      ⟨fun ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact lag
        · exact ha, List.mem_cons_of_mem _⟩
    rcases hc with ht | ⟨ht, h2, h3⟩
    · have hm : N.exit sp d ∈ d :: tr := by
        rw [hex]
        exact List.mem_cons_of_mem _ ht
      have hC := h.closed hN hg hm
      rw [Walk_eq N ord sp vis l h.not_mem, if_pos hxs, Cont_eq, if_pos (hex ▸ hm),
        hS' sp _ _ _ hn1 hC, hdx, filter_ne_cons_self, spliceArcs_cons hd,
        pend_cons_of_not_isLoopArc hd, addCount_bump]
      exact Start_congr_tr _ _ _ _ _ hmem
    · have hne : N.turn d ≠ d := by
        intro e'
        rw [e', e'] at h3
        exact h.not_mem h3
      have hn' : N.exit sp d ∉ d :: tr := by
        rw [hex]
        exact fun hm => (List.mem_cons.mp hm).elim hne ht
      have hM1 := h.step hg hn'
      rw [hex] at hM1
      have hxs2 : N.hit (N.turn d) ∈ sp := h2 ▸ h.x_mem
      have hg2 : Grow N sp (N.hit d :: vis) (N.turn d) sp := Or.inl rfl
      have hex2 : N.exit sp (N.turn d) = N.turn (N.turn d) := Net.exit_of_mem hxs2
      have hm2 : N.exit sp (N.turn d) ∈ N.turn d :: d :: tr := by
        rw [hex2]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)
      have hC := hM1.closed hN hg2 hm2
      have hn2 : Fintype.card A - (N.turn d :: d :: tr).toFinset.card ≤ n - 1 := by
        rw [card_toFinset_cons hM1.not_mem, card_toFinset_cons h.not_mem]
        omega
      have hnl : ¬ N.IsLoopArc x (N.turn d) := fun hl => hd (Net.isLoopArc_of_turn hdx hl)
      rw [Walk_eq N ord sp vis l h.not_mem, if_pos hxs, Cont_eq, if_neg (hex ▸ hn'),
        Walk_eq N ord sp _ l hM1.not_mem, if_pos hxs2, Cont_eq, if_pos (hex2 ▸ hm2),
        hS' sp _ _ _ hn2 hC, h2, hdx, filter_ne_cons_self, filter_ne_cons_self,
        spliceArcs_cons hnl, spliceArcs_cons hd, Net.last_turn hdx hd,
        pend_cons_of_not_isLoopArc hnl, pend_cons_of_not_isLoopArc hd, addCount_bump]
      exact Start_congr_tr _ _ _ _ _ fun a => ((List.mem_cons.trans
        (or_iff_right_of_imp fun e' => e' ▸ List.mem_cons_self)).trans (hmem a))
  · -- the chain of `d` is fresh: the walk follows it to its last arc
    rw [if_neg lag]
    by_cases hdx : N.hit d = x
    · have hxs : N.hit d ∈ sp := hdx ▸ h.x_mem
      have hex : N.exit sp d = N.turn d := Net.exit_of_mem hxs
      have hnl : ¬ N.IsLoopArc x (N.turn d) := fun hl => hd (Net.isLoopArc_of_turn hdx hl)
      have hne : N.turn d ≠ d := by
        intro e'
        exact hd (Net.isLoopArc_iff.mpr ⟨hdx, by rw [e']; exact hdx, by rw [e', e']; exact hdx⟩)
      have hn' : N.exit sp d ∉ d :: tr := by
        rw [hex]
        refine fun hm => (List.mem_cons.mp hm).elim hne fun ht => ?_
        exact lag (mem_spliceArcs.mpr ⟨_, ht, hnl, Net.last_turn hdx hd⟩)
      have hM1 := h.step hg hn'
      rw [hex] at hM1
      rw [Walk_eq N ord sp vis l h.not_mem, if_pos hxs, Cont_eq, if_neg (hex ▸ hn')]
      by_cases h2 : N.hit (N.turn d) = x
      · have h3 : N.hit (N.turn (N.turn d)) ≠ x :=
          fun h3 => hd (Net.isLoopArc_iff.mpr ⟨hdx, h2, h3⟩)
        have hL : N.last x d = N.turn (N.turn d) := by
          unfold Net.last
          simp [hdx, h2]
        have hnl2 : ¬ N.IsLoopArc x (N.turn (N.turn d)) :=
          fun hl => h3 (Net.isLoopArc_iff.mp hl).1
        have hxs2 : N.hit (N.turn d) ∈ sp := h2 ▸ h.x_mem
        have hg2 : Grow N sp (N.hit d :: vis) (N.turn d) sp := Or.inl rfl
        have hex2 : N.exit sp (N.turn d) = N.turn (N.turn d) := Net.exit_of_mem hxs2
        have hn2 : N.exit sp (N.turn d) ∉ N.turn d :: d :: tr := by
          rw [hex2]
          intro hm
          rcases List.mem_cons.mp hm with e' | hm
          · exact hne (hN.turn_injective e')
          · rcases List.mem_cons.mp hm with e' | hm
            · exact h3 (by rw [e']; exact hdx)
            · exact lag (mem_spliceArcs.mpr ⟨_, hm, hnl2, by rw [Net.last_of_hit_ne h3, hL]⟩)
        have hM2 := hM1.step hg2 hn2
        rw [hex2] at hM2
        rw [Walk_eq N ord sp _ l hM1.not_mem, if_pos hxs2, Cont_eq, if_neg (hex2 ▸ hn2), hL]
        refine real_step hN hW' hS' hM2 h3 ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ l
        · rw [card_toFinset_cons hM2.not_mem, card_toFinset_cons hM1.not_mem,
            card_toFinset_cons h.not_mem]
          omega
        · rw [filter_ne_cons h3, h2, filter_ne_cons_self, hdx, filter_ne_cons_self]
        · simp [hdx, h2, h3]
        · intro a
          rw [spliceArcs_cons hnl2, spliceArcs_cons hnl, spliceArcs_cons hd,
            Net.last_of_hit_ne h3, Net.last_turn hdx hd, hL]
          simp
        · rw [← hL]
          exact lag
        · rw [pend_cons_of_not_isLoopArc hnl2, pend_cons_of_not_isLoopArc hnl,
            pend_cons_of_not_isLoopArc hd]
      · have hL : N.last x d = N.turn d := by
          unfold Net.last
          simp [hdx, h2]
        rw [hL]
        refine real_step hN hW' hS' hM1 h2 ?_ _ _ _ ?_ ?_ ?_ ?_ ?_ l
        · rw [card_toFinset_cons hM1.not_mem, card_toFinset_cons h.not_mem]
          omega
        · rw [filter_ne_cons h2, hdx, filter_ne_cons_self]
        · simp [hdx, h2]
        · intro a
          rw [spliceArcs_cons hnl, spliceArcs_cons hd, Net.last_of_hit_ne h2, hL]
          simp
        · rw [← hL]
          exact lag
        · rw [pend_cons_of_not_isLoopArc hnl, pend_cons_of_not_isLoopArc hd]
    · rw [Net.last_of_hit_ne hdx] at lag ⊢
      refine real_step hN hW' hS' h hdx hn1 _ _ _ ?_ ?_ ?_ ?_ ?_ l
      · exact filter_ne_cons hdx vis
      · simp [hdx]
      · intro a
        rw [spliceArcs_cons hd, Net.last_of_hit_ne hdx]
      · exact lag
      · exact pend_cons_of_not_isLoopArc hd tr

theorem simStart_of (hN : N.IsRegular src) {ord : List A} (hord : ∀ a, a ∈ ord) {n : ℕ}
    (hW : SimWalk N src x ord n)
    (ih : ∀ m < n, SimWalk N src x ord m ∧ SimStart N x ord m) : SimStart N x ord n := by
  intro sp vis T l hn hC
  rw [Start_eq N ord]
  cases hf : ord.find? (fun a => decide (a ∉ T)) with
  | none =>
    have hall : ∀ a, a ∈ T := fun a => by
      have := List.find?_eq_none.mp hf a (hord a)
      simpa using this
    have hf' : (spliceOrd N x ord).find? (fun a => decide (a ∉ spliceArcs N x T)) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp only [spliceOrd, List.mem_filter, List.mem_map, decide_eq_true_eq] at he
      obtain ⟨⟨a, -, rfl⟩, hne⟩ := he
      have : N.last x a ∈ spliceArcs N x T := mem_spliceArcs.mpr ⟨a, hall a, hne, rfl⟩
      simpa using this
    rw [Start_eq (N.contract x), hf', pend_eq_zero hall]
    rfl
  | some a =>
    have ha : a ∉ T := by simpa using List.find?_some hf
    have hM := hC.mid ha
    have hlt := card_toFinset_lt ha
    obtain ⟨-, hS'⟩ := ih (n - 1) (by omega)
    have hg : Grow N sp vis a sp := Or.inl rfl
    show Walk N ord sp vis T a l = _
    by_cases hl : N.IsLoopArc x a
    · obtain ⟨h1, h2, -⟩ := Net.isLoopArc_iff.mp hl
      have hxs : N.hit a ∈ sp := h1 ▸ hC.x_mem
      have hex : N.exit sp a = N.turn a := Net.exit_of_mem hxs
      rcases hN.turn_of_isLoopArc hl with e | ⟨e, e2⟩
      · have hm : N.exit sp a ∈ a :: T := by
          rw [hex, e]
          exact List.mem_cons_self
        have hn1 : Fintype.card A - (a :: T).toFinset.card ≤ n - 1 := by
          rw [card_toFinset_cons ha]
          omega
        rw [Walk_eq N ord sp vis l ha, if_pos hxs, Cont_eq, if_pos (hex ▸ hm),
          hS' sp _ _ _ hn1 (hM.closed hN hg hm), h1, filter_ne_cons_self,
          spliceArcs_cons_of_isLoopArc hl, addCount_bump', pend_cons_of_turn_eq h1 e ha]
      · have ht : N.turn a ∉ T := fun ht => ha (hC.mem_of_turn_mem hN h1 ht)
        have hn' : N.exit sp a ∉ a :: T := by
          rw [hex]
          exact fun hm => (List.mem_cons.mp hm).elim e ht
        have hM1 := hM.step hg hn'
        rw [hex] at hM1
        have hxs2 : N.hit (N.turn a) ∈ sp := h2 ▸ hC.x_mem
        have hg2 : Grow N sp (N.hit a :: vis) (N.turn a) sp := Or.inl rfl
        have hex2 : N.exit sp (N.turn a) = N.turn (N.turn a) := Net.exit_of_mem hxs2
        have hm2 : N.exit sp (N.turn a) ∈ N.turn a :: a :: T := by
          rw [hex2, e2]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        have hn2 : Fintype.card A - (N.turn a :: a :: T).toFinset.card ≤ n - 1 := by
          rw [card_toFinset_cons hM1.not_mem, card_toFinset_cons ha]
          omega
        rw [Walk_eq N ord sp vis l ha, if_pos hxs, Cont_eq, if_neg (hex ▸ hn'),
          Walk_eq N ord sp _ l hM1.not_mem, if_pos hxs2, Cont_eq, if_pos (hex2 ▸ hm2),
          hS' sp _ _ _ hn2 (hM1.closed hN hg2 hm2), h2, h1, filter_ne_cons_self,
          filter_ne_cons_self, spliceArcs_cons_of_isLoopArc (hN.isLoopArc_turn hl),
          spliceArcs_cons_of_isLoopArc hl, addCount_bump',
          pend_cons_cons_of_turn_ne h1 e h2 e2 ha ht]
    · have hnm : N.last x a ∉ spliceArcs N x T := by
        intro hm
        obtain ⟨b, hb, -, e⟩ := mem_spliceArcs.mp hm
        rcases hN.eq_of_last_eq e with rfl | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact ha hb
        · exact ha (hC.turn_mem h1 hb)
        · exact ha (hC.turn_mem h2 (hC.turn_mem h1 hb))
        · exact ha (hC.mem_of_turn_mem hN h1 hb)
        · exact ha (hC.mem_of_turn_mem hN h1 (hC.mem_of_turn_mem hN h2 hb))
      have hf' : (spliceOrd N x ord).find? (fun e => decide (e ∉ spliceArcs N x T)) =
          some (N.last x a) := by
        obtain ⟨-, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.mp hf
        refine List.find?_eq_some_iff_append.mpr ⟨by simpa using hnm,
          (as.map (N.last x)).filter (fun e => decide (N.hit e ≠ x)),
          (bs.map (N.last x)).filter (fun e => decide (N.hit e ≠ x)), ?_, ?_⟩
        · have : ¬ N.hit (N.last x a) = x := Net.hit_last hl
          simp [spliceOrd, this]
        · intro e he
          simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at he
          obtain ⟨⟨b, hb, rfl⟩, hne⟩ := he
          have hbT : b ∈ T := by simpa using has b hb
          have : N.last x b ∈ spliceArcs N x T := mem_spliceArcs.mpr ⟨b, hbT, hne, rfl⟩
          simpa using this
      rw [Start_eq (N.contract x), hf']
      show _ = Walk (N.contract x) (spliceOrd N x ord) sp _ (spliceArcs N x T) (N.last x a) _
      rw [hW sp vis T a a l hn hM (Or.inr rfl) hl, Cont_eq, if_neg hnm]

theorem splice_sim (hN : N.IsRegular src) {ord : List A} (hord : ∀ a, a ∈ ord) (n : ℕ) :
    SimWalk N src x ord n ∧ SimStart N x ord n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hW := simWalk_of_lt hN ord ih
    exact ⟨hW, simStart_of hN hord hW ih⟩

/-- **Splicing a crossing from the start.** The walk that splices the crossing `x` from the start
has the leaves of the walk through the system with `x` spliced, which again treats `x` as spliced
(its arcs end at no crossing `x` any more), with the circles through `x` alone added to the
number of components. -/
theorem Start_splice (hN : N.IsRegular src) {ord : List A} (hord : ∀ a, a ∈ ord)
    (l : ℕ × ℕ × ℤ × ℕ) :
    Start N ord [x] [] [] l =
      Start (N.contract x) ((ord.map (N.last x)).filter fun e => decide (N.hit e ≠ x)) [x] [] []
        (l.1, l.2.1, l.2.2.1, l.2.2.2 + N.loopCount x) := by
  have hC : Closed N x [x] ([] : List K) ([] : List A) :=
    ⟨List.mem_cons_self, fun a ha => absurd ha List.not_mem_nil,
      fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil⟩
  have h := (splice_sim hN hord (Fintype.card A)).2 [x] [] [] l (Nat.sub_le _ _) hC
  rw [h, pend_nil]
  rfl

end Simulation

end Template

end LinkPoly
