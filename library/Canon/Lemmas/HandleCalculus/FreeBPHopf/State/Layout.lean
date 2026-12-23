/-
Layouts on all positions below their number of ends, and the states they give.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Ops
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Crossing
import Mathlib.Data.List.Range
import Mathlib.Data.List.Perm.Subperm

/-!
# Ends and mates of layered states

* `HandleCalculus.FreeBP.mateIn`: the other end of the chord at a position of a layout.
* `HandleCalculus.FreeBP.Ranged`: layouts on the positions below twice the number of chords.
* `HandleCalculus.FreeBP.SwapData.exists_cls_perm`: a state has a layout in every height order.
* `HandleCalculus.FreeBP.SwapData.ends`, `mate`: their values on states.
* `HandleCalculus.FreeBP.SwapData.IsFull`: the states of ranged layouts.
-/

namespace HandleCalculus.FreeBP

/-- The other end of the chord at the position `x`, or `x` if there is none. -/
def mateIn (l : List Chord) (x : ℕ) : ℕ :=
  match l.find? fun u => decide (Has u x) with
  | some u => farEnd u x
  | none => x

/-- All ends lie below twice the number of chords. -/
def Ranged (l : List Chord) : Prop := ∀ u ∈ l, u.2 < 2 * l.length

/-- The mate of an end of a chord. -/
theorem mateIn_of_mem {l : List Chord} (hl : Good l) {u : Chord} (hu : u ∈ l) {x : ℕ}
    (h : Has u x) : mateIn l x = farEnd u x := by
  unfold mateIn
  rcases e : l.find? (fun v => decide (Has v x)) with _ | v
  · exact absurd h (by simpa using List.find?_eq_none.1 e u hu)
  · have hv : Has v x := of_decide_eq_true (List.find?_some (p := fun v => decide (Has v x)) e)
    simp [hl.eq_of_has (List.mem_of_find?_eq_some e) hu hv h]

/-- A position without a chord is its own mate. -/
theorem mateIn_of_not {l : List Chord} {x : ℕ} (h : ∀ u ∈ l, ¬ Has u x) : mateIn l x = x := by
  unfold mateIn
  rw [List.find?_eq_none.2 (by simpa using h)]

/-- Mates ignore the order of heights. -/
theorem mateIn_perm {l l' : List Chord} (hl : Good l) (e : l.Perm l') (x : ℕ) :
    mateIn l x = mateIn l' x := by
  by_cases h : ∃ u ∈ l, Has u x
  · obtain ⟨u, hu, hx⟩ := h
    rw [mateIn_of_mem hl hu hx, mateIn_of_mem (hl.of_perm e) (e.mem_iff.1 hu) hx]
  · simp only [not_exists, not_and] at h
    rw [mateIn_of_not h, mateIn_of_not fun u hu => h u (e.mem_iff.2 hu)]

/-- A chord has both ends at mates. -/
theorem mateIn_left {l : List Chord} (hl : Good l) {u : Chord} (hu : u ∈ l) :
    mateIn l u.1 = u.2 ∧ mateIn l u.2 = u.1 := by
  have := hl.lt u hu
  refine ⟨?_, ?_⟩
  · rw [mateIn_of_mem hl hu (Or.inl rfl)]
    simp [farEnd]
  · rw [mateIn_of_mem hl hu (Or.inr rfl), farEnd, if_neg (by omega)]

/-- Every position below the number of ends belongs to a chord. -/
theorem Ranged.exists_has {l : List Chord} (hr : Ranged l) (hl : Good l) {x : ℕ}
    (hx : x < 2 * l.length) : ∃ u ∈ l, Has u x := by
  let E : List ℕ := l.flatMap fun u => [u.1, u.2]
  have hlen : E.length = 2 * l.length := by
    simp only [E]
    clear hr hl hx
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  have hnd : E.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun u hu => ?_, ?_⟩
    · have := hl.lt u hu
      simp; omega
    · refine hl.apart.imp fun {u v} h p hp hp' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
      unfold ChordApart at h
      omega
  have hsub : E ⊆ List.range (2 * l.length) := fun p hp => by
    obtain ⟨u, hu, hp⟩ := List.mem_flatMap.1 hp
    have := hr u hu
    have := hl.lt u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [List.mem_range]
    omega
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [hlen])
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 (hperm.mem_iff.2 (List.mem_range.2 hx))
  refine ⟨u, hu, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.imp Eq.symm Eq.symm

/-- Mates of a ranged layout: a fixed-point-free involution of its positions. -/
theorem Ranged.mateIn_spec {l : List Chord} (hr : Ranged l) (hl : Good l) {x : ℕ}
    (hx : x < 2 * l.length) :
    mateIn l x < 2 * l.length ∧ mateIn l (mateIn l x) = x ∧ mateIn l x ≠ x := by
  obtain ⟨u, hu, h⟩ := hr.exists_has hl hx
  obtain ⟨h₁, h₂⟩ := mateIn_left hl hu
  have := hl.lt u hu
  have := hr u hu
  rcases h with rfl | rfl
  · rw [h₁, h₂]
    omega
  · rw [h₂, h₁]
    omega

/-- Being ranged ignores the order of heights. -/
theorem Ranged.of_perm {l l' : List Chord} (h : Ranged l) (e : l.Perm l') : Ranged l' :=
  fun u hu => e.length_eq ▸ h u (e.mem_iff.2 hu)

/-- The mate of a renamed end, in a layout with the renamed chord. -/
theorem mateIn_reChord {l L : List Chord} (hl : Good l) (hL : Good L) {f : ℕ → ℕ} {u : Chord}
    (hu : u ∈ l) (hU : reChord f u ∈ L) {x : ℕ} (h : Has u x) :
    mateIn L (f x) = f (mateIn l x) := by
  obtain ⟨h₁, h₂⟩ := mateIn_left hl hu
  obtain ⟨h₃, h₄⟩ := mateIn_left hL hU
  rcases h with rfl | rfl
  · rw [h₁]
    exact h₃
  · rw [h₂]
    exact h₄

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- A layout of a state may be replaced by any reordering of its heights. -/
theorem exists_cls_perm {l l' : List Chord} (e : l.Perm l') : ∀ (pre : List Chord) {x : E},
    S.Valid (pre ++ l, x) →
    ∃ y, S.Valid (pre ++ l', y) ∧ S.cls (pre ++ l', y) = S.cls (pre ++ l, x) := by
  induction e with
  | nil => exact fun _ x h => ⟨x, h, rfl⟩
  | cons a _ ih =>
    intro pre x h
    obtain ⟨y, hy, e⟩ := ih (pre ++ [a]) (x := x) (by simpa using h)
    simp only [List.append_assoc, List.singleton_append] at hy e
    exact ⟨y, hy, e⟩
  | swap a b l => exact fun pre x h => ⟨_, h.exchange, (S.cls_exchange h).symm⟩
  | trans _ _ ih₁ ih₂ =>
    intro pre x h
    obtain ⟨y, hy, e⟩ := ih₁ pre h
    obtain ⟨z, hz, e'⟩ := ih₂ pre hy
    exact ⟨z, hz, e'.trans e⟩

/-- The number of ends of a state. -/
def ends : S.State → ℕ :=
  Quot.lift (fun s => 2 * s.1.length) fun _ _ ⟨_, _, _, _, hs, ht, _⟩ => by simp [hs, ht]

/-- The other end of the chord at a position of a state. -/
def mate : S.State → ℕ → ℕ :=
  Quot.lift (fun s => mateIn s.1) fun _ _ ⟨pre, a, b, post, hs, ht, _, hg, _⟩ => funext fun x => by
    rw [hs] at hg ⊢
    rw [ht]
    exact mateIn_perm hg ((List.Perm.swap b a post).append_left pre) x

/-- The ends of a layout. -/
theorem ends_cls (l : List Chord) (x : E) : S.ends (S.cls (l, x)) = 2 * l.length :=
  rfl

/-- The mates of a layout. -/
theorem mate_cls (l : List Chord) (x : E) (p : ℕ) : S.mate (S.cls (l, x)) p = mateIn l p :=
  rfl

/-- The states of ranged valid layouts. -/
def IsFull (q : S.State) : Prop :=
  ∃ l x, S.Valid (l, x) ∧ Ranged l ∧ S.cls (l, x) = q

/-- A full state is valid. -/
theorem IsFull.isValid {q : S.State} (h : S.IsFull q) : S.IsValid q :=
  let ⟨_, _, hv, _, e⟩ := h
  ⟨_, hv, e⟩

/-- A crossing keeps a state full. -/
theorem isFull_cross {o : Bool} {i : ℕ} {q : S.State} (hq : S.IsFull q)
    (hi : i + 1 < S.ends q) : S.IsFull (S.cross o i q) := by
  obtain ⟨l₀, x₀, hv₀, hr₀, rfl⟩ := hq
  rw [← S.cls_sorted (key := posKey [upper o i, lower o i]) hv₀]
  have hv := S.valid_sorted (key := posKey [upper o i, lower o i]) hv₀
  have hp : (S.sorted (posKey [upper o i, lower o i]) (l₀, x₀)).1.Perm l₀ := S.sort_perm _ 0 l₀ x₀
  have hu := S.upperFirst_sorted (o := o) (i := i) hv₀
  generalize S.sorted (posKey [upper o i, lower o i]) (l₀, x₀) = t at hv hp hu
  obtain ⟨l, x⟩ := t
  have hr : Ranged l := hr₀.of_perm hp.symm
  rw [ends_cls, ← hp.length_eq] at hi
  rw [S.cross_cls hv hu]
  refine ⟨(S.crossRaw o i (l, x)).1, (S.crossRaw o i (l, x)).2, S.valid_crossRaw hv, ?_, rfl⟩
  by_cases hn : (i, i + 1) ∈ l
  · simp only [crossRaw, if_pos hn]
    exact hr
  · simp only [crossRaw, if_neg hn]
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    have := hr w hw
    simp only [relabel, swap_succ_apply, List.length_map] at hi ⊢
    split_ifs <;> omega

end SwapData

end HandleCalculus.FreeBP
