/-
Grid diagrams with the same list of jumps are joined by commutations.
-/
import Canon.Lemmas.Grid.EventList
import Canon.Lemmas.Grid.RowOrder

/-!
# Grid diagrams with the same list of jumps

The list of the jumps of a grid diagram records, for every column, the rank of the row that is
left and the rank of the row that is reached among the rows that carry a strand there, and
whether the jump goes upwards.  Two diagrams with the same list of jumps have the same
permutation `next` of the columns, and their rows stand in the same order as far as rows are
concerned that no commutation can exchange; hence they are joined by commutations of rows.

## Main results

* `Grid.Diagram.lMoveEquiv_of_jw_eq`: two diagrams with the same list of jumps are joined by
  commutations of rows, whatever the labels of their columns.
* `Grid.Events.moveEquiv_of_jw_eq`: the same for lists of real events whose events leave heights
  of the same colours.
-/

namespace Grid

namespace Events

variable {H H' : Type*} [LinearOrder H] [LinearOrder H']

/-- The rank of the height `y` among the rows of `A`: the number of the rows of `A` below `y`. -/
def rank (A : Finset H) (y : H) : ℕ := (A.filter (· < y)).card

/-- The rank grows with the height. -/
theorem rank_mono (A : Finset H) {y z : H} (h : y ≤ z) : rank A y ≤ rank A z :=
  Finset.card_le_card fun a ha => by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans_le h⟩

/-- A row of `A` has a smaller rank than every greater height. -/
theorem rank_lt_rank {A : Finset H} {y z : H} (hy : y ∈ A) (h : y < z) : rank A y < rank A z := by
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans h⟩
  · have := hsub (Finset.mem_filter.2 ⟨hy, h⟩)
    simp at this

/-- The ranks of a row of `A` and of a height are ordered as the two heights. -/
theorem rank_lt_rank_iff {A : Finset H} {y z : H} (hy : y ∈ A) : rank A y < rank A z ↔ y < z :=
  ⟨fun h => by
    by_contra hzy
    exact absurd (rank_mono A (not_lt.1 hzy)) (not_le.2 h), rank_lt_rank hy⟩

/-- Two rows of `A` with the same rank are equal. -/
theorem eq_of_rank_eq {A : Finset H} {y z : H} (hy : y ∈ A) (hz : z ∈ A)
    (h : rank A y = rank A z) : y = z := by
  rcases lt_trichotomy y z with hlt | heq | hgt
  · exact absurd h (rank_lt_rank hy hlt).ne
  · exact heq
  · exact absurd h (rank_lt_rank hz hgt).ne'

/-- A height that is not a row of `B` lies below a row of `B` exactly when its rank is at most
the rank of that row. -/
theorem lt_iff_rank_le {B : Finset H} {o y : H} (ho : o ∉ B) (hy : y ∈ B) :
    o < y ↔ rank B o ≤ rank B y := by
  refine ⟨fun h => rank_mono B h.le, fun h => ?_⟩
  by_contra hc
  have hne : y ≠ o := fun h' => ho (h' ▸ hy)
  exact absurd h (not_le.2 (rank_lt_rank hy (lt_of_le_of_ne (not_lt.1 hc) hne)))

/-- The rank after a row is removed. -/
theorem rank_erase {A : Finset H} {x : H} (hx : x ∈ A) (y : H) :
    rank A y = rank (A.erase x) y + if x < y then 1 else 0 := by
  unfold rank
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hx, h⟩)]
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

/-- The rank after a row is added. -/
theorem rank_insert {B : Finset H} {o : H} (ho : o ∉ B) (y : H) :
    rank (insert o B) y = rank B y + if o < y then 1 else 0 := by
  unfold rank
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ho])]
  · rw [add_zero]

/-- After two events with the same jump, the two rows that are reached have the same rank. -/
theorem rank_step_self {A : Finset H} {A' : Finset H'} {e : H × H} {e' : H' × H'}
    (ho : e.2 ∉ A.erase e.1) (ho' : e'.2 ∉ A'.erase e'.1) (hsym : sym A e = sym A' e') :
    rank (step A e) e.2 = rank (step A' e') e'.2 := by
  have h2 : rank (A.erase e.1) e.2 = rank (A'.erase e'.1) e'.2 :=
    congrArg (fun s : ℕ × ℕ × Bool => s.2.1) hsym
  unfold step
  rw [rank_insert ho, rank_insert ho', h2]
  simp

/-- After two events with the same jump, two rows with the same rank that are not left have the
same rank again. -/
theorem rank_step_of_ne {A : Finset H} {A' : Finset H'} {e : H × H} {e' : H' × H'}
    (hx : e.1 ∈ A) (hx' : e'.1 ∈ A') (ho : e.2 ∉ A.erase e.1) (ho' : e'.2 ∉ A'.erase e'.1)
    (hsym : sym A e = sym A' e') {y : H} {y' : H'} (hy : y ∈ A) (hy' : y' ∈ A')
    (hne : y ≠ e.1) (hr : rank A y = rank A' y') :
    y' ≠ e'.1 ∧ rank (step A e) y = rank (step A' e') y' := by
  have h1 : rank A e.1 = rank A' e'.1 := congrArg (fun s : ℕ × ℕ × Bool => s.1) hsym
  have h2 : rank (A.erase e.1) e.2 = rank (A'.erase e'.1) e'.2 :=
    congrArg (fun s : ℕ × ℕ × Bool => s.2.1) hsym
  have hne' : y' ≠ e'.1 := by
    rintro rfl
    exact hne (eq_of_rank_eq hy hx (by rw [hr, h1]))
  refine ⟨hne', ?_⟩
  have hlt : e.1 < y ↔ e'.1 < y' := by
    rw [← rank_lt_rank_iff hx, ← rank_lt_rank_iff hx', h1, hr]
  have h3 : rank (A.erase e.1) y = rank (A'.erase e'.1) y' := by
    have a := rank_erase hx y
    have a' := rank_erase hx' y'
    by_cases hc : e.1 < y
    · have hc' := hlt.1 hc
      simp only [hc, hc', if_true] at a a'
      omega
    · have hc' : ¬ e'.1 < y' := fun h => hc (hlt.2 h)
      simp only [hc, hc', if_false] at a a'
      omega
  have hyB : y ∈ A.erase e.1 := Finset.mem_erase.2 ⟨hne, hy⟩
  have hyB' : y' ∈ A'.erase e'.1 := Finset.mem_erase.2 ⟨hne', hy'⟩
  have hlt2 : e.2 < y ↔ e'.2 < y' := by
    rw [lt_iff_rank_le ho hyB, lt_iff_rank_le ho' hyB', h2, h3]
  unfold step
  rw [rank_insert ho, rank_insert ho', h3]
  by_cases hc : e.2 < y
  · simp [hc, hlt2.1 hc]
  · have hc' : ¬ e'.2 < y' := fun h => hc (hlt2.2 h)
    simp [hc, hc']

/-- The rows that carry a strand after one more event of a list. -/
theorem after_take_succ (A : Finset H) (E : List (H × H)) (k : ℕ) (hk : k < E.length) :
    after A (E.take (k + 1)) = step (after A (E.take k)) E[k] := by
  rw [List.take_succ_eq_append_getElem hk, after_append]
  rfl

/-- The jump of the event of index `k` of a list is taken among the rows that carry a strand
after the events before it. -/
theorem getElem_jw (A : Finset H) (E : List (H × H)) (k : ℕ) (hk : k < E.length) :
    (jw A E)[k]'(by rw [length_jw]; exact hk) = sym (after A (E.take k)) E[k] := by
  induction E generalizing A k with
  | nil => simp at hk
  | cons e E ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [jw, List.getElem_cons_succ, List.take_succ_cons, after_cons]
      exact ih _ _ _

end Events

namespace Diagram

open Events

variable {n : ℕ}

/-- The row `r` of the diagram `D` carries a strand between the columns `k - 1` and `k`, when
every row is run towards the right from its `O` to its `X`, around the cylinder if the `X` is on
the left of the `O`. -/
def RowAlive (D : Diagram n) (r : Fin n) (k : ℕ) : Prop :=
  ((D.O.symm r : ℕ) < k ∧ k ≤ (D.X.symm r : ℕ)) ∨
    ((D.X.symm r : ℕ) < (D.O.symm r : ℕ) ∧ (k ≤ (D.X.symm r : ℕ) ∨ (D.O.symm r : ℕ) < k))

instance (D : Diagram n) (r : Fin n) (k : ℕ) : Decidable (D.RowAlive r k) := by
  unfold RowAlive; infer_instance

/-- The two decorations of a row stand in different columns. -/
theorem O_symm_ne_X_symm (D : Diagram n) (r : Fin n) :
    (D.O.symm r : ℕ) ≠ (D.X.symm r : ℕ) := by
  intro h
  have h' : D.O.symm r = D.X.symm r := Fin.ext h
  apply D.O_ne_X (D.O.symm r)
  rw [Equiv.apply_symm_apply, h', Equiv.apply_symm_apply]

/-- The rows that carry a strand on the right of the column `k` are the row of its `O` and the
rows that carried one on its left, except the row of its `X`. -/
theorem rowAlive_succ (D : Diagram n) (k : Fin n) (r : Fin n) :
    D.RowAlive r (k + 1) ↔ r = D.O k ∨ (r ≠ D.X k ∧ D.RowAlive r k) := by
  have h1 : r = D.O k ↔ (D.O.symm r : ℕ) = k := by
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  have h2 : r = D.X k ↔ (D.X.symm r : ℕ) = k := by
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  have hne := D.O_symm_ne_X_symm r
  have hO := (D.O.symm r).isLt
  have hX := (D.X.symm r).isLt
  have hk := k.isLt
  unfold RowAlive
  rw [ne_eq, h1, h2]
  omega

/-- The row of the `X` of a column carries a strand on the left of the column. -/
theorem rowAlive_X (D : Diagram n) (k : Fin n) : D.RowAlive (D.X k) k := by
  have hne := D.O_symm_ne_X_symm (D.X k)
  unfold RowAlive
  rw [Equiv.symm_apply_apply] at hne ⊢
  omega

/-- The row of the `O` of a column carries no strand on the left of the column. -/
theorem not_rowAlive_O (D : Diagram n) (k : Fin n) : ¬ D.RowAlive (D.O k) k := by
  have hne := D.O_symm_ne_X_symm (D.O k)
  unfold RowAlive
  rw [Equiv.symm_apply_apply] at hne ⊢
  omega

/-- The list of the columns of the diagram `D` when the row `r` has the height `β r`. -/
def eventsAt {H : Type*} (D : Diagram n) (β : Fin n → H) : List (H × H) :=
  List.ofFn fun j => (β (D.X j), β (D.O j))

/-- The list of the columns of a diagram of grid number `n` has `n` events. -/
theorem length_eventsAt {H : Type*} (D : Diagram n) (β : Fin n → H) :
    (D.eventsAt β).length = n := by
  simp [eventsAt]

/-- The event of the column `k`. -/
theorem getElem_eventsAt {H : Type*} (D : Diagram n) (β : Fin n → H) (k : ℕ) (hk : k < n) :
    (D.eventsAt β)[k]'(by rw [length_eventsAt]; exact hk) =
      (β (D.X ⟨k, hk⟩), β (D.O ⟨k, hk⟩)) := by
  simp [eventsAt]

/-- The index of a value of an injective function in the list of its values. -/
theorem idxOf_ofFn_of_injective {α : Type*} [DecidableEq α] {f : Fin n → α}
    (hf : Function.Injective f) (i : Fin n) : (List.ofFn f).idxOf (f i) = i := by
  have hi : (i : ℕ) < (List.ofFn f).length := by simp
  have h := (List.nodup_ofFn.2 hf).idxOf_getElem i hi
  rwa [List.getElem_ofFn] at h

/-- The rows that carry a strand on the left of the first column of a diagram. -/
theorem init_eventsAt {H : Type*} [LinearOrder H] (D : Diagram n) {β : Fin n → H}
    (hβ : Function.Injective β) :
    init (D.eventsAt β) = (Finset.univ.filter fun r => D.RowAlive r 0).image β := by
  have hfst : (D.eventsAt β).map Prod.fst = List.ofFn fun j => β (D.X j) := by
    simp only [eventsAt, List.map_ofFn]; rfl
  have hsnd : (D.eventsAt β).map Prod.snd = List.ofFn fun j => β (D.O j) := by
    simp only [eventsAt, List.map_ofFn]; rfl
  have hiX : ∀ r, (List.ofFn fun j => β (D.X j)).idxOf (β r) = (D.X.symm r : ℕ) := by
    intro r
    have := idxOf_ofFn_of_injective (f := fun j => β (D.X j)) (hβ.comp D.X.injective)
      (D.X.symm r)
    simpa using this
  have hiO : ∀ r, (List.ofFn fun j => β (D.O j)).idxOf (β r) = (D.O.symm r : ℕ) := by
    intro r
    have := idxOf_ofFn_of_injective (f := fun j => β (D.O j)) (hβ.comp D.O.injective)
      (D.O.symm r)
    simpa using this
  ext y
  simp only [init, hfst, hsnd, Finset.mem_filter, List.mem_toFinset, List.mem_ofFn,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨j, rfl⟩, h⟩
    rw [hiX, hiO] at h
    exact ⟨D.X j, ⟨Finset.mem_univ _, by unfold RowAlive; omega⟩, rfl⟩
  · rintro ⟨r, ⟨-, hr⟩, rfl⟩
    refine ⟨⟨D.X.symm r, by simp⟩, ?_⟩
    rw [hiX, hiO]
    unfold RowAlive at hr
    omega

/-- The rows that carry a strand on the left of the column `k` of a diagram. -/
theorem after_take_eventsAt {H : Type*} [LinearOrder H] (D : Diagram n) {β : Fin n → H}
    (hβ : Function.Injective β) (k : ℕ) (hk : k ≤ n) :
    after (init (D.eventsAt β)) ((D.eventsAt β).take k) =
      (Finset.univ.filter fun r => D.RowAlive r k).image β := by
  induction k with
  | zero => simpa [after_nil] using D.init_eventsAt hβ
  | succ k ih =>
    have hk' : k < n := hk
    rw [after_take_succ _ _ k (by rw [length_eventsAt]; exact hk'), ih hk'.le,
      getElem_eventsAt _ _ _ hk']
    ext y
    simp only [step, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨hne, r, hr, rfl⟩)
      · exact ⟨D.O ⟨k, hk'⟩, (D.rowAlive_succ ⟨k, hk'⟩ _).2 (Or.inl rfl), rfl⟩
      · refine ⟨r, (D.rowAlive_succ ⟨k, hk'⟩ _).2 (Or.inr ⟨?_, hr⟩), rfl⟩
        rintro rfl
        exact hne rfl
    · rintro ⟨r, hr, rfl⟩
      rcases (D.rowAlive_succ ⟨k, hk'⟩ _).1 hr with rfl | ⟨hne, hr'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => hne (hβ h), r, hr', rfl⟩

/-- A row carries a strand on the left of the column `k` exactly when its height is among the
heights found from the list of the columns. -/
theorem mem_after_take_eventsAt {H : Type*} [LinearOrder H] (D : Diagram n) {β : Fin n → H}
    (hβ : Function.Injective β) (k : ℕ) (hk : k ≤ n) (r : Fin n) :
    β r ∈ after (init (D.eventsAt β)) ((D.eventsAt β).take k) ↔ D.RowAlive r k := by
  rw [D.after_take_eventsAt hβ k hk]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r', hr', h⟩ => hβ h ▸ hr', fun h => ⟨r, h, rfl⟩⟩

/-- On the right of the last column the same rows carry a strand as on the left of the first
one. -/
theorem after_take_eventsAt_self {H : Type*} [LinearOrder H] (D : Diagram n) {β : Fin n → H}
    (hβ : Function.Injective β) :
    after (init (D.eventsAt β)) ((D.eventsAt β).take n) =
      after (init (D.eventsAt β)) ((D.eventsAt β).take 0) := by
  rw [D.after_take_eventsAt hβ n le_rfl, D.after_take_eventsAt hβ 0 (Nat.zero_le n)]
  congr 1
  refine Finset.filter_congr fun r _ => ?_
  have hO := (D.O.symm r).isLt
  have hX := (D.X.symm r).isLt
  unfold RowAlive
  omega

/-- The row of the `O` of the column `c` carries a strand from the column `c` to the column
`next c`. -/
theorem rowAlive_O_iff (D : Diagram n) (c : Fin n) (k : ℕ) :
    D.RowAlive (D.O c) k ↔ ((c : ℕ) < k ∧ k ≤ (D.next c : ℕ)) ∨
      ((D.next c : ℕ) < c ∧ (k ≤ (D.next c : ℕ) ∨ (c : ℕ) < k)) := by
  unfold RowAlive
  rw [Equiv.symm_apply_apply]
  rfl

/-- Two diagrams with the same list of jumps have the same permutation `next` of the columns,
and two rows that no commutation can exchange, because their decorations are interleaved or
share a column, stand in the same order in both. -/
theorem next_eq_and_order_of_jw_eq {H H' : Type*} [LinearOrder H] [LinearOrder H']
    {D D' : Diagram n} {β : Fin n → H} {β' : Fin n → H'} (hβ : StrictMono β)
    (hβ' : StrictMono β')
    (hjw : jw (init (D.eventsAt β)) (D.eventsAt β) =
      jw (init (D'.eventsAt β')) (D'.eventsAt β')) :
    D.next = D'.next ∧ ∀ c c' : Fin n, ¬ OnOneArc c (D.next c) c' (D.next c') →
      (D.O c < D.O c' ↔ D'.O c < D'.O c') := by
  -- the rows that carry a strand on the left of the column `k`
  set A : ℕ → Finset H := fun k => after (init (D.eventsAt β)) ((D.eventsAt β).take k) with hA
  set A' : ℕ → Finset H' :=
    fun k => after (init (D'.eventsAt β')) ((D'.eventsAt β').take k) with hA'
  have hsym : ∀ (k : ℕ) (hk : k < n),
      sym (A k) (β (D.X ⟨k, hk⟩), β (D.O ⟨k, hk⟩)) =
        sym (A' k) (β' (D'.X ⟨k, hk⟩), β' (D'.O ⟨k, hk⟩)) := by
    intro k hk
    have h1 := getElem_jw (init (D.eventsAt β)) (D.eventsAt β) k
      (by rw [length_eventsAt]; exact hk)
    have h2 := getElem_jw (init (D'.eventsAt β')) (D'.eventsAt β') k
      (by rw [length_eventsAt]; exact hk)
    rw [getElem_eventsAt _ _ _ hk] at h1 h2
    rw [hA, hA', ← h1, ← h2]
    exact List.getElem_of_eq hjw _
  have hmem : ∀ k, k ≤ n → ∀ r, β r ∈ A k ↔ D.RowAlive r k :=
    fun k hk r => D.mem_after_take_eventsAt hβ.injective k hk r
  have hmem' : ∀ k, k ≤ n → ∀ r, β' r ∈ A' k ↔ D'.RowAlive r k :=
    fun k hk r => D'.mem_after_take_eventsAt hβ'.injective k hk r
  have hsucc : ∀ (k : ℕ) (hk : k < n),
      A (k + 1) = insert (β (D.O ⟨k, hk⟩)) ((A k).erase (β (D.X ⟨k, hk⟩))) := by
    intro k hk
    simp only [hA]
    rw [after_take_succ _ _ k (by rw [length_eventsAt]; exact hk), getElem_eventsAt _ _ _ hk]
    rfl
  have hsucc' : ∀ (k : ℕ) (hk : k < n),
      A' (k + 1) = insert (β' (D'.O ⟨k, hk⟩)) ((A' k).erase (β' (D'.X ⟨k, hk⟩))) := by
    intro k hk
    simp only [hA']
    rw [after_take_succ _ _ k (by rw [length_eventsAt]; exact hk), getElem_eventsAt _ _ _ hk]
    rfl
  have hx : ∀ (k : ℕ) (hk : k < n), β (D.X ⟨k, hk⟩) ∈ A k :=
    fun k hk => (hmem k hk.le _).2 (D.rowAlive_X ⟨k, hk⟩)
  have hx' : ∀ (k : ℕ) (hk : k < n), β' (D'.X ⟨k, hk⟩) ∈ A' k :=
    fun k hk => (hmem' k hk.le _).2 (D'.rowAlive_X ⟨k, hk⟩)
  have ho : ∀ (k : ℕ) (hk : k < n), β (D.O ⟨k, hk⟩) ∉ (A k).erase (β (D.X ⟨k, hk⟩)) :=
    fun k hk h => D.not_rowAlive_O ⟨k, hk⟩ ((hmem k hk.le _).1 (Finset.mem_of_mem_erase h))
  have ho' : ∀ (k : ℕ) (hk : k < n), β' (D'.O ⟨k, hk⟩) ∉ (A' k).erase (β' (D'.X ⟨k, hk⟩)) :=
    fun k hk h => D'.not_rowAlive_O ⟨k, hk⟩ ((hmem' k hk.le _).1 (Finset.mem_of_mem_erase h))
  -- the row reached at the column `c` has the same rank in both diagrams wherever it is alive
  let P : ℕ → Fin n → Prop := fun k c => β (D.O c) ∈ A k →
    β' (D'.O c) ∈ A' k ∧ rank (A k) (β (D.O c)) = rank (A' k) (β' (D'.O c))
  have hstep : ∀ (k : ℕ) (hk : k < n) (c : Fin n), (c ≠ ⟨k, hk⟩ → P k c) → P (k + 1) c := by
    intro k hk c hP hm
    rw [hsucc k hk] at hm ⊢
    rw [hsucc' k hk]
    by_cases hc : c = ⟨k, hk⟩
    · subst hc
      exact ⟨Finset.mem_insert_self _ _, rank_step_self (e := (_, _)) (e' := (_, _))
        (ho k hk) (ho' k hk) (hsym k hk)⟩
    · have hne : β (D.O c) ≠ β (D.O ⟨k, hk⟩) := fun h => hc (D.O.injective (hβ.injective h))
      obtain ⟨hne1, hy⟩ := Finset.mem_erase.1 (Finset.mem_of_mem_insert_of_ne hm hne)
      obtain ⟨hy', hr⟩ := hP hc hy
      obtain ⟨hne', hr'⟩ := rank_step_of_ne (e := (_, _)) (e' := (_, _)) (hx k hk) (hx' k hk)
        (ho k hk) (ho' k hk) (hsym k hk) hy hy' hne1 hr
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne', hy'⟩), hr'⟩
  have hJ : ∀ k, k ≤ n → ∀ c : Fin n, (c : ℕ) < k → P k c := by
    intro k
    induction k with
    | zero => intro _ c hc; exact absurd hc (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk c hc
      refine hstep k hk c fun hne => ih (Nat.le_of_succ_le hk) c ?_
      have : (c : ℕ) ≠ k := fun h => hne (Fin.ext h)
      omega
  have hn0 : A n = A 0 := D.after_take_eventsAt_self hβ.injective
  have hn0' : A' n = A' 0 := D'.after_take_eventsAt_self hβ'.injective
  have hP0 : ∀ c, P 0 c := by
    intro c hm
    have h := hJ n le_rfl c c.isLt (by rw [hn0]; exact hm)
    rwa [hn0, hn0'] at h
  have hP : ∀ k, k ≤ n → ∀ c, P k c := by
    intro k
    induction k with
    | zero => intro _; exact hP0
    | succ k ih => intro hk c; exact hstep k hk c fun _ => ih (Nat.le_of_succ_le hk) c
  -- the permutation `next`
  have hnext : ∀ c, D'.next c = D.next c := by
    intro c
    have hXd : D.X (D.next c) = D.O c := by rw [next_apply, Equiv.apply_symm_apply]
    have hm : β (D.O c) ∈ A (D.next c) := by
      rw [← hXd]; exact hx (D.next c) (D.next c).isLt
    obtain ⟨hy', hr⟩ := hP (D.next c) (D.next c).isLt.le c hm
    have h1 : rank (A (D.next c)) (β (D.X (D.next c))) =
        rank (A' (D.next c)) (β' (D'.X (D.next c))) :=
      congrArg (fun s : ℕ × ℕ × Bool => s.1) (hsym (D.next c) (D.next c).isLt)
    have h2 : β' (D'.O c) = β' (D'.X (D.next c)) :=
      eq_of_rank_eq hy' (hx' (D.next c) (D.next c).isLt) (by rw [← hr, ← h1, hXd])
    rw [next_apply, hβ'.injective h2, Equiv.symm_apply_apply]
  refine ⟨Equiv.ext fun c => (hnext c).symm, ?_⟩
  intro c c' harc
  by_cases hcc : c = c'
  · subst hcc; simp
  -- two rows that carry a strand at the same place
  have hco : ∀ k, k ≤ n → D.RowAlive (D.O c) k → D.RowAlive (D.O c') k →
      (D.O c < D.O c' ↔ D'.O c < D'.O c') := by
    intro k hk h1 h2
    have hm1 := (hmem k hk _).2 h1
    have hm2 := (hmem k hk _).2 h2
    obtain ⟨hy1, hr1⟩ := hP k hk c hm1
    obtain ⟨hy2, hr2⟩ := hP k hk c' hm2
    rw [← hβ.lt_iff_lt, ← hβ'.lt_iff_lt, ← rank_lt_rank_iff hm1, ← rank_lt_rank_iff hy1, hr1,
      hr2]
  -- two rows joined by a column
  have hflag : ∀ a b : Fin n, D.next a = b → (D.O a < D.O b ↔ D'.O a < D'.O b) := by
    intro a b hab
    have hXb : D.X b = D.O a := by rw [← hab, next_apply, Equiv.apply_symm_apply]
    have hXb' : D'.X b = D'.O a := by rw [← hab, ← hnext a, next_apply, Equiv.apply_symm_apply]
    have h3 : decide (β (D.X b) < β (D.O b)) = decide (β' (D'.X b) < β' (D'.O b)) :=
      congrArg (fun s : ℕ × ℕ × Bool => s.2.2) (hsym b b.isLt)
    rw [hXb, hXb'] at h3
    rw [← hβ.lt_iff_lt, ← hβ'.lt_iff_lt]
    exact decide_eq_decide.1 h3
  by_cases h1 : D.next c = c'
  · exact hflag c c' h1
  by_cases h2 : D.next c' = c
  · have h := hflag c' c h2
    have hne : D.O c ≠ D.O c' := fun h => hcc (D.O.injective h)
    have hne' : D'.O c ≠ D'.O c' := fun h => hcc (D'.O.injective h)
    constructor
    · intro hlt
      by_contra hlt'
      exact lt_asymm hlt (h.2 (lt_of_le_of_ne (not_lt.1 hlt') hne'.symm))
    · intro hlt
      by_contra hlt'
      exact lt_asymm hlt (h.1 (lt_of_le_of_ne (not_lt.1 hlt') hne.symm))
  have hd := D.next_ne c
  have hd' := D.next_ne c'
  have hdd : D.next c ≠ D.next c' := fun h => hcc (D.next.injective h)
  have hc'n := c'.isLt
  have hdn := (D.next c').isLt
  by_cases h3 : InOpenArc c (D.next c) c'
  · refine hco (c' + 1) hc'n ((D.rowAlive_O_iff c _).2 ?_) ((D.rowAlive_O_iff c' _).2 ?_)
    · simp only [InOpenArc, Fin.lt_def] at h3
      omega
    · simp only [ne_eq, Fin.ext_iff] at hd'
      omega
  · refine hco (D.next c') hdn.le ((D.rowAlive_O_iff c _).2 ?_) ((D.rowAlive_O_iff c' _).2 ?_)
    · simp only [OnOneArc, InOpenArc, Fin.lt_def] at harc h3
      simp only [ne_eq, Fin.ext_iff] at hd hd' hdd hcc h1 h2
      omega
    · simp only [ne_eq, Fin.ext_iff] at hd'
      omega

/-- Two diagrams with the same list of jumps, for some increasing heights of their rows, are
joined by a sequence of commutations of rows, which keep any labels of the columns. -/
theorem lMoveEquiv_of_jw_eq {H H' : Type*} [LinearOrder H] [LinearOrder H'] {l : ℕ}
    {D D' : Diagram n} {β : Fin n → H} {β' : Fin n → H'} (hβ : StrictMono β)
    (hβ' : StrictMono β') (lab : Fin n → Fin l)
    (hjw : jw (init (D.eventsAt β)) (D.eventsAt β) =
      jw (init (D'.eventsAt β')) (D'.eventsAt β')) :
    D.LMoveEquiv lab D' lab := by
  obtain ⟨h1, h2⟩ := next_eq_and_order_of_jw_eq hβ hβ' hjw
  exact lMoveEquiv_of_next_eq lab h1 h2

end Diagram

namespace Events

/-- Two lists of real events with the same list of jumps and the same colours of the heights
left by their events, one event after the other, are joined by labelled grid moves: their
diagrams differ by commutations of rows. -/
theorem moveEquiv_of_jw_eq {l : ℕ} {χ : ℝ → Fin l} {E E' : List (ℝ × ℝ)}
    (hjw : jw (init E) E = jw (init E') E')
    (hcol : E.map (fun e => χ e.1) = E'.map fun e => χ e.1) : MoveEquiv χ E E' := by
  intro m m' D D' hD hD'
  have hm : m = m' := by rw [← hD.length_eq, ← hD'.length_eq]; simpa using congrArg List.length hcol
  subst hm
  have hlab : (fun j : Fin m => χ (E.getD j 0).1) = fun j : Fin m => χ (E'.getD j 0).1 := by
    funext j
    have h1 : (j : ℕ) < E.length := by rw [hD.length_eq]; exact j.isLt
    have h2 : (j : ℕ) < E'.length := by rw [hD'.length_eq]; exact j.isLt
    have h3 : (E.map fun e => χ e.1)[(j : ℕ)]'(by simpa using h1) =
        (E'.map fun e => χ e.1)[(j : ℕ)]'(by simpa using h2) := by
      simp only [hcol]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using h3
  rw [hlab]
  obtain ⟨β, hβ, rfl⟩ := hD
  obtain ⟨β', hβ', rfl⟩ := hD'
  exact Diagram.lMoveEquiv_of_jw_eq (D := D) (D' := D') hβ hβ' _ hjw

end Events

end Grid
