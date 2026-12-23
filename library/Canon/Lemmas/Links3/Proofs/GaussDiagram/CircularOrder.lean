import Canon.Lemmas.GaussDiagram.CyclicOrder
import Canon.Bridge.Proofs.Virtual.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap

/-!
# Points of a circle and their cyclic word

The points of the circle `ℝ/ℤ` that are given by finitely many parameters are met in a cyclic order.
The cyclic word of this order determines the whole parts of the differences of the parameters up to
the choice of the parameters, and is determined by these whole parts. This compares two ways to say
that the crossings of two link projections follow each other in the same way.

## Main results

* `Published3.Links.IsRound`: a cyclic word lists points of a circle in their order.
* `Published3.Links.IsRound.eq`: the word is determined by its members.
* `Published3.Links.IsRound.congr_floor`, `Published3.Links.IsRound.exists_floor_eq`: the word and
  the whole parts of the differences.
* `Published3.Links.next_eq_iff_circleGap_lt`: the next arrow end of a Gauss diagram.
-/

namespace Published3.Links

open GaussDiagramB

variable {X Y : Type*} {θ θ' : X → ℝ} {c c' : Cycle X}

/-- The parameters `θ x + k x` increase along the list and stay within one turn of the circle. -/
def IsLift (θ : X → ℝ) (k : X → ℤ) (l : List X) : Prop :=
  l.Pairwise fun x y => θ x + k x < θ y + k y ∧ θ y + k y < θ x + k x + 1

/-- The cyclic word `c` lists its members in the order in which their points `θ x` of the circle
`ℝ/ℤ` are met. -/
def IsRound (θ : X → ℝ) (c : Cycle X) : Prop :=
  ∃ (l : List X) (k : X → ℤ), c = l ∧ IsLift θ k l

/-- A list of the points of a circle once around can begin at every point. -/
theorem IsLift.exists_of_isRotated {k : X → ℤ} {l l' : List X} (h : IsLift θ k l) (hl : l ~r l') :
    ∃ k', IsLift θ k' l' := by
  classical
  obtain ⟨m, hm, rfl⟩ := List.isRotated_iff_mod.1 hl
  rw [List.rotate_eq_drop_append_take hm]
  rw [← List.take_append_drop m l, IsLift, List.pairwise_append] at h
  obtain ⟨hA, hB, hAB⟩ := h
  have hd : ∀ y ∈ l.drop m, y ∉ l.take m := fun y hy hy' => lt_irrefl _ (hAB y hy' y hy).1
  refine ⟨fun y => if y ∈ l.take m then k y + 1 else k y, List.pairwise_append.2 ⟨?_, ?_, ?_⟩⟩
  · exact hB.imp_of_mem fun hx hy h => by simpa [hd _ hx, hd _ hy] using h
  · refine hA.imp_of_mem fun hx hy h => ?_
    simp only [hx, hy, if_true, Int.cast_add, Int.cast_one]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro x hx y hy
    have := hAB y hy x hx
    simp only [hy, hd x hx, if_true, if_false, Int.cast_add, Int.cast_one]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- Every list of a cyclic word in the order of a circle has increasing parameters. -/
theorem IsRound.exists_isLift (h : IsRound θ c) {l : List X} (hl : c = l) :
    ∃ k, IsLift θ k l := by
  obtain ⟨l', k, rfl, hk⟩ := h
  exact hk.exists_of_isRotated (Cycle.coe_eq_coe.1 hl)

/-- Different members of a cyclic word in the order of a circle are different points. -/
theorem IsLift.nodup {k : X → ℤ} {l : List X} (h : IsLift θ k l) : l.Nodup :=
  h.imp fun h h' => by subst h'; exact lt_irrefl _ h.1

/-- The members of a cyclic word in the order of a circle are met once. -/
theorem IsRound.nodup (h : IsRound θ c) : c.Nodup := by
  obtain ⟨l, k, rfl, hk⟩ := h
  exact hk.nodup

/-- A cyclic word with a member `x` is read off a list that begins with `x`. -/
theorem exists_eq_cons_of_mem {x : X} (hx : x ∈ c) : ∃ l : List X, c = (x :: l : List X) := by
  obtain ⟨m, rfl⟩ := exists_list_eq_cycle c
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (Cycle.mem_coe_iff.1 hx)
  exact ⟨t ++ s, Cycle.coe_eq_coe.2 (by simpa using List.isRotated_append (l := s) (l' := x :: t))⟩

/-- Different members of a cyclic word in the order of a circle do not have the same point. -/
theorem IsRound.ne_add_int (h : IsRound θ c) {x y : X} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y)
    (m : ℤ) : θ y ≠ θ x + m := by
  obtain ⟨l, rfl⟩ := exists_eq_cons_of_mem hx
  obtain ⟨k, hk⟩ := h.exists_isLift rfl
  have hy' : y ∈ l := (List.mem_cons.1 (Cycle.mem_coe_iff.1 hy)).resolve_left hne.symm
  obtain ⟨h1, h2⟩ := (List.pairwise_cons.1 hk).1 y hy'
  intro hm
  rw [hm] at h1 h2
  have h3 : (k x : ℝ) < m + k y := by linarith
  have h4 : (m : ℝ) + k y < k x + 1 := by linarith
  norm_cast at h3 h4
  omega

/-- **A cyclic word in the order of a circle is determined by its members.** -/
theorem IsRound.eq (h : IsRound θ c) (h' : IsRound θ c') (hm : ∀ x, x ∈ c ↔ x ∈ c') : c = c' := by
  obtain ⟨m, rfl⟩ := exists_list_eq_cycle c
  rcases m with _ | ⟨x, l⟩
  · obtain ⟨m', rfl⟩ := exists_list_eq_cycle c'
    have : m' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      simpa using (hm x).2 (Cycle.mem_coe_iff.2 hx)
    rw [this]
  obtain ⟨l', rfl⟩ := exists_eq_cons_of_mem ((hm x).1 (by simp))
  obtain ⟨k, hk⟩ := h.exists_isLift rfl
  obtain ⟨k', hk'⟩ := h'.exists_isLift rfl
  have hmem (y : X) : y ∈ l ↔ y ∈ l' := by
    have := hm y
    have h1 : x ∉ l := (List.nodup_cons.1 hk.nodup).1
    have h2 : x ∉ l' := (List.nodup_cons.1 hk'.nodup).1
    by_cases hy : y = x
    · subst hy
      exact iff_of_false h1 h2
    · simpa [hy] using this
  have hkk : ∀ y ∈ l, (k' y : ℝ) - k' x = k y - k x := fun y hy => by
    have h1 := (List.pairwise_cons.1 hk).1 y hy
    have h2 := (List.pairwise_cons.1 hk').1 y ((hmem y).1 hy)
    have h3 : (k' y : ℝ) - k' x < k y - k x + 1 := by linarith [h1.1, h2.2]
    have h4 : (k y : ℝ) - k x < k' y - k' x + 1 := by linarith [h1.2, h2.1]
    norm_cast at h3 h4 ⊢
    omega
  refine congrArg (fun l : List X => ((x :: l : List X) : Cycle X)) ?_
  refine eq_of_pairwise_lt_of_mem_iff (θ := fun y => θ y + k y)
    ((List.pairwise_cons.1 hk).2.imp And.left) ?_ hmem
  refine (List.pairwise_cons.1 hk').2.imp_of_mem fun {y z} hy hz h => ?_
  have := hkk y ((hmem y).2 hy)
  have := hkk z ((hmem z).2 hz)
  linarith [h.1]

/-- The order of a circle does not depend on the choice of the parameters of the points. -/
theorem IsRound.congr_add_int (h : IsRound θ c) {k : X → ℤ} (hk : ∀ x, θ' x = θ x + k x) :
    IsRound θ' c := by
  obtain ⟨l, m, rfl, hm⟩ := h
  exact ⟨l, fun x => m x - k x, rfl, hm.imp fun {x y} h => by
    rw [hk, hk]
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The members that satisfy `p` are met in the same order. -/
theorem IsRound.filter (h : IsRound θ c) (p : X → Bool) : IsRound θ (filterCycle p c) := by
  obtain ⟨l, k, rfl, hk⟩ := h
  exact ⟨l.filter p, k, rfl, hk.filter _⟩

/-- The order of a circle is kept when the members are renamed. -/
theorem isRound_map_iff {θ : Y → ℝ} {f : X → Y} (hf : Function.Injective f) :
    IsRound θ (c.map f) ↔ IsRound (fun x => θ (f x)) c := by
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := exists_list_eq_cycle c
    obtain ⟨k, hk⟩ := h.exists_isLift (Cycle.map_coe f l)
    exact ⟨l, k ∘ f, rfl, List.pairwise_map.1 hk⟩
  · rintro ⟨l, k, rfl, hk⟩
    refine ⟨l.map f, Function.extend f k 0, Cycle.map_coe f l, List.pairwise_map.2 ?_⟩
    simpa only [hf.extend_apply, IsLift] using hk

/-- **The cyclic word depends only on the whole parts of the differences of the parameters.** -/
theorem IsRound.congr_floor (h : IsRound θ c)
    (hf : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → ⌊θ y - θ x⌋ = ⌊θ' y - θ' x⌋)
    (hne : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → ∀ m : ℤ, θ' y ≠ θ' x + m) : IsRound θ' c := by
  obtain ⟨l, k, rfl, hk⟩ := h
  refine ⟨l, k, rfl, (hk.imp_of_mem fun {x y} hx hy h => ?_)⟩
  have hxy : x ≠ y := fun e => lt_irrefl _ (e ▸ h.1)
  have h1 : ⌊θ y - θ x⌋ = k x - k y :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
  have h2 := Int.floor_eq_iff.1 ((hf x (by simpa using hx) y (by simpa using hy) hxy).symm.trans h1)
  push_cast at h2
  refine ⟨lt_of_le_of_ne (by linarith [h2.1]) fun e => ?_, by linarith [h2.2]⟩
  exact hne x (by simpa using hx) y (by simpa using hy) hxy (k x - k y) (by push_cast; linarith)

/-- **The whole parts of the differences depend only on the cyclic word,** up to the choice of the
parameters of the points. -/
theorem IsRound.exists_floor_eq (h : IsRound θ c) (h' : IsRound θ' c) :
    ∃ k : X → ℤ, ∀ x ∈ c, ∀ y ∈ c, x ≠ y →
      ⌊(θ y + k y) - (θ x + k x)⌋ = ⌊θ' y - θ' x⌋ := by
  obtain ⟨l, k', rfl, hk'⟩ := h'
  obtain ⟨k, hk⟩ := h.exists_isLift rfl
  let R (x y : X) : Prop :=
    ⌊(θ y + (k y - k' y : ℤ)) - (θ x + (k x - k' x : ℤ))⌋ = ⌊θ' y - θ' x⌋
  have hR : l.Pairwise fun x y => R x y ∧ R y x := by
    refine (hk.and hk').imp fun {x y} h => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have key {a b : ℝ} {m : ℤ} (ha : m ≤ a ∧ a < m + 1) (hb : m ≤ b ∧ b < m + 1) : ⌊a⌋ = ⌊b⌋ :=
      (Int.floor_eq_iff.2 ha).trans (Int.floor_eq_iff.2 hb).symm
    constructor
    · refine key (m := k' x - k' y) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> push_cast <;> linarith
    · refine key (m := k' y - k' x - 1) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have : Std.Symm fun x y => R x y ∧ R y x := ⟨fun _ _ h => h.symm⟩
  exact ⟨fun x => k x - k' x, fun x hx y hy hne => (hR.forall (by simpa using hx)
    (by simpa using hy) hne).1⟩

/-- **The next point.** If the ends on a circle of a Gauss diagram are met in the order of their
parameters, the end after `x` is the first one on the way round the circle from `x`. -/
theorem next_eq_iff_circleGap_lt {n : ℕ} {G : GaussDiagramB n} {i : Fin n}
    {θ : Fin G.arrows × Bool → ℝ} (h : IsRound θ (G.circle i)) {x y : Fin G.arrows × Bool}
    (hx : x ∈ G.circle i) (hy : y ∈ G.circle i) : G.next x = y ↔
      ∀ z ∈ G.circle i, z ≠ y → Canon.circleGap (θ x) (θ y) < Canon.circleGap (θ x) (θ z) := by
  have key : ∀ z ∈ G.circle i, z ≠ G.next x →
      Canon.circleGap (θ x) (θ (G.next x)) < Canon.circleGap (θ x) (θ z) := by
    obtain ⟨l, hl, hnd⟩ := G.exists_circle_eq_cons_nodup hx
    obtain ⟨k, hk⟩ := h.exists_isLift hl
    have hgap (z : Fin G.arrows × Bool) (hz : z ∈ l) :
        Canon.circleGap (θ x) (θ z) = θ z + k z - (θ x + k x) := by
      have := (List.pairwise_cons.1 hk).1 z hz
      exact Canon.circleGap_eq (by linarith [this.1]) (by linarith [this.2])
        ⟨k z - k x, by push_cast; ring⟩
    have hn := G.next_iterate_apply hl hnd 1
    rw [Function.iterate_one] at hn
    rcases l with _ | ⟨w, l⟩
    · intro z hz hne
      have hz' : z = x := by simpa [hl] using hz
      exact absurd (hz'.trans (by simpa using hn.symm)) hne
    · have hw : G.next x = w := by simpa using hn
      rw [hw, hgap w List.mem_cons_self]
      intro z hz hne
      rw [hl, Cycle.mem_coe_iff, List.mem_cons, List.mem_cons] at hz
      have hxw := (List.pairwise_cons.1 hk).1 w List.mem_cons_self
      rcases hz with rfl | rfl | hz
      · rw [Canon.circleGap_self]
        linarith [hxw.2]
      · exact absurd rfl hne
      · rw [hgap z (List.mem_cons_of_mem w hz)]
        linarith [((List.pairwise_cons.1 (List.pairwise_cons.1 hk).2).1 z hz).1]
  refine ⟨fun e => e ▸ key, fun hmin => ?_⟩
  by_contra hne
  exact lt_asymm (hmin _ (G.next_mem_circle hx) hne) (key y hy (Ne.symm hne))

end Published3.Links
