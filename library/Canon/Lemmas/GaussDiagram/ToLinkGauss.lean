import Canon.Topology.Knot.Virtual.Link
import Canon.Lemmas.GaussDiagram.MoveInvariants
import Canon.Lemmas.Perm.CycleImage

/-!
# Gauss diagrams on numbered circles as Gauss diagrams on unnumbered circles

The library has two types of Gauss diagrams of links.  A `GaussDiagramB n` has `n` numbered
circles, each stored as the cyclic word of the arrow ends on it.  A `LinkGaussDiagram` has
unnumbered circles and is stored by the permutation that steps along the circles, together with
the number of circles without ends.  This file passes from the first to the second and proves
that the passage respects the Reidemeister moves.  It holds no notion.

## Main definitions and results

* `GaussDiagramB.toLinkGauss`: the same arrows, signs and steps, and the count of the empty
  cyclic words.
* `GaussDiagramB.numCircles_toLinkGauss`: it has `n` circles.
* `GaussDiagramB.toLinkGauss_isDeletion_of_iso`: a renumbering of the circles and arrows gives a
  renumbering of the arrows.
* `GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram`: the diagram induced on a subset of the
  arrows is the diagram with the other arrows deleted.
* `GaussDiagramB.toLinkGauss_move_of_isOmega1Move`,
  `GaussDiagramB.toLinkGauss_move_of_isOmega2Move`,
  `GaussDiagramB.toLinkGauss_eqvGen_of_isOmega3Move`: each move is a move.
* `GaussDiagramB.quot_toLinkGauss_eq_of_virtualEquiv`: diagrams that are joined by renumberings
  and moves of numbered circles have the same class of `VirtualLink`.
-/

namespace LinkGaussDiagram

/-- A bijection between the arrows of two Gauss diagrams that keeps the signs and carries the
steps along the circles of one to those of the other makes the first the second with its arrows
renumbered, if both have the same number of circles. -/
theorem isDeletion_empty_of_equiv {A B : LinkGaussDiagram} (e : Fin B.m ≃ Fin A.m)
    (hs : ∀ a, B.sign a = A.sign (e a))
    (hn : ∀ p, A.next (Prod.map e id p) = Prod.map e id (B.next p))
    (hc : B.numCircles = A.numCircles) : A.IsDeletion ∅ B := by
  refine ⟨e.toEmbedding, by simp, hs, fun p q => ⟨?_, ?_⟩, hc⟩
  · rintro rfl
    exact ⟨1, Nat.one_pos, by simpa using hn p, fun j h0 h1 => by omega⟩
  · rintro ⟨k, hk, hkq, hj⟩
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · exact absurd (hj 1 Nat.one_pos h1) (Finset.notMem_empty _)
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hkq
      exact Function.Injective.prodMap e.injective Function.injective_id
        ((hn p).symm.trans hkq)

end LinkGaussDiagram

namespace GaussDiagramB

variable {n : ℕ}

/-- The Gauss diagram with unnumbered circles that a Gauss diagram on `n` numbered circles
gives: the same arrows, signs and steps along the circles, and as many circles without ends as
there are empty cyclic words. -/
abbrev toLinkGauss (D : GaussDiagramB n) : LinkGaussDiagram :=
  ⟨D.arrows, D.next, D.sign, (Finset.univ.filter fun i => (D.circle i).length = 0).card⟩

/-- The successor of an entry in a cyclic word without repetitions that is given by a list. -/
theorem cycle_next_getElem {α : Type*} [DecidableEq α] (s : Cycle α) (hs : s.Nodup)
    (l : List α) (h : s = (l : Cycle α)) (j : ℕ) (hj : j < l.length) (hx : l[j] ∈ s) :
    s.next hs l[j] hx = l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  subst h
  exact List.next_getElem l (Cycle.nodup_coe_iff.1 hs) j hj

/-- Along a circle whose word is read as the list `l`, `next` steps from each entry to the
following one, and from the last entry to the first. -/
theorem next_getElem_of_circle_eq (D : GaussDiagramB n) {i : Fin n}
    {l : List (Fin D.arrows × Bool)} (h : D.circle i = (l : Cycle (Fin D.arrows × Bool)))
    (j : ℕ) (hj : j < l.length) :
    D.next l[j] = l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have hx : l[j] ∈ D.circle i := by
    rw [h]
    exact Cycle.mem_coe_iff.2 (List.getElem_mem hj)
  rw [D.next_eq_cycle_next hx]
  exact cycle_next_getElem _ _ l h j hj hx

/-- Along a circle whose word is read as the list `l`, `k` steps of `next` lead from the entry
at the place `j` to the entry at the place `j + k`, counted cyclically. -/
theorem next_pow_getElem_of_circle_eq (D : GaussDiagramB n) {i : Fin n}
    {l : List (Fin D.arrows × Bool)} (h : D.circle i = (l : Cycle (Fin D.arrows × Bool)))
    (k j : ℕ) (hj : j < l.length) :
    (D.next ^ k) l[j] = l[(j + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih,
      D.next_getElem_of_circle_eq h _ (Nat.mod_lt _ (by omega))]
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- The ends on the cycle of `next` through an end `x` are the ends on the circle of `x`. -/
theorem sameCycle_next_iff (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) (y : Fin D.arrows × Bool) :
    D.next.SameCycle x y ↔ y ∈ D.circle i := by
  constructor
  · intro hxy
    obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
    clear hxy
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact D.next_mem_circle ih
  · intro hy
    have h : D.circle i = ((Quotient.out (D.circle i) : List _) : Cycle (Fin D.arrows × Bool)) :=
      (Quotient.out_eq (D.circle i)).symm
    rw [h] at hx hy
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (Cycle.mem_coe_iff.1 hx)
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (Cycle.mem_coe_iff.1 hy)
    refine ⟨((b + ((Quotient.out (D.circle i) : List _).length - a) : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, D.next_pow_getElem_of_circle_eq h _ a ha]
    have : (a + (b + ((Quotient.out (D.circle i) : List _).length - a))) %
        (Quotient.out (D.circle i) : List _).length = b := by
      rw [show a + (b + ((Quotient.out (D.circle i) : List _).length - a)) =
        b + (Quotient.out (D.circle i) : List _).length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb]
    simp only [this]

/-- A cyclic word with an entry has positive length. -/
theorem cycle_length_ne_zero_of_mem {α : Type*} {s : Cycle α} {x : α} (h : x ∈ s) :
    s.length ≠ 0 := by
  induction s using Quotient.inductionOn' with
  | h l => exact (List.length_pos_of_mem (Cycle.mem_coe_iff.1 h)).ne'

/-- A cyclic word of positive length has an entry. -/
theorem exists_mem_of_cycle_length_ne_zero {α : Type*} {s : Cycle α} (h : s.length ≠ 0) :
    ∃ x, x ∈ s := by
  induction s using Quotient.inductionOn' with
  | h l =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
    exact ⟨x, Cycle.mem_coe_iff.2 hx⟩

/-- The cycles of `next` are as many as the circles that carry an end. -/
theorem card_cycles_next (D : GaussDiagramB n) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.next)) =
      (Finset.univ.filter fun i => (D.circle i).length ≠ 0).card := by
  choose idx hidx using D.exists_mem_circle_of_end
  let f : Quotient (Equiv.Perm.SameCycle.setoid D.next) →
      {i : Fin n // (D.circle i).length ≠ 0} :=
    Quotient.lift (fun x => ⟨idx x, cycle_length_ne_zero_of_mem (hidx x)⟩) (by
      intro x y hxy
      exact Subtype.ext
        (D.circle_eq_of_mem ((D.sameCycle_next_iff (hidx x) y).1 hxy) (hidx y)))
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun x y h => Quotient.sound ?_
      have h' : idx x = idx y := congrArg Subtype.val h
      exact (D.sameCycle_next_iff (hidx x) y).2 (h' ▸ hidx y)
    · rintro ⟨i, hi⟩
      obtain ⟨x, hx⟩ := exists_mem_of_cycle_length_ne_zero hi
      exact ⟨Quotient.mk _ x, Subtype.ext (D.circle_eq_of_mem (hidx x) hx)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The Gauss diagram with unnumbered circles that a Gauss diagram on `n` circles gives has
`n` circles. -/
theorem numCircles_toLinkGauss (D : GaussDiagramB n) : D.toLinkGauss.numCircles = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => (D.circle i).length = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' : D.toLinkGauss.numCircles = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.next)) +
      (Finset.univ.filter fun i => (D.circle i).length = 0).card := rfl
  have h'' : (Finset.univ.filter fun i => ¬ (D.circle i).length = 0).card =
      (Finset.univ.filter fun i => (D.circle i).length ≠ 0).card := rfl
  rw [h', D.card_cycles_next]
  omega

/-- The word of a circle can be read from any of its ends. -/
theorem exists_circle_eq_cons_of_mem (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) :
    ∃ l, D.circle i = ((x :: l : List _) : Cycle (Fin D.arrows × Bool)) := by
  have hc : D.circle i = ((Quotient.out (D.circle i) : List _) : Cycle (Fin D.arrows × Bool)) :=
    (Quotient.out_eq (D.circle i)).symm
  have hx' : x ∈ (Quotient.out (D.circle i) : List _) := by
    have := hx
    rw [hc] at this
    exact this
  obtain ⟨s, t, hst⟩ := List.append_of_mem hx'
  refine ⟨t ++ s, ?_⟩
  rw [hc, hst]
  exact Cycle.coe_eq_coe.2 (by simpa using List.isRotated_append (l := s) (l' := x :: t))

/-- Along a circle whose word is read from the end `x`, fewer steps of `next` than the circle
has ends lead from `x` to the entry at that place, and as many steps as the circle has ends lead
back to `x`. -/
theorem next_pow_of_circle_eq_cons (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    {t : List (Fin D.arrows × Bool)}
    (h : D.circle i = ((x :: t : List _) : Cycle (Fin D.arrows × Bool))) (k : ℕ)
    (hk : k ≤ t.length) :
    (D.next ^ k) x = (x :: t)[k]'(by simp; omega) ∧ (D.next ^ (t.length + 1)) x = x := by
  have h0 := D.next_pow_getElem_of_circle_eq h k 0 (by simp)
  have h1 := D.next_pow_getElem_of_circle_eq h (t.length + 1) 0 (by simp)
  simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add, Nat.mod_self] at h0 h1
  refine ⟨?_, h1⟩
  rw [h0]
  simp only [Nat.mod_eq_of_lt (show k < t.length + 1 by omega)]

/-- The step of `next` from the end at which the word of a circle is read. -/
theorem next_of_circle_eq_cons (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    {t : List (Fin D.arrows × Bool)}
    (h : D.circle i = ((x :: t : List _) : Cycle (Fin D.arrows × Bool))) :
    D.next x = t.headD x := by
  cases t with
  | nil => simpa using (D.next_pow_of_circle_eq_cons h 0 (by simp)).2
  | cons y r => simpa using (D.next_pow_of_circle_eq_cons h 1 (by simp)).1

/-- A map of arrow ends that carries the word of every circle of `D` to the word of a circle of
`D'` carries each step of `next` in `D` to a step of `next` in `D'`. -/
theorem next_apply_of_circle_map {n' : ℕ} {D : GaussDiagramB n} {D' : GaussDiagramB n'}
    (φ : Fin D.arrows × Bool → Fin D'.arrows × Bool)
    (h : ∀ i, ∃ j, D'.circle j = (D.circle i).map φ) (x : Fin D.arrows × Bool) :
    D'.next (φ x) = φ (D.next x) := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle_of_end x
  obtain ⟨t, ht⟩ := D.exists_circle_eq_cons_of_mem hi
  obtain ⟨j, hj⟩ := h i
  rw [ht, Cycle.map_coe, List.map_cons] at hj
  rw [D.next_of_circle_eq_cons ht, D'.next_of_circle_eq_cons hj]
  cases t <;> rfl

/-- In a list `x₀ :: t`, the first entry of `t` that is kept by a filter, or `x₀` if there is
none, stands at a place `k` (the place after the last one counting as the place of `x₀`) such
that no entry strictly between the places `0` and `k` is kept. -/
theorem exists_first_kept {α : Type*} (keep : α → Bool) (x₀ : α) (t : List α) :
    ∃ k, 0 < k ∧ k ≤ t.length + 1 ∧
      (∀ hk : k ≤ t.length, (x₀ :: t)[k]'(by simp; omega) = (t.filter keep).headD x₀) ∧
      (k = t.length + 1 → (t.filter keep).headD x₀ = x₀) ∧
      ∀ j (hj : j ≤ t.length), 0 < j → j < k →
        keep ((x₀ :: t)[j]'(by simp; omega)) = false := by
  cases hf : t.filter keep with
  | nil =>
    refine ⟨t.length + 1, by omega, le_rfl, fun hk => by omega, fun _ => rfl, ?_⟩
    intro j hj hj0 _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    rw [List.getElem_cons_succ]
    have := List.filter_eq_nil_iff.1 hf _ (List.getElem_mem (show j < t.length by omega))
    simpa using this
  | cons y r =>
    obtain ⟨t₁, t₂, rfl, h₁, hy, -⟩ := List.filter_eq_cons_iff.1 hf
    refine ⟨t₁.length + 1, by omega, by simp, fun hk => ?_, fun hk => ?_, ?_⟩
    · simp
    · simp at hk
    · intro j hj hj0 hjk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
      have := h₁ _ (List.getElem_mem (show j < t₁.length by omega))
      simpa using this

/-- Two lists with the same first entry that give the same cyclic word without repetitions have
the same second entry, the first one counting as the second if there is no other. -/
theorem headD_eq_of_coe_eq {α : Type*} [DecidableEq α] {x : α} {r₁ r₂ : List α}
    (hn : (x :: r₁).Nodup)
    (h : ((x :: r₁ : List α) : Cycle α) = ((x :: r₂ : List α) : Cycle α)) :
    r₁.headD x = r₂.headD x := by
  have hs : ((x :: r₁ : List α) : Cycle α).Nodup := Cycle.nodup_coe_iff.2 hn
  have hx : x ∈ ((x :: r₁ : List α) : Cycle α) := Cycle.mem_coe_iff.2 List.mem_cons_self
  have key : ∀ r : List α,
      ((x :: r₁ : List α) : Cycle α) = ((x :: r : List α) : Cycle α) →
        ((x :: r₁ : List α) : Cycle α).next hs x hx = r.headD x := by
    intro r hr
    refine (cycle_next_getElem _ hs (x :: r) hr 0 (by simp) hx).trans ?_
    cases r with
    | nil => simp
    | cons y r' => simp
  rw [← key r₁ rfl, ← key r₂ h]

/-- In a subdiagram, the step of `next` from an end is reached in the larger diagram by a
positive number of steps of `next` that pass only through ends of arrows outside the
subdiagram. -/
theorem exists_pow_next_of_isSubdiagram {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι) (p : Fin D.arrows × Bool) :
    ∃ k > 0, (D'.next ^ k) (Prod.map ι id p) = Prod.map ι id (D.next p) ∧
      ∀ j < k, 0 < j → ¬ ∃ y, ι y = ((D'.next ^ j) (Prod.map ι id p)).1 := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle_of_end p
  obtain ⟨u, hu⟩ := D.exists_circle_eq_cons_of_mem hi
  have hi' : Prod.map ι id p ∈ D'.circle i := (mem_circle_iff_of_isSubdiagram h p i).2 hi
  obtain ⟨t, ht⟩ := D'.exists_circle_eq_cons_of_mem hi'
  have hkeep : (fun e : Fin D'.arrows × Bool => decide (∃ b, ι b = e.1)) (Prod.map ι id p) =
      true := by
    simp
  have hcyc := h.2.1 i
  rw [hu, ht, Cycle.map_coe, List.map_cons] at hcyc
  have hfil : filterCycle (fun e : Fin D'.arrows × Bool => decide (∃ b, ι b = e.1))
      ((Prod.map ι id p :: t : List _) : Cycle (Fin D'.arrows × Bool)) =
      ((Prod.map ι id p :: t.filter (fun e => decide (∃ b, ι b = e.1)) : List _) :
        Cycle (Fin D'.arrows × Bool)) := by
    show (((Prod.map ι id p :: t).filter _ : List _) : Cycle (Fin D'.arrows × Bool)) = _
    rw [List.filter_cons_of_pos (p := fun e : Fin D'.arrows × Bool => decide (∃ b, ι b = e.1))
      (a := Prod.map ι id p) (l := t) hkeep]
  rw [hfil] at hcyc
  have hn : (Prod.map ι id p :: u.map (Prod.map ι id)).Nodup := by
    have := D.nodup i
    rw [hu, Cycle.nodup_coe_iff] at this
    have hinj : Function.Injective
        (Prod.map ι id : Fin D.arrows × Bool → Fin D'.arrows × Bool) :=
      Function.Injective.prodMap h.1 Function.injective_id
    simpa using this.map hinj
  have hnext : Prod.map ι id (D.next p) =
      (t.filter fun e => decide (∃ b, ι b = e.1)).headD (Prod.map ι id p) := by
    rw [← headD_eq_of_coe_eq hn hcyc, D.next_of_circle_eq_cons hu]
    cases u <;> rfl
  obtain ⟨k, hk0, hkle, hkv, hkfull, hskip⟩ :=
    exists_first_kept (fun e : Fin D'.arrows × Bool => decide (∃ b, ι b = e.1))
      (Prod.map ι id p) t
  refine ⟨k, hk0, ?_, ?_⟩
  · rcases Nat.lt_or_ge t.length k with hlt | hle
    · have hk : k = t.length + 1 := by omega
      subst hk
      rw [(D'.next_pow_of_circle_eq_cons ht 0 (Nat.zero_le _)).2, hnext, hkfull rfl]
    · rw [(D'.next_pow_of_circle_eq_cons ht k hle).1, hkv hle, hnext]
  · intro j hjk hj0
    have hj : j ≤ t.length := by omega
    rw [(D'.next_pow_of_circle_eq_cons ht j hj).1]
    have := hskip j hj hj0 hjk
    simpa using this

/-- A renumbering of the circles and of the arrows of a Gauss diagram on `n` circles gives a
renumbering of the arrows of the Gauss diagram with unnumbered circles. -/
theorem toLinkGauss_isDeletion_of_iso {D D' : GaussDiagramB n} (h : D.Iso D') :
    D'.toLinkGauss.IsDeletion ∅ D.toLinkGauss := by
  obtain ⟨ρ, σ, hc, hs⟩ := h
  refine LinkGaussDiagram.isDeletion_empty_of_equiv (A := D'.toLinkGauss) (B := D.toLinkGauss)
    σ hs ?_ (by rw [numCircles_toLinkGauss, numCircles_toLinkGauss])
  exact next_apply_of_circle_map (Prod.map σ id) fun i => ⟨ρ i, (hc i).symm⟩

/-- The diagram induced on a subset of the arrows, for Gauss diagrams on `n` circles, is the
diagram with the other arrows deleted, for Gauss diagrams with unnumbered circles. -/
theorem toLinkGauss_isDeletion_of_isSubdiagram {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι) {S : Finset (Fin D'.arrows)}
    (hS : ∀ x, x ∈ S ↔ ¬ ∃ y, ι y = x) : D'.toLinkGauss.IsDeletion S D.toLinkGauss := by
  choose k hk0 hk hskip using exists_pow_next_of_isSubdiagram h
  refine ⟨⟨ι, h.1⟩, ?_, h.2.2, ?_, by rw [numCircles_toLinkGauss, numCircles_toLinkGauss]⟩
  · ext x
    change (∃ y, ι y = x) ↔ x ∈ (Sᶜ : Finset (Fin D'.arrows))
    rw [Finset.mem_compl, hS, not_not]
  · exact Equiv.Perm.apply_eq_iff_exists_pow_of_steps D'.next D.next (Prod.map ι id)
      (Function.Injective.prodMap h.1 Function.injective_id) (fun p => p.1 ∈ S)
      (fun b hb => (hS _).1 hb ⟨b.1, rfl⟩) k hk0 hk
      (fun p j hj hj0 => (hS _).2 (hskip p j hj hj0))

/-- A first move on Gauss diagrams on `n` circles is a first move on the Gauss diagrams with
unnumbered circles, read from the diagram with more arrows to the one with fewer. -/
theorem toLinkGauss_move_of_isOmega1Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') : D'.toLinkGauss.Move D.toLinkGauss := by
  obtain ⟨a, ι, hι, hadj, hsub⟩ := h
  refine Or.inr (Or.inl ⟨a, hadj, toLinkGauss_isDeletion_of_isSubdiagram hsub fun x => ?_⟩)
  rw [Finset.mem_singleton, hι x, not_not]

/-- A second move on Gauss diagrams on `n` circles is a second move on the Gauss diagrams with
unnumbered circles, read from the diagram with more arrows to the one with fewer. -/
theorem toLinkGauss_move_of_isOmega2Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') : D'.toLinkGauss.Move D.toLinkGauss := by
  obtain ⟨a, b, ι, hab, hι, hsign, hat, hah, hsub⟩ := h
  have hneg : ∀ u v : ℤˣ, u * v = -1 → v = -u := by decide
  refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, hneg _ _ hsign, hat, hah,
    toLinkGauss_isDeletion_of_isSubdiagram hsub fun x => ?_⟩))
  rw [Finset.mem_insert, Finset.mem_singleton, hι x]
  tauto

/-- The three arrows of a third move on a Gauss diagram on `n` circles form a triangle of the
Gauss diagram with unnumbered circles.  If `a` runs from the top to the middle strand, `b` from
the top to the bottom strand and `c` from the middle to the bottom strand, the triangle is `c`,
`b`, `a`, and the orders on the three arcs are those of the move, the one on the middle strand
with the opposite sign. -/
theorem toLinkGauss_isTriangle {D : GaussDiagramB n} {a b c : Fin D.arrows} {o : ℤˣ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : D.Follows (o * D.sign a * D.sign c) (tail a) (tail b))
    (h₂ : D.Follows (o * D.sign a * D.sign b) (head a) (tail c))
    (h₃ : D.Follows o (head b) (head c)) :
    D.toLinkGauss.IsTriangle ![c, b, a]
      ![o * D.sign a * D.sign c, -(o * D.sign a * D.sign b), o] := by
  have hone : ∀ {u : ℤˣ} {x y : Fin D.arrows × Bool}, D.Follows u x y → u = 1 →
      D.next x = y := by
    rintro u x y (⟨-, h⟩ | ⟨hu, -⟩) hu1
    · exact h
    · exact absurd (hu.symm.trans hu1) (by decide)
  have hneg : ∀ {u : ℤˣ} {x y : Fin D.arrows × Bool}, D.Follows u x y → u = -1 →
      D.next y = x := by
    rintro u x y (⟨hu, -⟩ | ⟨-, h⟩) hu1
    · exact absurd (hu.symm.trans hu1) (by decide)
    · exact h
  have hflip : ∀ {u : ℤˣ}, -u = 1 → u = -1 := by decide
  have hflip' : ∀ {u : ℤˣ}, -u = -1 → u = 1 := by decide
  have hrule : ∀ sa sb sc o : ℤˣ,
      sa * 1 * (o * sa * sc) * -(-(o * sa * sb)) = sc * 1 * (-(o * sa * sb)) * -o ∧
        sc * 1 * (-(o * sa * sb)) * -o = sb * (-1) * o * -(o * sa * sc) := by decide
  refine ⟨?_, ?_, (hrule _ _ _ _).1, (hrule _ _ _ _).2⟩
  · intro i
    fin_cases i
    · exact ⟨fun hf => hone h₁ hf, fun hf => hneg h₁ hf⟩
    · exact ⟨fun hf => hneg h₂ (hflip hf), fun hf => hone h₂ (hflip' hf)⟩
    · exact ⟨fun hf => hone h₃ hf, fun hf => hneg h₃ hf⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij hbc.symm
      | exact absurd hij hac.symm
      | exact absurd hij hbc
      | exact absurd hij hab.symm
      | exact absurd hij hac
      | exact absurd hij hab

/-- A third move on Gauss diagrams on `n` circles is a third move on the Gauss diagrams with
unnumbered circles, followed by a renumbering of the arrows. -/
theorem toLinkGauss_eqvGen_of_isOmega3Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    Relation.EqvGen LinkGaussDiagram.Move D.toLinkGauss D'.toLinkGauss := by
  obtain ⟨a, b, c, o, σ, hab, hac, hbc, h₁, h₂, h₃, hcirc, hsign⟩ := h
  have hT := toLinkGauss_isTriangle hab hac hbc h₁ h₂ h₃
  let τ : Equiv.Perm (Fin D.arrows × Bool) :=
    Equiv.swap (a, false) (b, false) * Equiv.swap (c, false) (a, true) *
      Equiv.swap (b, true) (c, true)
  have hτ : τ = triangleSwap a b c := by
    show _ = Equiv.swap (tail a) (tail b) * Equiv.swap (head a) (tail c) *
      Equiv.swap (head b) (head c)
    rw [Equiv.swap_comm (head a) (tail c)]
    rfl
  let B : LinkGaussDiagram := ⟨D.arrows, τ * D.next * τ⁻¹, D.sign, D.toLinkGauss.free⟩
  have hmove : D.toLinkGauss.Move B := Or.inr (Or.inr (Or.inr ⟨_, _, hT, rfl⟩))
  have hren : D'.toLinkGauss.IsDeletion ∅ B := by
    refine LinkGaussDiagram.isDeletion_empty_of_equiv (A := D'.toLinkGauss) (B := B) σ
      (fun y => (hsign y).symm) (fun p => ?_) ?_
    · have := next_apply_of_circle_map (D := D) (D' := D') (Prod.map σ id ∘ triangleSwap a b c)
        (fun i => ⟨i, hcirc i⟩) (τ⁻¹ p)
      rw [← hτ] at this
      show D'.next (Prod.map σ id p) = Prod.map σ id ((τ * D.next * τ⁻¹) p)
      simpa using this
    · rw [numCircles_toLinkGauss]
      refine Eq.trans ?_ (numCircles_toLinkGauss D)
      show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (τ * D.next * τ⁻¹))) + _ =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.next)) + _
      rw [Equiv.Perm.card_cycles_eq_of_equiv τ (f := D.next) (g := τ * D.next * τ⁻¹)
        (fun y => by simp)]
  exact (Relation.EqvGen.rel _ _ hmove).trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hren)))

/-- One step between Gauss diagrams on `n` circles is a chain of steps between the Gauss
diagrams with unnumbered circles. -/
theorem toLinkGauss_eqvGen_of_step {D D' : GaussDiagramB n} (h : VirtualEquiv.Step D D') :
    Relation.EqvGen LinkGaussDiagram.Move D.toLinkGauss D'.toLinkGauss := by
  rcases h with h | h | h | h
  · exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inl (toLinkGauss_isDeletion_of_iso h)))
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (toLinkGauss_move_of_isOmega1Move h))
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (toLinkGauss_move_of_isOmega2Move h))
  · exact toLinkGauss_eqvGen_of_isOmega3Move h

/-- Gauss diagrams on `n` circles that give the same virtual link, in the sense of chains of
renumberings and moves on diagrams with numbered circles, give Gauss diagrams with unnumbered
circles that are joined by a chain of steps. -/
theorem toLinkGauss_eqvGen_of_virtualEquiv {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') :
    Relation.EqvGen LinkGaussDiagram.Move D.toLinkGauss D'.toLinkGauss := by
  induction h with
  | rel A B hAB => exact toLinkGauss_eqvGen_of_step hAB
  | refl A => exact Relation.EqvGen.refl _
  | symm A B _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans A B C _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Gauss diagrams on `n` circles that give the same virtual link, for diagrams with numbered
circles, have the same class among the Gauss diagrams with unnumbered circles. -/
theorem quot_toLinkGauss_eq_of_virtualEquiv {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') :
    (Quot.mk LinkGaussDiagram.Move D.toLinkGauss : VirtualLink) = Quot.mk _ D'.toLinkGauss :=
  Quot.eqvGen_sound (toLinkGauss_eqvGen_of_virtualEquiv h)

end GaussDiagramB
