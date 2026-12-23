/-
The cyclic orders at a vertex with a shortened link.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Shortening

/-!
# Regions of shortened links

A walk along the corners that enters the replaced path leaves it at the other end, so the regions
of the two links correspond; and the two links differ in as many arcs as nodes.

## Main results

* `FloerLinks.LinkCorners.IsShortening.isCompatibleAt`: the orders stay compatible.
-/

noncomputable section

open GlFoam GlFoam.Triangulation Set

namespace FloerLinks.LinkCorners

variable {α : Type} [DecidableEq α] {T T' : ℕ} {vertex : Fin T → Fin 3 → α}
  {vertex' : Fin T' → Fin 3 → α} {next : Fin T × Fin 3 → Fin T × Fin 3}
  {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {v a b c : α} {ta tb : Fin T'} {Ψ : Fin T' → Fin T}

/-- The turn at a node with two triangles goes to the other one. -/
theorem follows_of_two (hinj : ∀ t, Function.Injective (vertex t)) {w : α} {t u : Fin T}
    (hne : u ≠ t)
    (hu : ∀ z, v ∈ range (vertex z) ∧ w ∈ range (vertex z) ↔ z = t ∨ z = u) :
    Follows vertex next v w t u :=
  ⟨hne, ((hu u).2 (Or.inr rfl)).1, ((hu u).2 (Or.inr rfl)).2,
    fun _ _ hd => turnsTo_pair hinj hu hne.symm hd⟩

namespace IsShortening

variable (h : IsShortening vertex next vertex' next' v a b c ta tb Ψ)
include h

/-- Every corner has a follower in the first. -/
theorem exists_follows (x : Corner vertex v) : ∃ u, Follows vertex next v x.1.2 x.1.1 u := by
  by_cases hk : IsKept vertex' v a b c x.1.2
  · obtain ⟨t', hv', hx', e⟩ := h.exists_psi_eq x.2.1 x.2.2.1 x.2.2.2 hk
    obtain ⟨u', -, hu⟩ := h.follows t' _ hv' hx' x.2.2.2 fun e => h.not_isKept_new (e ▸ hk)
    exact ⟨_, e ▸ hu⟩
  · obtain ⟨u, hut, hu⟩ := h.two _ _ x.2.1 x.2.2.1 x.2.2.2 hk
    exact ⟨u, follows_of_two h.vertex_injective hut hu⟩

/-- At the new node the first new triangle turns to the other. -/
theorem follows_new : Follows vertex' next' v c ta tb := by
  refine follows_of_two h.vertex_injective' (fun e => ?_) fun z => ⟨fun hz => ?_, ?_⟩
  · exact h.first_mem.2.2 ((e ▸ h.last_mem).2.1)
  · exact h.at_new z hz.1 hz.2
  · rintro (rfl | rfl)
    exacts [⟨h.mem_first.1, h.mem_first.2.2⟩, ⟨h.symm.mem_first.1, h.symm.mem_first.2.2⟩]

/-- Every corner has a follower in the second. -/
theorem exists_follows' (x : Corner vertex' v) :
    ∃ u, Follows vertex' next' v x.1.2 x.1.1 u := by
  by_cases hc : x.1.2 = c
  · rcases h.at_new _ x.2.1 (hc ▸ x.2.2.1) with e | e
    · exact ⟨tb, by rw [hc, e]; exact h.follows_new⟩
    · exact ⟨ta, by rw [hc, e]; exact h.symm.follows_new⟩
  · obtain ⟨u, hu, -⟩ := h.follows _ _ x.2.1 x.2.2.1 x.2.2.2 hc
    exact ⟨u, hu⟩

/-- The step along the corners of the first. -/
def step (x : Corner vertex v) : Corner vertex v :=
  cornerStep h.vertex_injective h.exists_follows x

/-- The turn at a corner of the first. -/
def mate (z : Corner vertex v) : Corner vertex v :=
  turn h.exists_follows z

/-- A step is across the triangle and on by a turn. -/
theorem step_eq (x : Corner vertex v) : h.step x = h.mate (flip h.vertex_injective x) := rfl

/-- Turning twice at an inner node of the path does nothing. -/
theorem turn_turn {z : Corner vertex v} (hk : ¬ IsKept vertex' v a b c z.1.2) : h.mate (h.mate z) = z := by
  obtain ⟨u, hut, hu⟩ := h.two _ _ z.2.1 z.2.2.1 z.2.2.2 hk
  have h₁ := (h.exists_follows z).choose_spec
  have h₂ := (h.exists_follows (h.mate z)).choose_spec
  have e₁ : (h.mate z).1.1 = u := ((hu _).1 ⟨h₁.2.1, h₁.2.2.1⟩).resolve_left h₁.1
  exact Subtype.ext (Prod.ext (((hu _).1 ⟨h₂.2.1, h₂.2.2.1⟩).resolve_right
    fun e => h₂.1 (e.trans e₁.symm)) rfl)

/-- A turn moves. -/
theorem turn_ne (z : Corner vertex v) : h.mate z ≠ z := fun e =>
  (h.exists_follows z).choose_spec.1 (congrArg (fun x : Corner vertex v => x.1.1) e)

/-- A step to an inner node of the path is taken from one corner. -/
theorem step_injective_at {x y : Corner vertex v} (hk : ¬ IsKept vertex' v a b c (h.step x).1.2)
    (e : h.step x = h.step y) : x = y := by
  have hy : ¬ IsKept vertex' v a b c (h.step y).1.2 := e ▸ hk
  have e' : h.mate (h.mate (flip h.vertex_injective x)) = h.mate (h.mate (flip h.vertex_injective y)) := congrArg h.mate e
  rw [h.turn_turn (z := flip h.vertex_injective x) hk,
    h.turn_turn (z := flip h.vertex_injective y) hy] at e'
  rw [← flip_flip h.vertex_injective x, e', flip_flip]

/-- From every corner the steps come out of the path. -/
theorem exists_exit (hI : IsInteriorLink (linkGraph vertex v)) (x : Corner vertex v) :
    ∃ n, IsKept vertex' v a b c (flip h.vertex_injective (h.step^[n] x)).1.2 := by
  by_contra hno
  push Not at hno
  have hnew : ∀ i, ¬ IsKept vertex' v a b c (h.step^[i + 1] x).1.2 := fun i => by
    rw [Function.iterate_succ_apply']; exact hno i
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => h.step^[i + 1] x
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (by omega)
  have back : ∀ k, k ≤ i → h.step^[k + 1] x = h.step^[k + (j - i) + 1] x → h.step x = h.step^[j - i + 1] x := by
    intro k
    induction k with
    | zero => exact fun _ e => by simpa using e
    | succ k ih =>
      intro hk e
      refine ih (by omega) (h.step_injective_at ?_ ?_)
      · rw [← Function.iterate_succ_apply' h.step]; exact hnew _
      · rw [← Function.iterate_succ_apply' h.step, ← Function.iterate_succ_apply' h.step, e,
          show k + 1 + (j - i) + 1 = k + (j - i) + 1 + 1 by omega]
  have per := back i le_rfl (e.trans (by rw [Nat.add_sub_cancel' hlt.le]))
  -- the nodes of the orbit have no neighbours outside it
  let N : Set α := range fun k => (h.step^[k + 1] x).1.2
  have shift : ∀ k, h.step^[k + (j - i) + 1] x = h.step^[k + 1] x := fun k => by
    rw [add_assoc, Function.iterate_add_apply, ← per, ← Function.iterate_succ_apply]
  have closed : ∀ p q : neighbours vertex v, (linkGraph vertex v).Adj p q → (p : α) ∈ N →
      (q : α) ∈ N := by
    rintro p q ⟨hne, t, hv, hp, hq⟩ ⟨k, hk⟩
    dsimp only at hk
    have hqv := ((mem_neighbours_iff h.vertex_injective).1 q.2).1
    rw [← hk, ← shift] at hp
    set k' := k + (j - i) with hk'
    obtain ⟨m, hm⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    have hk₂ : (h.step^[k' + 1] x).1.2 = (p : α) := by rw [hk', shift, hk]
    set z := h.step^[k' + 1] x with hz
    obtain ⟨u, hut, hu⟩ := h.two _ _ z.2.1 z.2.2.1 z.2.2.2 (hnew _)
    rcases (hu t).1 ⟨hv, hp⟩ with rfl | rfl
    · -- the triangle of the corner: the node after it
      refine ⟨k' + 1, ?_⟩
      show (h.step^[k' + 1 + 1] x).1.2 = q
      rw [Function.iterate_succ_apply', ← hz]
      exact (congrArg (fun y : Corner vertex v => y.1.2)
        (eq_flip h.vertex_injective (x := z) (y := ⟨(z.1.1, (q : α)), hv, hq, hqv⟩) rfl
          fun e => hne (Subtype.ext (hk₂.symm.trans e.symm)))).symm
    · -- the other one: the node before it
      have hfl : z = h.mate (flip h.vertex_injective (h.step^[k'] x)) := by
        rw [hz, Function.iterate_succ_apply']; rfl
      have hs : h.mate z = flip h.vertex_injective (h.step^[k'] x) := by
        have hk₃ : ¬ IsKept vertex' v a b c (flip h.vertex_injective (h.step^[k'] x)).1.2 := hno _
        rw [hfl, h.turn_turn hk₃]
      have h₁ := (h.exists_follows z).choose_spec
      have ht : t = (flip h.vertex_injective (h.step^[k'] x)).1.1 := by
        rw [← hs]
        exact (((hu _).1 ⟨h₁.2.1, h₁.2.2.1⟩).resolve_left h₁.1).symm
      refine ⟨m, ?_⟩
      show (h.step^[m + 1] x).1.2 = q
      rw [← hm]
      by_contra hq'
      have hqe := eq_flip h.vertex_injective (x := h.step^[k'] x)
        (y := ⟨(t, (q : α)), hv, hq, hqv⟩) ht (Ne.symm hq')
      have hnode : (flip h.vertex_injective (h.step^[k'] x)).1.2 = z.1.2 := by rw [hfl]; rfl
      exact hne (Subtype.ext (hk₂.symm.trans (hnode.symm.trans
        (congrArg (fun y : Corner vertex v => y.1.2) hqe).symm)))
  have ha : a ∈ neighbours vertex v := (mem_neighbours_iff h.vertex_injective).2
    ⟨h.ne_nodes.1, _, h.first_mem.1, h.first_mem.2.1⟩
  have hx₁ : (h.step^[1] x).1.2 ∈ neighbours vertex v := (mem_neighbours_iff h.vertex_injective).2
    ⟨(h.step^[1] x).2.2.2, _, (h.step^[1] x).2.1, (h.step^[1] x).2.2.1⟩
  obtain ⟨p⟩ := hI.1.preconnected ⟨_, hx₁⟩ ⟨a, ha⟩
  have along : ∀ {p q : neighbours vertex v}, (linkGraph vertex v).Walk p q → (p : α) ∈ N →
      (q : α) ∈ N := by
    intro p q w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hp => ih (closed _ _ hadj hp)
  obtain ⟨k, hk⟩ := along p ⟨0, rfl⟩
  dsimp only at hk
  exact hnew k (Or.inl hk)

/-- Into the path at the one end, out at the other. -/
theorem exists_passage (hI : IsInteriorLink (linkGraph vertex v)) :
    ∃ n, (∀ i, i < n → ¬ IsKept vertex' v a b c (h.step^[i + 1]
        (⟨(Ψ ta, a), h.first_mem.1, h.first_mem.2.1, h.ne_nodes.1⟩ : Corner vertex v)).1.2) ∧
      flip h.vertex_injective (h.step^[n]
          (⟨(Ψ ta, a), h.first_mem.1, h.first_mem.2.1, h.ne_nodes.1⟩ : Corner vertex v)) =
        ⟨(Ψ tb, b), h.last_mem.1, h.last_mem.2.1, h.symm.ne_nodes.1⟩ := by
  classical
  set x₀ : Corner vertex v := ⟨(Ψ ta, a), h.first_mem.1, h.first_mem.2.1, h.ne_nodes.1⟩ with hx₀
  have hex := h.exists_exit hI x₀
  obtain ⟨n, hn, hmin⟩ : ∃ n, IsKept vertex' v a b c (flip h.vertex_injective (h.step^[n] x₀)).1.2 ∧
      ∀ i < n, ¬ IsKept vertex' v a b c (flip h.vertex_injective (h.step^[i] x₀)).1.2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hnew : ∀ i, i < n → ¬ IsKept vertex' v a b c (h.step^[i + 1] x₀).1.2 := fun i hi => by
    rw [Function.iterate_succ_apply']; exact hmin i hi
  refine ⟨n, hnew, ?_⟩
  set y := flip h.vertex_injective (h.step^[n] x₀) with hy
  have hpath : ∀ t', v ∈ range (vertex' t') → c ∉ range (vertex' t') → Ψ t' ≠ y.1.1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact fun t' hv hc => h.first_not_kept hv hc
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact h.not_kept_of_inner (h.step^[m + 1] x₀).2.2.1 (hnew m (by omega))
  obtain ⟨hab, h₁, h₂⟩ := h.path _ y.2.1 hpath _ y.2.2.1 y.2.2.2
  rcases hab hn with e | e
  · -- back at the start the walk would be a palindrome
    exfalso
    have hy₀ : y = x₀ := Subtype.ext (Prod.ext (h₁ e) e)
    have mirror : ∀ i ≤ n, h.step^[i] x₀ = flip h.vertex_injective (h.step^[n - i] x₀) := by
      intro i
      induction i with
      | zero => exact fun _ => hy₀.symm
      | succ i ih =>
        intro hi
        obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
        rw [Function.iterate_succ_apply', ih (by omega), step_eq, flip_flip, hm,
          show n - (i + 1) = m by omega, Function.iterate_succ_apply' h.step m x₀, step_eq,
          h.turn_turn (hmin m (by omega))]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have := mirror m (by omega)
      rw [show n - m = m by omega] at this
      exact (flip_node h.vertex_injective _).1
        (congrArg (fun x : Corner vertex v => x.1.2) this).symm
    · have := mirror (m + 1) (by omega)
      rw [show n - (m + 1) = m by omega, Function.iterate_succ_apply' h.step m x₀, step_eq] at this
      exact h.turn_ne _ this
  · exact Subtype.ext (Prod.ext (h₂ e) e)

omit h in
/-- The triangles at a point, counted. -/
theorem card_star {T : ℕ} (vertex : Fin T → Fin 3 → α) :
    (Finset.univ.filter fun t => ∃ k, vertex t k = v).card =
      Nat.card {t // v ∈ range (vertex t)} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [mem_range]

/-- The two links differ in as many triangles as nodes. -/
theorem card_balance :
    (Nat.card {t // v ∈ range (vertex' t)} : ℤ) - Nat.card (neighbours vertex' v) =
      Nat.card {t // v ∈ range (vertex t)} - Nat.card (neighbours vertex v) := by
  classical
  let S := {y : Corner vertex' v // y.1.2 ≠ c}
  let New := {x : α // x ∈ neighbours vertex v ∧ ¬ IsKept vertex' v a b c x}
  let Old := {x : α // x ∈ neighbours vertex v ∧ IsKept vertex' v a b c x}
  have kept : ∀ y : S, IsKept vertex' v a b c y.1.1.2 := fun y =>
    (h.isKept_or_new y.1.2.1 y.1.2.2.1 y.1.2.2.2).resolve_right y.2
  have toW : ∀ x : Corner vertex v, x.1.2 ∈ neighbours vertex v := fun x =>
    (mem_neighbours_iff h.vertex_injective).2 ⟨x.2.2.2, _, x.2.1, x.2.2.1⟩
  -- corners of the second
  let c₁ : Corner vertex' v := ⟨(ta, c), h.mem_first.1, h.mem_first.2.2, h.ne_nodes.2.1⟩
  let c₂ : Corner vertex' v := ⟨(tb, c), h.symm.mem_first.1, h.symm.mem_first.2.2, h.ne_nodes.2.1⟩
  have hV : Nat.card (Corner vertex' v) = Nat.card S + 2 := by
    rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim (fun y : S => y.1) fun i => cond i c₁ c₂)
      ⟨?_, fun x => ?_⟩).symm
    · refine Subtype.val_injective.sumElim (fun i j e => ?_) fun y i e => y.2 ?_
      · have := congrArg (fun x : Corner vertex' v => x.1.1) e
        cases i <;> cases j <;> first | rfl | skip
        · exact absurd (show tb = ta from this) h.follows_new.1
        · exact absurd (show tb = ta from this.symm) h.follows_new.1
      · have := congrArg (fun x : Corner vertex' v => x.1.2) e
        cases i <;> exact this
    · by_cases hc : x.1.2 = c
      · rcases h.at_new _ x.2.1 (hc ▸ x.2.2.1) with e | e
        · exact ⟨.inr true, Subtype.ext (Prod.ext e.symm hc.symm)⟩
        · exact ⟨.inr false, Subtype.ext (Prod.ext e.symm hc.symm)⟩
      · exact ⟨.inl ⟨x, hc⟩, rfl⟩
  -- the nodes
  have : Finite (neighbours vertex v) := Finite.of_surjective
    (fun x : Corner vertex v => (⟨x.1.2, toW x⟩ : neighbours vertex v)) fun z => by
      obtain ⟨hne, t, hv, hz⟩ := (mem_neighbours_iff h.vertex_injective).1 z.2
      exact ⟨⟨(t, z.1), hv, hz, hne⟩, rfl⟩
  have : Finite New := Finite.of_injective (fun z => (⟨z.1, z.2.1⟩ : neighbours vertex v))
    fun x y e => Subtype.ext (congrArg (fun z : neighbours vertex v => (z : α)) e)
  have : Finite Old := Finite.of_injective (fun z => (⟨z.1, z.2.1⟩ : neighbours vertex v))
    fun x y e => Subtype.ext (congrArg (fun z : neighbours vertex v => (z : α)) e)
  -- corners of the first
  have hnew : ∀ z : New, ∃ x : Corner vertex v, x.1.2 = z.1 := fun z => by
    obtain ⟨hne, t, hv, hz⟩ := (mem_neighbours_iff h.vertex_injective).1 z.2.1
    exact ⟨⟨(t, z.1), hv, hz, hne⟩, rfl⟩
  choose p hp using hnew
  have pk : ∀ z : New, ¬ IsKept vertex' v a b c (p z).1.2 := fun z => (hp z).symm ▸ z.2.2
  let ι : S → Corner vertex v := fun y => ⟨(Ψ y.1.1.1, y.1.1.2), (h.psi_mem y.1.2.1).1,
    (h.psi_mem y.1.2.1).2 _ y.1.2.2.1 y.2, y.1.2.2.2⟩
  have hW : Nat.card (Corner vertex v) = Nat.card S + Nat.card New * 2 := by
    rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod, ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective
      (Sum.elim ι fun z => cond z.2 (p z.1) (h.mate (p z.1))) ⟨?_, fun x => ?_⟩).symm
    · refine Function.Injective.sumElim (fun y y' e => ?_) (fun z z' e => ?_) fun y z e => ?_
      · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrArg Subtype.val e)
        exact Subtype.ext (Subtype.ext (Prod.ext (h.injOn y.1.2.1 y'.1.2.1 e₁) e₂))
      · obtain ⟨z, i⟩ := z
        obtain ⟨z', j⟩ := z'
        have hz : z = z' := Subtype.ext (by
          have := congrArg (fun x : Corner vertex v => x.1.2) e
          cases i <;> cases j <;> simpa [mate, turn, hp] using this)
        subst hz
        cases i <;> cases j <;> first | rfl | exact absurd e (h.turn_ne _) |
          exact absurd e.symm (h.turn_ne _)
      · obtain ⟨z, i⟩ := z
        refine z.2.2 ?_
        have := congrArg (fun x : Corner vertex v => x.1.2) e
        have hk := kept y
        cases i <;> simp [mate, turn, hp, ι] at this <;> exact this ▸ hk
    · by_cases hk : IsKept vertex' v a b c x.1.2
      · obtain ⟨t', hv', hx', e⟩ := h.exists_psi_eq x.2.1 x.2.2.1 x.2.2.2 hk
        exact ⟨.inl ⟨⟨(t', x.1.2), hv', hx', x.2.2.2⟩,
          fun e' => h.not_isKept_new (e' ▸ hk)⟩, Subtype.ext (Prod.ext e rfl)⟩
      · let z : New := ⟨x.1.2, toW x, hk⟩
        obtain ⟨u, hut, hu⟩ := h.two _ _ (p z).2.1 (p z).2.2.1 (p z).2.2.2 (pk z)
        have hs := (h.exists_follows (p z)).choose_spec
        rcases (hu x.1.1).1 ⟨x.2.1, (hp z).symm ▸ x.2.2.1⟩ with e | e
        · exact ⟨.inr (z, true), Subtype.ext (Prod.ext e.symm (hp z))⟩
        · exact ⟨.inr (z, false), Subtype.ext (Prod.ext
            ((((hu _).1 ⟨hs.2.1, hs.2.2.1⟩).resolve_left hs.1).trans e.symm) (hp z))⟩
  have nW : Nat.card (neighbours vertex v) = Nat.card Old + Nat.card New := by
    rw [← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim
      (fun z : Old => (⟨z.1, z.2.1⟩ : neighbours vertex v)) fun z : New => ⟨z.1, z.2.1⟩)
      ⟨?_, fun z => ?_⟩).symm
    · refine Function.Injective.sumElim (fun x y e => Subtype.ext (congrArg Subtype.val e :))
        (fun x y e => Subtype.ext (congrArg Subtype.val e :)) fun x y e => y.2.2 ?_
      have e' : (x : α) = y := congrArg Subtype.val e
      exact e' ▸ x.2.2
    · by_cases hk : IsKept vertex' v a b c z
      exacts [⟨.inl ⟨z, z.2, hk⟩, rfl⟩, ⟨.inr ⟨z, z.2, hk⟩, rfl⟩]
  have nV : Nat.card (neighbours vertex' v) = Nat.card Old + 1 := by
    have toV : ∀ z : Old, (z : α) ∈ neighbours vertex' v := fun z =>
      (mem_neighbours_iff h.vertex_injective').2
        ⟨((mem_neighbours_iff h.vertex_injective).1 z.2.1).1, h.exists_mem_of_isKept z.2.2⟩
    have hcn : c ∈ neighbours vertex' v := (mem_neighbours_iff h.vertex_injective').2
      ⟨h.ne_nodes.2.1, ta, h.mem_first.1, h.mem_first.2.2⟩
    rw [← Nat.card_unique (α := Unit), ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim
      (fun z : Old => (⟨z.1, toV z⟩ : neighbours vertex' v)) fun _ : Unit => ⟨c, hcn⟩)
      ⟨?_, fun z => ?_⟩).symm
    · refine Function.Injective.sumElim (fun x y e => Subtype.ext (congrArg Subtype.val e :))
        (fun _ _ _ => rfl) fun x _ e => h.not_isKept_new ?_
      have e' : x.1 = c := congrArg Subtype.val e
      exact (congrArg (IsKept vertex' v a b c) e').mp x.2.2
    · obtain ⟨hne, t', hv, hz⟩ := (mem_neighbours_iff h.vertex_injective').1 z.2
      rcases h.isKept_or_new hv hz hne with hk | e
      · obtain ⟨hv₁, hz₁⟩ := h.psi_mem hv
        exact ⟨.inl ⟨z, (mem_neighbours_iff h.vertex_injective).2
          ⟨hne, _, hv₁, hz₁ _ hz fun e => h.not_isKept_new (e ▸ hk)⟩, hk⟩, rfl⟩
      · exact ⟨.inr (), Subtype.ext e.symm⟩
  have e₁ := (card_corner h.vertex_injective').symm.trans hV
  have e₂ := (card_corner h.vertex_injective).symm.trans hW
  omega

/-- **The cyclic orders stay compatible.** -/
theorem isCompatibleAt (hI : IsInteriorLink (linkGraph vertex v))
    (hC : IsCompatibleAt vertex next v) : IsCompatibleAt vertex' next' v := by
  classical
  let g := cornerStep h.vertex_injective' h.exists_follows'
  let S := {y : Corner vertex' v // y.1.2 ≠ c}
  let ι : S → Corner vertex v := fun y => ⟨(Ψ y.1.1.1, y.1.1.2), (h.psi_mem y.1.2.1).1,
    (h.psi_mem y.1.2.1).2 _ y.1.2.2.1 y.2, y.1.2.2.2⟩
  have kept : ∀ y : S, IsKept vertex' v a b c (ι y).1.2 := fun y =>
    (h.isKept_or_new y.1.2.1 y.1.2.2.1 y.1.2.2.2).resolve_right y.2
  have inner : ∀ {x}, x ∈ range ι → IsKept vertex' v a b c x.1.2 := by
    rintro _ ⟨y, rfl⟩; exact kept y
  have hι : Function.Injective ι := fun y y' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact Subtype.ext (Subtype.ext (Prod.ext (h.injOn y.1.2.1 y'.1.2.1 e₁) e₂))
  -- a step to a kept node
  have stepW : ∀ (x : Corner vertex v) (t' : Fin T') (w : α), (flip h.vertex_injective x).1.2 = w →
      (flip h.vertex_injective x).1.1 = Ψ t' → ∀ hv : v ∈ range (vertex' t'),
      ∀ hw : w ∈ range (vertex' t'), ∀ hwv : w ≠ v, w ≠ c → ∃ y : S, h.step x = ι y ∧
        turn h.exists_follows' ⟨(t', w), hv, hw, hwv⟩ = y.1 := by
    intro x t' w ew et hv hw hwv hwc
    obtain ⟨u', hu, hu'⟩ := h.follows t' w hv hw hwv hwc
    refine ⟨⟨⟨(u', w), hu.2.1, hu.2.2.1, hwv⟩, hwc⟩, ?_, ?_⟩
    · refine cornerStep_eq h.vertex_injective h.exists_follows
        (ew ▸ (flip_node h.vertex_injective x).1) hwv (ew ▸ (flip h.vertex_injective x).2.2.1) rfl ?_
      rw [← flip_tri h.vertex_injective x, et]
      exact hu'
    · exact Subtype.ext (Prod.ext (follows_unique hwv hv hw hu
        (h.exists_follows' ⟨(t', w), hv, hw, hwv⟩).choose_spec) rfl)
  -- the returns
  have ret : ∀ y : S, ∃ y' : S, (∃ n, 0 < n ∧ h.step^[n] (ι y) = ι y' ∧
        ∀ i, 0 < i → i < n → h.step^[i] (ι y) ∉ range ι) ∧
      ∃ n, 0 < n ∧ g^[n] y.1 = y'.1 ∧ ∀ i, 0 < i → i < n → (g^[i] y.1).1.2 = c := by
    rintro ⟨x, hxc⟩
    set fx := flip h.vertex_injective' x with hfx
    by_cases hw : fx.1.2 = c
    · have hct : c ∈ range (vertex' x.1.1) := hw ▸ fx.2.2.1
      have hxk := (h.isKept_or_new x.2.1 x.2.2.1 x.2.2.2).resolve_right hxc
      -- in at one end of the path
      obtain ⟨t₀, t₁, a₀, b₀, h₀, hxt, hxa, hkeep⟩ : ∃ (t₀ t₁ : Fin T') (a₀ b₀ : α)
          (h₀ : IsShortening vertex next vertex' next' v a₀ b₀ c t₀ t₁ Ψ),
          x.1.1 = t₀ ∧ x.1.2 = a₀ ∧
            ∀ z, IsKept vertex' v a b c z → IsKept vertex' v a₀ b₀ c z := by
        rcases h.at_new _ x.2.1 hct with e | e
        · refine ⟨ta, tb, a, b, h, e, ?_, fun _ hz => hz⟩
          have := x.2.2.1
          rw [e, h.range_first] at this
          rcases this with e' | e' | e'
          exacts [absurd e' x.2.2.2, e', absurd e' hxc]
        · refine ⟨tb, ta, b, a, h.symm, e, ?_, fun _ hz => or_left_comm.1 hz⟩
          have := x.2.2.1
          rw [e, h.range_last] at this
          rcases this with e' | e' | e'
          exacts [absurd e' x.2.2.2, absurd e' hxc, e']
      obtain ⟨n, hnew, hexit⟩ := h₀.exists_passage hI
      have hstep : ∀ z, h₀.step z = h.step z := fun z => rfl
      have hst : h₀.step = h.step := funext hstep
      rw [hst] at hnew hexit
      set x₀ : Corner vertex v := ⟨(Ψ t₀, a₀), h₀.first_mem.1, h₀.first_mem.2.1, h₀.ne_nodes.1⟩
      have hιx : ι ⟨x, hxc⟩ = x₀ := Subtype.ext (Prod.ext (by simp [ι, x₀, hxt]) hxa)
      obtain ⟨y', hy₁, hy₂⟩ := stepW (h.step^[n] x₀) t₁ b₀
        (congrArg (fun z : Corner vertex v => z.1.2) hexit)
        (congrArg (fun z : Corner vertex v => z.1.1) hexit) h₀.symm.mem_first.1
        h₀.symm.mem_first.2.1 h₀.symm.ne_nodes.1 h₀.symm.ne_nodes.2.2
      refine ⟨y', ⟨n + 1, by omega, ?_, fun i hi hin hmem => ?_⟩, 2, by omega, ?_,
        fun i hi hi2 => ?_⟩
      · rw [hιx, Function.iterate_succ_apply']; exact hy₁
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hιx] at hmem
        exact hnew j (by omega) (hkeep _ (inner hmem))
      · rw [Function.iterate_succ_apply', Function.iterate_one]
        refine Eq.trans ?_ hy₂
        have e₁ : g x = ⟨(t₁, c), h₀.symm.mem_first.1, h₀.symm.mem_first.2.2, h₀.ne_nodes.2.1⟩ :=
          cornerStep_eq h.vertex_injective' h.exists_follows' hxc.symm h₀.ne_nodes.2.1 hct rfl
            (hxt ▸ h₀.follows_new)
        show turn h.exists_follows' (flip h.vertex_injective' (g x)) = _
        rw [e₁]
        refine congrArg (turn h.exists_follows') ?_
        exact (eq_flip h.vertex_injective' (x := ⟨(t₁, c), h₀.symm.mem_first.1,
          h₀.symm.mem_first.2.2, h₀.ne_nodes.2.1⟩) (y := ⟨(t₁, b₀), h₀.symm.mem_first.1,
          h₀.symm.mem_first.2.1, h₀.symm.ne_nodes.1⟩) rfl h₀.symm.ne_nodes.2.2).symm
      · obtain rfl : i = 1 := by omega
        exact hw
    · obtain ⟨hv₁, hall⟩ := h.psi_mem x.2.1
      have hwv := fx.2.2.2
      have hfl : flip h.vertex_injective (ι ⟨x, hxc⟩) =
          ⟨(Ψ x.1.1, fx.1.2), hv₁, hall _ fx.2.2.1 hw, hwv⟩ :=
        (eq_flip h.vertex_injective (x := ι ⟨x, hxc⟩)
          (y := ⟨(Ψ x.1.1, fx.1.2), hv₁, hall _ fx.2.2.1 hw, hwv⟩) rfl
          (flip_node h.vertex_injective' x).1).symm
      obtain ⟨y', hy₁, hy₂⟩ := stepW (ι ⟨x, hxc⟩) x.1.1 fx.1.2
        (by rw [hfl]) (by rw [hfl]) x.2.1 fx.2.2.1 hwv hw
      exact ⟨y', ⟨1, one_pos, hy₁, fun i hi hi' => absurd hi (by omega)⟩, 1, one_pos, hy₂,
        fun i hi hi' => absurd hi (by omega)⟩
  choose e hW hV using ret
  have hitW : ∀ x, ∃ n, h.step^[n] x ∈ range ι := fun x => by
    obtain ⟨n, hn⟩ := h.exists_exit hI x
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    set z := h.step (h.step^[n] x) with hz
    have hk : IsKept vertex' v a b c z.1.2 := hn
    obtain ⟨t', hv', hx', et⟩ := h.exists_psi_eq z.2.1 z.2.2.1 z.2.2.2 hk
    exact ⟨⟨⟨(t', z.1.2), hv', hx', z.2.2.2⟩, fun e' => h.not_isKept_new (e' ▸ hk)⟩,
      Subtype.ext (Prod.ext et rfl)⟩
  have hitV : ∀ x : Corner vertex' v, ∃ n, g^[n] x ∈ range (Subtype.val : S → _) := fun x => by
    by_cases hx : x.1.2 = c
    · refine ⟨1, ⟨⟨g x, fun e' => ?_⟩, rfl⟩⟩
      exact (flip_node h.vertex_injective' x).1 ((e' : (flip _ x).1.2 = c).trans hx.symm)
    · exact ⟨0, ⟨x, hx⟩, rfl⟩
  have hV' : ∀ y : S, ∃ n, 0 < n ∧ g^[n] y.1 = (e y).1 ∧
      ∀ i, 0 < i → i < n → g^[i] y.1 ∉ range (Subtype.val : S → _) := fun y => by
    obtain ⟨n, hn, e₁, e₂⟩ := hV y
    refine ⟨n, hn, e₁, fun i hi hi' ⟨z, hz⟩ => z.2 ?_⟩
    rw [hz]; exact e₂ i hi hi'
  have faces : Nat.card (LinkFace vertex' next' v) = Nat.card (LinkFace vertex next v) := by
    rw [card_linkFace h.vertex_injective' h.exists_follows',
      card_linkFace h.vertex_injective h.exists_follows,
      LinkCollapse.card_quot_return Subtype.val_injective hitV hV']
    exact (LinkCollapse.card_quot_return hι hitW hW).symm
  have hbal := h.card_balance
  unfold IsCompatibleAt at hC ⊢
  rw [card_star] at hC ⊢
  omega

end IsShortening

end FloerLinks.LinkCorners

end
