/-
Ordered families of loops in a finite graph.
-/
import Canon.Lemmas.NormalSurfaces.Haken.EdgeForest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic

/-!
# Ordered families of loops in a finite graph

A finite family of loops in a finite graph is *ordered* when the traversals of each edge and of
each vertex outside a given set of special vertices are totally ordered, compatibly with the
incidence, and each loop has a traversal that is highest on its edge and one that is lowest.

If the graph is connected and has few edges, compared with its vertices, the special ones among
them and the loops, then some edge is traversed by one loop only and once only.  Removing it keeps
the situation, and in the end no vertex is special and a tree is left.

## Main results

* `TreeSpelling.LoopSystem.Admissible.exists_private`, `exists_private_ne`: an edge with a single
  traversal, on any loop or on a loop other than a given one.
* `TreeSpelling.LoopSystem.Admissible.erase`: removing such an edge.
* `TreeSpelling.LoopSystem.Admissible.special_eq_empty`.
* `TreeSpelling.LoopSystem.Admissible.walk_eq`: without loops left the edges form a tree.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Finset

/-- A total transitive relation on a non-empty finite set has a greatest member. -/
theorem exists_max_of_total {α : Type*} (s : Finset α) (hs : s.Nonempty) (r : α → α → Prop)
    (htot : ∀ a ∈ s, ∀ b ∈ s, r a b ∨ r b a)
    (htr : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c) : ∃ m ∈ s, ∀ a ∈ s, r a m := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, by simp, fun b hb => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hb
    exact (htot b hb b hb).elim id id
  | cons a s ha _ ih =>
    obtain ⟨m, hm, hmax⟩ := ih (fun x hx y hy => htot x (mem_cons_of_mem hx) y (mem_cons_of_mem hy))
      (fun x hx y hy z hz => htr x (mem_cons_of_mem hx) y (mem_cons_of_mem hy) z (mem_cons_of_mem hz))
    rcases htot a (mem_cons_self a s) m (mem_cons_of_mem hm) with h | h
    · refine ⟨m, mem_cons_of_mem hm, fun b hb => ?_⟩
      rcases mem_cons.1 hb with rfl | hb
      exacts [h, hmax b hb]
    · refine ⟨a, mem_cons_self a s, fun b hb => ?_⟩
      rcases mem_cons.1 hb with rfl | hb
      · exact (htot b (mem_cons_self b s) b (mem_cons_self b s)).elim id id
      · exact htr b (mem_cons_of_mem hb) m (mem_cons_of_mem hm) a (mem_cons_self a s) (hmax b hb) h

/-- An ordered family of loops, indexed by `S`, with traversals `P`, in the graph with edges `Ed`
and vertices `Ve`. -/
structure LoopSystem (S P Ed Ve : Type*) where
  /-- The loop of a traversal. -/
  loop : P → S
  /-- The next traversal on the same loop. -/
  next : Equiv.Perm P
  loop_next : ∀ p, loop (next p) = loop p
  exists_iterate : ∀ p q, loop p = loop q → ∃ k : ℕ, next^[k] p = q
  loop_surjective : Function.Surjective loop
  /-- The edge that is traversed. -/
  edge : P → Ed
  /-- The vertex at which a traversal starts. -/
  vert : P → Ve
  /-- The direction of a traversal. -/
  dir : P → Bool
  /-- The ends of an edge. -/
  ends : Ed → Bool → Ve
  ends_start : ∀ p, ends (edge p) (!dir p) = vert p
  ends_finish : ∀ p, ends (edge p) (dir p) = vert (next p)
  /-- The special vertices. -/
  special : Finset Ve
  no_backtrack : ∀ p, vert (next p) ∉ special → edge (next p) = edge p → dir (next p) = dir p
  /-- The order of the traversals of an edge. -/
  leE : P → P → Prop
  totalE : ∀ p q, edge p = edge q → leE p q ∨ leE q p
  transE : ∀ p q r, edge p = edge q → edge q = edge r → leE p q → leE q r → leE p r
  antisymmE : ∀ p q, edge p = edge q → leE p q → leE q p → p = q
  /-- The order of the traversals that start at a vertex. -/
  leV : P → P → Prop
  totalV : ∀ p q, vert p = vert q → vert p ∉ special → leV p q ∨ leV q p
  transV : ∀ p q r, vert p = vert q → vert q = vert r → vert p ∉ special →
    leV p q → leV q r → leV p r
  antisymmV : ∀ p q, vert p = vert q → vert p ∉ special → leV p q → leV q p → p = q
  compatible : ∀ p q, edge p = edge q → leE p q → ∀ b, ends (edge p) b ∉ special →
    leV (if b = dir p then next p else p) (if b = dir q then next q else q)
  exists_top : ∀ s, ∃ p, loop p = s ∧ ∀ q, edge q = edge p → leE q p
  exists_bot : ∀ s, ∃ p, loop p = s ∧ ∀ q, edge q = edge p → leE p q

namespace LoopSystem

variable {S P Ed Ve : Type*} (L : LoopSystem S P Ed Ve)

/-- The same family with the opposite orders. -/
def dual : LoopSystem S P Ed Ve where
  loop := L.loop
  next := L.next
  loop_next := L.loop_next
  exists_iterate := L.exists_iterate
  loop_surjective := L.loop_surjective
  edge := L.edge
  vert := L.vert
  dir := L.dir
  ends := L.ends
  ends_start := L.ends_start
  ends_finish := L.ends_finish
  special := L.special
  no_backtrack := L.no_backtrack
  leE p q := L.leE q p
  totalE p q h := (L.totalE p q h).symm
  transE p q r h h' a b := L.transE r q p h'.symm h.symm b a
  antisymmE p q h a b := L.antisymmE p q h b a
  leV p q := L.leV q p
  totalV p q h hs := (L.totalV p q h hs).symm
  transV p q r h h' hs a b := L.transV r q p h'.symm h.symm (by rwa [← h', ← h]) b a
  antisymmV p q h hs a b := L.antisymmV p q h hs b a
  compatible p q h hle b hb := L.compatible q p h.symm hle b (by rwa [← h])
  exists_top := L.exists_bot
  exists_bot := L.exists_top

/-- The traversal `p` is highest on its edge among the loops in `R`. -/
def IsTopE (R : Finset S) (p : P) : Prop :=
  L.loop p ∈ R ∧ ∀ q, L.loop q ∈ R → L.edge q = L.edge p → L.leE q p

/-- The traversal `p` starts highest at its non-special vertex among the loops in `R`. -/
def IsTopV (R : Finset S) (p : P) : Prop :=
  L.loop p ∈ R ∧ L.vert p ∉ L.special ∧ ∀ q, L.loop q ∈ R → L.vert q = L.vert p → L.leV q p

/-- The traversal `p` is the only one of its edge among the loops in `R`. -/
def IsPrivate (R : Finset S) (p : P) : Prop :=
  ∀ q, L.loop q ∈ R → L.edge q = L.edge p → q = p

/-- Adjacency by an edge from `Ed'`. -/
def Adj (Ed' : Finset Ed) (x y : Ve) : Prop :=
  ∃ e ∈ Ed', ∃ b, L.ends e (!b) = x ∧ L.ends e b = y

/-- The loops in `R` use edges from `Ed'` only, these connect all vertices, and they are few. -/
structure Admissible [Fintype Ve] (R : Finset S) (Ed' : Finset Ed) : Prop where
  mem : ∀ p, L.loop p ∈ R → L.edge p ∈ Ed'
  connects : ∀ x y, Relation.ReflTransGen (L.Adj Ed') x y
  card_le : Ed'.card + L.special.card + 1 ≤ Fintype.card Ve + R.card

variable {L}

theorem loop_iterate (p : P) (k : ℕ) : L.loop (L.next^[k] p) = L.loop p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', L.loop_next, ih]

theorem loop_symm (p : P) : L.loop (L.next.symm p) = L.loop p := by
  conv_rhs => rw [← L.next.apply_symm_apply p]
  rw [L.loop_next]

/-- A highest start at a vertex is highest on its edge. -/
theorem IsTopV.isTopE [Fintype P] {R : Finset S} {p : P} (h : L.IsTopV R p) :
    L.IsTopE R p := by
  classical
  obtain ⟨hp, hs, hmax⟩ := h
  obtain ⟨m, hm, hmmax⟩ := exists_max_of_total
    (univ.filter fun q => L.loop q ∈ R ∧ L.edge q = L.edge p) ⟨p, by simp [hp]⟩ L.leE
    (fun a ha b hb => L.totalE a b (by simp at ha hb; rw [ha.2, hb.2]))
    (fun a ha b hb c hc => L.transE a b c (by simp at ha hb; rw [ha.2, hb.2])
      (by simp at hb hc; rw [hb.2, hc.2]))
  simp only [mem_filter, mem_univ, true_and] at hm hmmax
  have hpm : L.leE p m := hmmax p ⟨hp, rfl⟩
  have hsp : L.ends (L.edge p) (!L.dir p) ∉ L.special := by rwa [L.ends_start]
  have hc := L.compatible p m hm.2.symm hpm (!L.dir p) hsp
  simp only [Bool.not_eq_self, if_false] at hc
  by_cases hd : L.dir m = L.dir p
  · simp only [hd, Bool.not_eq_self, if_false] at hc
    have hv : L.vert m = L.vert p := by
      rw [← L.ends_start m, ← L.ends_start p, hm.2, hd]
    obtain rfl : p = m := L.antisymmV p m hv.symm hs hc (hmax m hm.1 hv)
    exact ⟨hp, fun q hq hqe => hmmax q ⟨hq, hqe⟩⟩
  · have hd' : (!L.dir p) = L.dir m := by revert hd; cases L.dir m <;> cases L.dir p <;> simp
    simp only [hd', if_true] at hc
    have hv : L.vert (L.next m) = L.vert p := by
      rw [← L.ends_finish m, ← L.ends_start p, hm.2, hd']
    have hpm' : p = L.next m :=
      L.antisymmV p _ hv.symm hs hc (hmax _ (by rw [L.loop_next]; exact hm.1) hv)
    exact absurd (L.no_backtrack m (by rw [hv]; exact hs) (by rw [← hpm', hm.2]))
      (by rw [← hpm']; exact Ne.symm hd)

/-- The traversal before a highest start at a vertex is highest on its edge. -/
theorem IsTopV.isTopE_symm [Fintype P] {R : Finset S} {p : P} (h : L.IsTopV R (L.next p)) :
    L.IsTopE R p := by
  classical
  obtain ⟨hp, hs, hmax⟩ := h
  rw [L.loop_next] at hp
  obtain ⟨m, hm, hmmax⟩ := exists_max_of_total
    (univ.filter fun q => L.loop q ∈ R ∧ L.edge q = L.edge p) ⟨p, by simp [hp]⟩ L.leE
    (fun a ha b hb => L.totalE a b (by simp at ha hb; rw [ha.2, hb.2]))
    (fun a ha b hb c hc => L.transE a b c (by simp at ha hb; rw [ha.2, hb.2])
      (by simp at hb hc; rw [hb.2, hc.2]))
  simp only [mem_filter, mem_univ, true_and] at hm hmmax
  have hpm : L.leE p m := hmmax p ⟨hp, rfl⟩
  have hsp : L.ends (L.edge p) (L.dir p) ∉ L.special := by rwa [L.ends_finish]
  have hc := L.compatible p m hm.2.symm hpm (L.dir p) hsp
  simp only [if_true] at hc
  by_cases hd : L.dir m = L.dir p
  · simp only [hd, if_true] at hc
    have hv : L.vert (L.next m) = L.vert (L.next p) := by
      rw [← L.ends_finish m, ← L.ends_finish p, hm.2, hd]
    obtain rfl : p = m := L.next.injective (L.antisymmV _ _ hv.symm hs hc
      (hmax _ (by rw [L.loop_next]; exact hm.1) hv))
    exact ⟨hp, fun q hq hqe => hmmax q ⟨hq, hqe⟩⟩
  · simp only [Ne.symm hd, if_false] at hc
    have hd' : L.dir p = !L.dir m := by revert hd; cases L.dir m <;> cases L.dir p <;> simp
    have hv : L.vert m = L.vert (L.next p) := by
      rw [← L.ends_start m, ← L.ends_finish p, hm.2, hd']
    have hpm' : L.next p = m := L.antisymmV _ _ hv.symm hs hc (hmax _ hm.1 hv)
    exact absurd (L.no_backtrack p hs (by rw [hpm', hm.2])) (by rw [hpm']; exact hd)

section Finite

variable [Fintype P] [DecidableEq S] [DecidableEq Ed] [DecidableEq Ve]

variable (L)

/-- The traversals of the loops in `R`. -/
def positions (R : Finset S) : Finset P := univ.filter fun p => L.loop p ∈ R

/-- The edges used by the loops in `R`. -/
def coveredE (R : Finset S) : Finset Ed := (L.positions R).image L.edge

/-- The vertices of the loops in `R`. -/
def coveredV (R : Finset S) : Finset Ve := (L.positions R).image L.vert

open scoped Classical in
/-- The traversals that are highest on their edges. -/
noncomputable def topE (R : Finset S) : Finset P := univ.filter (L.IsTopE R)

open scoped Classical in
/-- The traversals that start highest at their vertices. -/
noncomputable def topV (R : Finset S) : Finset P := univ.filter (L.IsTopV R)

variable {L}

omit [DecidableEq Ed] [DecidableEq Ve] in
theorem mem_positions {R : Finset S} {p : P} : p ∈ L.positions R ↔ L.loop p ∈ R := by
  simp [positions]

omit [DecidableEq Ve] in
/-- Every covered edge has one highest traversal. -/
theorem card_topE (R : Finset S) : (L.topE R).card = (L.coveredE R).card := by
  classical
  have hinj : Set.InjOn L.edge (L.topE R : Set P) := by
    intro p hp q hq hpq
    simp only [topE, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    exact L.antisymmE p q hpq (hq.2 p hp.1 hpq) (hp.2 q hq.1 hpq.symm)
  rw [← card_image_of_injOn hinj]
  congr 1
  ext e
  simp only [topE, coveredE, mem_image, mem_filter, mem_univ, true_and, mem_positions]
  refine ⟨fun ⟨p, hp, he⟩ => ⟨p, hp.1, he⟩, fun ⟨p, hp, he⟩ => ?_⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_of_total
    (univ.filter fun q => L.loop q ∈ R ∧ L.edge q = e) ⟨p, by simp [hp, he]⟩ L.leE
    (fun a ha b hb => L.totalE a b (by simp at ha hb; rw [ha.2, hb.2]))
    (fun a ha b hb c hc => L.transE a b c (by simp at ha hb; rw [ha.2, hb.2])
      (by simp at hb hc; rw [hb.2, hc.2]))
  simp only [mem_filter, mem_univ, true_and] at hm hmax
  exact ⟨m, ⟨hm.1, fun q hq hqe => hmax q ⟨hq, hqe.trans hm.2⟩⟩, hm.2⟩

omit [DecidableEq Ed] in
/-- Every covered vertex that is not special has one highest start. -/
theorem card_topV (R : Finset S) : (L.topV R).card = (L.coveredV R \ L.special).card := by
  classical
  have hinj : Set.InjOn L.vert (L.topV R : Set P) := by
    intro p hp q hq hpq
    simp only [topV, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    exact L.antisymmV p q hpq hp.2.1 (hq.2.2 p hp.1 hpq) (hp.2.2 q hq.1 hpq.symm)
  rw [← card_image_of_injOn hinj]
  congr 1
  ext v
  simp only [topV, coveredV, mem_image, mem_filter, mem_univ, true_and, mem_positions, mem_sdiff]
  refine ⟨fun ⟨p, hp, he⟩ => ⟨⟨p, hp.1, he⟩, he ▸ hp.2.1⟩, fun ⟨⟨p, hp, he⟩, hv⟩ => ?_⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_of_total
    (univ.filter fun q => L.loop q ∈ R ∧ L.vert q = v) ⟨p, by simp [hp, he]⟩ L.leV
    (fun a ha b hb => by simp at ha hb; exact L.totalV a b (by rw [ha.2, hb.2]) (ha.2 ▸ hv))
    (fun a ha b hb c hc => by
      simp at ha hb hc
      exact L.transV a b c (by rw [ha.2, hb.2]) (by rw [hb.2, hc.2]) (ha.2 ▸ hv))
  simp only [mem_filter, mem_univ, true_and] at hm hmax
  exact ⟨m, ⟨hm.1, hm.2.symm ▸ hv, fun q hq hqe => hmax q ⟨hq, hqe.trans hm.2⟩⟩, hm.2⟩

omit [DecidableEq S] [DecidableEq Ed] [DecidableEq Ve] in
theorem topV_subset_topE (R : Finset S) : L.topV R ⊆ L.topE R := by
  intro p hp
  simp only [topV, topE, mem_filter, mem_univ, true_and] at hp ⊢
  exact hp.isTopE

omit [DecidableEq Ed] [DecidableEq Ve] in
/-- A loop with as many highest starts as highest traversals has only highest ones. -/
theorem forall_top_of_card_le {R : Finset S} {g : S} (hg : g ∈ R)
    (h : ((L.topE R).filter (L.loop · = g)).card ≤ ((L.topV R).filter (L.loop · = g)).card) :
    ∀ p, L.loop p = g → L.IsTopE R p ∧ L.IsTopV R p := by
  classical
  have heq := eq_of_subset_of_card_le (filter_subset_filter _ (topV_subset_topE R)) h
  have hEV : ∀ p, L.loop p = g → L.IsTopE R p → L.IsTopV R p := fun p hp hpE => by
    have : p ∈ (L.topE R).filter (L.loop · = g) := by simp [topE, hp, hpE]
    rw [← heq] at this
    exact (by simpa [topV] using this : L.IsTopV R p ∧ _).1
  obtain ⟨p₀, hp₀, htop⟩ := L.exists_top g
  have hback : ∀ (k : ℕ) q, L.loop q = g → L.IsTopE R (L.next^[k] q) → L.IsTopE R q := by
    intro k
    induction k with
    | zero => exact fun q _ h => h
    | succ k ih =>
      intro q hq h
      rw [Function.iterate_succ_apply] at h
      have h' := ih (L.next q) (by rw [L.loop_next, hq]) h
      exact (hEV _ (by rw [L.loop_next, hq]) h').isTopE_symm
  intro p hp
  obtain ⟨k, hk⟩ := L.exists_iterate p p₀ (by rw [hp, hp₀])
  have := hback k p hp (hk.symm ▸ ⟨hp₀ ▸ hg, fun q _ hq => htop q hq⟩)
  exact ⟨this, hEV p hp this⟩

omit [DecidableEq Ed] [DecidableEq Ve] in
/-- If there are fewer highest traversals than highest starts and loops together, some loop has
only highest ones. -/
theorem exists_all_top {R : Finset S} {k : ℕ}
    (h : (L.topE R).card ≤ (L.topV R).card + k) (avoid : Finset S) (hav : avoid.card + k < R.card) :
    ∃ g ∈ R, g ∉ avoid ∧ ∀ p, L.loop p = g → L.IsTopE R p ∧ L.IsTopV R p := by
  classical
  by_contra! hno
  have hlt : ∀ g ∈ R \ avoid, ((L.topV R).filter (L.loop · = g)).card + 1 ≤
      ((L.topE R).filter (L.loop · = g)).card := fun g hg => by
    obtain ⟨hg, hga⟩ := mem_sdiff.1 hg
    by_contra! hc
    obtain ⟨p, hp, hp'⟩ := hno g hg hga
    obtain ⟨h₁, h₂⟩ := forall_top_of_card_le hg (by omega) p hp
    exact hp' h₁ h₂
  have hE : (L.topE R).card = ∑ g ∈ R, ((L.topE R).filter (L.loop · = g)).card :=
    card_eq_sum_card_fiberwise fun p hp => by
      simp only [topE, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact hp.1
  have hV : (L.topV R).card = ∑ g ∈ R, ((L.topV R).filter (L.loop · = g)).card :=
    card_eq_sum_card_fiberwise fun p hp => by
      simp only [topV, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact hp.1
  rw [← sum_sdiff (inter_subset_left : R ∩ avoid ⊆ R), sdiff_inter_self_left] at hE hV
  have h₁ := sum_le_sum hlt
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h₁
  have h₂ : ∑ g ∈ R ∩ avoid, ((L.topV R).filter (L.loop · = g)).card ≤
      ∑ g ∈ R ∩ avoid, ((L.topE R).filter (L.loop · = g)).card :=
    sum_le_sum fun g _ => card_le_card (filter_subset_filter _ (topV_subset_topE R))
  have h₃ : R.card ≤ (R \ avoid).card + avoid.card := by
    have := card_sdiff_add_card (s := R) (t := avoid)
    have := card_le_card (subset_union_left : R ⊆ R ∪ avoid)
    omega
  omega

end Finite

section Parents

variable [Fintype Ve] (L)

/-- The vertices that are joined to `Rt` by at most `n` edges from `Ed'`. -/
def Reach (Ed' : Finset Ed) (Rt : Finset Ve) : ℕ → Ve → Prop
  | 0, x => x ∈ Rt
  | n + 1, x => Reach Ed' Rt n x ∨
      ∃ e ∈ Ed', ∃ b, Reach Ed' Rt n (L.ends e (!b)) ∧ L.ends e b = x

variable {L}

omit [Fintype Ve] in
/-- **Parents.**  Towards a non-empty set of roots each vertex outside it has an edge to a vertex
of lower level, and different vertices have different ones. -/
theorem exists_parent [Nonempty Ed] {Ed' : Finset Ed}
    (hconn : ∀ x y, Relation.ReflTransGen (L.Adj Ed') x y) {Rt : Finset Ve} (hRt : Rt.Nonempty) :
    ∃ (d : Ve → ℕ) (par : Ve → Ed), (∀ x ∉ Rt, par x ∈ Ed' ∧ ∃ b, L.ends (par x) b = x ∧
        d (L.ends (par x) (!b)) < d x) ∧ Set.InjOn par {x | x ∉ Rt} := by
  classical
  obtain ⟨r, hr⟩ := hRt
  have hreach : ∀ x, ∃ n, L.Reach Ed' Rt n x := fun x => by
    induction hconn r x with
    | refl => exact ⟨0, hr⟩
    | tail _ hadj ih =>
      obtain ⟨e, he, b, h₁, h₂⟩ := hadj
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .inr ⟨e, he, b, h₁.symm ▸ hn, h₂⟩⟩
  let d : Ve → ℕ := fun x => Nat.find (hreach x)
  have hpar : ∀ x, ∃ e, x ∉ Rt → e ∈ Ed' ∧ ∃ b, L.ends e b = x ∧ d (L.ends e (!b)) < d x := by
    intro x
    by_cases hx : x ∈ Rt
    · exact ⟨Classical.arbitrary Ed, fun h => absurd hx h⟩
    have hspec := Nat.find_spec (hreach x)
    cases hn : Nat.find (hreach x) with
    | zero => rw [hn] at hspec; exact absurd hspec hx
    | succ n =>
      rw [hn] at hspec
      rcases hspec with h | ⟨e, he, b, h₁, h₂⟩
      · exact absurd (Nat.find_min' (hreach x) h) (by omega)
      · refine ⟨e, fun _ => ⟨he, b, h₂, ?_⟩⟩
        have : d (L.ends e (!b)) ≤ n := Nat.find_min' _ h₁
        show _ < Nat.find (hreach x)
        omega
  choose par hpar using hpar
  refine ⟨d, par, hpar, fun x hx y hy hxy => ?_⟩
  obtain ⟨-, b, hb, hlt⟩ := hpar x hx
  obtain ⟨-, c, hc, hlt'⟩ := hpar y hy
  rw [← hxy] at hc hlt'
  by_cases hbc : c = b
  · rw [← hb, ← hc, hbc]
  · obtain rfl : c = !b := by revert hbc; cases b <;> cases c <;> simp
    rw [hc] at hlt
    rw [Bool.not_not, hb] at hlt'
    omega

end Parents

namespace Admissible

variable [Fintype P] [Fintype Ve] [DecidableEq S] [DecidableEq Ed] [DecidableEq Ve]
  {R : Finset S} {Ed' : Finset Ed}

omit [Fintype P] [DecidableEq S] [DecidableEq Ed] [DecidableEq Ve] in
/-- The dual family is admissible in the same cases. -/
theorem dual (h : L.Admissible R Ed') : L.dual.Admissible R Ed' :=
  ⟨h.mem, h.connects, h.card_le⟩

/-- The basic count of highest traversals. -/
theorem card_topE_add_one_le (h : L.Admissible R Ed') (hR : R.Nonempty) :
    (L.topE R).card + 1 ≤ (L.topV R).card + R.card := by
  obtain ⟨g, hg⟩ := hR
  obtain ⟨p₀, hp₀⟩ := L.loop_surjective g
  have : Nonempty Ed := ⟨L.edge p₀⟩
  obtain ⟨d, par, hpar, hinj⟩ := exists_parent h.connects (Rt := L.coveredV R)
    ⟨L.vert p₀, mem_image_of_mem _ (mem_positions.2 (hp₀ ▸ hg))⟩
  have hsub : (univ \ L.coveredV R).image par ⊆ Ed' \ L.coveredE R := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    have hx' : x ∉ L.coveredV R := (mem_sdiff.1 hx).2
    obtain ⟨he', b, hb, -⟩ := hpar x hx'
    refine mem_sdiff.2 ⟨he', fun hc => hx' ?_⟩
    obtain ⟨q, hq, hqe⟩ := mem_image.1 hc
    rw [← hb, ← hqe]
    by_cases hbd : b = L.dir q
    · exact mem_image.2 ⟨L.next q, mem_positions.2 (by rw [L.loop_next]; exact mem_positions.1 hq),
        by rw [hbd, L.ends_finish]⟩
    · obtain rfl : b = !L.dir q := by revert hbd; cases b <;> cases L.dir q <;> simp
      exact mem_image.2 ⟨q, hq, (L.ends_start q).symm⟩
  have h₁ := card_le_card hsub
  rw [card_image_of_injOn (hinj.mono fun x hx => (mem_sdiff.1 (mem_coe.1 hx)).2),
    card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 he
      exact h.mem q (mem_positions.1 hq)), card_univ] at h₁
  have h₂ : (L.coveredE R).card ≤ Ed'.card := card_le_card fun e he => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact h.mem q (mem_positions.1 hq)
  have h₃ := card_le_univ (L.coveredV R)
  have h₄ : (L.coveredV R).card ≤ (L.coveredV R \ L.special).card + L.special.card := by
    rw [card_sdiff_add_card]; exact card_le_card subset_union_left
  have h₅ := h.card_le
  rw [L.card_topE R, L.card_topV R]
  omega

/-- **A private traversal.** -/
theorem exists_private (h : L.Admissible R Ed') (hR : R.Nonempty) :
    ∃ p, L.loop p ∈ R ∧ L.IsPrivate R p := by
  have hc := h.card_topE_add_one_le hR
  obtain ⟨g, hg, -, hall⟩ := exists_all_top (L := L) (R := R) (k := R.card - 1)
    (by omega) ∅ (by have := hR.card_pos; simp; omega)
  obtain ⟨p, hp, hbot⟩ := L.exists_bot g
  exact ⟨p, hp ▸ hg, fun q hq hqe =>
    L.antisymmE q p hqe ((hall p hp).1.2 q hq hqe) (hbot q hqe)⟩

/-- **A private traversal away from a given loop.** -/
theorem exists_private_ne (h : L.Admissible R Ed') {f r : S} (hr : r ∈ R) (hrf : r ≠ f) :
    ∃ p, L.loop p ∈ R ∧ L.loop p ≠ f ∧ L.IsPrivate R p := by
  classical
  by_contra! hno
  have hR : R.Nonempty := ⟨r, hr⟩
  have hside : ∀ M : LoopSystem S P Ed Ve, M.Admissible R Ed' → M.loop = L.loop → M.edge = L.edge →
      ∀ g ∈ R, (∀ p, M.loop p = g → M.IsTopE R p ∧ M.IsTopV R p) → g = f := by
    intro M _ hl he g hg hall
    by_contra hgf
    obtain ⟨p, hp, hbot⟩ := M.exists_bot g
    rw [hl] at hp
    have hp' : L.loop p ∈ R ∧ L.loop p ≠ f := hp.symm ▸ ⟨hg, hgf⟩
    refine hno p hp'.1 hp'.2 fun q hq hqe => ?_
    rw [← he] at hqe
    exact M.antisymmE q p hqe ((hall p (by rw [hl, hp])).1.2 q (by rwa [hl]) hqe) (hbot q hqe)
  have hpos : 0 < R.card := hR.card_pos
  obtain ⟨g₁, hg₁, -, hall₁⟩ := exists_all_top (L := L) (R := R) (k := R.card - 1)
    (by have := h.card_topE_add_one_le hR; omega) ∅ (by simp; omega)
  obtain rfl := hside L h rfl rfl g₁ hg₁ hall₁
  obtain ⟨g₂, hg₂, -, hall₂⟩ := exists_all_top (L := L.dual) (R := R) (k := R.card - 1)
    (by have := h.dual.card_topE_add_one_le hR; omega) ∅ (by simp; omega)
  obtain rfl := hside L.dual h.dual rfl rfl g₂ hg₂ hall₂
  -- Every traversal on the loop `g₂` is alone on its edge and at its vertex.
  set R₀ := R.erase g₂ with hR₀
  have hpureE : ∀ p, L.loop p = g₂ → ∀ q, L.loop q ∈ R → L.edge q = L.edge p → q = p :=
    fun p hp q hq hqe =>
      L.antisymmE q p hqe ((hall₁ p hp).1.2 q hq hqe) ((hall₂ p hp).1.2 q hq hqe)
  have hpureV : ∀ p, L.loop p = g₂ → L.vert p ∉ L.special ∧
      ∀ q, L.loop q ∈ R → L.vert q = L.vert p → q = p := fun p hp => by
    obtain ⟨-, hs, hmax⟩ := (hall₁ p hp).2
    exact ⟨hs, fun q hq hqv =>
      L.antisymmV q p hqv (hqv ▸ hs) (hmax q hq hqv) ((hall₂ p hp).2.2.2 q hq hqv)⟩
  set Pf := L.positions {g₂} with hPf
  have hPf' : ∀ p, p ∈ Pf ↔ L.loop p = g₂ := fun p => by simp [hPf, mem_positions]
  have hEf : (Pf.image L.edge).card = Pf.card := card_image_of_injOn fun p hp q hq hpq =>
    hpureE q ((hPf' q).1 hq) p (((hPf' p).1 hp).symm ▸ hg₁) hpq
  have hVf : (Pf.image L.vert).card = Pf.card := card_image_of_injOn fun p hp q hq hpq =>
    (hpureV q ((hPf' q).1 hq)).2 p (((hPf' p).1 hp).symm ▸ hg₁) hpq
  have hVdisj : Disjoint (L.coveredV R₀) (Pf.image L.vert) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    obtain ⟨p, hp, hpv⟩ := mem_image.1 hx'
    obtain ⟨hne, hqR⟩ := mem_erase.1 (mem_positions.1 hq)
    obtain rfl := (hpureV p ((hPf' p).1 hp)).2 q hqR hpv.symm
    exact hne ((hPf' q).1 hp)
  obtain ⟨pr, hpr⟩ := L.loop_surjective r
  have : Nonempty Ed := ⟨L.edge pr⟩
  obtain ⟨d, par, hpar, hinj⟩ := exists_parent h.connects (Rt := L.coveredV R₀)
    ⟨L.vert pr, mem_image_of_mem _ (mem_positions.2 (hpr.symm ▸ mem_erase.2 ⟨hrf, hr⟩))⟩
  have hmemV : ∀ q, L.loop q ∈ R₀ → ∀ b, L.ends (L.edge q) b ∈ L.coveredV R₀ := fun q hq b => by
    by_cases hbd : b = L.dir q
    · exact mem_image.2 ⟨L.next q, mem_positions.2 (by rwa [L.loop_next]),
        by rw [hbd, L.ends_finish]⟩
    · obtain rfl : b = !L.dir q := by revert hbd; cases b <;> cases L.dir q <;> simp
      exact mem_image.2 ⟨q, mem_positions.2 hq, (L.ends_start q).symm⟩
  have hends : ∀ e ∈ Pf.image L.edge, ∀ b, L.ends e b ∈ Pf.image L.vert := fun e he b => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    by_cases hbd : b = L.dir p
    · exact mem_image.2 ⟨L.next p, (hPf' _).2 (by rw [L.loop_next]; exact (hPf' p).1 hp),
        by rw [hbd, L.ends_finish]⟩
    · obtain rfl : b = !L.dir p := by revert hbd; cases b <;> cases L.dir p <;> simp
      exact mem_image.2 ⟨p, hp, (L.ends_start p).symm⟩
  set X := univ \ L.coveredV R₀ with hX
  have hXmem : ∀ x, x ∈ X ↔ x ∉ L.coveredV R₀ := fun x => by simp [hX]
  have hmiss : ∃ e ∈ Pf.image L.edge, e ∉ X.image par := by
    by_contra! hsub
    obtain ⟨p₀, hp₀⟩ := L.loop_surjective g₂
    obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (Pf.image L.vert) d
      ⟨L.vert p₀, mem_image_of_mem _ ((hPf' _).2 hp₀)⟩
    have hle : (Pf.image L.edge).card ≤ ((Pf.image L.vert).erase x₀).card := by
      refine (card_le_card (t := ((Pf.image L.vert).erase x₀).image par) fun e he => ?_).trans
        card_image_le
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsub e he)
      obtain ⟨-, b, hb, hlt⟩ := hpar x ((hXmem x).1 hx)
      have hxV : x ∈ Pf.image L.vert := hb ▸ hends _ he b
      refine mem_image_of_mem _ (mem_erase.2 ⟨fun hxx => ?_, hxV⟩)
      have := hmin _ (hends _ he (!b))
      subst hxx
      omega
    rw [card_erase_of_mem hx₀] at hle
    have : 0 < (Pf.image L.vert).card := card_pos.2 ⟨x₀, hx₀⟩
    omega
  obtain ⟨e₀, he₀, he₀'⟩ := hmiss
  have hsubE : L.coveredE R₀ ⊆ Ed' := fun e he => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact h.mem q (mem_erase.1 (mem_positions.1 hq)).2
  have h₁ : (X.image par).card + 1 ≤ (Ed' \ L.coveredE R₀).card := by
    rw [← card_insert_of_notMem he₀']
    refine card_le_card (insert_subset_iff.2 ⟨mem_sdiff.2 ⟨?_, fun hc => ?_⟩, fun e he => ?_⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he₀
      exact h.mem p (((hPf' p).1 hp).symm ▸ hg₁)
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he₀
      obtain ⟨q, hq, hqe⟩ := mem_image.1 hc
      obtain ⟨hne, hqR⟩ := mem_erase.1 (mem_positions.1 hq)
      obtain rfl := hpureE p ((hPf' p).1 hp) q hqR hqe
      exact hne ((hPf' q).1 hp)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨he', b, hb, -⟩ := hpar x ((hXmem x).1 hx)
      refine mem_sdiff.2 ⟨he', fun hc => ?_⟩
      obtain ⟨q, hq, hqe⟩ := mem_image.1 hc
      exact (hXmem x).1 hx (hb ▸ hqe ▸ hmemV q (mem_positions.1 hq) b)
  rw [card_image_of_injOn (hinj.mono fun x hx => (hXmem x).1 (mem_coe.1 hx)), hX,
    card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset hsubE, card_univ] at h₁
  have h₂ : (L.topE R).card ≤ (L.coveredE R₀).card + Pf.card := by
    rw [L.card_topE R, ← hEf]
    refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    by_cases hqf : L.loop q = g₂
    · exact mem_union_right _ (mem_image_of_mem _ ((hPf' q).2 hqf))
    · exact mem_union_left _
        (mem_image_of_mem _ (mem_positions.2 (mem_erase.2 ⟨hqf, mem_positions.1 hq⟩)))
  have h₃ : (L.coveredV R₀ \ L.special).card + Pf.card ≤ (L.topV R).card := by
    rw [L.card_topV R, ← hVf, ← card_union_of_disjoint (hVdisj.mono_left sdiff_subset)]
    refine card_le_card (union_subset (sdiff_subset_sdiff
      (image_subset_image fun q hq => mem_positions.2 (mem_erase.1 (mem_positions.1 hq)).2) subset_rfl)
      fun x hx => ?_)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact mem_sdiff.2 ⟨mem_image_of_mem _ (mem_positions.2 (((hPf' p).1 hp).symm ▸ hg₁)),
      (hpureV p ((hPf' p).1 hp)).1⟩
  have h₄ : (L.coveredV R₀).card ≤ (L.coveredV R₀ \ L.special).card + L.special.card := by
    rw [card_sdiff_add_card]; exact card_le_card subset_union_left
  have h₅ := h.card_le
  have h₆ := card_le_univ (L.coveredV R₀)
  have h₇ := card_le_card hsubE
  have hR1 : 1 < R.card := one_lt_card.2 ⟨r, hr, g₂, hg₁, hrf⟩
  obtain ⟨g₃, hg₃, hne, hall₃⟩ := exists_all_top (L := L) (R := R) (k := R.card - 2)
    (by omega) {g₂} (by simp; omega)
  exact (notMem_singleton.1 hne) (hside L h rfl rfl g₃ hg₃ hall₃)

omit [Fintype P] [DecidableEq Ve] in
/-- Removing the edge of a private traversal. -/
theorem erase (h : L.Admissible R Ed') {p : P} (hp : L.loop p ∈ R) (hpr : L.IsPrivate R p) :
    L.Admissible (R.erase (L.loop p)) (Ed'.erase (L.edge p)) where
  mem q hq := by
    obtain ⟨hne, hqR⟩ := mem_erase.1 hq
    exact mem_erase.2 ⟨fun he => hne (by rw [hpr q hqR he]), h.mem q hqR⟩
  connects := by
    classical
    have hstep : ∀ q, L.loop q = L.loop p → q ≠ p → L.Adj (Ed'.erase (L.edge p)) (L.vert q)
        (L.vert (L.next q)) := fun q hq hqp =>
      ⟨L.edge q, mem_erase.2 ⟨fun he => hqp (hpr q (hq ▸ hp) he), h.mem q (hq ▸ hp)⟩, L.dir q,
        L.ends_start q, L.ends_finish q⟩
    have hex : ∃ k, L.next^[k] (L.next p) = p := L.exists_iterate _ _ (L.loop_next p)
    have hchain : ∀ j, j ≤ Nat.find hex → Relation.ReflTransGen (L.Adj (Ed'.erase (L.edge p)))
        (L.vert (L.next p)) (L.vert (L.next^[j] (L.next p))) := by
      intro j
      induction j with
      | zero => exact fun _ => .refl
      | succ j ih =>
        intro hj
        refine (ih (by omega)).tail ?_
        rw [Function.iterate_succ_apply']
        exact hstep _ (by rw [loop_iterate, L.loop_next]) (Nat.find_min hex (by omega))
    have h₁ := hchain _ le_rfl
    rw [Nat.find_spec hex] at h₁
    have hsymm : ∀ x y, L.Adj (Ed'.erase (L.edge p)) x y → L.Adj (Ed'.erase (L.edge p)) y x := by
      rintro x y ⟨e, he, b, hx, hy⟩
      exact ⟨e, he, !b, by rw [Bool.not_not, hy], hx⟩
    have h₂ : Relation.ReflTransGen (L.Adj (Ed'.erase (L.edge p)))
        (L.vert p) (L.vert (L.next p)) := by
      clear hchain
      generalize L.vert p = y at h₁
      induction h₁ with
      | refl => exact .refl
      | tail _ hadj ih => exact .head (hsymm _ _ hadj) ih
    have key : ∀ x y, L.Adj Ed' x y →
        Relation.ReflTransGen (L.Adj (Ed'.erase (L.edge p))) x y := by
      rintro x y ⟨e, he, b, rfl, rfl⟩
      by_cases hep : e = L.edge p
      · subst hep
        by_cases hbd : b = L.dir p
        · rw [hbd, L.ends_start, L.ends_finish]
          exact h₂
        · obtain rfl : b = !L.dir p := by revert hbd; cases b <;> cases L.dir p <;> simp
          rw [Bool.not_not, L.ends_start, L.ends_finish]
          exact h₁
      · exact .single ⟨e, mem_erase.2 ⟨hep, he⟩, b, rfl, rfl⟩
    intro x y
    induction h.connects x y with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.trans (key _ _ hadj)
  card_le := by
    rw [card_erase_of_mem (h.mem p hp), card_erase_of_mem hp]
    have := h.card_le
    have := card_pos.2 ⟨_, h.mem p hp⟩
    have := card_pos.2 ⟨_, hp⟩
    omega

omit [Fintype P] [DecidableEq Ve] in
/-- Adding a loop together with one new edge. -/
theorem insert (h : L.Admissible R Ed') {f : S} (hf : f ∉ R) {e : Ed} (he : e ∉ Ed')
    (hmem : ∀ p, L.loop p = f → L.edge p ∈ Insert.insert e Ed') :
    L.Admissible (Insert.insert f R) (Insert.insert e Ed') where
  mem p hp := by
    rcases mem_insert.1 hp with hp | hp
    exacts [hmem p hp, mem_insert_of_mem (h.mem p hp)]
  connects x y := by
    induction h.connects x y with
    | refl => exact .refl
    | tail _ hadj ih =>
      obtain ⟨e', he', b, hx, hy⟩ := hadj
      exact ih.tail ⟨e', mem_insert_of_mem he', b, hx, hy⟩
  card_le := by
    rw [card_insert_of_notMem hf, card_insert_of_notMem he]
    have := h.card_le
    omega

omit [Fintype P] [DecidableEq S] [DecidableEq Ed] in
/-- Without loops there is no special vertex. -/
theorem special_eq_empty_of_empty [Nonempty Ed] (h : L.Admissible ∅ Ed') [Nonempty Ve] :
    L.special = ∅ ∧ Ed'.card + 1 = Fintype.card Ve := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Ve›
  obtain ⟨d, par, hpar, hinj⟩ := exists_parent h.connects (Rt := {x₀}) (singleton_nonempty _)
  have h₁ : (univ \ {x₀} : Finset Ve).card ≤ Ed'.card :=
    card_le_card_of_injOn par (fun x hx => (hpar x (mem_sdiff.1 (mem_coe.1 hx)).2).1)
      (hinj.mono fun x hx => (mem_sdiff.1 (mem_coe.1 hx)).2)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_singleton] at h₁
  have h₂ := h.card_le
  rw [card_empty] at h₂
  exact ⟨card_eq_zero.1 (by omega), by omega⟩

/-- **No vertex is special.** -/
theorem special_eq_empty [Nonempty Ed] [Nonempty Ve] (h : L.Admissible R Ed') :
    L.special = ∅ := by
  induction R using Finset.strongInduction generalizing Ed' with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exact h.special_eq_empty_of_empty.1
    · obtain ⟨p, hp, hpr⟩ := h.exists_private hR
      exact ih _ (erase_ssubset hp) (h.erase hp hpr)

omit [Fintype P] [DecidableEq S] in
/-- Without loops the edges are those of a forest. -/
theorem exists_forest [Nonempty Ed] (h : L.Admissible ∅ Ed') (x : Ve) :
    ∃ F : EdgeForest Ed (Ve ⊕ Ed × Bool), ∀ e ∈ Ed', ∀ b, F.ends e b = .inl (L.ends e b) := by
  classical
  have : Nonempty Ve := ⟨x⟩
  obtain ⟨d, par, hpar, hinj⟩ := exists_parent h.connects (Rt := {x}) (singleton_nonempty _)
  have hinj' : Set.InjOn par ↑(univ \ {x} : Finset Ve) :=
    hinj.mono fun z hz => (mem_sdiff.1 (mem_coe.1 hz)).2
  have himg : (univ \ {x}).image par = Ed' := by
    refine eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      exact (hpar z (mem_sdiff.1 hz).2).1
    · rw [card_image_of_injOn hinj', card_sdiff_of_subset (subset_univ _), card_univ,
        card_singleton]
      have := h.special_eq_empty_of_empty.2
      omega
  have hchild : ∀ e ∈ Ed', ∃ b, L.ends e b ∉ ({x} : Finset Ve) ∧ par (L.ends e b) = e ∧
      d (L.ends e (!b)) < d (L.ends e b) := fun e he => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (himg.symm ▸ he)
    obtain ⟨-, b, hb, hlt⟩ := hpar z (mem_sdiff.1 hz).2
    exact ⟨b, by rw [hb]; exact (mem_sdiff.1 hz).2, by rw [hb], by rw [hb]; exact hlt⟩
  choose! side hside using hchild
  -- The step towards the root.
  let up : Ve → Ve := fun z => if z = x then z else L.ends (par z) (!side (par z))
  have hup : ∀ e ∈ Ed', up (L.ends e (side e)) = L.ends e (!side e) := fun e he => by
    simp only [up]
    rw [if_neg (fun h' => (hside e he).1 (mem_singleton.2 h')), (hside e he).2.1]
  have hup_le : ∀ z, d (up z) ≤ d z := fun z => by
    by_cases hz : z = x
    · simp [up, hz]
    · obtain ⟨he, b, hb, hlt⟩ := hpar z (by simpa using hz)
      obtain ⟨hs₁, hs₂, hs₃⟩ := hside _ he
      have hzs : L.ends (par z) (side (par z)) = z :=
        hinj (by simpa using hs₁) (by simpa using hz) hs₂
      simp only [up, if_neg hz]
      exact le_of_lt (hs₃.trans_le (le_of_eq (congrArg d hzs)))
  let Anc : Ve → Ve → Prop := fun z w => ∃ k : ℕ, up^[k] w = z
  have hanc : ∀ z w, w ≠ z → (Anc z w ↔ Anc z (up w)) := fun z w hwz => by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact absurd hk hwz
      | succ k => exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
  let F : EdgeForest Ed (Ve ⊕ Ed × Bool) :=
    { ends := fun e b => if e ∈ Ed' then .inl (L.ends e b) else .inr (e, b)
      colour := fun e z => Sum.elim
        (fun w => if e ∈ Ed' then decide (Anc (L.ends e (side e)) w) == side e else false)
        (fun fc => if fc.1 = e then fc.2 else false) z
      colour_self := fun e b => by
        by_cases he : e ∈ Ed'
        · simp only [if_pos he, Sum.elim_inl]
          by_cases hb : b = side e
          · subst hb
            simp [Anc, show ∃ k : ℕ, up^[k] (L.ends e (side e)) = L.ends e (side e) from ⟨0, rfl⟩]
          · obtain rfl : b = !side e := by revert hb; cases b <;> cases side e <;> simp
            have hnot : ¬ Anc (L.ends e (side e)) (L.ends e (!side e)) := by
              rintro ⟨k, hk⟩
              have hle : ∀ (k : ℕ) w, d (up^[k] w) ≤ d w := fun k => by
                induction k with
                | zero => exact fun _ => le_rfl
                | succ k ih =>
                  intro w
                  rw [Function.iterate_succ_apply]
                  exact (ih _).trans (hup_le w)
              have := hle k (L.ends e (!side e))
              rw [hk] at this
              exact absurd (hside e he).2.2 (not_lt.2 this)
            simp [hnot]
        · simp [he]
      colour_other := fun e f hfe b => by
        by_cases hf : f ∈ Ed'
        · simp only [if_pos hf, Sum.elim_inl]
          by_cases he : e ∈ Ed'
          · simp only [if_pos he]
            have hne : L.ends f (side f) ≠ L.ends e (side e) := fun heq => hfe (by
              rw [← (hside f hf).2.1, heq, (hside e he).2.1])
            have hiff := hanc _ _ hne
            rw [hup f hf] at hiff
            by_cases hb : b = side f
            · subst hb; simp [hiff]
            · obtain rfl : b = !side f := by revert hb; cases b <;> cases side f <;> simp
              simp [hiff]
          · simp [he]
        · simp [hf, hfe] }
  exact ⟨F, fun e he b => if_pos he⟩

omit [Fintype P] [DecidableEq S] in
/-- **Without loops the edges form a tree**: reduced walks with the same ends are equal. -/
theorem walk_eq (h : L.Admissible ∅ Ed') {x y : Ve} {l m : List (Ed × Bool)}
    (hl : IsEdgeWalk L.ends x l y) (hlE : ∀ s ∈ l, s.1 ∈ Ed')
    (hlr : l.IsChain fun s t => t ≠ (s.1, !s.2))
    (hm : IsEdgeWalk L.ends x m y) (hmE : ∀ s ∈ m, s.1 ∈ Ed')
    (hmr : m.IsChain fun s t => t ≠ (s.1, !s.2)) : l = m := by
  classical
  rcases isEmpty_or_nonempty Ed with hEd | hEd
  · exact (List.eq_nil_iff_forall_not_mem.2 fun s _ => hEd.elim s.1).trans
      (List.eq_nil_iff_forall_not_mem.2 fun s _ => hEd.elim s.1).symm
  have : Nonempty Ve := ⟨x⟩
  obtain ⟨F, hF⟩ := h.exists_forest x
  have hlift : ∀ {z w : Ve} {k : List (Ed × Bool)}, IsEdgeWalk L.ends z k w →
      (∀ s ∈ k, s.1 ∈ Ed') → IsEdgeWalk F.ends (.inl z) k (.inl w) := by
    intro z w k
    induction k generalizing z with
    | nil => intro hz _; exact congrArg Sum.inl hz
    | cons s k ih =>
      intro hz hs
      have hs₁ := hs s List.mem_cons_self
      have hk := ih hz.2 (fun t ht => hs t (List.mem_cons_of_mem _ ht))
      exact ⟨by rw [hF _ hs₁, hz.1], by rw [hF _ hs₁]; exact hk⟩
  have hred : ∀ {z w : Ve} {k : List (Ed × Bool)}, IsEdgeWalk L.ends z k w →
      (∀ s ∈ k, s.1 ∈ Ed') → (k.IsChain fun s t => t ≠ (s.1, !s.2)) → IsReducedWalk k := by
    intro z w k
    induction k generalizing z with
    | nil => intro _ _ _; exact List.isChain_nil
    | cons s k ih =>
      intro hz hs hc
      cases k with
      | nil => exact List.isChain_singleton _
      | cons t k =>
        obtain ⟨hst, hc'⟩ := List.isChain_cons_cons.1 hc
        refine List.isChain_cons_cons.2
          ⟨fun heq => ?_, ih hz.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hc'⟩
        obtain ⟨e, b⟩ := s
        obtain ⟨e', c⟩ := t
        change e = e' at heq
        subst heq
        have hloop : L.ends e (!c) = L.ends e b := hz.2.1
        have hbc : b = c := by
          revert hst; cases b <;> cases c <;> simp
        subst hbc
        have he := hs (e, b) List.mem_cons_self
        have hcol := congrArg (fun z => F.colour e (Sum.inl z)) hloop
        simp only [← hF e he, F.colour_self] at hcol
        simp at hcol
  exact F.eq_of_nodup (hlift hl hlE) (F.nodup_of_isReducedWalk (hlift hl hlE) (hred hl hlE hlr))
    (hlift hm hmE) (F.nodup_of_isReducedWalk (hlift hm hmE) (hred hm hmE hmr))

end Admissible

end LoopSystem

end TreeSpelling
