/-
Layouts of actions on graphs are lifts of the quotient graph.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Layout
import Canon.Lemmas.Links3.Proofs.GroupTheory.GraphGroups
import Canon.Published3.BassSerre.QuotientLift

/-!
# Lifts of the quotient graph

The proofs describe an action on a graph by a layout: chosen positions of the vertices of the
quotient graph, elements for its darts, and a rooted spanning tree.  If the group acts by
automorphisms of the graph, this is a lift of the quotient graph, and every lift over a maximal tree
comes from a layout.  The graph of groups of a layout is the quotient graph of groups.

## Main definitions and results

* `Published3.Links.QuotientLift.quotientLift`: the lift of a layout.
* `Published3.Links.QuotientLift.exists_layout`: the layout of a lift.
* `Published3.Links.QuotientLift.graph_eq`: the graphs of groups.
-/

namespace Published3.Links.QuotientLift

open LowDimensionalTopology.GraphGroup MulAction Published3.BassSerre

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {A : SimpleGraph X} {V D : Type}
  (L : Layout G A V D) {O : Set D}

/-- The edges of the spanning tree of a layout, with the directions of the darts in `O`. -/
def tree (O : Set D) : Set O :=
  {e | ∃ v h, L.parent v h = e ∨ L.parent v h = L.rev e}

/-- **A layout is a lift of the quotient graph**, if the group acts by automorphisms: the positions
are the chosen vertices, and the elements of the darts are those of the edges. -/
def quotientLift (hO : ∀ d, L.rev d ∈ O ↔ d ∉ O)
    (hA : ∀ (g : G) {x y : X}, A.Adj x y → A.Adj (g • x) (g • y)) :
    QuotientLift G A (fun e : O => L.src e) (fun e : O => L.src (L.rev e)) (tree L O) where
  vertex := L.pos
  γ e := L.elem e
  existsUnique_vertex x := by
    obtain ⟨v, g, rfl⟩ := L.pos_cover x
    refine ⟨v, mem_orbit _ g, fun w ⟨h, hw⟩ => L.pos_inj w v (g⁻¹ * h) ?_⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact hw
  adj_iff x y := by
    constructor
    · intro h
      obtain ⟨v, g, rfl⟩ := L.pos_cover x
      obtain ⟨d, rfl, k, hk, hd⟩ := L.dart_cover v (g⁻¹ • y) (by simpa using hA g⁻¹ h)
      rw [eq_inv_smul_iff] at hd
      by_cases hdO : d ∈ O
      · exact ⟨⟨d, hdO⟩, g * k, by simp only [mul_smul, hk, hd]⟩
      · refine ⟨⟨L.rev d, (hO d).2 hdO⟩, g * k * L.elem d, ?_⟩
        simp only [mul_smul, hd, L.elem_rev, L.rev_rev, smul_inv_smul, hk]
        exact Sym2.eq_swap
    · rintro ⟨e, g, h⟩
      have h1 := hA g (L.adj e)
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h1, h1.symm]
  edge_unique e e' g h := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := L.pos_inj _ _ _ h1
      exact ⟨Subtype.ext (L.dart_inj e e' g h3 (h1.trans (congrArg L.pos h3.symm)) h2), h1⟩
    · have h3 : ((L.elem e')⁻¹ * g) • L.pos (L.src e) = L.pos (L.src (L.rev e')) := by
        rw [mul_smul, h1, inv_smul_smul]
      have h4 := L.pos_inj _ _ _ h3
      have h5 := L.dart_inj e (L.rev e') _ h4 (h3.trans (congrArg L.pos h4.symm)) (by
        rw [mul_smul, h2, L.elem_rev, L.rev_rev])
      exact absurd e'.2 ((hO _).1 (h5 ▸ e.2))
  γ_eq_one := by
    rintro e ⟨v, h, he | he⟩
    · exact he ▸ L.elem_parent v h
    · rw [← inv_eq_one, ← L.elem_rev, ← he, L.elem_parent]

/-- **The graph of groups of a layout is the quotient graph of groups.** -/
theorem graph_eq {G : Type} [Group G] [MulAction G X] (L : Layout G A V D)
    (hO : ∀ d, L.rev d ∈ O ↔ d ∉ O)
    (hA : ∀ (g : G) {x y : X}, A.Adj x y → A.Adj (g • x) (g • y)) :
    GraphGroups.graph (Γ := L.graph) hO =
      (quotientLift L hO hA).graphOfGroups (GraphGroups.isMaximalTree_tree (Γ := L.graph) hO) :=
  rfl

/-! ### The layout of a lift -/

/-- If an action has a lift of the quotient graph, it is by automorphisms of the graph. -/
theorem adj_smul {Y E : Type*} {tail head : E → Y} {T : Set E} (Q : QuotientLift G A tail head T)
    (g : G) {x y : X} (h : A.Adj x y) : A.Adj (g • x) (g • y) := by
  obtain ⟨e, k, h⟩ := (Q.adj_iff x y).1 h
  exact (Q.adj_iff _ _).2 ⟨e, g * k, by simpa [mul_smul] using congrArg (Sym2.map (g • ·)) h⟩

/-- Steps from a point to all others give a rank that grows along one step to each of them. -/
theorem exists_rank {W : Type*} {r : W → W → Prop} {a : W} (h : ∀ v, Relation.ReflTransGen r a v) :
    ∃ rank : W → ℕ, ∀ v ≠ a, ∃ w, r w v ∧ rank w < rank v := by
  classical
  let S (n : ℕ) : Set W := (fun s => {v | ∃ w ∈ s, r w v})^[n] {a}
  have hS (v) : ∃ n, v ∈ S n := by
    induction h v with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by
        simp only [S, Function.iterate_succ_apply']
        exact ⟨_, hn, hbc⟩⟩
  refine ⟨fun v => Nat.find (hS v), fun v hv => ?_⟩
  have h1 := Nat.find_spec (hS v)
  cases hn : Nat.find (hS v) with
  | zero =>
    rw [hn] at h1
    exact absurd h1 hv
  | succ n =>
    rw [hn] at h1
    simp only [S, Function.iterate_succ_apply'] at h1
    obtain ⟨w, hw, hwv⟩ := h1
    exact ⟨w, hwv, ((Nat.find_min' (hS w) hw).trans_lt n.lt_succ_self).trans_eq hn.symm⟩

variable {Y E : Type} {tail head : E → Y} {T : Set E}

/-- **A lift of the quotient graph over a maximal tree comes from a layout.** Its darts are the
edges with a direction, and its spanning tree is the maximal tree. -/
theorem exists_layout (Q : QuotientLift G A tail head T) (hT : IsMaximalTree tail head T) :
    ∃ L : Layout G A Y (E × Bool), L.pos = Q.vertex ∧ (∀ x, L.rev x = (x.1, !x.2)) ∧
      ∀ e, L.src (e, true) = tail e ∧ L.src (e, false) = head e ∧ L.elem (e, true) = Q.γ e ∧
        (e ∈ T ↔ ∃ v h, (L.parent v h).1 = e) := by
  obtain ⟨⟨root⟩, hjoin, hbridge⟩ := isMaximalTree_iff.1 hT
  obtain ⟨rank, hrank⟩ := exists_rank (hjoin root)
  let src (x : E × Bool) : Y := cond x.2 (tail x.1) (head x.1)
  let elem (x : E × Bool) : G := cond x.2 (Q.γ x.1) (Q.γ x.1)⁻¹
  let k (x : E × Bool) : G := cond x.2 1 (Q.γ x.1)⁻¹
  have hpar (v) (hv : v ≠ root) :
      ∃ x : E × Bool, x.1 ∈ T ∧ src (x.1, !x.2) = v ∧ rank (src x) < rank v := by
    obtain ⟨w, ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hw⟩ := hrank v hv
    exacts [⟨(e, true), he, rfl, hw⟩, ⟨(e, false), he, rfl, hw⟩]
  choose parent hp1 hp2 hp3 using hpar
  have hs (x : E × Bool) : s(Q.vertex (src x), elem x • Q.vertex (src (x.1, !x.2))) =
      s(k x • Q.vertex (tail x.1), k x • Q.γ x.1 • Q.vertex (head x.1)) := by
    rcases x with ⟨e, _ | _⟩
    · simp [src, elem, k, Sym2.eq_swap]
    · simp [src, elem, k]
  have hinj (v w) (g : G) (h : g • Q.vertex v = Q.vertex w) : v = w :=
    (Q.existsUnique_vertex (Q.vertex w)).unique ⟨g, h⟩ (mem_orbit_self _)
  have hadj (x) : A.Adj (Q.vertex (src x)) (elem x • Q.vertex (src (x.1, !x.2))) :=
    (Q.adj_iff _ _).2 ⟨x.1, k x, hs x⟩
  let L : Layout G A Y (E × Bool) :=
    { pos := Q.vertex
      root := root
      rank := rank
      src := src
      rev := fun x => (x.1, !x.2)
      elem := elem
      parent := parent
      rev_rev := fun x => by simp
      rev_ne := fun x h => by simpa using congrArg Prod.snd h
      elem_rev := by rintro ⟨e, _ | _⟩ <;> simp [elem]
      src_rev_parent := hp2
      rank_parent := hp3
      elem_parent := fun v h => by
        have h1 := Q.γ_eq_one _ (hp1 v h)
        simp only [elem, h1, inv_one, Bool.cond_self]
      adj := hadj
      pos_inj := hinj
      pos_cover := fun x => by
        obtain ⟨v, ⟨g, hg⟩, -⟩ := Q.existsUnique_vertex x
        exact ⟨v, g, hg⟩
      dart_cover := fun v x h => by
        obtain ⟨e, g, h⟩ := (Q.adj_iff _ _).1 h
        rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · obtain rfl := hinj _ _ _ h1.symm
          exact ⟨(e, true), rfl, g, h1.symm, rfl⟩
        · rw [← mul_smul] at h1
          obtain rfl := hinj _ _ _ h1.symm
          exact ⟨(e, false), rfl, g * Q.γ e, h1.symm, by simp [elem, src, mul_smul]⟩
      dart_inj := fun d d' g h1 h2 h3 => by
        have h4 : s(g • k d • Q.vertex (tail d.1), g • k d • Q.γ d.1 • Q.vertex (head d.1)) =
            s(k d' • Q.vertex (tail d'.1), k d' • Q.γ d'.1 • Q.vertex (head d'.1)) := by
          rw [← hs d', ← h3, ← h1, ← h2]
          exact (congrArg (Sym2.map (g • ·)) (hs d)).symm
        obtain ⟨h5, h6⟩ := Q.edge_unique d.1 d'.1 ((k d')⁻¹ * g * k d) (by
          simpa [mul_smul] using congrArg (Sym2.map ((k d')⁻¹ • ·)) h4)
        obtain ⟨e, b⟩ := d
        obtain ⟨e', b'⟩ := d'
        obtain rfl : e = e' := h5
        have hloop (h : tail e = head e) : Q.γ e • Q.vertex (tail e) ≠ Q.vertex (tail e) :=
          fun h' => (hadj (e, true)).ne (h'.symm.trans (by rw [h]; rfl))
        cases b <;> cases b'
        · rfl
        · have h7 : g • Q.vertex (tail e) = Q.vertex (tail e) := by
            simpa only [src, cond_true, cond_false, show head e = tail e from h1] using h2
          refine absurd ?_ (hloop h1.symm)
          rw [← eq_inv_smul_iff]
          refine smul_left_cancel g (h7.trans ?_)
          simpa [k, mul_smul] using h6.symm
        · have h7 : g • Q.vertex (tail e) = Q.vertex (tail e) := h2
          exact absurd (by simpa [k, mul_smul, h7] using h6) (hloop h1)
        · rfl }
  refine ⟨L, rfl, fun _ => rfl, fun e => ⟨rfl, rfl, rfl, fun he => ?_, ?_⟩⟩
  · by_contra! hne
    have hr (v) : Joined tail head (T \ {e}) root v := by
      induction hn : rank v using Nat.strong_induction_on generalizing v with
      | _ n ih =>
        by_cases hv : v = root
        · exact hv ▸ .refl
        refine (ih _ (hn ▸ hp3 v hv) _ rfl).tail ⟨(parent v hv).1, ⟨hp1 v hv, hne v hv⟩, ?_⟩
        have h1 := hp2 v hv
        generalize parent v hv = x at h1 ⊢
        rcases x with ⟨e', _ | _⟩
        exacts [.inr ⟨h1, rfl⟩, .inl ⟨rfl, h1⟩]
    exact hbridge e he ((hr _).symm.trans (hr _))
  · rintro ⟨v, h, rfl⟩
    exact hp1 v h

end Published3.Links.QuotientLift
