/-
The normal form theorem for graphs of groups.
-/
import Canon.Lemmas.Links3.BassSerre.Step
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The normal form theorem

`Published3.BassSerre.existsUnique_normalWord`: every element of the fundamental group of a graph of
groups is the value of exactly one normal word from a given vertex to another one.

A normal word gives a path without backtracking in the Bass–Serre tree, and its length is the
distance between the ends.
-/

universe u

namespace Published3.BassSerre

theorem dist_or {V : Type*} {X : SimpleGraph V} (hX : X.IsTree) {a b : V} (h : X.Adj a b) (z : V) :
    X.dist a z = X.dist b z + 1 ∨ X.dist b z = X.dist a z + 1 := by
  rw [SimpleGraph.dist_comm (u := a), SimpleGraph.dist_comm (u := b)]
  exact hX.dist_eq_dist_add_one_of_adj z h

/-- In a tree only one neighbour of a vertex `a` is nearer to another vertex `z`. -/
theorem eq_of_dist {V : Type*} {X : SimpleGraph V} (hX : X.IsTree) {a b b' z : V} (h : X.Adj a b)
    (h' : X.Adj a b') (hd : X.dist a z = X.dist b z + 1) (hd' : X.dist a z = X.dist b' z + 1) :
    b = b' := by
  obtain ⟨p, hp⟩ := hX.connected.exists_walk_length_eq_dist b z
  obtain ⟨p', hp'⟩ := hX.connected.exists_walk_length_eq_dist b' z
  have h1 := (p.cons h).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_cons, hp, hd])
  have h2 := (p'.cons h').isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_cons, hp', hd'])
  have := hX.isAcyclic.subsingleton_path a z
  have h3 := congrArg Subtype.val (Subsingleton.elim (α := X.Path a z) ⟨_, h1⟩ ⟨_, h2⟩)
  simpa using congrArg SimpleGraph.Walk.snd h3

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}

theorem dist_smul (g : FundamentalGroup Γ T) (x y : TreeVertex T) :
    (tree T).dist (g • x) (g • y) = (tree T).dist x y := by
  suffices ∀ (g : FundamentalGroup Γ T) x y, (tree T).dist (g • x) (g • y) ≤ (tree T).dist x y by
    refine (this g x y).antisymm ?_
    simpa using this g⁻¹ (g • x) (g • y)
  intro g x y
  by_cases h : (tree T).Reachable x y
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    let f : tree T →g tree T := ⟨(g • ·), (smul_adj_iff g _ _).2⟩
    rw [← hp, ← SimpleGraph.Walk.length_map f]
    exact SimpleGraph.dist_le _
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable fun h' =>
      h (by simpa using reachable_smul g⁻¹ h')]
    exact Nat.zero_le _

/-- The vertex of the Bass–Serre tree where a path from the coset of `1` ends. -/
def pathEnd (T : Set Γ.E) : Γ.V → List (Step Γ) → TreeVertex T
  | v, [] => ⟨v, (1 : FundamentalGroup Γ T)⟩
  | _, x :: l => x.val T • pathEnd T (target x.1) l

theorem endpoint_cons (v : Γ.V) (x : Step Γ) (l : List (Step Γ)) :
    endpoint v (x :: l) = endpoint (target x.1) l := by
  cases l with
  | nil => rfl
  | cons y l =>
    rw [endpoint, endpoint, List.getLast?_cons_cons, List.getLast?_cons]
    rfl

theorem pathEnd_eq (v : Γ.V) (l : List (Step Γ)) :
    pathEnd T v l = ⟨endpoint v l, ((l.map (Step.val T)).prod : FundamentalGroup Γ T)⟩ := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    rw [pathEnd, ih, endpoint_cons, List.map_cons, List.prod_cons]
    rfl

/-- The step back to the coset of `1`. -/
def Step.reverse (x : Step Γ) : Step Γ :=
  ⟨(x.1.1, !x.1.2), 1⟩

theorem Step.source_reverse (x : Step Γ) : source x.reverse.1 = target x.1 := by
  obtain ⟨⟨e, _ | _⟩, s⟩ := x <;> rfl

theorem Step.reverse_vert (x : Step Γ) : x.reverse.vert T =
    (x.val T)⁻¹ • ⟨source x.1, (1 : FundamentalGroup Γ T)⟩ := by
  rw [val, mul_inv_rev, mul_smul, ← map_inv, ofVertex_smul, ← mk_eq_smul]
  obtain ⟨⟨e, _ | _⟩, s⟩ := x
  · refine congrArg (fun g : FundamentalGroup Γ T => (⟨Γ.head e, g⟩ : TreeVertex T)) ?_
    exact (congrArg (· * _) (map_one _)).trans ((one_mul _).trans (inv_inv _).symm)
  · refine congrArg (fun g : FundamentalGroup Γ T => (⟨Γ.tail e, g⟩ : TreeVertex T)) ?_
    exact (congrArg (· * _) (map_one _)).trans (one_mul _)

theorem Step.vert_eq_smul (x : Step Γ) :
    x.vert T = x.val T • ⟨target x.1, (1 : FundamentalGroup Γ T)⟩ :=
  mk_eq_smul _ _

theorem Step.adj (hT : IsMaximalTree Γ.tail Γ.head T) (x : Step Γ) :
    (tree T).Adj ⟨source x.1, (1 : FundamentalGroup Γ T)⟩ (x.vert T) :=
  (tree_adj_iff hT _ _).2 ⟨_, _, x.edge_eq⟩

/-- The length of a reduced path is the distance between its ends. -/
theorem dist_pathEnd (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) :
    ∀ (l : List (Step Γ)) (v : Γ.V), IsReducedPath S v l →
      (tree T).dist ⟨v, (1 : FundamentalGroup Γ T)⟩ (pathEnd T v l) = l.length
  | [], _, _ => SimpleGraph.dist_self
  | x :: l, v, h => by
    obtain ⟨rfl, hx, hback, hl⟩ := h
    have ih := dist_pathEnd hT S l _ hl
    have hX := tree_isTree hT
    have h1 : (tree T).Adj ⟨target x.1, (1 : FundamentalGroup Γ T)⟩ (x.reverse.vert T) := by
      rw [← x.source_reverse]
      exact x.reverse.adj hT
    rw [pathEnd, ← dist_smul (x.val T)⁻¹, inv_smul_smul, ← Step.reverse_vert, List.length_cons,
      ← ih]
    refine (dist_or hX h1 _).resolve_left fun h2 => ?_
    cases l with
    | nil => exact absurd (ih.symm.trans h2) (by simp)
    | cons y l =>
      obtain ⟨hy1, hy, -, hl'⟩ := hl
      have h3 : (tree T).Adj ⟨target x.1, (1 : FundamentalGroup Γ T)⟩ (y.vert T) := by
        rw [← hy1]
        exact y.adj hT
      have h4 : (tree T).dist (y.vert T) (pathEnd T (target x.1) (y :: l)) = l.length := by
        rw [pathEnd, y.vert_eq_smul, dist_smul]
        exact dist_pathEnd hT S l _ hl'
      have h5 := eq_of_dist hX h1 h3 h2 (by rw [ih, h4, List.length_cons])
      have h6 := step_injective hT S (S.one_mem _) hy (x.source_reverse.trans hy1.symm) h5
      subst h6
      exact hback _ rfl rfl rfl

theorem dist_vert (hT : IsMaximalTree Γ.tail Γ.head T) {S : Transversal Γ} (x : Step Γ)
    {l : List (Step Γ)} (h : IsReducedPath S (target x.1) l) :
    (tree T).dist (x.vert T) (x.val T • pathEnd T (target x.1) l) = l.length := by
  rw [x.vert_eq_smul, dist_smul, dist_pathEnd hT S l _ h]

/-- Every vertex is the end of a reduced path. -/
theorem exists_pathEnd (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) (n : ℕ) :
    ∀ (v : Γ.V) (z : TreeVertex T), (tree T).dist ⟨v, (1 : FundamentalGroup Γ T)⟩ z = n →
      ∃ l, IsReducedPath S v l ∧ pathEnd T v l = z := by
  have hX := tree_isTree hT
  induction n with
  | zero =>
    intro v z h
    exact ⟨[], trivial, (hX.connected.dist_eq_zero_iff).1 h⟩
  | succ n ih =>
    intro v z h
    obtain ⟨p, hp⟩ := hX.connected.exists_walk_length_eq_dist ⟨v, (1 : FundamentalGroup Γ T)⟩ z
    rw [h] at hp
    cases p with
    | nil => exact absurd hp (by simp)
    | @cons _ b _ hb p =>
      rw [SimpleGraph.Walk.length_cons, add_left_inj] at hp
      have hbz : (tree T).dist b z = n := by
        have h1 := SimpleGraph.dist_le p
        have h2 := dist_or hX hb z
        omega
      obtain ⟨x, rfl, hx, rfl⟩ := exists_step hT S hb
      obtain ⟨l, hl, hlz⟩ := ih (target x.1) ((x.val T)⁻¹ • z) (by
        rw [← dist_smul (x.val T), smul_inv_smul, ← x.vert_eq_smul, hbz])
      refine ⟨x :: l, ⟨rfl, hx, fun y hy hy1 hy2 => ?_, hl⟩, by rw [pathEnd, hlz, smul_inv_smul]⟩
      cases l with
      | nil => cases hy
      | cons y' l =>
        obtain rfl : y' = y := by simpa using hy
        obtain rfl : y' = x.reverse := by
          obtain ⟨d, s⟩ := y'
          obtain rfl : d = _ := hy1
          obtain rfl : s = 1 := hy2
          rfl
        have h1 := dist_pathEnd hT S _ _ hl
        have h2 := dist_vert hT _ hl.2.2.2
        rw [hlz, ← dist_smul (x.val T), smul_inv_smul, ← x.vert_eq_smul, hbz] at h1
        rw [← pathEnd.eq_2 T (target x.1), hlz, Step.reverse_vert, dist_smul, h] at h2
        rw [List.length_cons] at h1
        omega

/-- A reduced path is determined by its end. -/
theorem pathEnd_injective (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) :
    ∀ (l l' : List (Step Γ)) (v : Γ.V), IsReducedPath S v l → IsReducedPath S v l' →
      pathEnd T v l = pathEnd T v l' → l = l' := by
  have hX := tree_isTree hT
  intro l
  induction l with
  | nil =>
    intro l' v h h' hl
    have := dist_pathEnd hT S l' v h'
    rw [← hl, dist_pathEnd hT S [] v h] at this
    exact (List.length_eq_zero_iff.1 this.symm).symm
  | cons x l ih =>
    intro l' v h h' hl
    have h1 := dist_pathEnd hT S _ v h
    have h2 := dist_pathEnd hT S l' v h'
    rw [← hl, h1] at h2
    cases l' with
    | nil => exact absurd h2 (by simp)
    | cons x' l' =>
      obtain ⟨rfl, hx, -, h⟩ := h
      obtain ⟨hv, hx', -, h'⟩ := h'
      rw [List.length_cons, List.length_cons, add_left_inj] at h2
      have h3 := x'.adj hT
      rw [hv] at h3
      have h4 := eq_of_dist hX (x.adj hT) h3
        (h1.trans (congrArg (· + 1) (dist_vert hT x h).symm)) (by
        rw [h1, hl]
        exact congrArg (· + 1) (h2.trans (dist_vert hT x' h').symm))
      obtain rfl := step_injective hT S hx hx' hv.symm h4
      rw [ih l' _ h h' (smul_left_cancel _ hl)]

theorem pathEnd_normalWord (S : Transversal Γ) {v : Γ.V} (n : NormalWord S v) :
    pathEnd T v n.path = ⟨endpoint v n.path, n.prod T⟩ := by
  rw [pathEnd_eq]
  exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨n.last, (inv_mul_cancel_left _ _).symm⟩))

/-- **The normal form theorem**: every element of the fundamental group is the value of exactly one
normal word from a given vertex to another one. -/
theorem existsUnique_normalWord (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) (v w : Γ.V)
    (g : FundamentalGroup Γ T) :
    ∃! n : NormalWord S v, endpoint v n.path = w ∧ n.prod T = g := by
  obtain ⟨l, hl, h⟩ := exists_pathEnd hT S _ v ⟨w, g⟩ rfl
  rw [pathEnd_eq] at h
  obtain rfl : endpoint v l = w := congrArg Sigma.fst h
  obtain ⟨k, hk⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h).2)
  have hg : (⟨l, hl, k⟩ : NormalWord S v).prod T = g := by
    rw [NormalWord.prod]
    exact (congrArg _ hk).trans (mul_inv_cancel_left _ _)
  refine ⟨⟨l, hl, k⟩, ⟨rfl, hg⟩, fun n hn => ?_⟩
  have h1 : n.path = l := pathEnd_injective hT S _ _ v n.isReducedPath hl (by
    have h2 := pathEnd_normalWord (T := T) S ⟨l, hl, k⟩
    rw [hg] at h2
    rw [pathEnd_normalWord, hn.2, h2]
    exact congrArg (fun w => (⟨w, g⟩ : TreeVertex T)) hn.1)
  obtain ⟨l', hl', k'⟩ := n
  obtain rfl : l' = l := h1
  have h2 := mul_left_cancel (hn.2.trans hg.symm)
  exact congrArg (NormalWord.mk l' hl) (ofVertex_injective hT _ h2)

end Published3.BassSerre
