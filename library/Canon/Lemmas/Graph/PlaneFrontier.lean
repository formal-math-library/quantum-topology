import Canon.Lemmas.CombinatorialMap.CycleLabelling
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Graph.PlanarGenusZero

/-!
# Plane graphs with a frontier

A calculus for proving that a multigraph built layer by layer is planar. The multigraph of an
edge list `es` on the vertices `Fin n` is *plane with frontier* `f`, a list of vertices
(`Graph.IsPlaneFrontier es f`), when the graph together with one more vertex, the apex, joined
to the entries of `f` by one edge each, has a rotation system of genus zero in which these
edges leave the apex in the order of the list. The frontier is the part of the graph that can
still be reached from outside.

* `Graph.isPlaneFrontier_nil`: the graph without edges, with the empty frontier.
* `Graph.IsPlaneFrontier.fresh`: a vertex that meets no edge and is not in the frontier may be
  put into the frontier at any place.
* `Graph.IsPlaneFrontier.edge`: an edge may be added between two neighbours in the frontier.
* `Graph.IsPlaneFrontier.dup`: an entry of the frontier may be repeated.
* `Graph.IsPlaneFrontier.drop`: an entry of the frontier may be dropped.
* `Graph.IsPlaneFrontier.isPlanar_of_nil`: a plane graph with the empty frontier is planar.

The rotation systems live on darts `ι × Bool` for a finite type `ι` of edges with spare
elements (`Graph.PlaneFrontierMap`): an edge that is not in use has both darts alone at vertices
of their own, and every step glues darts of spare edges into vertices or takes darts out, by the
lemmas of `Canon/Lemmas/CombinatorialMap/GenusZeroGluing.lean`.
-/

namespace List

variable {α : Type*} {R R' : α → α → Prop}

/-- A chain stays a chain for another relation when a new element `y` is put between two
neighbours `a₀` and `b`, if the new relation holds from `a₀` to `y`, from `y` to `b`, and
wherever the old one holds with a second entry other than `b`. -/
theorem IsChain.insert_of_imp {A B : List α} {a₀ b y : α} (h : IsChain R (A ++ a₀ :: b :: B))
    (hnd : (A ++ a₀ :: b :: B).Nodup)
    (hR : ∀ p c, p ∈ A ++ a₀ :: b :: B → c ∈ A ++ a₀ :: b :: B → R p c → c ≠ b → R' p c)
    (h1 : R' a₀ y) (h2 : R' y b) : IsChain R' (A ++ a₀ :: y :: b :: B) := by
  rw [isChain_append_cons_cons] at h ⊢
  obtain ⟨hA, -, hB⟩ := h
  have hb : b ∉ A ++ [a₀] ∧ b ∉ B := by
    have h3 : (A ++ [a₀] ++ b :: B).Nodup := by simpa using hnd
    rw [nodup_middle, nodup_cons] at h3
    exact ⟨fun h4 => h3.1 (mem_append_left _ h4), fun h4 => h3.1 (mem_append_right _ h4)⟩
  refine ⟨hA.imp_of_mem_tail_imp fun p c hp hc hpc => ?_, h1, ?_⟩
  · have hc' : c ∈ A ++ [a₀] := mem_of_mem_tail hc
    refine hR p c ?_ ?_ hpc fun hcb => hb.1 (hcb ▸ hc')
    · simp only [mem_append, mem_cons, not_mem_nil, or_false] at hp ⊢
      tauto
    · simp only [mem_append, mem_cons, not_mem_nil, or_false] at hc' ⊢
      tauto
  · rw [isChain_cons_cons]
    refine ⟨h2, hB.imp_of_mem_tail_imp fun p c hp hc hpc => ?_⟩
    have hc' : c ∈ B := hc
    refine hR p c ?_ ?_ hpc fun hcb => hb.2 (hcb ▸ hc')
    · simp only [mem_append, mem_cons] at hp ⊢
      tauto
    · simp only [mem_append, mem_cons] at hc' ⊢
      tauto

/-- A chain stays a chain for another relation when an element `a` between `a₀` and `b` is
left out, if the new relation holds from `a₀` to `b` and wherever the old one holds between
entries other than `a`. -/
theorem IsChain.erase_of_imp {A B : List α} {a₀ a b : α}
    (h : IsChain R (A ++ a₀ :: a :: b :: B)) (hnd : (A ++ a₀ :: a :: b :: B).Nodup)
    (hR : ∀ p c, p ∈ A ++ a₀ :: a :: b :: B → c ∈ A ++ a₀ :: a :: b :: B → R p c → c ≠ a →
      p ≠ a → R' p c)
    (h1 : R' a₀ b) : IsChain R' (A ++ a₀ :: b :: B) := by
  rw [isChain_append_cons_cons] at h ⊢
  obtain ⟨hA, -, hB⟩ := h
  rw [isChain_cons_cons] at hB
  have ha : a ∉ A ++ [a₀] ∧ a ∉ b :: B := by
    have h3 : (A ++ [a₀] ++ a :: b :: B).Nodup := by simpa using hnd
    rw [nodup_middle, nodup_cons] at h3
    exact ⟨fun h4 => h3.1 (mem_append_left _ h4), fun h4 => h3.1 (mem_append_right _ h4)⟩
  refine ⟨hA.imp_of_mem_tail_imp fun p c hp hc hpc => ?_, h1,
    hB.2.imp_of_mem_tail_imp fun p c hp hc hpc => ?_⟩
  · have hc' : c ∈ A ++ [a₀] := mem_of_mem_tail hc
    refine hR p c ?_ ?_ hpc (fun hca => ha.1 (hca ▸ hc')) fun hpa => ha.1 (hpa ▸ hp)
    · simp only [mem_append, mem_cons, not_mem_nil, or_false] at hp ⊢
      tauto
    · simp only [mem_append, mem_cons, not_mem_nil, or_false] at hc' ⊢
      tauto
  · have hc' : c ∈ b :: B := mem_of_mem_tail hc
    refine hR p c ?_ ?_ hpc (fun hca => ha.2 (hca ▸ hc')) fun hpa => ha.2 (hpa ▸ hp)
    · simp only [mem_append, mem_cons] at hp ⊢
      tauto
    · simp only [mem_append, mem_cons] at hc' ⊢
      tauto

end List

namespace CombinatorialMapB

/-- The flip of the darts `E × Bool`: it exchanges the two darts `(e, false)` and `(e, true)`
of every edge `e`. -/
abbrev edgeFlip (E : Type*) : Equiv.Perm (E × Bool) :=
  Equiv.prodCongr (Equiv.refl E) Equiv.boolNot

/-- The flip sends the dart `(e, b)` to `(e, !b)`. -/
theorem edgeFlip_apply {E : Type*} (e : E) (b : Bool) : edgeFlip E (e, b) = (e, !b) := rfl

/-- The flip is an involution. -/
theorem edgeFlip_edgeFlip {E : Type*} (d : E × Bool) : edgeFlip E (edgeFlip E d) = d := by
  obtain ⟨e, b⟩ := d
  rw [edgeFlip_apply, edgeFlip_apply, Bool.not_not]

/-- The flip has no fixed point. -/
theorem edgeFlip_ne {E : Type*} (d : E × Bool) : edgeFlip E d ≠ d := by
  obtain ⟨e, b⟩ := d
  rw [edgeFlip_apply]
  cases b <;> simp

/-- A point with `f a = b` lies on one cycle of `f` with `b`. -/
theorem sameCycle_of_apply_eq {D : Type*} {f : Equiv.Perm D} {a b : D} (h : f a = b) :
    f.SameCycle a b :=
  ⟨1, by rw [zpow_one, h]⟩

/-- For a fixed-point-free involution `α`, genus zero is Euler's formula `V + F = E + 2 c`. -/
theorem isGenusZero_iff_euler {D : Type*} [Finite D] (σ α : Equiv.Perm D)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) :
    IsGenusZero σ α ↔
      numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
        numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)) := by
  cases nonempty_fintype D
  have h := card_eq_two_mul_numOrbits hα hα'
  unfold IsGenusZero
  rw [Nat.card_eq_fintype_card, h]
  omega

/-- **A union of connected pieces.** If the darts `D'` of a map are embedded in the darts of a
map of genus zero, compatibly with the rotations and with the fixed-point-free involutions,
then the map on `D'` has genus zero. -/
theorem IsGenusZero.of_injective {D D' : Type*} [Finite D] [Finite D'] {σ α : Equiv.Perm D}
    {σ' α' : Equiv.Perm D'} (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hβ : ∀ d, α' (α' d) = d) (hβ' : ∀ d, α' d ≠ d) (h : IsGenusZero σ α) (emb : D' → D)
    (hemb : Function.Injective emb) (hσ : ∀ d, emb (σ' d) = σ (emb d))
    (hemα : ∀ d, emb (α' d) = α (emb d)) : IsGenusZero σ' α' := by
  classical
  cases nonempty_fintype D
  cases nonempty_fintype D'
  rw [isGenusZero_iff_euler _ _ hα hα'] at h
  rw [isGenusZero_iff_euler _ _ hβ hβ', ← hasFacePotentials_iff_euler _ _ hβ hβ',
    ← hasPotentials_iff_hasFacePotentials]
  exact (hasPotentials_of_euler σ α hα hα' h).of_injective emb hemb hσ hemα

/-- Two darts lie on one cycle of a rotation as soon as their images under an embedding that
commutes with the rotations lie on one cycle. -/
theorem sameCycle_of_injective {D D' : Type*} [Finite D] {σ : Equiv.Perm D}
    {σ' : Equiv.Perm D'} (emb : D' → D) (hemb : Function.Injective emb)
    (hσ : ∀ d, emb (σ' d) = σ (emb d)) {x y : D'} (h : σ.SameCycle (emb x) (emb y)) :
    σ'.SameCycle x y := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  have key : ∀ i : ℕ, emb ((σ' ^ i) x) = (σ ^ i) (emb x) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, pow_succ', Equiv.Perm.mul_apply]
  exact ⟨i, by rw [zpow_natCast]; exact hemb ((key i).trans hi)⟩

end CombinatorialMapB

namespace Graph

open CombinatorialMapB Equiv

/-- A rotation system of genus zero that shows the multigraph of the edge list `es` to be plane
with frontier `f`. The darts are the pairs `(i, b)` of an edge `i : ι` and a direction; `σ` turns
the darts about their vertices and `base` names the vertex of each dart: `Sum.inl (some v)` is
the vertex `v` of the graph, `Sum.inl none` the apex, and `Sum.inr d` the vertex of a dart `d`
that is alone. The edge `root` is a loop at the apex, the edges in `real` are the edges of the
graph in the order of `es`, the edges in `front` join the entries of `f` to the apex, and all
other edges are spare: both their darts are alone. About the apex the rotation runs from the
first dart of the loop through the darts of `front` in their order to the second dart of the
loop. -/
structure PlaneFrontierMap {n : ℕ} (es : List (Fin n × Fin n)) (f : List (Fin n)) where
  /-- The edges of the map, spare ones included. -/
  ι : Type
  /-- The type of edges is finite. -/
  [fintype : Fintype ι]
  /-- Equality of edges is decidable. -/
  [decEq : DecidableEq ι]
  /-- The rotation of the darts about their vertices. -/
  σ : Perm (ι × Bool)
  /-- The vertex of each dart. -/
  base : ι × Bool → Option (Fin n) ⊕ (ι × Bool)
  /-- The loop at the apex. -/
  root : ι
  /-- The edges of the graph, in the order of the edge list. -/
  real : List ι
  /-- The edges that join the frontier to the apex, in the order of the frontier. -/
  front : List ι
  /-- The loop, the edges of the graph and the edges to the apex are pairwise different. -/
  nodup : (root :: (real ++ front)).Nodup
  /-- The map has genus zero. -/
  genusZero : IsGenusZero σ (edgeFlip ι)
  /-- The darts with the same vertex form one cycle of the rotation. -/
  labelling : IsCycleLabelling σ base
  /-- Both darts of the loop lie at the apex. -/
  base_root : ∀ b, base (root, b) = Sum.inl none
  /-- The darts of the edges of the graph lie at the ends given by the edge list. -/
  base_real : real.map (fun r => (base (r, false), base (r, true))) =
    es.map fun e => (Sum.inl (some e.1), Sum.inl (some e.2))
  /-- The first darts of the edges to the apex lie at the entries of the frontier. -/
  base_front : front.map (fun j => base (j, false)) = f.map fun u => Sum.inl (some u)
  /-- The second darts of the edges to the apex lie at the apex. -/
  base_apex : ∀ j ∈ front, base (j, true) = Sum.inl none
  /-- Both darts of a spare edge are alone. -/
  base_spare : ∀ i, i ≠ root → i ∉ real → i ∉ front → ∀ b, base (i, b) = Sum.inr (i, b)
  /-- About the apex the rotation runs from the first dart of the loop through the edges to
  the apex, in their order, to the second dart of the loop. -/
  chain : ((root, false) :: (front.map fun j => (j, true)) ++ [(root, true)]).IsChain
    fun d d' => σ d = d'

/-- The multigraph of the edge list `es` is plane with frontier `f`: for every number `k` there
is a rotation system of genus zero on the graph together with an apex joined to the entries
of `f`, in their order, that has at least `k` spare edges. -/
def IsPlaneFrontier {n : ℕ} (es : List (Fin n × Fin n)) (f : List (Fin n)) : Prop :=
  ∀ k : ℕ, ∃ M : PlaneFrontierMap es f, k + M.real.length + M.front.length < Nat.card M.ι

namespace PlaneFrontierMap

variable {n : ℕ} {es : List (Fin n × Fin n)} {f : List (Fin n)} (M : PlaneFrontierMap es f)

/-- The darts at the apex, in the order of the rotation. -/
def apexDarts : List (M.ι × Bool) :=
  (M.root, false) :: (M.front.map fun j => (j, true)) ++ [(M.root, true)]

/-- The two darts of an edge of the graph lie at vertices of the graph. -/
theorem base_of_mem_real {r : M.ι} (hr : r ∈ M.real) :
    ∃ e ∈ es, M.base (r, false) = Sum.inl (some e.1) ∧ M.base (r, true) = Sum.inl (some e.2) := by
  have h1 : (M.base (r, false), M.base (r, true)) ∈
      M.real.map (fun r => (M.base (r, false), M.base (r, true))) := List.mem_map_of_mem hr
  rw [M.base_real] at h1
  obtain ⟨e, he, h2⟩ := List.mem_map.1 h1
  exact ⟨e, he, (Prod.ext_iff.1 h2).1.symm, (Prod.ext_iff.1 h2).2.symm⟩

/-- The first dart of an edge to the apex lies at an entry of the frontier. -/
theorem base_of_mem_front {j : M.ι} (hj : j ∈ M.front) :
    ∃ u ∈ f, M.base (j, false) = Sum.inl (some u) := by
  have h1 : M.base (j, false) ∈ M.front.map (fun j => M.base (j, false)) :=
    List.mem_map_of_mem hj
  rw [M.base_front] at h1
  obtain ⟨u, hu, h2⟩ := List.mem_map.1 h1
  exact ⟨u, hu, h2.symm⟩

/-- The loop is not an edge to the apex. -/
theorem root_notMem_front : M.root ∉ M.front := fun h =>
  (List.nodup_cons.1 M.nodup).1 (List.mem_append_right _ h)

/-- An edge of the graph is not an edge to the apex. -/
theorem notMem_front_of_mem_real {r : M.ι} (hr : r ∈ M.real) : r ∉ M.front := fun h =>
  (List.nodup_append.1 (List.nodup_cons.1 M.nodup).2).2.2 r hr r h rfl

/-- The vertex of a dart is a vertex of the graph, the apex, or the dart itself. -/
theorem base_cases (d : M.ι × Bool) :
    (∃ v, M.base d = Sum.inl (some v) ∧
        (v ∈ f ∨ ∃ e ∈ es, e.1 = v ∨ e.2 = v) ∧ (d.1 ∈ M.real ∨ d.1 ∈ M.front ∧ d.2 = false)) ∨
      (M.base d = Sum.inl none ∧ (d.1 = M.root ∨ d.1 ∈ M.front ∧ d.2 = true)) ∨
      (M.base d = Sum.inr d ∧ d.1 ≠ M.root ∧ d.1 ∉ M.real ∧ d.1 ∉ M.front) := by
  obtain ⟨i, b⟩ := d
  by_cases hroot : i = M.root
  · exact Or.inr (Or.inl ⟨hroot ▸ M.base_root b, Or.inl hroot⟩)
  by_cases hr : i ∈ M.real
  · obtain ⟨e, he, h1, h2⟩ := M.base_of_mem_real hr
    cases b
    · exact Or.inl ⟨e.1, h1, Or.inr ⟨e, he, Or.inl rfl⟩, Or.inl hr⟩
    · exact Or.inl ⟨e.2, h2, Or.inr ⟨e, he, Or.inr rfl⟩, Or.inl hr⟩
  by_cases hf : i ∈ M.front
  · cases b
    · obtain ⟨u, hu, h1⟩ := M.base_of_mem_front hf
      exact Or.inl ⟨u, h1, Or.inl hu, Or.inr ⟨hf, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨M.base_apex i hf, Or.inr ⟨hf, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨M.base_spare i hroot hr hf b, hroot, hr, hf⟩)

/-- A dart whose vertex is named after a dart is that dart. -/
theorem eq_of_base_eq_inr {d d' : M.ι × Bool} (h : M.base d = Sum.inr d') : d = d' := by
  rcases M.base_cases d with ⟨v, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1] at h
    exact absurd h (by simp)
  · rw [h1] at h
    exact absurd h (by simp)
  · rw [h1] at h
    exact Sum.inr.inj h

/-- A dart of a spare edge is alone at its vertex. -/
theorem eq_of_base_eq_spare {i : M.ι} (hroot : i ≠ M.root) (hr : i ∉ M.real) (hf : i ∉ M.front)
    (b : Bool) (d : M.ι × Bool) (h : M.base d = M.base (i, b)) : d = (i, b) :=
  M.eq_of_base_eq_inr (h.trans (M.base_spare i hroot hr hf b))

/-- The rotation fixes the darts of a spare edge. -/
theorem apply_spare {i : M.ι} (hroot : i ≠ M.root) (hr : i ∉ M.real) (hf : i ∉ M.front)
    (b : Bool) : M.σ (i, b) = (i, b) :=
  M.labelling.apply_eq_self (M.eq_of_base_eq_spare hroot hr hf b)

/-- No dart lies at a vertex named after a dart of an edge in use. -/
theorem base_ne_inr {i : M.ι} (hi : i = M.root ∨ i ∈ M.real ∨ i ∈ M.front) (b : Bool)
    (d : M.ι × Bool) : M.base d ≠ Sum.inr (i, b) := by
  intro h
  have h1 := M.eq_of_base_eq_inr h
  subst h1
  rcases M.base_cases (i, b) with ⟨v, h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, h3, h4⟩
  · rw [h1] at h
    exact absurd h (by simp)
  · rw [h1] at h
    exact absurd h (by simp)
  · rcases hi with hi | hi | hi
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi

/-- There is a spare edge as soon as the edges outnumber the loop, the edges of the graph and
the edges to the apex. -/
theorem exists_spare (h : 1 + M.real.length + M.front.length < Nat.card M.ι) :
    ∃ i, i ≠ M.root ∧ i ∉ M.real ∧ i ∉ M.front := by
  let _ := M.fintype
  let _ := M.decEq
  by_contra hcon
  have h1 : (Finset.univ : Finset M.ι) ⊆ (M.root :: (M.real ++ M.front)).toFinset := by
    intro i _
    rw [List.mem_toFinset]
    by_contra h2
    refine hcon ⟨i, fun h3 => h2 (h3 ▸ List.mem_cons_self), fun h3 => h2 ?_, fun h3 => h2 ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h3)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h3)
  have h2 := (Finset.card_le_card h1).trans (List.toFinset_card_le _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, List.length_cons, List.length_append] at h2
  omega

/-- The darts at the apex are pairwise different. -/
theorem nodup_apexDarts : M.apexDarts.Nodup := by
  have h1 := M.nodup
  have h2 : (M.front.map fun j => ((j, true) : M.ι × Bool)).Nodup :=
    List.Nodup.map (fun a b hab => (Prod.ext_iff.1 hab).1)
      (List.nodup_append.1 (List.nodup_cons.1 h1).2).2.1
  unfold apexDarts
  rw [List.cons_append, List.nodup_cons, List.nodup_append]
  refine ⟨?_, h2, List.nodup_singleton _, ?_⟩
  · simp
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [hb]
    intro h3
    have h4 : j = M.root := (Prod.ext_iff.1 h3).1
    exact M.root_notMem_front (h4 ▸ hj)

/-- The darts at the apex have the apex as their vertex. -/
theorem base_of_mem_apexDarts {d : M.ι × Bool} (hd : d ∈ M.apexDarts) :
    M.base d = Sum.inl none := by
  unfold apexDarts at hd
  rw [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hd
  rcases hd with rfl | hd | rfl
  · exact M.base_root false
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    exact M.base_apex j hj
  · exact M.base_root true

end PlaneFrontierMap

/-- The graph on `n` vertices without edges is plane with the empty frontier. -/
theorem isPlaneFrontier_nil (n : ℕ) : IsPlaneFrontier ([] : List (Fin n × Fin n)) [] := by
  intro k
  have hgz : IsGenusZero (swap ((0 : Fin (k + 1)), false) (0, true)) (edgeFlip (Fin (k + 1))) := by
    have h1 := (isGenusZero_one_prodCongr_boolNot (Fin (k + 1))).mul_swap_left_of_sameCycle_face
      (x := ((0 : Fin (k + 1)), false)) (y := (0, true)) edgeFlip_edgeFlip
      (fun h => by rw [Perm.sameCycle_one] at h; exact absurd h (by simp))
      (sameCycle_of_apply_eq rfl)
    rwa [one_mul] at h1
  refine ⟨{ ι := Fin (k + 1)
            σ := swap (0, false) (0, true)
            base := fun d => if d.1 = 0 then Sum.inl none else Sum.inr d
            root := 0
            real := []
            front := []
            nodup := by simp
            genusZero := hgz
            labelling := ⟨fun d => ?_, fun d d' hdd' => ?_⟩
            base_root := fun b => if_pos rfl
            base_real := rfl
            base_front := rfl
            base_apex := fun j hj => absurd hj List.not_mem_nil
            base_spare := fun i hi _ _ b => if_neg hi
            chain := by
              change List.IsChain _ [((0 : Fin (k + 1)), false), (0, true)]
              rw [List.isChain_pair]
              exact swap_apply_left _ _ }, ?_⟩
  · by_cases hd : d = (0, false)
    · rw [hd, swap_apply_left]
      rfl
    · by_cases hd' : d = (0, true)
      · rw [hd', swap_apply_right]
        rfl
      · rw [swap_apply_of_ne_of_ne hd hd']
  · obtain ⟨i, b⟩ := d
    obtain ⟨i', b'⟩ := d'
    by_cases hi : i = 0
    · by_cases hi' : i' = 0
      · subst hi hi'
        by_cases hb : b = b'
        · rw [hb]
        · refine sameCycle_of_apply_eq ?_
          cases b <;> cases b' <;> simp_all
      · simp only [hi, hi', if_true, if_false] at hdd'
        exact absurd hdd' (by simp)
    · by_cases hi' : i' = 0
      · simp only [hi, hi', if_true, if_false] at hdd'
        exact absurd hdd' (by simp)
      · simp only [hi, hi', if_false] at hdd'
        rw [Sum.inr.inj hdd']
  · change k + 0 + 0 < Nat.card (Fin (k + 1))
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- The darts of the `i`-th edge of the graph lie at the two entries of the `i`-th pair of the
edge list. -/
theorem PlaneFrontierMap.base_real_getElem {n : ℕ} {es : List (Fin n × Fin n)} {f : List (Fin n)}
    (M : PlaneFrontierMap es f) (i : ℕ) (hi : i < es.length) (hi' : i < M.real.length) (b : Bool) :
    M.base (M.real[i], b) = Sum.inl (some (edgeListEnd es (⟨i, hi⟩, b))) := by
  have h1 := List.getElem_of_eq M.base_real (i := i) (by rw [List.length_map]; exact hi')
  rw [List.getElem_map, List.getElem_map] at h1
  cases b
  · exact (Prod.ext_iff.1 h1).1
  · exact (Prod.ext_iff.1 h1).2

/-- A multigraph that is plane with the empty frontier is planar. -/
theorem IsPlaneFrontier.isPlanar_of_nil {n : ℕ} {es : List (Fin n × Fin n)}
    (h : IsPlaneFrontier es []) : (Code.toGraph es).IsPlanar := by
  obtain ⟨M, -⟩ := h 0
  let _ := M.fintype
  let _ := M.decEq
  have hfront : M.front = [] := List.map_eq_nil_iff.1 M.base_front
  have hlen : M.real.length = es.length := by
    have h1 := congrArg List.length M.base_real
    rwa [List.length_map, List.length_map] at h1
  have hreal : ∀ d : M.ι × Bool, d.1 ∈ M.real ↔ ∃ v, M.base d = Sum.inl (some v) := by
    intro d
    constructor
    · intro hd
      obtain ⟨e, -, h1, h2⟩ := M.base_of_mem_real hd
      obtain ⟨i, b⟩ := d
      cases b
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
    · rintro ⟨v, hv⟩
      rcases M.base_cases d with ⟨-, -, -, h1 | ⟨h1, -⟩⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · rw [hfront] at h1
        exact absurd h1 List.not_mem_nil
      · rw [h1] at hv
        exact absurd hv (by simp)
      · rw [h1] at hv
        exact absurd hv (by simp)
  have hP : ∀ d : M.ι × Bool, (M.σ d).1 ∈ M.real ↔ d.1 ∈ M.real := by
    intro d
    rw [hreal, hreal, M.labelling.1]
  let e : Fin es.length × Bool ≃ {d : M.ι × Bool // d.1 ∈ M.real} :=
    Equiv.ofBijective
      (fun x => ⟨(M.real[x.1.val]'(by rw [hlen]; exact x.1.isLt), x.2), List.getElem_mem _⟩)
      ⟨fun x y hxy => by
        have h1 := congrArg Subtype.val hxy
        have h2 : M.real[x.1.val]'(by rw [hlen]; exact x.1.isLt) =
            M.real[y.1.val]'(by rw [hlen]; exact y.1.isLt) := (Prod.ext_iff.1 h1).1
        have hnd : M.real.Nodup := (List.nodup_append.1 (List.nodup_cons.1 M.nodup).2).1
        exact Prod.ext (Fin.ext ((hnd.getElem_inj_iff).1 h2)) (Prod.ext_iff.1 h1).2,
      fun y => by
        obtain ⟨⟨r, b⟩, hr⟩ := y
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        exact ⟨(⟨i, hlen ▸ hi⟩, b), rfl⟩⟩
  let emb : Fin es.length × Bool → M.ι × Bool := fun x => (e x).1
  have hemb : Function.Injective emb := fun x y hxy => e.injective (Subtype.ext hxy)
  let σ₀ : Perm (Fin es.length × Bool) := e.symm.permCongr (M.σ.subtypePerm hP)
  have hσ₀ : ∀ x, emb (σ₀ x) = M.σ (emb x) := by
    intro x
    change (e (e.symm.permCongr (M.σ.subtypePerm hP) x)).1 = M.σ (e x).1
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
  have hbase : ∀ x : Fin es.length × Bool,
      M.base (emb x) = Sum.inl (some (edgeListEnd es x)) := fun x =>
    M.base_real_getElem x.1.val x.1.isLt (by rw [hlen]; exact x.1.isLt) x.2
  have hgz : IsGenusZero σ₀ (edgeFlip (Fin es.length)) :=
    M.genusZero.of_injective edgeFlip_edgeFlip edgeFlip_ne edgeFlip_edgeFlip edgeFlip_ne emb hemb
      hσ₀ (fun x => rfl)
  refine isPlanar_toGraph_of_isGenusZero es σ₀ (fun x => ?_) (fun x y hxy => ?_) hgz
  · have h1 := M.labelling.1 (emb x)
    rw [← hσ₀, hbase, hbase] at h1
    exact Option.some.inj (Sum.inl.inj h1)
  · refine sameCycle_of_injective emb hemb hσ₀ (M.labelling.2 _ _ ?_)
    rw [hbase, hbase, hxy]

/-- No dart lies at a vertex of the graph that meets no edge and is not in the frontier. -/
theorem PlaneFrontierMap.base_ne_of_unused {n : ℕ} {es : List (Fin n × Fin n)} {f : List (Fin n)}
    (M : PlaneFrontierMap es f) {w : Fin n} (hw : w ∉ f) (hw' : ∀ e ∈ es, e.1 ≠ w ∧ e.2 ≠ w)
    (d : M.ι × Bool) : M.base d ≠ Sum.inl (some w) := by
  intro h
  rcases M.base_cases d with ⟨v, h1, h2 | ⟨e, he, h2 | h2⟩, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1] at h
    exact hw (Option.some.inj (Sum.inl.inj h) ▸ h2)
  · rw [h1] at h
    exact (hw' e he).1 (h2.trans (Option.some.inj (Sum.inl.inj h)))
  · rw [h1] at h
    exact (hw' e he).2 (h2.trans (Option.some.inj (Sum.inl.inj h)))
  · rw [h1] at h
    exact absurd h (by simp)
  · rw [h1] at h
    exact absurd h (by simp)

/-- The darts at the apex split at any place of the frontier: the part up to that place ends
with a dart `a₀`, and the part after it begins with a dart `b`. -/
theorem PlaneFrontierMap.exists_apexDarts_eq {n : ℕ} {es : List (Fin n × Fin n)}
    {f : List (Fin n)} (M : PlaneFrontierMap es f) {L₁ L₂ : List M.ι} (hL : M.front = L₁ ++ L₂) :
    ∃ A a₀ b B, ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) = A ++ [a₀] ∧
      (L₂.map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)] = b :: B ∧
      M.apexDarts = A ++ a₀ :: b :: B := by
  have hX : ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) ≠ [] :=
    List.cons_ne_nil _ _
  obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil
    (l := (L₂.map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) (by simp)
  refine ⟨_, _, b, B, (List.dropLast_append_getLast hX).symm, hB, ?_⟩
  have h1 : ∀ (X : List (M.ι × Bool)) (x : M.ι × Bool), X ++ x :: b :: B = X ++ [x] ++ b :: B :=
    fun X x => by simp
  unfold PlaneFrontierMap.apexDarts
  rw [h1, List.dropLast_append_getLast hX, ← hB, hL, List.map_append]
  simp

/-- **A new entry of the frontier.** A vertex that meets no edge and is not in the frontier may
be put into the frontier at any place. -/
theorem IsPlaneFrontier.fresh {n : ℕ} {es : List (Fin n × Fin n)} {l₁ l₂ : List (Fin n)}
    {w : Fin n} (h : IsPlaneFrontier es (l₁ ++ l₂)) (hw : w ∉ l₁ ++ l₂)
    (hw' : ∀ e ∈ es, e.1 ≠ w ∧ e.2 ≠ w) : IsPlaneFrontier es (l₁ ++ w :: l₂) := by
  intro k
  obtain ⟨M, hM⟩ := h (k + 1)
  let _ := M.fintype
  let _ := M.decEq
  obtain ⟨i₀, hroot, hr, hf⟩ := M.exists_spare (by omega)
  have hbf := M.base_front
  rw [List.map_append] at hbf
  obtain ⟨L₁, L₂, hL, hL₁, hL₂⟩ := List.map_eq_append_iff.1 hbf
  obtain ⟨A, a₀, b, B, hA, hB, hdarts⟩ := M.exists_apexDarts_eq hL
  have hchain : List.IsChain (fun d d' => M.σ d = d') (A ++ a₀ :: b :: B) := hdarts ▸ M.chain
  have hnd : (A ++ a₀ :: b :: B).Nodup := hdarts ▸ M.nodup_apexDarts
  have ha₀ : M.base a₀ = Sum.inl none :=
    M.base_of_mem_apexDarts (by rw [hdarts]; simp)
  have hysol := M.eq_of_base_eq_spare hroot hr hf true
  have hnsol := M.eq_of_base_eq_spare hroot hr hf false
  have hby : M.base (i₀, true) = Sum.inr (i₀, true) := M.base_spare i₀ hroot hr hf true
  have hbn : M.base (i₀, false) = Sum.inr (i₀, false) := M.base_spare i₀ hroot hr hf false
  have hσy : M.σ (i₀, true) = (i₀, true) := M.apply_spare hroot hr hf true
  have hσn : M.σ (i₀, false) = (i₀, false) := M.apply_spare hroot hr hf false
  have ha₀y : a₀ ≠ (i₀, true) := fun h1 => by
    rw [h1, hby] at ha₀
    exact absurd ha₀ (by simp)
  have ha₀n : a₀ ≠ (i₀, false) := fun h1 => by
    rw [h1, hbn] at ha₀
    exact absurd ha₀ (by simp)
  have hσa₀ : M.σ a₀ = b := (List.isChain_append_cons_cons.1 hchain).2.1
  have hgz : IsGenusZero (M.σ * swap a₀ (i₀, true)) (edgeFlip M.ι) := by
    refine M.genusZero.mul_swap_left_of_not_rel edgeFlip_edgeFlip fun hS => ?_
    rcases eq_or_eq_of_sup_rel_of_fixed edgeFlip_edgeFlip hσy hσn hS with h1 | h1
    · exact ha₀y h1
    · exact ha₀n h1
  have hlab1 := M.labelling.mul_swap_update hysol ha₀y
  rw [ha₀] at hlab1
  have hlab : IsCycleLabelling (M.σ * swap a₀ (i₀, true))
      (Function.update (Function.update M.base (i₀, true) (Sum.inl none)) (i₀, false)
        (Sum.inl (some w))) := by
    refine hlab1.update (fun d hd => ?_) (fun d hd => ?_)
    · rw [Function.update_of_ne (by simp : ((i₀, false) : M.ι × Bool) ≠ (i₀, true)), hbn] at hd
      by_cases hdy : d = (i₀, true)
      · rw [hdy, Function.update_self] at hd
        exact absurd hd (by simp)
      · rw [Function.update_of_ne hdy] at hd
        exact M.eq_of_base_eq_inr hd
    · by_cases hdy : d = (i₀, true)
      · rw [hdy, Function.update_self] at hd
        exact absurd hd (by simp)
      · rw [Function.update_of_ne hdy] at hd
        exact M.base_ne_of_unused hw hw' d hd
  have hbase : ∀ i, i ≠ i₀ → ∀ b',
      Function.update (Function.update M.base (i₀, true) (Sum.inl none)) (i₀, false)
        (Sum.inl (some w)) (i, b') = M.base (i, b') := by
    intro i hi b'
    rw [Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1),
      Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1)]
  have hi₀L : i₀ ∉ L₁ ∧ i₀ ∉ L₂ := by
    rw [hL, List.mem_append] at hf
    exact ⟨fun h1 => hf (Or.inl h1), fun h1 => hf (Or.inr h1)⟩
  refine ⟨{ ι := M.ι
            fintype := M.fintype
            decEq := M.decEq
            σ := M.σ * swap a₀ (i₀, true)
            base := Function.update (Function.update M.base (i₀, true) (Sum.inl none)) (i₀, false)
              (Sum.inl (some w))
            root := M.root
            real := M.real
            front := L₁ ++ i₀ :: L₂
            nodup := ?_
            genusZero := hgz
            labelling := hlab
            base_root := fun b' => (hbase M.root (Ne.symm hroot) b').trans (M.base_root b')
            base_real := ?_
            base_front := ?_
            base_apex := ?_
            base_spare := ?_
            chain := ?_ }, ?_⟩
  · have h1 := M.nodup
    rw [hL] at h1
    have h2 : M.root :: (M.real ++ (L₁ ++ i₀ :: L₂)) = (M.root :: (M.real ++ L₁)) ++ i₀ :: L₂ := by
      simp
    rw [h2, List.nodup_middle, List.nodup_cons]
    refine ⟨?_, by simpa using h1⟩
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append, not_or]
    exact ⟨hroot, hr, hi₀L.1, hi₀L.2⟩
  · rw [← M.base_real]
    refine List.map_congr_left fun r hr' => ?_
    have hri : r ≠ i₀ := fun h1 => hr (h1 ▸ hr')
    rw [hbase r hri, hbase r hri]
  · rw [List.map_append, List.map_cons, List.map_append, List.map_cons, Function.update_self,
      ← hL₁, ← hL₂]
    congr 1
    · refine List.map_congr_left fun j hj => hbase j (fun h1 => hi₀L.1 (h1 ▸ hj)) false
    · congr 1
      refine List.map_congr_left fun j hj => hbase j (fun h1 => hi₀L.2 (h1 ▸ hj)) false
  · intro j hj
    by_cases hji : j = i₀
    · rw [hji, Function.update_of_ne (by simp), Function.update_self]
    · rw [hbase j hji]
      refine M.base_apex j ?_
      rw [hL]
      simp only [List.mem_append, List.mem_cons] at hj ⊢
      tauto
  · intro i hi hi' hi'' b'
    have hii : i ≠ i₀ := fun h1 => hi'' (by rw [h1]; simp)
    rw [hbase i hii]
    refine M.base_spare i hi hi' ?_ b'
    rw [hL]
    simp only [List.mem_append, List.mem_cons] at hi'' ⊢
    tauto
  · have h1 : ((M.root, false) :: ((L₁ ++ i₀ :: L₂).map fun j => ((j, true) : M.ι × Bool)) ++
        [(M.root, true)]) = A ++ a₀ :: (i₀, true) :: b :: B := by
      have h2 : ((M.root, false) :: ((L₁ ++ i₀ :: L₂).map fun j => ((j, true) : M.ι × Bool)) ++
          [(M.root, true)]) = ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) ++
            (i₀, true) :: ((L₂.map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) := by
        simp
      rw [h2, hA, hB, List.append_assoc, List.singleton_append]
    rw [h1]
    refine hchain.insert_of_imp hnd (fun p c hp hc hpc hcb => ?_) ?_ ?_
    · have hp1 : p ≠ a₀ := fun h2 => hcb (by rw [← hpc, h2, hσa₀])
      have hp2 : p ≠ (i₀, true) := fun h2 => by
        have h3 := M.base_of_mem_apexDarts (hdarts ▸ hp)
        rw [h2, hby] at h3
        exact absurd h3 (by simp)
      rw [Perm.mul_swap_apply_of_ne_of_ne M.σ hp1 hp2, hpc]
    · rw [Perm.mul_swap_apply_left, hσy]
    · rw [Perm.mul_swap_apply_right, hσa₀]
  · change k + M.real.length + (L₁ ++ i₀ :: L₂).length < Nat.card M.ι
    rw [hL] at hM
    simp only [List.length_append, List.length_cons] at hM ⊢
    omega

/-- **An edge between neighbours of the frontier.** If `u` and `v` follow each other in the
frontier, the edge from `u` to `v` may be added, and the frontier stays. -/
theorem IsPlaneFrontier.edge {n : ℕ} {es : List (Fin n × Fin n)} {l₁ l₂ : List (Fin n)}
    {u v : Fin n} (h : IsPlaneFrontier es (l₁ ++ u :: v :: l₂)) :
    IsPlaneFrontier (es ++ [(u, v)]) (l₁ ++ u :: v :: l₂) := by
  intro k
  obtain ⟨M, hM⟩ := h (k + 1)
  let _ := M.fintype
  let _ := M.decEq
  obtain ⟨i₀, hroot, hr, hf⟩ := M.exists_spare (by omega)
  have hbf := M.base_front
  rw [List.map_append, List.map_cons, List.map_cons] at hbf
  obtain ⟨L₁, L', hL, hL₁, hL'⟩ := List.map_eq_append_iff.1 hbf
  obtain ⟨j, L'', rfl, hj, hL''⟩ := List.map_eq_cons_iff.1 hL'
  obtain ⟨j', L₂, rfl, hj', hL₂⟩ := List.map_eq_cons_iff.1 hL''
  have hjf : j ∈ M.front := by rw [hL]; simp
  have hj'f : j' ∈ M.front := by rw [hL]; simp
  have hji : j ≠ i₀ := fun h1 => hf (h1 ▸ hjf)
  have hj'i : j' ≠ i₀ := fun h1 => hf (h1 ▸ hj'f)
  have hσj : M.σ (j, true) = (j', true) := by
    have h1 := M.chain
    have h2 : ((M.root, false) :: (M.front.map fun j => ((j, true) : M.ι × Bool)) ++
        [(M.root, true)]) = ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) ++
          (j, true) :: (j', true) :: ((L₂.map fun j => ((j, true) : M.ι × Bool)) ++
            [(M.root, true)]) := by
      rw [hL]
      simp
    rw [h2, List.isChain_append_cons_cons] at h1
    exact h1.2.1
  have hnsol := M.eq_of_base_eq_spare hroot hr hf false
  have hby : M.base (i₀, true) = Sum.inr (i₀, true) := M.base_spare i₀ hroot hr hf true
  have hbn : M.base (i₀, false) = Sum.inr (i₀, false) := M.base_spare i₀ hroot hr hf false
  have hσy : M.σ (i₀, true) = (i₀, true) := M.apply_spare hroot hr hf true
  have hσn : M.σ (i₀, false) = (i₀, false) := M.apply_spare hroot hr hf false
  have hbp : M.base (M.σ⁻¹ (j, false)) = Sum.inl (some u) := (M.labelling.base_inv _).trans hj
  have hσp : M.σ (M.σ⁻¹ (j, false)) = (j, false) := M.σ.apply_symm_apply _
  have hpn1 : M.σ⁻¹ (j, false) ≠ (i₀, false) := fun h1 => by
    rw [h1, hbn] at hbp
    exact absurd hbp (by simp)
  have hpn2 : M.σ⁻¹ (j, false) ≠ (i₀, true) := fun h1 => by
    rw [h1, hby] at hbp
    exact absurd hbp (by simp)
  have hgz1 : IsGenusZero (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false)) (edgeFlip M.ι) := by
    refine M.genusZero.mul_swap_left_of_not_rel edgeFlip_edgeFlip fun hS => ?_
    rcases eq_or_eq_of_sup_rel_of_fixed edgeFlip_edgeFlip hσn hσy hS with h1 | h1
    · exact hpn1 h1
    · exact hpn2 h1
  have hlab1 := M.labelling.mul_swap_update hnsol hpn1
  rw [hbp] at hlab1
  have hσ1n2 : (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false)) (i₀, true) = (i₀, true) := by
    rw [Perm.mul_swap_apply_of_ne_of_ne M.σ (Ne.symm hpn2) (by simp), hσy]
  have hx2n2 : ((j', false) : M.ι × Bool) ≠ (i₀, true) := by simp
  have hgz2 : IsGenusZero (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false) * swap (j', false) (i₀, true))
      (edgeFlip M.ι) := by
    refine hgz1.mul_swap_left_of_sameCycle_face edgeFlip_edgeFlip
      (fun hs => hx2n2 (eq_of_sameCycle_of_apply_eq hσ1n2 hs)) ?_
    have s1 : (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false) * edgeFlip M.ι) (i₀, false) =
        (i₀, true) := by
      rw [Perm.mul_apply]
      exact hσ1n2
    have s2 : (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false) * edgeFlip M.ι) (i₀, true) =
        (j, false) := by
      rw [Perm.mul_apply]
      change (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false)) (i₀, false) = (j, false)
      rw [Perm.mul_swap_apply_right, hσp]
    have s3 : (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false) * edgeFlip M.ι) (j, false) =
        (j', true) := by
      rw [Perm.mul_apply]
      change (M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false)) (j, true) = (j', true)
      have h1 : ((j, true) : M.ι × Bool) ≠ M.σ⁻¹ (j, false) := fun h1 => by
        rw [← h1, M.base_apex j hjf] at hbp
        exact absurd hbp (by simp)
      rw [Perm.mul_swap_apply_of_ne_of_ne M.σ h1 (by simp [hji]), hσj]
    exact ((sameCycle_of_apply_eq s1).trans
      ((sameCycle_of_apply_eq s2).trans (sameCycle_of_apply_eq s3))).symm
  have hlab2 := hlab1.mul_swap_update (x := (j', false)) (y := (i₀, true)) (fun d hd => by
    rw [Function.update_of_ne (by simp : ((i₀, true) : M.ι × Bool) ≠ (i₀, false)), hby] at hd
    by_cases hdn : d = (i₀, false)
    · rw [hdn, Function.update_self] at hd
      exact absurd hd (by simp)
    · rw [Function.update_of_ne hdn] at hd
      exact M.eq_of_base_eq_inr hd) hx2n2
  rw [Function.update_of_ne (by simp [hj'i] : ((j', false) : M.ι × Bool) ≠ (i₀, false)), hj']
    at hlab2
  have hbase : ∀ i, i ≠ i₀ → ∀ b',
      Function.update (Function.update M.base (i₀, false) (Sum.inl (some u))) (i₀, true)
        (Sum.inl (some v)) (i, b') = M.base (i, b') := by
    intro i hi b'
    rw [Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1),
      Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1)]
  refine ⟨{ ι := M.ι
            fintype := M.fintype
            decEq := M.decEq
            σ := M.σ * swap (M.σ⁻¹ (j, false)) (i₀, false) * swap (j', false) (i₀, true)
            base := Function.update (Function.update M.base (i₀, false) (Sum.inl (some u)))
              (i₀, true) (Sum.inl (some v))
            root := M.root
            real := M.real ++ [i₀]
            front := M.front
            nodup := ?_
            genusZero := hgz2
            labelling := hlab2
            base_root := fun b' => (hbase M.root (Ne.symm hroot) b').trans (M.base_root b')
            base_real := ?_
            base_front := ?_
            base_apex := fun i hi => (hbase i (fun h1 => hf (h1 ▸ hi)) true).trans
              (M.base_apex i hi)
            base_spare := ?_
            chain := ?_ }, ?_⟩
  · have h1 := M.nodup
    have h2 : M.root :: (M.real ++ [i₀] ++ M.front) = (M.root :: M.real) ++ i₀ :: M.front := by
      simp
    rw [h2, List.nodup_middle, List.nodup_cons]
    refine ⟨?_, by simpa using h1⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, not_or]
    exact ⟨hroot, hr, hf⟩
  · rw [List.map_append, List.map_append, ← M.base_real]
    congr 1
    · refine List.map_congr_left fun r hr' => ?_
      have hri : r ≠ i₀ := fun h1 => hr (h1 ▸ hr')
      rw [hbase r hri, hbase r hri]
    · rw [List.map_singleton, List.map_singleton, Function.update_self,
        Function.update_of_ne (by simp), Function.update_self]
  · rw [← M.base_front]
    exact List.map_congr_left fun i hi => hbase i (fun h1 => hf (h1 ▸ hi)) false
  · intro i hi hi' hi'' b'
    have hii : i ≠ i₀ := fun h1 => hi' (by rw [h1]; simp)
    rw [hbase i hii]
    exact M.base_spare i hi (fun h1 => hi' (List.mem_append_left _ h1)) hi'' b'
  · refine M.chain.imp_of_mem_imp fun a c ha _ hac => ?_
    have hba : M.base a = Sum.inl none := M.base_of_mem_apexDarts ha
    have h1 : a ≠ M.σ⁻¹ (j, false) := fun h1 => by
      rw [h1, hbp] at hba
      exact absurd hba (by simp)
    have h2 : a ≠ (i₀, false) := fun h1 => by
      rw [h1, hbn] at hba
      exact absurd hba (by simp)
    have h3 : a ≠ (j', false) := fun h1 => by
      rw [h1, hj'] at hba
      exact absurd hba (by simp)
    have h4 : a ≠ (i₀, true) := fun h1 => by
      rw [h1, hby] at hba
      exact absurd hba (by simp)
    rw [Perm.mul_swap_apply_of_ne_of_ne _ h3 h4, Perm.mul_swap_apply_of_ne_of_ne M.σ h1 h2, hac]
  · change k + (M.real ++ [i₀]).length + M.front.length < Nat.card M.ι
    rw [List.length_append, List.length_singleton]
    omega

/-- **A repeated entry of the frontier.** An entry of the frontier may be repeated: the vertex
is joined to the apex by a second edge beside the first. -/
theorem IsPlaneFrontier.dup {n : ℕ} {es : List (Fin n × Fin n)} {l₁ l₂ : List (Fin n)}
    {u : Fin n} (h : IsPlaneFrontier es (l₁ ++ u :: l₂)) :
    IsPlaneFrontier es (l₁ ++ u :: u :: l₂) := by
  intro k
  obtain ⟨M, hM⟩ := h (k + 1)
  let _ := M.fintype
  let _ := M.decEq
  obtain ⟨i₀, hroot, hr, hf⟩ := M.exists_spare (by omega)
  have hbf := M.base_front
  rw [List.map_append, List.map_cons] at hbf
  obtain ⟨L₁, L', hL, hL₁, hL'⟩ := List.map_eq_append_iff.1 hbf
  obtain ⟨j, L₂, rfl, hj, hL₂⟩ := List.map_eq_cons_iff.1 hL'
  have hjf : j ∈ M.front := by rw [hL]; simp
  have hji : j ≠ i₀ := fun h1 => hf (h1 ▸ hjf)
  obtain ⟨A, a₀, b, B, hA, hB, hdarts⟩ := M.exists_apexDarts_eq hL
  have hb : b = (j, true) := by
    rw [List.map_cons, List.cons_append] at hB
    exact (List.cons_eq_cons.1 hB).1.symm
  have hchain : List.IsChain (fun d d' => M.σ d = d') (A ++ a₀ :: b :: B) := hdarts ▸ M.chain
  have hnd : (A ++ a₀ :: b :: B).Nodup := hdarts ▸ M.nodup_apexDarts
  have ha₀ : M.base a₀ = Sum.inl none :=
    M.base_of_mem_apexDarts (by rw [hdarts]; simp)
  have hysol := M.eq_of_base_eq_spare hroot hr hf true
  have hby : M.base (i₀, true) = Sum.inr (i₀, true) := M.base_spare i₀ hroot hr hf true
  have hbn : M.base (i₀, false) = Sum.inr (i₀, false) := M.base_spare i₀ hroot hr hf false
  have hσy : M.σ (i₀, true) = (i₀, true) := M.apply_spare hroot hr hf true
  have hσn : M.σ (i₀, false) = (i₀, false) := M.apply_spare hroot hr hf false
  have ha₀y : a₀ ≠ (i₀, true) := fun h1 => by
    rw [h1, hby] at ha₀
    exact absurd ha₀ (by simp)
  have ha₀n : a₀ ≠ (i₀, false) := fun h1 => by
    rw [h1, hbn] at ha₀
    exact absurd ha₀ (by simp)
  have ha₀j : a₀ ≠ (j, false) := fun h1 => by
    rw [h1, hj] at ha₀
    exact absurd ha₀ (by simp)
  have hσa₀ : M.σ a₀ = (j, true) := hb ▸ (List.isChain_append_cons_cons.1 hchain).2.1
  have hgz1 : IsGenusZero (M.σ * swap a₀ (i₀, true)) (edgeFlip M.ι) := by
    refine M.genusZero.mul_swap_left_of_not_rel edgeFlip_edgeFlip fun hS => ?_
    rcases eq_or_eq_of_sup_rel_of_fixed edgeFlip_edgeFlip hσy hσn hS with h1 | h1
    · exact ha₀y h1
    · exact ha₀n h1
  have hlab1 := M.labelling.mul_swap_update hysol ha₀y
  rw [ha₀] at hlab1
  have hσ1n : (M.σ * swap a₀ (i₀, true)) (i₀, false) = (i₀, false) := by
    rw [Perm.mul_swap_apply_of_ne_of_ne M.σ (Ne.symm ha₀n) (by simp), hσn]
  have hjn : ((j, false) : M.ι × Bool) ≠ (i₀, false) := by simp [hji]
  have hgz2 : IsGenusZero (M.σ * swap a₀ (i₀, true) * swap (j, false) (i₀, false))
      (edgeFlip M.ι) := by
    refine hgz1.mul_swap_left_of_sameCycle_face edgeFlip_edgeFlip
      (fun hs => hjn (eq_of_sameCycle_of_apply_eq hσ1n hs)) ?_
    have s1 : (M.σ * swap a₀ (i₀, true) * edgeFlip M.ι) (i₀, true) = (i₀, false) := by
      rw [Perm.mul_apply]
      exact hσ1n
    have s2 : (M.σ * swap a₀ (i₀, true) * edgeFlip M.ι) (i₀, false) = (j, true) := by
      rw [Perm.mul_apply]
      change (M.σ * swap a₀ (i₀, true)) (i₀, true) = (j, true)
      rw [Perm.mul_swap_apply_right, hσa₀]
    exact ((sameCycle_of_apply_eq s1).trans (sameCycle_of_apply_eq s2)).symm
  have hlab2 := hlab1.mul_swap_update (x := (j, false)) (y := (i₀, false)) (fun d hd => by
    rw [Function.update_of_ne (by simp : ((i₀, false) : M.ι × Bool) ≠ (i₀, true)), hbn] at hd
    by_cases hdy : d = (i₀, true)
    · rw [hdy, Function.update_self] at hd
      exact absurd hd (by simp)
    · rw [Function.update_of_ne hdy] at hd
      exact M.eq_of_base_eq_inr hd) hjn
  rw [Function.update_of_ne (by simp : ((j, false) : M.ι × Bool) ≠ (i₀, true)), hj] at hlab2
  have hbase : ∀ i, i ≠ i₀ → ∀ b',
      Function.update (Function.update M.base (i₀, true) (Sum.inl none)) (i₀, false)
        (Sum.inl (some u)) (i, b') = M.base (i, b') := by
    intro i hi b'
    rw [Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1),
      Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1)]
  have hi₀L : i₀ ∉ L₁ ∧ i₀ ∉ j :: L₂ := by
    rw [hL, List.mem_append] at hf
    exact ⟨fun h1 => hf (Or.inl h1), fun h1 => hf (Or.inr h1)⟩
  refine ⟨{ ι := M.ι
            fintype := M.fintype
            decEq := M.decEq
            σ := M.σ * swap a₀ (i₀, true) * swap (j, false) (i₀, false)
            base := Function.update (Function.update M.base (i₀, true) (Sum.inl none)) (i₀, false)
              (Sum.inl (some u))
            root := M.root
            real := M.real
            front := L₁ ++ i₀ :: j :: L₂
            nodup := ?_
            genusZero := hgz2
            labelling := hlab2
            base_root := fun b' => (hbase M.root (Ne.symm hroot) b').trans (M.base_root b')
            base_real := ?_
            base_front := ?_
            base_apex := ?_
            base_spare := ?_
            chain := ?_ }, ?_⟩
  · have h1 := M.nodup
    rw [hL] at h1
    have h2 : M.root :: (M.real ++ (L₁ ++ i₀ :: j :: L₂)) =
        (M.root :: (M.real ++ L₁)) ++ i₀ :: j :: L₂ := by
      simp
    rw [h2, List.nodup_middle, List.nodup_cons]
    refine ⟨?_, by simpa using h1⟩
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append, not_or]
    exact ⟨hroot, hr, hi₀L.1, fun h1 => hi₀L.2 (List.mem_cons.2 (Or.inl h1)),
      fun h1 => hi₀L.2 (List.mem_cons.2 (Or.inr h1))⟩
  · rw [← M.base_real]
    refine List.map_congr_left fun r hr' => ?_
    have hri : r ≠ i₀ := fun h1 => hr (h1 ▸ hr')
    rw [hbase r hri, hbase r hri]
  · have e1 : ∀ L : List M.ι, i₀ ∉ L →
        (L.map fun j => Function.update (Function.update M.base (i₀, true) (Sum.inl none))
          (i₀, false) (Sum.inl (some u)) (j, false)) = L.map fun j => M.base (j, false) :=
      fun L hiL => List.map_congr_left fun i hi => hbase i (fun h1 => hiL (h1 ▸ hi)) false
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, List.map_cons,
      List.map_cons, Function.update_self, e1 L₁ hi₀L.1,
      e1 L₂ (fun h1 => hi₀L.2 (List.mem_cons_of_mem _ h1)), hbase j hji false, hj, hL₁, hL₂]
  · intro i hi
    by_cases hii : i = i₀
    · rw [hii, Function.update_of_ne (by simp), Function.update_self]
    · rw [hbase i hii]
      refine M.base_apex i ?_
      rw [hL]
      simp only [List.mem_append, List.mem_cons] at hi ⊢
      tauto
  · intro i hi hi' hi'' b'
    have hii : i ≠ i₀ := fun h1 => hi'' (by rw [h1]; simp)
    rw [hbase i hii]
    refine M.base_spare i hi hi' ?_ b'
    rw [hL]
    simp only [List.mem_append, List.mem_cons] at hi'' ⊢
    tauto
  · have h1 : ((M.root, false) ::
        ((L₁ ++ i₀ :: j :: L₂).map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) =
          A ++ a₀ :: (i₀, true) :: b :: B := by
      have h2 : ((M.root, false) ::
          ((L₁ ++ i₀ :: j :: L₂).map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) =
            ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) ++ (i₀, true) ::
              (((j :: L₂).map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) := by
        simp
      rw [h2, hA, hB, List.append_assoc, List.singleton_append]
    rw [h1]
    refine hchain.insert_of_imp hnd (fun p c hp hc hpc hcb => ?_) ?_ ?_
    · have hbp : M.base p = Sum.inl none := M.base_of_mem_apexDarts (hdarts ▸ hp)
      have hp1 : p ≠ a₀ := fun h2 => hcb (by rw [← hpc, h2, hσa₀, hb])
      have hp2 : p ≠ (i₀, true) := fun h2 => by
        rw [h2, hby] at hbp
        exact absurd hbp (by simp)
      have hp3 : p ≠ (j, false) := fun h2 => by
        rw [h2, hj] at hbp
        exact absurd hbp (by simp)
      have hp4 : p ≠ (i₀, false) := fun h2 => by
        rw [h2, hbn] at hbp
        exact absurd hbp (by simp)
      rw [Perm.mul_swap_apply_of_ne_of_ne _ hp3 hp4, Perm.mul_swap_apply_of_ne_of_ne M.σ hp1 hp2,
        hpc]
    · rw [Perm.mul_swap_apply_of_ne_of_ne _ ha₀j ha₀n, Perm.mul_swap_apply_left, hσy]
    · rw [Perm.mul_swap_apply_of_ne_of_ne _ (by simp) (by simp), Perm.mul_swap_apply_right,
        hσa₀, hb]
  · change k + M.real.length + (L₁ ++ i₀ :: j :: L₂).length < Nat.card M.ι
    rw [hL] at hM
    simp only [List.length_append, List.length_cons] at hM ⊢
    omega

/-- **Dropping an entry of the frontier.** An entry of the frontier may be dropped: its edge to
the apex is taken away. -/
theorem IsPlaneFrontier.drop {n : ℕ} {es : List (Fin n × Fin n)} {l₁ l₂ : List (Fin n)}
    {u : Fin n} (h : IsPlaneFrontier es (l₁ ++ u :: l₂)) : IsPlaneFrontier es (l₁ ++ l₂) := by
  intro k
  obtain ⟨M, hM⟩ := h k
  let _ := M.fintype
  let _ := M.decEq
  have hbf := M.base_front
  rw [List.map_append, List.map_cons] at hbf
  obtain ⟨L₁, L', hL, hL₁, hL'⟩ := List.map_eq_append_iff.1 hbf
  obtain ⟨j, L₂, rfl, hj, hL₂⟩ := List.map_eq_cons_iff.1 hL'
  have hjf : j ∈ M.front := by rw [hL]; simp
  have hjroot : j ≠ M.root := fun h1 => M.root_notMem_front (h1 ▸ hjf)
  have hjL : j ∉ L₁ ∧ j ∉ L₂ := by
    have h1 := (List.nodup_append.1 (List.nodup_cons.1 M.nodup).2).2.1
    rw [hL, List.nodup_middle, List.nodup_cons, List.mem_append] at h1
    exact ⟨fun h2 => h1.1 (Or.inl h2), fun h2 => h1.1 (Or.inr h2)⟩
  obtain ⟨A, a₀, b₀, B₀, hA, hB₀, hdarts⟩ := M.exists_apexDarts_eq hL
  rw [List.map_cons, List.cons_append] at hB₀
  obtain ⟨hb₀, hB₀'⟩ := List.cons_eq_cons.1 hB₀
  obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil
    (l := (L₂.map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) (by simp)
  rw [← hb₀, ← hB₀', hB] at hdarts
  have hchain : List.IsChain (fun d d' => M.σ d = d') (A ++ a₀ :: (j, true) :: b :: B) :=
    hdarts ▸ M.chain
  have hnd : (A ++ a₀ :: (j, true) :: b :: B).Nodup := hdarts ▸ M.nodup_apexDarts
  have hσa₀ : M.σ a₀ = (j, true) := (List.isChain_append_cons_cons.1 hchain).2.1
  have hσa : M.σ (j, true) = b :=
    (List.isChain_cons_cons.1 (List.isChain_append_cons_cons.1 hchain).2.2).1
  have hinv : M.σ⁻¹ (j, true) = a₀ := by
    rw [Perm.inv_eq_iff_eq, hσa₀]
  have ha₀ : M.base a₀ = Sum.inl none :=
    M.base_of_mem_apexDarts (by rw [hdarts]; simp)
  have hbb : M.base b = Sum.inl none :=
    M.base_of_mem_apexDarts (by rw [hdarts]; simp)
  have hgz := (M.genusZero.mul_swap_inv_self edgeFlip_edgeFlip (j, true)).mul_swap_inv_self
    edgeFlip_edgeFlip (j, false)
  have hlab1 := M.labelling.mul_swap_inv_update (j, true)
    (M.base_ne_inr (Or.inr (Or.inr hjf)) true)
  have hlab2 := hlab1.mul_swap_inv_update (j, false) (l := Sum.inr (j, false)) (fun d hd => by
    by_cases hda : d = (j, true)
    · rw [hda, Function.update_self] at hd
      exact absurd (Sum.inr.inj hd) (by simp)
    · rw [Function.update_of_ne hda] at hd
      exact M.base_ne_inr (Or.inr (Or.inr hjf)) false d hd)
  have hbase : ∀ i, i ≠ j → ∀ b',
      Function.update (Function.update M.base (j, true) (Sum.inr (j, true))) (j, false)
        (Sum.inr (j, false)) (i, b') = M.base (i, b') := by
    intro i hi b'
    rw [Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1),
      Function.update_of_ne (fun h1 => hi (Prod.ext_iff.1 h1).1)]
  have hσ1 : ∀ p, M.base p = Sum.inl none → ∀ c, M.base c = Sum.inl none →
      (M.σ * swap (M.σ⁻¹ (j, true)) (j, true)) p = c →
      (M.σ * swap (M.σ⁻¹ (j, true)) (j, true) *
        swap ((M.σ * swap (M.σ⁻¹ (j, true)) (j, true))⁻¹ (j, false)) (j, false)) p = c := by
    intro p hp c hc hpc
    have h1 : p ≠ (M.σ * swap (M.σ⁻¹ (j, true)) (j, true))⁻¹ (j, false) := fun h1 => by
      have h3 : (M.σ * swap (M.σ⁻¹ (j, true)) (j, true)) p = (j, false) := by
        rw [h1]
        exact Equiv.apply_symm_apply _ _
      rw [← hpc, h3, hj] at hc
      exact absurd hc (by simp)
    have h2 : p ≠ (j, false) := fun h2 => by
      rw [h2, hj] at hp
      exact absurd hp (by simp)
    rw [Perm.mul_swap_apply_of_ne_of_ne _ h1 h2, hpc]
  refine ⟨{ ι := M.ι
            fintype := M.fintype
            decEq := M.decEq
            σ := M.σ * swap (M.σ⁻¹ (j, true)) (j, true) *
              swap ((M.σ * swap (M.σ⁻¹ (j, true)) (j, true))⁻¹ (j, false)) (j, false)
            base := Function.update (Function.update M.base (j, true) (Sum.inr (j, true)))
              (j, false) (Sum.inr (j, false))
            root := M.root
            real := M.real
            front := L₁ ++ L₂
            nodup := ?_
            genusZero := hgz
            labelling := hlab2
            base_root := fun b' => (hbase M.root (Ne.symm hjroot) b').trans (M.base_root b')
            base_real := ?_
            base_front := ?_
            base_apex := ?_
            base_spare := ?_
            chain := ?_ }, ?_⟩
  · have h1 := M.nodup
    rw [hL] at h1
    have h2 : M.root :: (M.real ++ (L₁ ++ j :: L₂)) = (M.root :: (M.real ++ L₁)) ++ j :: L₂ := by
      simp
    rw [h2, List.nodup_middle, List.nodup_cons] at h1
    simpa using h1.2
  · rw [← M.base_real]
    refine List.map_congr_left fun r hr' => ?_
    have hrj : r ≠ j := fun h1 => M.notMem_front_of_mem_real hr' (h1 ▸ hjf)
    rw [hbase r hrj, hbase r hrj]
  · rw [List.map_append, List.map_append, ← hL₁, ← hL₂]
    congr 1
    · refine List.map_congr_left fun i hi => hbase i (fun h1 => hjL.1 (h1 ▸ hi)) false
    · refine List.map_congr_left fun i hi => hbase i (fun h1 => hjL.2 (h1 ▸ hi)) false
  · intro i hi
    have hij : i ≠ j := fun h1 => by
      rw [h1, List.mem_append] at hi
      exact hi.elim hjL.1 hjL.2
    rw [hbase i hij]
    refine M.base_apex i ?_
    rw [hL]
    simp only [List.mem_append, List.mem_cons] at hi ⊢
    tauto
  · intro i hi hi' hi'' b'
    by_cases hij : i = j
    · rw [hij]
      cases b'
      · rw [Function.update_self]
      · rw [Function.update_of_ne (by simp), Function.update_self]
    · rw [hbase i hij]
      refine M.base_spare i hi hi' ?_ b'
      rw [hL]
      simp only [List.mem_append, List.mem_cons] at hi'' ⊢
      tauto
  · have h1 : ((M.root, false) :: ((L₁ ++ L₂).map fun j => ((j, true) : M.ι × Bool)) ++
        [(M.root, true)]) = A ++ a₀ :: b :: B := by
      have h2 : ((M.root, false) :: ((L₁ ++ L₂).map fun j => ((j, true) : M.ι × Bool)) ++
          [(M.root, true)]) = ((M.root, false) :: L₁.map fun j => ((j, true) : M.ι × Bool)) ++
            ((L₂.map fun j => ((j, true) : M.ι × Bool)) ++ [(M.root, true)]) := by
        simp
      rw [h2, hA, hB, List.append_assoc, List.singleton_append]
    rw [h1]
    refine hchain.erase_of_imp hnd (fun p c hp hc hpc hca hpa => ?_) ?_
    · have hbp : M.base p = Sum.inl none := M.base_of_mem_apexDarts (hdarts ▸ hp)
      have hbc : M.base c = Sum.inl none := M.base_of_mem_apexDarts (hdarts ▸ hc)
      refine hσ1 p hbp c hbc ?_
      have h2 : p ≠ M.σ⁻¹ (j, true) := fun h2 =>
        hca (by rw [← hpc, h2]; exact Equiv.apply_symm_apply _ _)
      rw [Perm.mul_swap_apply_of_ne_of_ne M.σ h2 hpa, hpc]
    · refine hσ1 a₀ ha₀ b hbb ?_
      rw [hinv, Perm.mul_swap_apply_left, hσa]
  · change k + M.real.length + (L₁ ++ L₂).length < Nat.card M.ι
    rw [hL] at hM
    simp only [List.length_append, List.length_cons] at hM ⊢
    omega

end Graph
