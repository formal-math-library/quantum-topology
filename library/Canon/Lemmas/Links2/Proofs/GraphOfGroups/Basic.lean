/-
The graphs of groups of the proofs are the official graphs of groups with a few choices.
-/
import Canon.GroupTheory.GraphOfGroups
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Graphs of groups

`LowDimensionalTopology.GraphGroup K V D` describes a graph of groups by its edges in both directions, the
darts `D`, with the vertex groups inside one group `K` and with a rooted spanning tree.  The
official `BassSerre.GraphOfGroups` has edges with a chosen direction and an abstract group at every
vertex and every edge.  With a direction for every edge the first is the second, and up to
isomorphism every official graph of groups with its vertices and edges in the lowest universe
arises in this way.

## Main definitions and results

* `Published2.Links.GraphOfGroups.toOfficial`: the official graph of groups.
* `Published2.Links.GraphOfGroups.exists_isDirection`: directions exist.
* `Published2.Links.GraphOfGroups.Iso`: isomorphisms of official graphs of groups.
* `Published2.Links.GraphOfGroups.exists_iso_toOfficial_iff`: the official graphs of groups that
  arise.
-/

noncomputable section

namespace Published2.Links.GraphOfGroups

open LowDimensionalTopology

universe u

section ToOfficial

variable {K : Type u} [Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- The set `P` of darts has exactly one dart from every pair of opposite ones, which is a choice of
a direction for every edge. -/
def IsDirection (P : Set D) : Prop := ∀ d, Γ.rev d ∈ P ↔ d ∉ P

/-- Every graph of groups of the proofs has a direction for its edges. -/
theorem exists_isDirection : ∃ P, IsDirection Γ P := by
  refine ⟨{d | WellOrderingRel d (Γ.rev d)}, fun d => ?_⟩
  simp only [Set.mem_ofPred_eq, Γ.rev_rev]
  refine ⟨fun h h' => asymm_of WellOrderingRel h h', fun h => ?_⟩
  exact ((trichotomous_of WellOrderingRel d (Γ.rev d)).resolve_left h).resolve_left
    (Γ.rev_ne d).symm

/-- The gluing along a dart as a homomorphism to the group at its end. -/
def glue (d : D) : Γ.edge d →* Γ.grp (Γ.tgt d) where
  toFun a := ⟨Γ.tr d a, Γ.tr_mem_grp a.2⟩
  map_one' := Subtype.ext (Γ.tr_one d)
  map_mul' a b := Subtype.ext (Γ.tr_mul d a a.2 b b.2)

variable {P : Set D} (hP : IsDirection Γ P)

/-- **A graph of groups of the proofs as an official one**, for a direction of its edges: the same
vertices with the same groups, for every dart of the direction an edge from its start to its end
with the subgroup of the dart, and as homomorphisms the inclusion and the gluing. -/
def toOfficial : BassSerre.GraphOfGroups.{u} where
  V := ULift V
  E := ULift P
  tail e := ⟨Γ.src e.down⟩
  head e := ⟨Γ.tgt e.down⟩
  nonempty := ⟨⟨Γ.root⟩⟩
  connected := by
    let R : ULift.{u} V → ULift.{u} V → Prop := fun a b => ∃ e : ULift.{u} P,
      ((⟨Γ.src e.down⟩ : ULift V) = a ∧ (⟨Γ.tgt e.down⟩ : ULift V) = b) ∨
        ((⟨Γ.src e.down⟩ : ULift V) = b ∧ (⟨Γ.tgt e.down⟩ : ULift V) = a)
    have hsymm : Std.Symm R := ⟨fun a b ⟨e, he⟩ => ⟨e, he.symm⟩⟩
    have hroot : ∀ n v, Γ.rank v < n → Relation.ReflTransGen R ⟨Γ.root⟩ ⟨v⟩ := by
      intro n
      induction n with
      | zero => exact fun v h => absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro v hv
        by_cases h : v = Γ.root
        · rw [h]
        · refine (ih _ ((Γ.rank_parent v h).trans_le (Nat.lt_succ_iff.1 hv))).tail ?_
          by_cases hd : Γ.parent v h ∈ P
          · exact ⟨⟨_, hd⟩, .inl ⟨rfl, congrArg _ (Γ.src_rev_parent v h)⟩⟩
          · exact ⟨⟨_, (hP _).2 hd⟩, .inr ⟨congrArg _ (Γ.src_rev_parent v h),
              congrArg _ (Γ.tgt_rev _)⟩⟩
    exact fun x y => (symm_of (Relation.ReflTransGen R) (hroot _ x.down (Nat.lt_succ_self _))).trans
      (hroot _ y.down (Nat.lt_succ_self _))
  vertexGroup v := Γ.grp v.down
  edgeGroup e := Γ.edge e.down
  α e := Subgroup.inclusion (Γ.edge_le e.down)
  ω e := glue Γ e.down
  α_injective e := Subgroup.inclusion_injective _
  ω_injective e a b h := Subtype.ext <| by
    rw [← Γ.tr_rev e.down a a.2, ← Γ.tr_rev e.down b b.2]
    exact congrArg (Γ.tr _) (Subtype.ext_iff.1 h)

end ToOfficial

/-- An isomorphism of official graphs of groups: bijections of the vertices and of the edges that
respect tails and heads, and isomorphisms of the vertex groups and of the edge groups that respect
the homomorphisms from edge groups to vertex groups. -/
structure Iso (G H : BassSerre.GraphOfGroups.{u}) where
  /-- The bijection of the vertices. -/
  vertex : G.V ≃ H.V
  /-- The bijection of the edges. -/
  edge : G.E ≃ H.E
  /-- Tails go to tails. -/
  tail_edge : ∀ e, vertex (G.tail e) = H.tail (edge e)
  /-- Heads go to heads. -/
  head_edge : ∀ e, vertex (G.head e) = H.head (edge e)
  /-- The isomorphisms of the vertex groups. -/
  vertexGroup : ∀ v, G.vertexGroup v ≃* H.vertexGroup (vertex v)
  /-- The isomorphisms of the edge groups. -/
  edgeGroup : ∀ e, G.edgeGroup e ≃* H.edgeGroup (edge e)
  /-- They respect the homomorphisms to the groups of the tails. -/
  α_edgeGroup : ∀ e a, HEq (vertexGroup (G.tail e) (G.α e a)) (H.α (edge e) (edgeGroup e a))
  /-- They respect the homomorphisms to the groups of the heads. -/
  ω_edgeGroup : ∀ e a, HEq (vertexGroup (G.head e) (G.ω e a)) (H.ω (edge e) (edgeGroup e a))

/-- Distances from a vertex of a connected graph: every other vertex has a neighbour that is nearer
to the chosen one. -/
private theorem exists_rank {V : Type*} {R : V → V → Prop} {x₀ : V}
    (h : ∀ x, Relation.ReflTransGen R x₀ x) :
    ∃ rank : V → ℕ, ∀ v ≠ x₀, ∃ u, R u v ∧ rank u < rank v := by
  classical
  let reach : ℕ → V → Prop := fun n =>
    Nat.rec (motive := fun _ => V → Prop) (fun v => v = x₀) (fun _ p v => ∃ u, p u ∧ R u v) n
  have hreach : ∀ v, ∃ n, reach n v := fun v => by
    induction h v with
    | refl => exact ⟨0, rfl⟩
    | tail _ huv ih => exact ⟨ih.choose + 1, _, ih.choose_spec, huv⟩
  refine ⟨fun v => Nat.find (hreach v), fun v hv => ?_⟩
  have hs : reach (Nat.find (hreach v)) v := Nat.find_spec (hreach v)
  have h0 : Nat.find (hreach v) ≠ 0 := fun h0 => by
    rw [h0] at hs
    exact hv hs
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hn] at hs
  obtain ⟨u, hu, huv⟩ := hs
  exact ⟨u, huv, (Nat.lt_succ_of_le (Nat.find_min' _ hu)).trans_eq hn.symm⟩

section OfOfficial

variable (G : BassSerre.GraphOfGroups.{u})

open Classical in
/-- The group of an edge in the product of the vertex groups, at its tail or at its head. -/
private def incl (e : G.E) : Bool → (G.edgeGroup e →* ∀ v, G.vertexGroup v)
  | true => (MonoidHom.mulSingle G.vertexGroup (G.tail e)).comp (G.α e)
  | false => (MonoidHom.mulSingle G.vertexGroup (G.head e)).comp (G.ω e)

private theorem incl_injective (e : G.E) (b : Bool) : Function.Injective (incl G e b) := by
  classical
  cases b
  · exact (Pi.mulSingle_injective (G.head e)).comp (G.ω_injective e)
  · exact (Pi.mulSingle_injective (G.tail e)).comp (G.α_injective e)

/-- The gluing along an edge in the product of the vertex groups. -/
private def gl (e : G.E) (b : Bool) (k : ∀ v, G.vertexGroup v) : ∀ v, G.vertexGroup v :=
  incl G e (!b) (Function.invFun (incl G e b) k)

private theorem gl_incl (e : G.E) (b : Bool) (a : G.edgeGroup e) :
    gl G e b (incl G e b a) = incl G e (!b) a :=
  congrArg _ (Function.leftInverse_invFun (incl_injective G e b) a)

/-- The end of an edge. -/
private def endOf (e : G.E) : Bool → G.V
  | true => G.tail e
  | false => G.head e

variable [Small.{0} G.V] [Small.{0} G.E]

open Classical in
/-- An official graph of groups with its vertex groups in their product, a root, and a spanning tree
of shortest paths. -/
private theorem exists_graphGroup :
    ∃ Γ : GraphGroup (∀ v, G.vertexGroup v) (Shrink.{0} G.V) (Shrink.{0} G.E × Bool),
      (∀ d, Γ.src d = equivShrink _ (endOf G ((equivShrink _).symm d.1) d.2)) ∧
      (∀ d, Γ.rev d = (d.1, !d.2)) ∧
      (∀ v, Γ.grp v = (MonoidHom.mulSingle G.vertexGroup ((equivShrink _).symm v)).range) ∧
      (∀ d, Γ.edge d = (incl G ((equivShrink _).symm d.1) d.2).range) ∧
      ∀ d, Γ.tr d = gl G ((equivShrink _).symm d.1) d.2 := by
  obtain ⟨x₀⟩ := G.nonempty
  obtain ⟨rank, hrank⟩ := exists_rank (G.connected x₀)
  have hparent : ∀ v : Shrink.{0} G.V, v ≠ equivShrink _ x₀ → ∃ d : Shrink.{0} G.E × Bool,
      endOf G ((equivShrink _).symm d.1) (!d.2) = (equivShrink _).symm v ∧
      rank (endOf G ((equivShrink _).symm d.1) d.2) < rank ((equivShrink _).symm v) := by
    intro v hv
    obtain ⟨u, ⟨e, he⟩, hu⟩ := hrank ((equivShrink _).symm v) fun h =>
      hv ((Equiv.symm_apply_eq _).1 h)
    rcases he with ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact ⟨(equivShrink _ e, true), by simpa [endOf] using h, by simpa [endOf] using hu⟩
    · exact ⟨(equivShrink _ e, false), by simpa [endOf] using h, by simpa [endOf] using hu⟩
  choose parent hp hlt using hparent
  refine ⟨{
    src := fun d => equivShrink _ (endOf G ((equivShrink _).symm d.1) d.2)
    rev := fun d => (d.1, !d.2)
    rev_rev := fun d => by simp
    rev_ne := fun d h => by simpa using congrArg Prod.snd h
    grp := fun v => (MonoidHom.mulSingle G.vertexGroup ((equivShrink _).symm v)).range
    edge := fun d => (incl G ((equivShrink _).symm d.1) d.2).range
    edge_le := fun d => ?_
    tr := fun d => gl G ((equivShrink _).symm d.1) d.2
    tr_mem := ?_
    tr_mul := ?_
    tr_rev := ?_
    root := equivShrink _ x₀
    rank := fun v => rank ((equivShrink _).symm v)
    parent := parent
    src_rev_parent := fun v h => by rw [hp, Equiv.apply_symm_apply]
    rank_parent := fun v h => by rw [Equiv.symm_apply_apply]; exact hlt v h },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨e, b⟩ := d
    rw [Equiv.symm_apply_apply]
    rintro _ ⟨a, rfl⟩
    cases b <;> exact ⟨_, rfl⟩
  · rintro ⟨e, b⟩ _ ⟨a, rfl⟩
    exact ⟨a, (gl_incl G _ b a).symm⟩
  · rintro ⟨e, b⟩ _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    dsimp only
    rw [← map_mul, gl_incl, gl_incl, gl_incl, map_mul]
  · rintro ⟨e, b⟩ _ ⟨a, rfl⟩
    dsimp only
    rw [gl_incl, gl_incl, Bool.not_not]

/-- An official graph of groups with few vertices and edges is one of the proofs. -/
private theorem exists_iso_toOfficial_of_small :
    ∃ (K : Type u) (_ : Group K) (V D : Type) (Γ : GraphGroup K V D) (P : Set D)
      (hP : IsDirection Γ P), Nonempty (Iso G (toOfficial Γ hP)) := by
  classical
  obtain ⟨Γ, hsrc, hrev, hgrp, hedge, htr⟩ := exists_graphGroup G
  have hP : IsDirection Γ {d | d.2 = true} := fun d => by simp [hrev]
  have hsrc' : ∀ e b, Γ.src (equivShrink _ e, b) = equivShrink _ (endOf G e b) := fun e b => by
    rw [hsrc, Equiv.symm_apply_apply]
  have hgrp' : ∀ v, (MonoidHom.mulSingle G.vertexGroup v).range = Γ.grp (equivShrink _ v) :=
    fun v => by rw [hgrp, Equiv.symm_apply_apply]
  have hedge' : ∀ e b, (incl G e b).range = Γ.edge (equivShrink _ e, b) := fun e b => by
    rw [hedge, Equiv.symm_apply_apply]
  have htr' : ∀ e b a, Γ.tr (equivShrink _ e, b) (incl G e b a) = incl G e (!b) a :=
    fun e b a => by rw [htr, Equiv.symm_apply_apply, gl_incl]
  have htail : ∀ e, equivShrink _ (G.tail e) = Γ.src (equivShrink _ e, true) :=
    fun e => (hsrc' e true).symm
  have hhead : ∀ e, equivShrink _ (G.head e) = Γ.tgt (equivShrink _ e, true) := fun e => by
    rw [GraphGroup.tgt, hrev]
    exact (hsrc' e false).symm
  refine ⟨_, _, _, _, Γ, {d | d.2 = true}, hP, ⟨{
    vertex := (equivShrink _).trans Equiv.ulift.symm
    edge := {
      toFun := fun e => ⟨⟨(equivShrink _ e, true), rfl⟩⟩
      invFun := fun x => (equivShrink _).symm x.down.1.1
      left_inv := fun e => Equiv.symm_apply_apply _ _
      right_inv := fun ⟨⟨(e, b), hb⟩⟩ => by
        obtain rfl : b = true := hb
        simp
        rfl }
    tail_edge := fun e => congrArg ULift.up (htail e)
    head_edge := fun e => congrArg ULift.up (hhead e)
    vertexGroup := fun v => (MonoidHom.ofInjective (f := MonoidHom.mulSingle G.vertexGroup v)
      (Pi.mulSingle_injective v)).trans (MulEquiv.subgroupCongr (hgrp' v))
    edgeGroup := fun e => (MonoidHom.ofInjective (incl_injective G e true)).trans
      (MulEquiv.subgroupCongr (hedge' e true))
    α_edgeGroup := fun e a => (Subtype.heq_iff_coe_eq fun k =>
      Iff.of_eq (congrArg (fun v => k ∈ Γ.grp v) (htail e))).2 rfl
    ω_edgeGroup := fun e a => (Subtype.heq_iff_coe_eq fun k =>
      Iff.of_eq (congrArg (fun v => k ∈ Γ.grp v) (hhead e))).2 (htr' e true a).symm }⟩⟩

end OfOfficial

/-- **The official graphs of groups that come from the proofs.**  Up to isomorphism they are exactly
those whose vertices and edges form small types, that is all of them but for universes: the notion
of the proofs has its vertices and darts in the lowest universe. -/
theorem exists_iso_toOfficial_iff (G : BassSerre.GraphOfGroups.{u}) :
    (∃ (K : Type u) (_ : Group K) (V D : Type) (Γ : GraphGroup K V D) (P : Set D)
      (hP : IsDirection Γ P), Nonempty (Iso G (toOfficial Γ hP))) ↔
      Small.{0} G.V ∧ Small.{0} G.E :=
  ⟨fun ⟨_, _, V, _, _, P, _, ⟨f⟩⟩ => ⟨⟨V, ⟨f.vertex.trans Equiv.ulift⟩⟩,
    ⟨P, ⟨f.edge.trans Equiv.ulift⟩⟩⟩, fun ⟨_, _⟩ => exists_iso_toOfficial_of_small G⟩

end Published2.Links.GraphOfGroups
