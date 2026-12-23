/-
The tree of a surface with tori among its components, and the fibre classes at one of its vertices.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CrossingTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Sets

/-!
# The tree of a surface with tori

A closed three-manifold is cut along a surface, whose components are tori or have larger genus.  Its
fundamental group acts on the tree of the surface.  A vertex of the tree is described by the group
of a part of the manifold and the set of the lifted components of the surface.  The fibre classes of
the manifold that belong to this group are its marks, which are known from the part alone, and some
classes that come from the other side of a torus.

## Main definitions

* `UniversalPairing.IsTorusGroup`: commutative groups with two different classes.
* `UniversalPairing.IsVertexModel`: a group and a set that describe a vertex and its edges.
* `UniversalPairing.IsSurfaceTree`: the trees considered here.

## Main results

* `UniversalPairing.IsSurfaceTree.isFibreClass_map`: the marks at a vertex are fibre classes.
* `UniversalPairing.IsSurfaceTree.exists_torus`: the other fibre classes at a vertex meet a torus.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G Γ E V : Type*} [Group G] [Group Γ] [MulAction G E] [MulAction Γ V] {T : SimpleGraph V}

/-- **A torus group**: commutative, with two different classes. -/
structure IsTorusGroup (L : Subgroup G) : Prop where
  /-- The group is commutative. -/
  commute ⦃x : G⦄ : x ∈ L → ∀ ⦃y⦄, y ∈ L → Commute x y
  /-- There are two different classes. -/
  exists_ne : ∃ x ∈ L, ∃ y ∈ L, x ≠ 1 ∧ y ≠ 1 ∧ PowerClass.mk x ≠ .mk y

/-- Every class in a torus group has a companion. -/
theorem IsTorusGroup.exists_mk_ne {L : Subgroup G} (hL : IsTorusGroup L) (c : PowerClass G) :
    ∃ y ∈ L, y ≠ 1 ∧ PowerClass.mk y ≠ c := by
  obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := hL.exists_ne
  by_cases h : PowerClass.mk x = c
  · exact ⟨y, hy, hy1, fun h' => hxy (h.trans h'.symm)⟩
  · exact ⟨x, hx, hx1, h⟩

/-- Injective homomorphisms match torus groups. -/
theorem isTorusGroup_map_iff {f : G →* Γ} (hf : Injective f) {L : Subgroup G} :
    IsTorusGroup (L.map f) ↔ IsTorusGroup L := by
  have h1 : ∀ x, f x ≠ 1 ↔ x ≠ 1 := fun x => map_ne_one_iff f hf
  have h2 : ∀ x y, PowerClass.mk (f x) ≠ .mk (f y) ↔ PowerClass.mk x ≠ .mk y := fun x y =>
    (PowerClass.map_injective hf).ne_iff (x := .mk x) (y := .mk y)
  constructor
  · rintro ⟨h, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hx1, hy1, hxy⟩
    exact ⟨fun x hx y hy => (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).of_map hf, x, hx, y, hy, (h1 x).1 hx1,
      (h1 y).1 hy1, (h2 x y).1 hxy⟩
  · rintro ⟨h, x, hx, y, hy, hx1, hy1, hxy⟩
    refine ⟨?_, f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (h1 x).2 hx1, (h1 y).2 hy1, (h2 x y).2 hxy⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (h hx hy).map f

/-- **A model of a vertex**: a group with a set of edges that maps onto the stabiliser of the vertex
and its neighbours. -/
structure IsVertexModel (T : SimpleGraph V) (v : V) (f : G →* Γ) (ε : E → V) : Prop where
  /-- The map of groups is injective. -/
  injective : Injective f
  /-- Its image is the stabiliser of the vertex. -/
  range_eq : f.range = stabilizer Γ v
  /-- The map of edges is injective. -/
  injective_edge : Injective ε
  /-- Its image consists of the neighbours. -/
  adj_iff {a : V} : T.Adj v a ↔ a ∈ Set.range ε
  /-- The map of edges is equivariant. -/
  smul_edge (g : G) (e : E) : ε (g • e) = f g • ε e

namespace IsVertexModel

variable {v : V} {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε)
include h

theorem smul_eq (g : G) : f g • v = v := mem_stabilizer_iff.1 (h.range_eq.le ⟨g, rfl⟩)

theorem adj (e : E) : T.Adj v (ε e) := h.adj_iff.2 ⟨e, rfl⟩

theorem map_mem_stabilizer {g : G} {e : E} : f g ∈ stabilizer Γ (ε e) ↔ g ∈ stabilizer G e := by
  rw [mem_stabilizer_iff, ← h.smul_edge, h.injective_edge.eq_iff, mem_stabilizer_iff]

theorem comap_stabilizer (e : E) : (stabilizer Γ (ε e)).comap f = stabilizer G e :=
  Subgroup.ext fun _ => h.map_mem_stabilizer

theorem meets_iff {c : PowerClass G} {e : E} :
    (c.map f).Meets (stabilizer Γ (ε e)) ↔ c.Meets (stabilizer G e) := by
  obtain ⟨g, rfl⟩ := PowerClass.mk_surjective c
  simp only [PowerClass.map_mk, PowerClass.meets_mk, ← map_zpow, h.map_mem_stabilizer]

theorem exists_map_eq {c : PowerClass Γ} :
    c.Meets (stabilizer Γ v) ↔ ∃ d, PowerClass.map f d = c := by
  rw [← h.range_eq, PowerClass.meets_range]

theorem map_stabilizer (c : PowerClass G) :
    (stabilizer G c).map f = stabilizer Γ v ⊓ stabilizer Γ (c.map f) := by
  ext x
  rw [← h.range_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, (PowerClass.map_smul f g c).symm.trans (congrArg _ hg)⟩
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine ⟨g, PowerClass.map_injective h.injective ?_, rfl⟩
    exact (PowerClass.map_smul f g c).trans hg

theorem map_ne_mk_one {c : PowerClass G} : c.map f ≠ .mk 1 ↔ c ≠ .mk 1 := by
  rw [← (PowerClass.map_injective h.injective).ne_iff (y := .mk 1), PowerClass.map_mk, map_one]

/-- The stabiliser of an edge. -/
theorem map_stabilizer_edge (a : E) :
    (stabilizer G a).map f = stabilizer Γ v ⊓ stabilizer Γ (ε a) := by
  rw [← h.comap_stabilizer, Subgroup.map_comap_eq, h.range_eq]

/-- The common stabiliser of two edges. -/
theorem map_inf_stabilizer (a b : E) : (stabilizer G a ⊓ stabilizer G b).map f =
    stabilizer Γ v ⊓ stabilizer Γ (ε a) ⊓ stabilizer Γ (ε b) := by
  rw [← h.comap_stabilizer, ← h.comap_stabilizer, ← Subgroup.comap_inf, Subgroup.map_comap_eq,
    h.range_eq, inf_assoc]

end IsVertexModel

section Tree

/-- The first step from a vertex of a tree to another one. -/
theorem exists_adj_between (hT : T.IsTree) {p q : V} (h : p ≠ q) :
    ∃ x, T.Adj p x ∧ Between T p q x := by
  obtain ⟨x, hx, hxd⟩ := exists_between hT p q (i := 1) (hT.connected.pos_dist_of_ne h)
  exact ⟨x, dist_eq_one_iff_adj.1 hxd, hx⟩

/-- A vertex that is not on an edge is seen from one of its ends through another edge. -/
theorem exists_adj_between_of_adj (hT : T.IsTree) {p q u : V} (hpq : T.Adj p q) (hp : u ≠ p)
    (hq : u ≠ q) : (∃ x, T.Adj p x ∧ x ≠ q ∧ Between T p u x) ∨
      ∃ x, T.Adj q x ∧ x ≠ p ∧ Between T q u x := by
  have key : ∀ {p q : V}, T.Adj p q → u ≠ p → T.dist p u + 1 = T.dist q u →
      ∃ x, T.Adj p x ∧ x ≠ q ∧ Between T p u x := fun {p q} hpq hp h => by
    obtain ⟨x, hx, hx'⟩ := exists_adj_between hT (Ne.symm hp)
    refine ⟨x, hx, fun e => ?_, hx'⟩
    subst e
    have e' : T.dist p x + T.dist x u = T.dist p u := hx'
    omega
  exact ((hT.dist_eq_dist_add_one_of_adj u hpq.symm).imp (fun h => key hpq hp (by
    rw [dist_comm, ← h, dist_comm])) fun h => key hpq.symm hq (by rw [dist_comm, ← h, dist_comm]))

end Tree

variable (Γ T) in
/-- **The tree of a surface** whose components are tori or have larger genus. -/
structure IsSurfaceTree : Prop extends IsSeamTree Γ T where
  /-- The group keeps the two sides. -/
  even_dist (g : Γ) (v : V) : Even (T.dist v (g • v))
  /-- The stabiliser of an edge is that of a torus, or its commutative subgroups are cyclic. -/
  isTorusGroup_or ⦃a b : V⦄ : T.Adj a b → IsTorusGroup (stabilizer Γ a ⊓ stabilizer Γ b) ∨
    ∀ H ≤ stabilizer Γ a ⊓ stabilizer Γ b, (∀ x ∈ H, ∀ y ∈ H, Commute x y) → IsCyclic H
  /-- The common elements of a torus and another edge are in one class. -/
  mk_eq_mk ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b →
    IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ a) → ∀ ⦃x y : Γ⦄, x ≠ 1 → y ≠ 1 →
      x ∈ stabilizer Γ v ⊓ stabilizer Γ a ⊓ stabilizer Γ b →
      y ∈ stabilizer Γ v ⊓ stabilizer Γ a ⊓ stabilizer Γ b → PowerClass.mk x = .mk y
  /-- A fibre class that meets an edge that is no torus meets another edge at both ends. -/
  exists_adj_of_isFibreClass ⦃v a : V⦄ : T.Adj v a →
    ¬ IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ a) → ∀ ⦃c : PowerClass Γ⦄, IsFibreClass c →
      c.Meets (stabilizer Γ v ⊓ stabilizer Γ a) → ∃ b, T.Adj v b ∧ b ≠ a ∧ c.Meets (stabilizer Γ b)

namespace IsSurfaceTree

variable (hT : IsSurfaceTree Γ T) {v a b : V} {l : Γ}
include hT

/-- An element of a torus that fixes another edge at a vertex fixes a third one. -/
theorem exists_third (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hL : IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ a)) (hl : l ≠ 1) (hlv : l • v = v)
    (hla : l • a = a) (hlb : l • b = b) : ∃ x, T.Adj v x ∧ a ≠ x ∧ b ≠ x ∧ l • x = x := by
  obtain ⟨y, hy, hy1, hyl⟩ := hL.exists_mk_ne (.mk l)
  have hyv : y • v = v := hy.1
  have hya : y • a = a := hy.2
  refine ⟨y • b, ?_, fun e => hab ?_, fun e => hyl ?_, ?_⟩
  · have := hT.adj_smul y hb
    rwa [hyv] at this
  · exact smul_left_cancel y (hya.trans e)
  · exact hT.mk_eq_mk ha hb hab hL hy1 hl ⟨hy, e.symm⟩ ⟨⟨hlv, hla⟩, hlb⟩
  · rw [smul_smul, (hL.commute ⟨hlv, hla⟩ hy).eq, mul_smul, hlb]

/-- **The marks at a vertex are fibre classes.** -/
theorem isFibreClass_map {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) {c : PowerClass G}
    (hc : c ∈ edgeMarks G E) : IsFibreClass (c.map f) := by
  rcases hc with hc | ⟨hc1, a, b, x, hab, hax, hbx, ha, hb, hx⟩
  · exact ⟨h.map_ne_mk_one.2 hc.ne_one, ((isLarge_map_iff h.injective).2 hc.isLarge).mono
      ((h.map_stabilizer c).le.trans inf_le_right)⟩
  · obtain ⟨l, ⟨⟨hla, hlb⟩, hlx⟩, rfl⟩ := (ha.exists_mem_inf hb).exists_mem_inf hx
    refine hT.isFibreClass_of_adj (h.adj a) (h.adj b) (h.adj x) (h.injective_edge.ne hab)
      (h.injective_edge.ne hax) (h.injective_edge.ne hbx) (l := f l) (fun e => hc1 ?_)
      (h.smul_eq l) (h.map_mem_stabilizer.2 hla) (h.map_mem_stabilizer.2 hlb)
      (h.map_mem_stabilizer.2 hlx)
    rw [← map_one f] at e
    rw [h.injective e]

/-- A class that meets a torus at a vertex and another edge is a mark. -/
theorem mem_edgeMarks {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) {c : PowerClass G}
    {a b : E} (hL : IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ (ε a))) (hc1 : c ≠ .mk 1)
    (hab : a ≠ b) (ha : c.Meets (stabilizer G a)) (hb : c.Meets (stabilizer G b)) :
    c ∈ edgeMarks G E := by
  obtain ⟨l, ⟨hla, hlb⟩, rfl⟩ := ha.exists_mem_inf hb
  obtain ⟨x, hx, hax, hbx, hlx⟩ := hT.exists_third (h.adj a) (h.adj b) (h.injective_edge.ne hab) hL
    (l := f l) (fun e => hc1 (by rw [← map_one f] at e; rw [h.injective e]))
    (h.smul_eq l) (h.map_mem_stabilizer.2 hla) (h.map_mem_stabilizer.2 hlb)
  obtain ⟨x, rfl⟩ := h.adj_iff.1 hx
  exact .inr ⟨hc1, a, b, x, hab, fun e => hax (e ▸ rfl), fun e => hbx (e ▸ rfl), ha, hb,
    ⟨l, h.map_mem_stabilizer.1 hlx, rfl⟩⟩

/-- **The fibre classes at a vertex** that are no marks come from the other side of a torus. -/
theorem exists_torus {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) {c : PowerClass G}
    (hc : IsFibreClass (c.map f)) (hcE : c ∉ edgeMarks G E) :
    ∃ a : E, IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ (ε a)) ∧ c.Meets (stabilizer G a) ∧
      ∀ b : E, c.Meets (stabilizer G b) → b = a := by
  have hc1 : c ≠ .mk 1 := h.map_ne_mk_one.1 hc.ne_one
  have hlarge : ¬ IsLarge (stabilizer Γ v ⊓ stabilizer Γ (c.map f)) := fun hl => by
    rw [← h.map_stabilizer, isLarge_map_iff h.injective] at hl
    exact hcE (.inl ⟨hc1, hl⟩)
  have hv : (c.map f).Meets (stabilizer Γ v) := h.exists_map_eq.2 ⟨c, rfl⟩
  -- the class meets an edge
  obtain ⟨a, ha⟩ : ∃ a : E, c.Meets (stabilizer G a) := by
    by_contra! hno
    refine hlarge (hc.isLarge.mono (le_inf (fun g hg => ?_) le_rfl))
    by_contra hgv
    have hgv' := (PowerClass.meets_stabilizer_smul g).2 hv
    rw [mem_stabilizer_iff.1 hg] at hgv'
    obtain ⟨x, hx, hx'⟩ := exists_adj_between hT.isTree (p := v) (q := g • v) fun e => hgv e.symm
    obtain ⟨a, rfl⟩ := h.adj_iff.1 hx
    exact hno a (h.meets_iff.1 (hv.of_between hT.isTree hT.adj_smul hgv' hx'))
  by_cases hL : IsTorusGroup (stabilizer Γ v ⊓ stabilizer Γ (ε a))
  · exact ⟨a, hL, ha, fun b hb => by_contra fun hba =>
      hcE (hT.mem_edgeMarks h hL hc1 (Ne.symm hba) ha hb)⟩
  -- if it is no torus, the class meets exactly two edges
  exfalso
  obtain ⟨b, hb, hba, hcb⟩ := hT.exists_adj_of_isFibreClass (h.adj a) hL hc
    (hv.exists_mem_inf (h.meets_iff.2 ha))
  obtain ⟨b, rfl⟩ := h.adj_iff.1 hb
  replace hcb := h.meets_iff.1 hcb
  have hba' : b ≠ a := fun e => hba (e ▸ rfl)
  obtain ⟨l, ⟨hla, hlb⟩, rfl⟩ := ha.exists_mem_inf hcb
  refine hlarge (hT.isLarge_of_isFibreClass (h.adj a) hb hba.symm (h.smul_eq l)
    (h.map_mem_stabilizer.2 hla) (h.map_mem_stabilizer.2 hlb) (fun x hx hlx => ?_) hc)
  obtain ⟨x, rfl⟩ := h.adj_iff.1 hx
  by_contra! hne
  exact hcE (.inr ⟨hc1, a, b, x, hba'.symm, fun e => hne.1 (e ▸ rfl), fun e => hne.2 (e ▸ rfl), ha,
    hcb, h.meets_iff.1 hlx⟩)

end IsSurfaceTree

end UniversalPairing
