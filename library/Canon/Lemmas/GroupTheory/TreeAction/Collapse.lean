import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Collapsing an invariant forest

A group acts freely on the edges of a tree. Collapsing each component of an invariant set of edges
to a point gives such a tree again, and the stabiliser of a point acts so on the component that
was collapsed to it.

## Main results

* `TreeAction.IsFreeOnEdges.exists_collapse`: the collapsed tree.
* `TreeAction.IsFreeOnEdges.fibre`: the tree over one of its points.
-/

open SimpleGraph MulAction

universe u v

namespace TreeAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T Z : SimpleGraph V}

/-- Collapsing the components of an invariant forest. -/
theorem IsFreeOnEdges.exists_collapse (hT : IsFreeOnEdges G T) (hZT : Z ≤ T)
    (hZ : ∀ (g : G) ⦃x y⦄, Z.Adj x y → Z.Adj (g • x) (g • y)) :
    ∃ (Y : Type v) (_ : MulAction G Y) (π : V → Y) (S : SimpleGraph Y),
      IsFreeOnEdges G S ∧ Function.Surjective π ∧ (∀ (g : G) x, π (g • x) = g • π x) ∧
      (∀ x y, π x = π y ↔ Z.Reachable x y) ∧
      (∀ ⦃x y⦄, T.Adj x y → ¬ Z.Adj x y → S.Adj (π x) (π y)) ∧
      ∀ ⦃p q⦄, S.Adj p q → ∃ x y, T.Adj x y ∧ ¬ Z.Adj x y ∧ π x = p ∧ π y = q := by
  let sm : G → (Z →g Z) := fun g => ⟨(g • ·), fun h => hZ g h⟩
  let : MulAction G Z.ConnectedComponent :=
    { smul := fun g C => C.map (sm g)
      one_smul := fun C => by
        induction C using ConnectedComponent.ind with
        | h x => exact congrArg Z.connectedComponentMk (one_smul G x)
      mul_smul := fun g h C => by
        induction C using ConnectedComponent.ind with
        | h x => exact congrArg Z.connectedComponentMk (mul_smul g h x) }
  let π : V → Z.ConnectedComponent := Z.connectedComponentMk
  have hπ : ∀ (g : G) x, π (g • x) = g • π x := fun _ _ => rfl
  have hπeq : ∀ x y, π x = π y ↔ Z.Reachable x y := fun x y => ConnectedComponent.eq
  -- the forest does not join the ends of another edge
  have hsep : ∀ {x y x' y'}, T.Adj x y → ¬ Z.Adj x y → π x = π x' → π y = π y' →
      T.Adj x' y' → s(x', y') = s(x, y) := by
    intro x y x' y' hxy hn hx hy hxy'
    by_contra hne
    have hle : Z ≤ T.deleteEdges {s(x, y)} := fun p q hpq => deleteEdges_adj.2 ⟨hZT hpq, fun hh =>
      hn ((mem_edgeSet (G := Z)).1 (Set.mem_singleton_iff.1 hh ▸ (mem_edgeSet (G := Z)).2 hpq))⟩
    exact hT.not_reachable_deleteEdges hxy <| (((hπeq _ _).1 hx).mono hle).trans <|
      (Adj.reachable (deleteEdges_adj.2 ⟨hxy', hne⟩)).trans (((hπeq _ _).1 hy.symm).mono hle)
  have hne : ∀ {x y}, T.Adj x y → ¬ Z.Adj x y → π x ≠ π y := fun {x y} hxy hn h =>
    hT.not_reachable_deleteEdges hxy <| ((hπeq _ _).1 h).mono fun p q hpq =>
      deleteEdges_adj.2 ⟨hZT hpq, fun hh =>
        hn ((mem_edgeSet (G := Z)).1 (Set.mem_singleton_iff.1 hh ▸ (mem_edgeSet (G := Z)).2 hpq))⟩
  let S : SimpleGraph Z.ConnectedComponent :=
    SimpleGraph.fromRel fun p q => ∃ x y, T.Adj x y ∧ ¬ Z.Adj x y ∧ π x = p ∧ π y = q
  have hSd : ∀ {p q}, S.Adj p q → ∃ x y, T.Adj x y ∧ ¬ Z.Adj x y ∧ π x = p ∧ π y = q := by
    rintro p q ⟨-, h | ⟨x, y, h1, h2, h3, h4⟩⟩
    exacts [h, ⟨y, x, h1.symm, fun h => h2 h.symm, h4, h3⟩]
  have hSu : ∀ {x y}, T.Adj x y → ¬ Z.Adj x y → S.Adj (π x) (π y) := fun h hn =>
    ⟨hne h hn, .inl ⟨_, _, h, hn, rfl, rfl⟩⟩
  refine ⟨_, inferInstance, π, S, ⟨⟨?_, ?_⟩, ?_, ?_⟩, Quot.mk_surjective, hπ, hπeq, @hSu, @hSd⟩
  · have : Nonempty Z.ConnectedComponent := hT.isTree.connected.nonempty.map π
    refine ⟨fun p q => ?_⟩
    induction p using ConnectedComponent.ind with | h x =>
    induction q using ConnectedComponent.ind with | h y =>
    obtain ⟨w⟩ := hT.isTree.connected.preconnected x y
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      by_cases hz : Z.Adj a b
      · rwa [ConnectedComponent.sound hz.reachable]
      · exact (hSu hab hz).reachable.trans ih
  · refine isAcyclic_iff_forall_isBridge.2 fun e he => ?_
    induction e using Sym2.ind with | _ p q =>
    rw [mem_edgeSet] at he
    obtain ⟨x, y, hxy, hn, rfl, rfl⟩ := hSd he
    rw [SimpleGraph.isBridge_iff]
    intro hr
    have hle : Z ≤ T.deleteEdges {s(x, y)} := fun p q hpq => deleteEdges_adj.2 ⟨hZT hpq, fun hh =>
      hn ((mem_edgeSet (G := Z)).1 (Set.mem_singleton_iff.1 hh ▸ (mem_edgeSet (G := Z)).2 hpq))⟩
    suffices ∀ r, Relation.ReflTransGen (S.deleteEdges {s(π x, π y)}).Adj (π x) r →
        ∀ z, π z = r → (T.deleteEdges {s(x, y)}).Reachable x z from
      hT.not_reachable_deleteEdges hxy (this _ ((reachable_iff_reflTransGen _ _).1 hr) y rfl)
    intro r hr
    induction hr with
    | refl => exact fun z hz => ((hπeq _ _).1 hz.symm).mono hle
    | @tail r r' _ hrr ih =>
      intro z hz
      obtain ⟨hS', hmem⟩ := deleteEdges_adj.1 hrr
      obtain ⟨a, b, hab, -, rfl, rfl⟩ := hSd hS'
      refine ((ih a rfl).trans (Adj.reachable (deleteEdges_adj.2 ⟨hab, fun hh => hmem ?_⟩))).trans
        (((hπeq _ _).1 hz.symm).mono hle)
      simpa using congrArg (Sym2.map π) (Set.mem_singleton_iff.1 hh)
  · intro g p q h
    obtain ⟨x, y, hxy, hn, rfl, rfl⟩ := hSd h
    rw [← hπ, ← hπ]
    exact hSu (hT.adj g hxy) fun hh => hn (by simpa using hZ g⁻¹ hh)
  · intro g p q h he
    obtain ⟨x, y, hxy, hn, rfl, rfl⟩ := hSd h
    rw [← hπ, ← hπ] at he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hT.eq_one hxy (hsep hxy hn h1.symm h2.symm (hT.adj g hxy))
    · refine hT.eq_one hxy ?_
      rw [Sym2.eq_swap]
      exact hsep hxy hn h2.symm h1.symm (hT.adj g hxy).symm

/-- The stabiliser of a point acts freely on the edges of the component collapsed to it. -/
theorem IsFreeOnEdges.fibre (hT : IsFreeOnEdges G T) (hZT : Z ≤ T)
    (hZ : ∀ (g : G) ⦃x y⦄, Z.Adj x y → Z.Adj (g • x) (g • y)) {Y : Type v} [MulAction G Y]
    {π : V → Y} (hπ : ∀ (g : G) x, π (g • x) = g • π x)
    (hπeq : ∀ x y, π x = π y ↔ Z.Reachable x y) (x₀ : V) :
    ∃ (F : Type v) (_ : MulAction (stabilizer G (π x₀)) F) (ι : F → V) (S : SimpleGraph F),
      IsFreeOnEdges (stabilizer G (π x₀)) S ∧ Function.Injective ι ∧
      (∀ z, π (ι z) = π x₀) ∧ ∀ (g : stabilizer G (π x₀)) z, ι (g • z) = (g : G) • ι z := by
  let C : Set V := {z | π z = π x₀}
  let : MulAction (stabilizer G (π x₀)) C :=
    { smul := fun g z => ⟨(g : G) • (z : V), by
        show π ((g : G) • (z : V)) = π x₀
        rw [hπ, z.2]
        exact g.2⟩
      one_smul := fun z => Subtype.ext (one_smul G (z : V))
      mul_smul := fun g h z => Subtype.ext (mul_smul (g : G) h (z : V)) }
  have : Nonempty C := ⟨⟨x₀, rfl⟩⟩
  refine ⟨C, inferInstance, Subtype.val, Z.induce C, ⟨⟨⟨fun a b => ?_⟩, ?_⟩, ?_, ?_⟩,
    Subtype.val_injective, fun z => z.2, fun _ _ => rfl⟩
  · obtain ⟨w⟩ := (hπeq _ _).1 (a.2.trans b.2.symm)
    suffices ∀ (p q : V) (w : Z.Walk p q) (hp : p ∈ C) (hq : q ∈ C),
        (Z.induce C).Reachable ⟨p, hp⟩ ⟨q, hq⟩ from this _ _ w a.2 b.2
    intro p q w
    induction w with
    | nil => exact fun hp hq => Reachable.refl _
    | @cons p p' _ h w ih =>
      intro hp hq
      have hp' : p' ∈ C := ((hπeq _ _).2 h.symm.reachable).trans hp
      exact (Adj.reachable (show (Z.induce C).Adj ⟨p, hp⟩ ⟨p', hp'⟩ from h)).trans (ih hp' hq)
  · exact (hT.isTree.2.anti hZT).induce C
  · exact fun g a b h => hZ _ h
  · intro g a b h he
    exact Subtype.ext (hT.eq_one (hZT h) (congrArg (Sym2.map Subtype.val) he))

end TreeAction
