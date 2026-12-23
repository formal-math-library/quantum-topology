import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps
import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes

/-!
# The cuts of a composite whose middle colours are kept

Let every Hecke colour that acts in the second of two operations be kept by the first.  Then a
cut of the composite is one of the inner part at the module or one of the outer part, and two
cuts that differ by one colour come from one of the two.

## Main results

* `LanglandsTheory.Segal.exists_inner_or_outer`
* `LanglandsTheory.Segal.exists_inner_or_outer_step`
-/

noncomputable section

universe w

open CategoryTheory InfinityCat
open LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral
open LanglandsTheory.HeckeSteps (IsKeptColour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {S T Z : HeckeActionOperad.{w}} (f : S ⟶ T) (g : T ⟶ Z)

/-- Every Hecke colour that acts in the second operation is kept by the first. -/
def KeepsActing : Prop :=
  ∀ b, (g.act b).isSome → (T.points.colour b).isHecke = true → IsKeptColour f b

/-- A cut all of whose colours act in the inner operation is one of the inner part. -/
theorem exists_inner_of_forall {c : GlobalNode (moduleOp (f ≫ g))} (hc : c.punctured = ∅)
    (hU : ∀ a ∈ c.inputs, (f.act a).isSome) :
    ∃ d : GlobalNode (moduleOp f),
      d.punctured = ∅ ∧ d.inputs = c.inputs ∧ d.lift (toInner f g) = c := by
  refine ⟨⟨c.inputs, ∅, fun a ha => ⟨hU a ha, (c.inputs_subset ha).2⟩,
    fun a a' haa ha' => c.mem_of_before a a' ?_ ha'⟩, rfl, rfl,
    GlobalNode.ext (Set.ext fun a => ⟨?_, fun ha => ⟨c.inputs_subset ha, Or.inr ⟨a, rfl, ha⟩⟩⟩)
      ((Set.image_empty _).trans hc.symm)⟩
  · obtain ⟨ha, ha''⟩ := f.acting_of_before a a' haa
    exact ⟨⟨(isSome_compAct f g a).2 (Or.inl ha.1), ha.2⟩,
      ⟨(isSome_compAct f g a').2 (Or.inl ha''.1), ha''.2⟩, Or.inl ⟨ha.1, ha''.1, haa⟩⟩
  · rintro ⟨-, h | ⟨a', ha', h⟩⟩
    · exact nomatch h
    · exact (Option.some_injective _ ha') ▸ h

/-- A cut with a colour over the middle has all colours that act in the inner operation. -/
theorem mem_of_isSome {c : GlobalNode (moduleOp (f ≫ g))} {a a' : Fin S.points.index.card}
    (ha : a ∈ c.inputs) (hn : ¬ (f.act a).isSome) (ha' : IsActingHecke f.act a') :
    a' ∈ c.inputs :=
  c.mem_of_before a' a ⟨⟨(isSome_compAct f g a').2 (Or.inl ha'.1), ha'.2⟩, c.inputs_subset ha,
    Or.inr (Or.inl ⟨ha'.1, hn⟩)⟩ ha

variable {f g} (hk : KeepsActing f g)
include hk

/-- A colour of the composite that does not act in the inner operation is the one over a kept
colour of the middle. -/
theorem exists_over {a : Fin S.points.index.card}
    (ha : a ∈ ModuleOperation.actingInputs (moduleOp (f ≫ g))) (hn : ¬ (f.act a).isSome) :
    ∃ b, f.points.index a = some b ∧ IsActingHecke g.act b ∧
      ∀ a', f.points.index a' = some b → a' = a := by
  obtain ⟨b, hab, hb⟩ := ((isSome_compAct f g a).1 ha.1).resolve_left hn
  have hH := f.points.hecke_of_meets hab ha.2
  obtain ⟨a₀, h₀, -⟩ := hk b hb hH
  exact ⟨b, hab, ⟨hb, hH⟩, fun a' ha' => ((h₀ a').1 ha').trans ((h₀ a).1 hab).symm⟩

/-- A cut with all colours that act in the inner operation is one of the outer part. -/
theorem exists_outer_of_forall {c : GlobalNode (moduleOp (f ≫ g))} (hc : c.punctured = ∅)
    (hall : ∀ a, IsActingHecke f.act a → a ∈ c.inputs) :
    ∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧ p.lift (toOuter f g) = c := by
  refine ⟨⟨{x | IsActingHecke g.act x ∧ ∃ a ∈ c.inputs, f.points.index a = some x}, ∅,
    fun x hx => hx.1, fun x y hxy hy => ?_⟩, rfl,
    GlobalNode.ext (Set.ext fun a => ⟨?_, fun ha => ?_⟩) ((Set.image_empty _).trans hc.symm)⟩
  · obtain ⟨hy', ay, hay, hayy⟩ := hy
    obtain ⟨hx, -⟩ := g.acting_of_before x y hxy
    obtain ⟨ax, hax, hkind, -⟩ := hk x hx.1 hx.2
    refine ⟨hx, ax, c.mem_of_before ax ay ?_ hay, (hax ax).2 rfl⟩
    exact ⟨⟨(isSome_compAct f g ax).2 (Or.inr ⟨x, (hax ax).2 rfl, hx.1⟩), hkind.trans hx.2⟩,
      c.inputs_subset hay, Or.inr (Or.inr ⟨x, y, (hax ax).2 rfl, hayy, Or.inl hxy⟩)⟩
  · rintro ⟨hact, hs | ⟨x, hx, hx', a', ha', ha''⟩⟩
    · exact hall a ⟨hs, hact.2⟩
    · obtain ⟨a₀, h₀, -⟩ := hk x hx'.1 hx'.2
      rwa [(h₀ a).1 hx, ← (h₀ a').1 ha'']
  · refine ⟨c.inputs_subset ha, ?_⟩
    by_cases hs : (f.act a).isSome
    · exact Or.inl hs
    · obtain ⟨b, hab, hb, -⟩ := exists_over hk (c.inputs_subset ha) hs
      exact Or.inr ⟨b, hab, hb, a, ha, hab⟩

/-- **Every cut is one of the inner part at the module or one of the outer part.** -/
theorem exists_inner_or_outer (c : GlobalNode (moduleOp (f ≫ g))) (hc : c.punctured = ∅) :
    (∃ d : GlobalNode (moduleOp f), d.punctured = ∅ ∧ d.lift (toInner f g) = c) ∨
      ∃ p : GlobalNode (moduleOp g), p.punctured = ∅ ∧ p.lift (toOuter f g) = c := by
  by_cases hU : ∀ a ∈ c.inputs, (f.act a).isSome
  · obtain ⟨d, hd, -, h⟩ := exists_inner_of_forall f g hc hU
    exact Or.inl ⟨d, hd, h⟩
  · obtain ⟨a, ha, hn⟩ := not_forall₂.1 hU
    exact Or.inr (exists_outer_of_forall hk hc fun _ => mem_of_isSome f g ha hn)

/-- A node of the outer part restricts to another when their lifts differ in one colour over a
kept one only, whose labels are punctured. -/
theorem le_of_lift_insert {p : GlobalNode (moduleOp g)} (hp : p.punctured = ∅)
    {p' : GlobalNode (moduleOp g)} {a : Fin S.points.index.card} {b : Fin T.points.index.card}
    (hab : f.points.index a = some b)
    (hins : (p'.lift (toOuter f g)).inputs = insert a (p.lift (toOuter f g)).inputs)
    (hp' : p'.punctured = {j | ModuleOperation.Reaches (moduleOp g) b j}) : p ≤ p' := by
  refine ⟨hp ▸ Set.empty_subset _, fun x hx j hj => ?_⟩
  have hx' : IsActingHecke g.act x := by
    by_contra hn
    exact hx (iff_of_false (fun h => hn (p.inputs_subset h)) fun h => hn (p'.inputs_subset h))
  obtain ⟨ax, hax, hkind, -⟩ := hk x hx'.1 hx'.2
  have hxa : f.points.index ax = some x := (hax ax).2 rfl
  have hmem : ∀ q : GlobalNode (moduleOp g),
      ax ∈ (q.lift (toOuter f g)).inputs ↔ x ∈ q.inputs := fun q =>
    ⟨fun h => h.2.elim (fun hs => absurd hs (not_isSome_act f hxa))
        fun ⟨y, hy, hyq⟩ => Option.some_injective _ (hxa.symm.trans hy) ▸ hyq,
      fun h => ⟨⟨(isSome_compAct f g ax).2 (Or.inr ⟨x, hxa, hx'.1⟩), hkind.trans hx'.2⟩,
        Or.inr ⟨x, hxa, h⟩⟩⟩
  by_cases hax' : ax = a
  · rw [hp']
    rw [hax', hab] at hxa
    exact Option.some_injective _ hxa ▸ hj
  · exact absurd ((hmem p).symm.trans ((by rw [hins]; simp [hax'] :
      ax ∈ (p.lift (toOuter f g)).inputs ↔ ax ∈ (p'.lift (toOuter f g)).inputs).trans (hmem p'))) hx

/-- **Cuts that differ by one colour come from one of the two parts.** -/
theorem exists_inner_or_outer_step (c n : GlobalNode (moduleOp (f ≫ g)))
    (a : Fin S.points.index.card) (hc : c.punctured = ∅) (ha : a ∉ c.inputs)
    (hn : n.inputs = insert a c.inputs)
    (hj : n.punctured = {j | ModuleOperation.Reaches (moduleOp (f ≫ g)) a j}) :
    (∃ d d' : GlobalNode (moduleOp f), d ≤ d' ∧ d.punctured = ∅ ∧ d.lift (toInner f g) = c ∧
        d'.lift (toInner f g) = n) ∨
      ∃ p p' : GlobalNode (moduleOp g), p ≤ p' ∧ p.punctured = ∅ ∧ p.lift (toOuter f g) = c ∧
        p'.lift (toOuter f g) = n := by
  have han : a ∈ n.inputs := hn ▸ Set.mem_insert _ _
  by_cases hfa : (f.act a).isSome
  · have hU : ∀ x ∈ c.inputs, (f.act x).isSome := fun x hx => by
      by_contra hx'
      exact ha (mem_of_isSome f g hx hx' ⟨hfa, (n.inputs_subset han).2⟩)
    obtain ⟨d, hd, hdi, hdc⟩ := exists_inner_of_forall f g hc hU
    let n₀ : GlobalNode (moduleOp (f ≫ g)) := ⟨n.inputs, ∅, n.inputs_subset, n.mem_of_before⟩
    obtain ⟨e, -, hei, hec⟩ := exists_inner_of_forall f g (c := n₀) rfl fun x hx =>
      ((hn ▸ hx : x ∈ insert a c.inputs)).elim (fun h => h ▸ hfa) (hU x)
    let d' : GlobalNode (moduleOp f) :=
      ⟨e.inputs, {j | ModuleOperation.Reaches (moduleOp f) a j}, e.inputs_subset, e.mem_of_before⟩
    refine Or.inl ⟨d, d', ⟨hd ▸ Set.empty_subset _, fun x hx j hxj => ?_⟩, hd, hdc,
      GlobalNode.ext (congrArg GlobalNode.inputs hec :) ?_⟩
    · obtain rfl : x = a := by
        by_contra hne
        refine hx ?_
        change x ∈ d.inputs ↔ x ∈ e.inputs
        rw [hdi, hei]
        change _ ↔ x ∈ n.inputs
        simp [hn, hne]
      exact hxj
    · rw [hj]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hfa
      have e' : compAct f g a = some fun i => g.label (l i) := by
        rw [compAct_of_none f g (f.index_of_act a hfa), hl]
        rfl
      refine Set.ext fun j => ⟨?_, ?_⟩
      · rintro ⟨j₀, ⟨l', hl', i, rfl⟩, rfl⟩
        obtain rfl := Option.some_injective _ (hl.symm.trans hl')
        exact ⟨_, e', i, rfl⟩
      · rintro ⟨l', hl', i, rfl⟩
        obtain rfl := Option.some_injective _ (e'.symm.trans hl')
        exact ⟨l i, ⟨l, hl, i, rfl⟩, rfl⟩
  · obtain ⟨b, hab, hb, huniq⟩ := exists_over hk (n.inputs_subset han) hfa
    have hall : ∀ x, IsActingHecke f.act x → x ∈ c.inputs := fun x hx => by
      have := mem_of_isSome f g han hfa hx
      rw [hn] at this
      exact this.resolve_left fun e => hfa (e ▸ hx.1)
    obtain ⟨p, hp, hpc⟩ := exists_outer_of_forall hk hc hall
    let n₀ : GlobalNode (moduleOp (f ≫ g)) := ⟨n.inputs, ∅, n.inputs_subset, n.mem_of_before⟩
    obtain ⟨q, -, hqc⟩ := exists_outer_of_forall hk (c := n₀) rfl fun x hx =>
      show x ∈ n.inputs from hn ▸ Or.inr (hall x hx)
    let p' : GlobalNode (moduleOp g) :=
      ⟨q.inputs, {j | ModuleOperation.Reaches (moduleOp g) b j}, q.inputs_subset, q.mem_of_before⟩
    have hp'i : (p'.lift (toOuter f g)).inputs = n.inputs :=
      (congrArg GlobalNode.inputs hqc :)
    refine Or.inr ⟨p, p', le_of_lift_insert hk hp hab
      (hp'i.trans (hn.trans (by rw [← hpc]))) rfl, hp, hpc, GlobalNode.ext hp'i ?_⟩
    rw [hj]
    obtain ⟨a₀, h₀, -, h, hbij, -⟩ := hk b hb.1 hb.2
    obtain rfl : a₀ = a := (h₀ a).1 hab ▸ rfl
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hb.1
    have e' : compAct f g a₀ = some fun i => l (f.points.label a₀ b hab i) := by
      rw [compAct_of_index f g hab, hl]
      rfl
    refine Set.ext fun j => ⟨?_, ?_⟩
    · rintro ⟨j₀, ⟨l', hl', i, rfl⟩, rfl⟩
      obtain rfl := Option.some_injective _ (hl.symm.trans hl')
      obtain ⟨i', rfl⟩ := hbij.2 i
      exact ⟨_, e', i', rfl⟩
    · rintro ⟨l', hl', i, rfl⟩
      obtain rfl := Option.some_injective _ (e'.symm.trans hl')
      exact ⟨_, ⟨l, hl, f.points.label a₀ b hab i, rfl⟩, rfl⟩

end LanglandsTheory.Segal

end
