/-
Local systems of finite sets on a tree with a group action.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Local systems on a tree with a group action

Let a group act on a tree and on a set `B` over the nodes with finite fibres. A local system
joins each point over a node to one point over each neighbouring node, symmetrically and
equivariantly. Its classes meet every fibre exactly once, so the group acts on finitely many
classes: the kernel of this action is a subgroup of finite index. This replaces presentations by
graphs of groups.

If the fibres have one size and an element fixing a point and a neighbouring node fixes the points
over that node, every partial local system extends to a local system, by one orbit of pairs at a
time.

## Main results

* `SimpleGraph.LocalSystem.eq_of_joined`, `SimpleGraph.LocalSystem.exists_joined`
* `SimpleGraph.LocalSystem.exists_normal_finiteIndex`
* `SimpleGraph.IsPartialSystem.exists_localSystem`
-/

open MulAction

namespace SimpleGraph

variable {G α B : Type*} [Group G] [MulAction G B]

variable (G) in
/-- A partial local system over the nodes: a symmetric equivariant relation joining points over
neighbouring nodes, each point to at most one over each neighbour. -/
structure IsPartialSystem (T : SimpleGraph α) (node : B → α) (R : B → B → Prop) : Prop where
  /-- Joined points lie over neighbours. -/
  adj : ∀ {b b'}, R b b' → T.Adj (node b) (node b')
  /-- Joining is symmetric. -/
  symm : ∀ {b b'}, R b b' → R b' b
  /-- Joining is equivariant. -/
  smul : ∀ (g : G) {b b'}, R b b' → R (g • b) (g • b')
  /-- A point is joined to at most one point over a node. -/
  unique : ∀ {b b' b''}, R b b' → R b b'' → node b' = node b'' → b' = b''

variable (G) in
/-- A local system: every point is joined to exactly one point over each neighbouring node. -/
structure LocalSystem (T : SimpleGraph α) (node : B → α) where
  /-- The joined pairs. -/
  next : B → B → Prop
  /-- They form a partial local system. -/
  isPartialSystem : IsPartialSystem G T node next
  /-- Every point is joined to a point over each neighbour. -/
  exists_next : ∀ b a, T.Adj (node b) a → ∃ b', node b' = a ∧ next b b'

namespace LocalSystem

variable {T : SimpleGraph α} {node : B → α} (L : LocalSystem G T node)

/-- Two points are in one class. -/
def Joined : B → B → Prop :=
  Relation.ReflTransGen L.next

/-- A point follows every walk from its node. -/
theorem exists_lift {a a' : α} (w : T.Walk a a') {b : B} (hb : node b = a) :
    ∃ b', node b' = a' ∧ L.Joined b b' := by
  induction w generalizing b with
  | nil => exact ⟨b, hb, Relation.ReflTransGen.refl⟩
  | @cons a c a' h w ih =>
    obtain ⟨b₁, hb₁, hn⟩ := L.exists_next b c (hb ▸ h)
    obtain ⟨b', hb', hj⟩ := ih hb₁
    exact ⟨b', hb', Relation.ReflTransGen.head hn hj⟩

/-- Every class meets every fibre. -/
theorem exists_joined (hT : T.Connected) (b : B) (a : α) :
    ∃ b', node b' = a ∧ L.Joined b b' :=
  (hT.preconnected (node b) a).elim fun w => L.exists_lift w rfl

/-- A class along a walk, step by step. -/
inductive Lift : ∀ {a a' : α}, T.Walk a a' → B → B → Prop
  | nil {a : α} {b : B} : node b = a → Lift (Walk.nil : T.Walk a a) b b
  | cons {a c a' : α} {h : T.Adj a c} {w : T.Walk c a'} {b b₁ b' : B} :
      node b = a → L.next b b₁ → Lift w b₁ b' → Lift (Walk.cons h w) b b'

theorem Lift.node_start {a a' : α} {w : T.Walk a a'} {b b' : B} (h : L.Lift w b b') :
    node b = a := by
  cases h <;> assumption

/-- Joined points are the ends of a lifted walk. -/
theorem exists_lift_of_joined {b b' : B} (h : L.Joined b b') :
    ∃ w : T.Walk (node b) (node b'), L.Lift w b b' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Walk.nil, Lift.nil rfl⟩
  | @head b c hbc _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨Walk.cons (L.isPartialSystem.adj hbc) w, Lift.cons rfl hbc hw⟩

/-- In a tree a lifted closed walk ends where it starts: each class meets a fibre once. -/
theorem lift_bypass [DecidableEq α] {a a' : α} (hT : T.IsAcyclic) {w : T.Walk a a'} {b b' : B}
    (h : L.Lift w b b') : ∃ p : T.Walk a a', p.IsPath ∧ L.Lift p b b' := by
  induction h with
  | nil hb => exact ⟨Walk.nil, Walk.IsPath.nil, Lift.nil hb⟩
  | @cons a c a' hadj w b b₁ b' hb hn _ ih =>
    obtain ⟨p, hp, hlift⟩ := ih
    by_cases ha : a ∈ p.support
    · cases hlift with
      | nil h' =>
        simp only [Walk.support_nil, List.mem_singleton] at ha
        exact absurd ha hadj.ne
      | @cons _ d _ hcd q _ b₂ _ hb₁ hn₂ hq =>
        have hmem : a ∈ q.support := by
          simp only [Walk.support_cons, List.mem_cons] at ha
          exact ha.resolve_left hadj.ne
        obtain rfl : d = a := by
          by_contra hne
          have hsnd := hT.eq_snd_of_adj_start hp hadj.symm
            (Walk.support_cons hcd q ▸ List.mem_cons_of_mem c hmem)
          simp only [Walk.snd_cons] at hsnd
          exact hne hsnd.symm
        obtain rfl : b₂ = b :=
          L.isPartialSystem.unique hn₂ (L.isPartialSystem.symm hn)
            (hq.node_start.trans hb.symm)
        exact ⟨q, hp.of_cons, hq⟩
    · exact ⟨Walk.cons hadj p, hp.cons ha, Lift.cons hb hn hlift⟩

/-- Each class meets each fibre at most once. -/
theorem eq_of_joined (hT : T.IsAcyclic) {b b' : B} (h : L.Joined b b')
    (hnode : node b = node b') : b = b' := by
  classical
  obtain ⟨w, hw⟩ := L.exists_lift_of_joined h
  obtain ⟨p, hp, hlift⟩ := L.lift_bypass hT hw
  revert p
  rw [← hnode]
  intro p hp hlift
  obtain rfl := (Walk.isPath_iff_nil.1 hp).eq_nil
  cases hlift
  rfl

/-- Joining is an equivalence. -/
theorem joined_equivalence : Equivalence L.Joined where
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hn ih => exact Relation.ReflTransGen.head (L.isPartialSystem.symm hn) ih
  trans := Relation.ReflTransGen.trans

/-- Translation keeps classes. -/
theorem joined_smul (g : G) {b b' : B} (h : L.Joined b b') : L.Joined (g • b) (g • b') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hn ih => exact ih.tail (L.isPartialSystem.smul g hn)

/-- The classes of a local system. -/
@[reducible]
def classSetoid : Setoid B :=
  ⟨L.Joined, L.joined_equivalence⟩

/-- **The kernel of a local system.** Finitely many classes give a normal subgroup of finite
index all whose elements keep every class. -/
theorem exists_normal_finiteIndex (hT : T.IsTree) (a₀ : α) (hfib : {b | node b = a₀}.Finite) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g, g ∈ N ↔ ∀ b, L.Joined (g • b) b := by
  let act : MulAction G (Quotient L.classSetoid) :=
    { smul := fun g => Quotient.map (g • ·) fun _ _ h => L.joined_smul g h
      one_smul := fun q => Quotient.inductionOn q fun b =>
        congrArg (Quotient.mk L.classSetoid) (one_smul G b)
      mul_smul := fun g g' q => Quotient.inductionOn q fun b =>
        congrArg (Quotient.mk L.classSetoid) (mul_smul g g' b) }
  have := hfib.to_subtype
  have : Finite (Quotient L.classSetoid) := Finite.of_surjective
    (fun b : {b | node b = a₀} => Quotient.mk L.classSetoid b.1) fun q => by
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨b', hb', hj⟩ := L.exists_joined hT.connected b a₀
      exact ⟨⟨b', hb'⟩, Quotient.sound (L.joined_equivalence.symm hj)⟩
  let ρ : G →* Equiv.Perm (Quotient L.classSetoid) := MulAction.toPermHom G _
  refine ⟨ρ.ker, inferInstance, inferInstance, fun g => ?_⟩
  rw [MonoidHom.mem_ker]
  refine ⟨fun h b => Quotient.exact (Equiv.congr_fun h (Quotient.mk L.classSetoid b)),
    fun h => Equiv.ext fun q => Quotient.inductionOn q fun b => Quotient.sound (h b)⟩

end LocalSystem

namespace IsPartialSystem

variable {T : SimpleGraph α} {node : B → α} {R : B → B → Prop}

/-- A translate of a joined pair is joined only if the pair is. -/
theorem smul_iff (hR : IsPartialSystem G T node R) (g : G) {b b' : B} :
    R (g • b) (g • b') ↔ R b b' :=
  ⟨fun h => by simpa using hR.smul g⁻¹ h, hR.smul g⟩

variable [MulAction G α] (hsmul : ∀ (g : G) b, node (g • b) = g • node b)
  (hadj : ∀ (g : G) {a a' : α}, T.Adj a a' → T.Adj (g • a) (g • a'))
  (hinv : ∀ (g : G) {a a' : α}, T.Adj a a' → g • a = a' → g • a' ≠ a)
  (hfin : ∀ a, {b | node b = a}.Finite)
  (hcard : ∀ a a', T.Adj a a' → {b | node b = a}.ncard = {b | node b = a'}.ncard)
  (hfix : ∀ (g : G) b b', T.Adj (node b) (node b') → g • b = b → g • node b' = node b' → g • b' = b')

omit [MulAction G α] in
include hfin hcard in
/-- If a point has no partner over a neighbour, some point over the neighbour has none back. -/
theorem exists_unmatched (hR : IsPartialSystem G T node R) {b : B} {a : α}
    (ha : T.Adj (node b) a) (hb : ¬∃ b', node b' = a ∧ R b b') :
    ∃ b', node b' = a ∧ ¬∃ c, node c = node b ∧ R b' c := by
  classical
  by_contra hall
  simp only [not_exists, not_and, not_not, not_forall] at hall
  choose f hf hRf using fun b' (hb' : b' ∈ {b' | node b' = a}) => hall b' hb'
  refine Nat.lt_irrefl _ (?_ : {b' | node b' = a}.ncard < {b' | node b' = a}.ncard)
  calc {b' | node b' = a}.ncard ≤ ({c | node c = node b} \ {b}).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun b' => if h : node b' = a then f b' h else b)
          (fun b' hb' => ?_) (fun x hx y hy hxy => ?_) ((hfin _).sdiff)
        · simp only [Set.mem_ofPred_eq] at hb'
          simp only [dif_pos hb', Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨hf b' hb', fun e => hb ⟨b', hb', hR.symm (e ▸ hRf b' hb')⟩⟩
        · simp only [Set.mem_ofPred_eq] at hx hy
          simp only [dif_pos hx, dif_pos hy] at hxy
          exact hR.unique (hR.symm (hRf x hx)) (hxy ▸ hR.symm (hRf y hy)) (hx.trans hy.symm)
    _ < {c | node c = node b}.ncard :=
        Set.ncard_sdiff_singleton_lt_of_mem rfl (hfin _)
    _ = _ := hcard _ _ ha

include hsmul hadj hinv hfix in
/-- Adjoining the translates of a pair of unmatched points keeps a partial local system. -/
theorem adjoin (hR : IsPartialSystem G T node R) {b b' : B} (ha : T.Adj (node b) (node b'))
    (hb : ¬∃ c, node c = node b' ∧ R b c) (hb' : ¬∃ c, node c = node b ∧ R b' c) :
    IsPartialSystem G T node fun x y => R x y ∨
      ∃ g : G, (x = g • b ∧ y = g • b') ∨ (x = g • b' ∧ y = g • b) where
  adj := by
    rintro x y (h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact hR.adj h
    · simpa [hsmul] using hadj g ha
    · simpa [hsmul] using hadj g ha.symm
  symm := by
    rintro x y (h | ⟨g, h | h⟩)
    · exact Or.inl (hR.symm h)
    · exact Or.inr ⟨g, Or.inr h.symm⟩
    · exact Or.inr ⟨g, Or.inl h.symm⟩
  smul := by
    rintro k x y (h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl (hR.smul k h)
    · exact Or.inr ⟨k * g, Or.inl ⟨(mul_smul k g b).symm, (mul_smul k g b').symm⟩⟩
    · exact Or.inr ⟨k * g, Or.inr ⟨(mul_smul k g b').symm, (mul_smul k g b).symm⟩⟩
  unique := by
    have old : ∀ {u v : B}, (¬∃ c, node c = node v ∧ R u c) → ∀ (g : G) (y : B),
        R (g • u) y → node y = g • node v → False := fun {u v} hu g y h hy => by
      refine hu ⟨g⁻¹ • y, by rw [hsmul, hy, inv_smul_smul], (hR.smul_iff g).1 ?_⟩
      rwa [smul_inv_smul]
    have same : ∀ {u v : B}, T.Adj (node u) (node v) → ∀ g k : G, g • u = k • u →
        g • node v = k • node v → g • v = k • v := fun {u v} huv g k h h' => by
      have := hfix (k⁻¹ * g) u v huv (by rw [mul_smul, h, inv_smul_smul])
        (by rw [mul_smul, h', inv_smul_smul])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have cross : ∀ g k : G, g • b = k • b' → g • node b' = k • node b → False := fun g k h h' => by
      have h'' : g • node b = k • node b' := by rw [← hsmul, ← hsmul, h]
      exact hinv (k⁻¹ * g) ha (by rw [mul_smul, h'', inv_smul_smul])
        (by rw [mul_smul, h', inv_smul_smul])
    rintro x y z (h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) (h' | ⟨k, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩) hn
    · exact hR.unique h h' hn
    · exact (old hb k y (hx ▸ h) (hn.trans (hsmul k b'))).elim
    · exact (old hb' k y (hx ▸ h) (hn.trans (hsmul k b))).elim
    · exact (old hb g z h' (hn.symm.trans (hsmul g b'))).elim
    · exact same ha g k hx (by rw [← hsmul, hn, hsmul])
    · exact (cross g k hx (by rw [← hsmul, hn, hsmul])).elim
    · exact (old hb' g z h' (hn.symm.trans (hsmul g b))).elim
    · exact (cross k g hx.symm (by rw [← hsmul, ← hn, hsmul])).elim
    · exact same ha.symm g k hx (by rw [← hsmul, hn, hsmul])

include hsmul hadj hinv hfin hcard hfix in
/-- **Extension.** With finitely many orbits of pairs of a point and a neighbouring node, fibres
of one size and elements fixing a point fixing the points over a fixed neighbour, a partial
local system extends. -/
theorem exists_localSystem (hR : IsPartialSystem G T node R) {P : Set (B × α)} (hP : P.Finite)
    (hcover : ∀ b a, T.Adj (node b) a → ∃ g : G, (g • b, g • a) ∈ P) :
    ∃ L : LocalSystem G T node, ∀ b b', R b b' → L.next b b' := by
  generalize hn : {p ∈ P | T.Adj (node p.1) p.2 ∧ ¬∃ c, node c = p.2 ∧ R p.1 c}.ncard = n
  induction n using Nat.strongRecOn generalizing R with
  | _ n ih =>
    by_cases hdone : ∀ b a, T.Adj (node b) a → ∃ c, node c = a ∧ R b c
    · exact ⟨⟨R, hR, hdone⟩, fun _ _ h => h⟩
    simp only [not_forall, exists_prop] at hdone
    obtain ⟨b, a, hba, hb⟩ := hdone
    obtain ⟨g, hg⟩ := hcover b a hba
    obtain ⟨b', rfl, hb'⟩ := hR.exists_unmatched hfin hcard hba hb
    have hR' := hR.adjoin hsmul hadj hinv hfix hba hb hb'
    set R' := fun x y => R x y ∨
      ∃ g : G, (x = g • b ∧ y = g • b') ∨ (x = g • b' ∧ y = g • b)
    suffices hlt : {p ∈ P | T.Adj (node p.1) p.2 ∧ ¬∃ c, node c = p.2 ∧ R' p.1 c}.ncard < n from
      (ih _ hlt hR' rfl).imp fun L hL x y h => hL x y (Or.inl h)
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun p hp => ⟨hp.1, hp.2.1, fun ⟨c, hc, h⟩ => hp.2.2 ⟨c, hc,
      Or.inl h⟩⟩, fun hsub => ?_⟩ (hP.subset fun p hp => hp.1)
    have hmem : (g • b, g • node b') ∈
        {p ∈ P | T.Adj (node p.1) p.2 ∧ ¬∃ c, node c = p.2 ∧ R p.1 c} := by
      refine ⟨hg, by simpa [hsmul] using hadj g hba, fun ⟨c, hc, h⟩ => hb ⟨g⁻¹ • c, ?_, ?_⟩⟩
      · rw [hsmul, show node c = g • node b' from hc, inv_smul_smul]
      · exact (hR.smul_iff g).1 (by rwa [smul_inv_smul])
    exact (hsub hmem).2.2 ⟨g • b', hsmul g b', Or.inr ⟨g, Or.inl ⟨rfl, rfl⟩⟩⟩

end IsPartialSystem

end SimpleGraph
