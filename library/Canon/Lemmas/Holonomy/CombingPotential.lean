import Mathlib.CategoryTheory.Iso
import Mathlib.Order.WellFounded

/-!
# Potentials for holonomies on a combed graph

Let `X` be the vertices of a graph with adjacency `Adj`, each vertex `a` carrying an object `ob a`
of a category and each edge an isomorphism `hol a b : ob a ≅ ob b` (a holonomy). Suppose moreover
that an equivalence relation `Sim` on the vertices comes with transport isomorphisms
`tr a b : ob a ≅ ob b` forming a cocycle. A *potential* is a family `pot a : ob a ≅ ob base` with
`pot a = hol a b ≪≫ pot b` along every edge and `pot a = tr a b ≪≫ pot b` along `Sim`; it exists
exactly when the holonomy of every closed path is trivial, and it yields the consistent family
`pot a ≪≫ (pot b).symm` of isomorphisms between any two vertices.

This file proves that a potential exists when the graph is *combed*: a deterministic, terminating
relation `Step ⊆ Adj` leads from every vertex to a vertex equivalent to `base`, it is compatible
with `Sim`, and every edge `a — b` is either a step, or the two steps `a → a₁`, `b → b₁` close
up with it to a commuting square or to a commuting pentagon, up to `Sim`.

The application is to the graph of ideal triangulations of a surface and diagonal exchanges,
with `Sim` the re-indexing of the edges, where the squares and pentagons are the classical
relations between flips.

## Main results

* `CombingPotential.HolonomyGraph.IsCombed.exists_potential`: a combed graph has a potential.
* `CombingPotential.HolonomyGraph.IsCombed.existsUnique_family`: on a combed graph there is exactly
  one family of isomorphisms `Φ a b : ob a ≅ ob b`, for all pairs of vertices, that is compatible
  with composition and restricts to the holonomy on edges and to the transport on equivalent
  vertices.
-/

open CategoryTheory

namespace CombingPotential

universe u v w

variable {X : Type u} {𝒞 : Type v} [Category.{w} 𝒞]

/-- The data of a graph with holonomies, transports along an equivalence relation, and a
combing towards a base vertex. -/
structure HolonomyGraph (X : Type u) (𝒞 : Type v) [Category.{w} 𝒞] where
  /-- The object carried by a vertex. -/
  ob : X → 𝒞
  /-- Adjacency of vertices. -/
  Adj : X → X → Prop
  /-- The holonomy of an edge. -/
  hol : ∀ a b, Adj a b → (ob a ≅ ob b)
  /-- The equivalence of vertices. -/
  Sim : X → X → Prop
  /-- The transport along an equivalence. -/
  tr : ∀ a b, Sim a b → (ob a ≅ ob b)
  /-- The combing: the next vertex on the way to the base. -/
  Step : X → X → Prop
  /-- The base vertex. -/
  base : X

namespace HolonomyGraph

variable (S : HolonomyGraph X 𝒞)

/-- The edge `a — b` and the steps `a → a₁`, `b → b₁` close up to a commuting square, up to
equivalence: `a₁` is adjacent to a vertex `c` equivalent to `b₁`, and the two ways round have the
same holonomy. -/
def Square (a b : X) (hab : S.Adj a b) : Prop :=
  ∃ (a₁ b₁ c : X) (_ : S.Step a a₁) (_ : S.Step b b₁) (h₃ : S.Adj a a₁) (h₄ : S.Adj b b₁)
    (h₅ : S.Adj a₁ c) (h₆ : S.Sim c b₁),
    S.hol a a₁ h₃ ≪≫ S.hol a₁ c h₅ ≪≫ S.tr c b₁ h₆ = S.hol a b hab ≪≫ S.hol b b₁ h₄

/-- The edge `a — b` and the steps `a → a₁`, `b → b₁` close up to a commuting pentagon, up to
equivalence: `a₁` is adjacent to `p`, `b₁` is adjacent to `p'`, the vertices `p` and `p'` are
equivalent, one of these two edges is a step, and the two ways round have the same holonomy. -/
def Pentagon (a b : X) (hab : S.Adj a b) : Prop :=
  ∃ (a₁ b₁ p p' : X) (_ : S.Step a a₁) (_ : S.Step b b₁) (h₃ : S.Adj a a₁) (h₄ : S.Adj b b₁)
    (h₅ : S.Adj a₁ p) (h₆ : S.Adj b₁ p') (h₇ : S.Sim p p'),
    (S.Step b₁ p' ∨ S.Step a₁ p) ∧
    S.hol a a₁ h₃ ≪≫ S.hol a₁ p h₅ ≪≫ S.tr p p' h₇ =
      S.hol a b hab ≪≫ S.hol b b₁ h₄ ≪≫ S.hol b₁ p' h₆

/-- The axioms of a combed graph with holonomies. -/
structure IsCombed : Prop where
  /-- `Sim` is symmetric. -/
  sim_symm : ∀ a b, S.Sim a b → S.Sim b a
  /-- The transports form a cocycle. -/
  tr_trans : ∀ a b c (h₁ : S.Sim a b) (h₂ : S.Sim b c) (h₃ : S.Sim a c),
    S.tr a b h₁ ≪≫ S.tr b c h₂ = S.tr a c h₃
  /-- Steps are edges. -/
  step_adj : ∀ a b, S.Step a b → S.Adj a b
  /-- Every vertex has at most one step. -/
  step_unique : ∀ a b c, S.Step a b → S.Step a c → b = c
  /-- There is no infinite sequence of steps. -/
  step_wf : WellFounded fun b a => S.Step a b
  /-- A vertex without step is equivalent to the base. -/
  normal_sim : ∀ a, (∀ b, ¬ S.Step a b) → S.Sim a S.base
  /-- Steps are compatible with equivalence and transport. -/
  step_sim : ∀ a a' b (h : S.Sim a a') (hab : S.Adj a b), S.Step a b →
    ∃ (b' : X) (hab' : S.Adj a' b') (hb : S.Sim b b'), S.Step a' b' ∧
      S.tr a a' h ≪≫ S.hol a' b' hab' = S.hol a b hab ≪≫ S.tr b b' hb
  /-- The holonomy of an edge and of the reversed edge are inverse to each other. -/
  hol_symm : ∀ a b (h : S.Adj a b) (h' : S.Adj b a), S.hol a b h ≪≫ S.hol b a h' = Iso.refl _
  /-- Every edge is a step, or closes up with the two steps to a square or a pentagon. -/
  local_confluence : ∀ a b (h : S.Adj a b),
    S.Step a b ∨ S.Step b a ∨ S.Square a b h ∨ S.Pentagon a b h

namespace IsCombed

variable {S}
variable (hS : S.IsCombed)
include hS

/-- The number of steps from a vertex to a vertex without step. -/
noncomputable def len : X → ℕ :=
  hS.step_wf.fix fun a ih =>
    open Classical in
    if h : ∃ b, S.Step a b then ih h.choose h.choose_spec + 1 else 0

/-- The potential of a combed graph: the composite of the holonomies along the steps from a
vertex to a vertex without step, followed by the transport to the base. -/
noncomputable def pot : ∀ a : X, S.ob a ≅ S.ob S.base :=
  hS.step_wf.fix (C := fun a => S.ob a ≅ S.ob S.base) fun a ih =>
    open Classical in
    if h : ∃ b, S.Step a b then
      S.hol a h.choose (hS.step_adj _ _ h.choose_spec) ≪≫ ih h.choose h.choose_spec
    else S.tr a S.base (hS.normal_sim a (not_exists.mp h))

/-- The number of steps from `a` is one more than the number of steps from its successor. -/
theorem len_of_step {a b : X} (h : S.Step a b) : hS.len a = hS.len b + 1 := by
  have hex : ∃ b, S.Step a b := ⟨b, h⟩
  have hb : hex.choose = b := hS.step_unique _ _ _ hex.choose_spec h
  rw [len, WellFounded.fix_eq, dif_pos hex]
  change hS.len hex.choose + 1 = hS.len b + 1
  rw [hb]

/-- A vertex without step is at zero steps from such a vertex. -/
theorem len_of_normal {a : X} (h : ∀ b, ¬ S.Step a b) : hS.len a = 0 := by
  rw [len, WellFounded.fix_eq, dif_neg (not_exists.mpr h)]

/-- The potential of `a` is the holonomy of its step followed by the potential of its
successor. -/
theorem pot_of_step {a b : X} (h : S.Step a b) (h' : S.Adj a b) :
    hS.pot a = S.hol a b h' ≪≫ hS.pot b := by
  have hex : ∃ b, S.Step a b := ⟨b, h⟩
  have key : ∀ (c : X) (hc : S.Step a c),
      S.hol a c (hS.step_adj _ _ hc) ≪≫ hS.pot c = S.hol a b h' ≪≫ hS.pot b := by
    intro c hc
    obtain rfl := hS.step_unique _ _ _ hc h
    rfl
  rw [pot, WellFounded.fix_eq, dif_pos hex]
  exact key _ hex.choose_spec

/-- The potential of a vertex without step is its transport to the base. -/
theorem pot_of_normal {a : X} (h : ∀ b, ¬ S.Step a b) (h' : S.Sim a S.base) :
    hS.pot a = S.tr a S.base h' := by
  rw [pot, WellFounded.fix_eq, dif_neg (not_exists.mpr h)]

/-- The transport from a vertex to itself is the identity. -/
theorem tr_self (a : X) (h : S.Sim a a) : S.tr a a h = Iso.refl _ := by
  have h1 := hS.tr_trans a a a h h h
  ext
  have h2 : (S.tr a a h).hom ≫ (S.tr a a h).hom = 𝟙 _ ≫ (S.tr a a h).hom := by
    rw [Category.id_comp, ← Iso.trans_hom, h1]
  exact (cancel_mono _).mp h2

/-- Equivalent vertices are either both without step or both with a step. -/
theorem normal_of_sim {a a' : X} (h : S.Sim a a') (ha : ∀ b, ¬ S.Step a b) (b' : X) :
    ¬ S.Step a' b' := by
  intro hb'
  obtain ⟨b, -, -, hb, -⟩ := hS.step_sim a' a b' (hS.sim_symm _ _ h) (hS.step_adj _ _ hb') hb'
  exact ha b hb

/-- Equivalent vertices are at the same number of steps from a vertex without step. -/
theorem len_sim (a : X) : ∀ a', S.Sim a a' → hS.len a = hS.len a' := by
  induction a using hS.step_wf.induction with
  | _ a ih =>
    intro a' h
    by_cases hex : ∃ b, S.Step a b
    · obtain ⟨b, hb⟩ := hex
      obtain ⟨b', -, hbb', hb', -⟩ := hS.step_sim a a' b h (hS.step_adj _ _ hb) hb
      rw [hS.len_of_step hb, hS.len_of_step hb', ih b hb b' hbb']
    · have ha : ∀ b, ¬ S.Step a b := not_exists.mp hex
      rw [hS.len_of_normal ha, hS.len_of_normal (hS.normal_of_sim h ha)]

/-- The potential is compatible with the transports. -/
theorem pot_sim (a : X) : ∀ a' (h : S.Sim a a'), hS.pot a = S.tr a a' h ≪≫ hS.pot a' := by
  induction a using hS.step_wf.induction with
  | _ a ih =>
    intro a' h
    by_cases hex : ∃ b, S.Step a b
    · obtain ⟨b, hb⟩ := hex
      obtain ⟨b', hab', hbb', hb', hnat⟩ := hS.step_sim a a' b h (hS.step_adj _ _ hb) hb
      rw [hS.pot_of_step hb (hS.step_adj _ _ hb), hS.pot_of_step hb' hab', ih b hb b' hbb',
        ← Iso.trans_assoc, ← hnat, Iso.trans_assoc]
    · have ha : ∀ b, ¬ S.Step a b := not_exists.mp hex
      have ha' := hS.normal_of_sim h ha
      rw [hS.pot_of_normal ha (hS.normal_sim a ha), hS.pot_of_normal ha' (hS.normal_sim a' ha'),
        hS.tr_trans]

/-- The potential is compatible with the holonomies, by induction on the number of steps from
the two ends of the edge. -/
theorem pot_adj_aux (n : ℕ) : ∀ (a b : X) (h : S.Adj a b), hS.len a + hS.len b = n →
    hS.pot a = S.hol a b h ≪≫ hS.pot b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b h hn
    rcases hS.local_confluence a b h with hab | hba | hsq | hpent
    · exact hS.pot_of_step hab h
    · have h' := hS.step_adj _ _ hba
      rw [hS.pot_of_step hba h', ← Iso.trans_assoc, hS.hol_symm a b h h', Iso.refl_trans]
    · obtain ⟨a₁, b₁, c, ha, hb, h₃, h₄, h₅, h₆, hcomm⟩ := hsq
      have hlen : hS.len a₁ + hS.len c < n := by
        rw [← hn, hS.len_of_step ha, hS.len_of_step hb, hS.len_sim c b₁ h₆]
        omega
      calc hS.pot a = S.hol a a₁ h₃ ≪≫ S.hol a₁ c h₅ ≪≫ S.tr c b₁ h₆ ≪≫ hS.pot b₁ := by
            rw [hS.pot_of_step ha h₃, ih _ hlen a₁ c h₅ rfl, hS.pot_sim c b₁ h₆]
        _ = (S.hol a a₁ h₃ ≪≫ S.hol a₁ c h₅ ≪≫ S.tr c b₁ h₆) ≪≫ hS.pot b₁ := by
            simp only [Iso.trans_assoc]
        _ = S.hol a b h ≪≫ hS.pot b := by
            rw [hcomm, hS.pot_of_step hb h₄, Iso.trans_assoc]
    · obtain ⟨a₁, b₁, p, p', ha, hb, h₃, h₄, h₅, h₆, h₇, hstep, hcomm⟩ := hpent
      have hpb : hS.pot b₁ = S.hol b₁ p' h₆ ≪≫ hS.pot p' := by
        rcases hstep with hs | hs
        · exact hS.pot_of_step hs h₆
        · have hlen : hS.len b₁ + hS.len p' < n := by
            rw [← hn, hS.len_of_step ha, hS.len_of_step hb, hS.len_of_step hs,
              ← hS.len_sim p p' h₇]
            omega
          exact ih _ hlen b₁ p' h₆ rfl
      have hpa : hS.pot a₁ = S.hol a₁ p h₅ ≪≫ hS.pot p := by
        rcases hstep with hs | hs
        · have hlen : hS.len a₁ + hS.len p < n := by
            rw [← hn, hS.len_of_step ha, hS.len_of_step hb, hS.len_of_step hs,
              hS.len_sim p p' h₇]
            omega
          exact ih _ hlen a₁ p h₅ rfl
        · exact hS.pot_of_step hs h₅
      calc hS.pot a = S.hol a a₁ h₃ ≪≫ S.hol a₁ p h₅ ≪≫ S.tr p p' h₇ ≪≫ hS.pot p' := by
            rw [hS.pot_of_step ha h₃, hpa, hS.pot_sim p p' h₇]
        _ = (S.hol a a₁ h₃ ≪≫ S.hol a₁ p h₅ ≪≫ S.tr p p' h₇) ≪≫ hS.pot p' := by
            simp only [Iso.trans_assoc]
        _ = S.hol a b h ≪≫ hS.pot b := by
            rw [hcomm, hS.pot_of_step hb h₄, hpb]
            simp only [Iso.trans_assoc]

/-- The potential is compatible with the holonomies. -/
theorem pot_adj (a b : X) (h : S.Adj a b) : hS.pot a = S.hol a b h ≪≫ hS.pot b :=
  hS.pot_adj_aux _ a b h rfl

/-- A combed graph has a potential: isomorphisms from the objects of all vertices to the object
of the base, compatible with the holonomies of the edges and with the transports. -/
theorem exists_potential :
    ∃ pot : ∀ a : X, S.ob a ≅ S.ob S.base,
      (∀ a b (h : S.Adj a b), pot a = S.hol a b h ≪≫ pot b) ∧
      (∀ a b (h : S.Sim a b), pot a = S.tr a b h ≪≫ pot b) :=
  ⟨hS.pot, hS.pot_adj, fun a b h => hS.pot_sim a b h⟩

/-- On a combed graph there is exactly one family of isomorphisms between the objects of any two
vertices that is compatible with composition, is the holonomy on every edge, and is the transport
on every pair of equivalent vertices. -/
theorem existsUnique_family :
    ∃! Φ : ∀ a b : X, S.ob a ≅ S.ob b,
      (∀ a b c, Φ a b ≪≫ Φ b c = Φ a c) ∧
      (∀ a b (h : S.Adj a b), Φ a b = S.hol a b h) ∧
      (∀ a b (h : S.Sim a b), Φ a b = S.tr a b h) := by
  refine ⟨fun a b => hS.pot a ≪≫ (hS.pot b).symm, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b c
    change (hS.pot a ≪≫ (hS.pot b).symm) ≪≫ hS.pot b ≪≫ (hS.pot c).symm = _
    rw [Iso.trans_assoc, ← Iso.trans_assoc (hS.pot b).symm, Iso.symm_self_id, Iso.refl_trans]
  · intro a b h
    change hS.pot a ≪≫ (hS.pot b).symm = _
    rw [hS.pot_adj a b h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  · intro a b h
    change hS.pot a ≪≫ (hS.pot b).symm = _
    rw [hS.pot_sim a b h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  · rintro Ψ ⟨hcomp, hadj, hsim⟩
    have hbase : ∀ a, Ψ a S.base = hS.pot a := by
      intro a
      induction a using hS.step_wf.induction with
      | _ a ih =>
        by_cases hex : ∃ b, S.Step a b
        · obtain ⟨b, hb⟩ := hex
          have hab := hS.step_adj _ _ hb
          rw [hS.pot_of_step hb hab, ← ih b hb, ← hadj a b hab, hcomp]
        · have ha : ∀ b, ¬ S.Step a b := not_exists.mp hex
          rw [hS.pot_of_normal ha (hS.normal_sim a ha), hsim]
    funext a b
    rw [← hbase a, ← hbase b, ← hcomp a b S.base, Iso.trans_assoc, Iso.self_symm_id,
      Iso.trans_refl]

end IsCombed

end HolonomyGraph

end CombingPotential
