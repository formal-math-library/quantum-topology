/-
The Bass–Serre trees of free products as trees of graphs of groups.
-/
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Published2.Graph.BassSerre
import Canon.Published3.BassSerre.Tree

/-!
# The Bass–Serre trees of free products as trees of graphs of groups

The library has the Bass–Serre tree of any graph of groups, `Published3.BassSerre.tree`, and
explicit trees for a free product `A ∗ B` and for `A ∗ ℤ` as an HNN extension,
`Published2.BassSerreTree.tree` and `Published2.BassSerreTree.hnnTree`.  Here the explicit ones are
shown to be the trees of the graph of groups with one edge from `A` to `B`, and of the one with one
vertex and a loop, where the group of the edge is trivial.

## Main results

* `Published3.BassSerre.FreeProduct.coprodEquiv`, `Published3.BassSerre.HNN.coprodEquiv`: the
  fundamental groups of the two graphs of groups.
* `Published3.BassSerre.FreeProduct.tree_adj_treeVertex_iff`: the tree of a free product.
* `Published3.BassSerre.HNN.tree_adj_treeVertex_iff`: the tree of an HNN extension.
-/

universe u

open Monoid.Coprod
open scoped Monoid.Coprod

namespace Published3.BassSerre

namespace FreeProduct

variable (A B : Type u) [Group A] [Group B]

/-- The graph of groups with one edge, which has the trivial group, and with the groups `A` and `B`
at its ends. -/
def segment : BassSerre.GraphOfGroups.{u} where
  V := PUnit ⊕ PUnit
  E := PUnit
  tail := .inl
  head := .inr
  nonempty := ⟨.inl ⟨⟩⟩
  connected := by
    rintro (x | x) (y | y)
    · rfl
    · exact .single ⟨⟨⟩, .inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨⟨⟩, .inr ⟨rfl, rfl⟩⟩
    · rfl
  vertexGroup := Sum.elim (fun _ => A) fun _ => B
  edgeGroup _ := PUnit
  vertexGroupGroup
    | .inl _ => inferInstanceAs (Group A)
    | .inr _ => inferInstanceAs (Group B)
  α _ := (1 : PUnit →* A)
  ω _ := (1 : PUnit →* B)
  α_injective _ := Function.injective_of_subsingleton _
  ω_injective _ := Function.injective_of_subsingleton _

/-- The end of the edge with the group `A`. -/
def endA : (segment A B).V := .inl ⟨⟩

/-- The end of the edge with the group `B`. -/
def endB : (segment A B).V := .inr ⟨⟩

/-- The inclusion of `A` in the fundamental group. -/
def ofA : A →* FundamentalGroup (segment A B) Set.univ := ofVertex Set.univ (endA A B)

/-- The inclusion of `B` in the fundamental group. -/
def ofB : B →* FundamentalGroup (segment A B) Set.univ := ofVertex Set.univ (endB A B)

/-- The inclusions of the groups at the ends in the free product. -/
def segmentHom : ∀ v, (segment A B).vertexGroup v →* A ∗ B
  | .inl _ => (inl : A →* A ∗ B)
  | .inr _ => (inr : B →* A ∗ B)

/-- The homomorphism from the fundamental group of this graph of groups to the free product. -/
def segmentLift : FundamentalGroup (segment A B) Set.univ →* A ∗ B :=
  lift (segmentHom A B) (fun _ => 1) (fun e c => by
    rw [one_mul, inv_one, mul_one]
    exact (map_one (inr : B →* A ∗ B)).trans (map_one (inl : A →* A ∗ B)).symm) fun _ _ => rfl

/-- It is the identity on `A`. -/
theorem segmentLift_ofA (a : A) : segmentLift A B (ofA A B a) = inl a :=
  lift_ofVertex (Γ := segment A B) _ _ _ _ (endA A B) a

/-- It is the identity on `B`. -/
theorem segmentLift_ofB (b : B) : segmentLift A B (ofB A B b) = inr b :=
  lift_ofVertex (Γ := segment A B) _ _ _ _ (endB A B) b

/-- The free product of `A` and `B` is the fundamental group of this graph of groups. -/
def coprodEquiv : A ∗ B ≃* FundamentalGroup (segment A B) Set.univ :=
  MonoidHom.toMulEquiv (Monoid.Coprod.lift (ofA A B) (ofB A B)) (segmentLift A B)
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun a => (congrArg (segmentLift A B)
        (lift_apply_inl (ofA A B) (ofB A B) a)).trans (segmentLift_ofA A B a))
      (MonoidHom.ext fun b => (congrArg (segmentLift A B)
        (lift_apply_inr (ofA A B) (ofB A B) b)).trans (segmentLift_ofB A B b)))
    (hom_ext (by
      rintro (v | v) g
      · exact (congrArg (Monoid.Coprod.lift (ofA A B) (ofB A B)) (segmentLift_ofA A B g)).trans
          (lift_apply_inl (ofA A B) (ofB A B) g)
      · exact (congrArg (Monoid.Coprod.lift (ofA A B) (ofB A B)) (segmentLift_ofB A B g)).trans
          (lift_apply_inr (ofA A B) (ofB A B) g)) fun e => by
        rw [stableLetter_of_mem _ (Set.mem_univ e), map_one, map_one])

/-- The isomorphism on `A`. -/
theorem coprodEquiv_inl (a : A) : coprodEquiv A B (inl a) = ofA A B a :=
  lift_apply_inl (ofA A B) (ofB A B) a

/-- The isomorphism on `B`. -/
theorem coprodEquiv_inr (b : B) : coprodEquiv A B (inr b) = ofB A B b :=
  lift_apply_inr (ofA A B) (ofB A B) b

/-- The vertex `g A` or `g B` of the tree of the free product, as a vertex of the tree of the graph
of groups. -/
def treeVertex : Published2.BassSerreTree.Vertex A B → TreeVertex (Γ := segment A B) Set.univ
  | .inl q => ⟨endA A B, Quotient.map' (coprodEquiv A B) (fun g h H => by
      rw [QuotientGroup.leftRel_apply] at H ⊢
      obtain ⟨a, ha⟩ := H
      exact ⟨a, by rw [← map_inv, ← map_mul, ← ha, coprodEquiv_inl]; rfl⟩) q⟩
  | .inr q => ⟨endB A B, Quotient.map' (coprodEquiv A B) (fun g h H => by
      rw [QuotientGroup.leftRel_apply] at H ⊢
      obtain ⟨b, hb⟩ := H
      exact ⟨b, by rw [← map_inv, ← map_mul, ← hb, coprodEquiv_inr]; rfl⟩) q⟩

/-- This is a bijection of the vertices. -/
theorem bijective_treeVertex : Function.Bijective (treeVertex A B) := by
  constructor
  · rintro (q | q) (q' | q') h
    · induction q, q' using Quotient.inductionOn₂' with | _ g g'
      refine congrArg Sum.inl (QuotientGroup.eq.2 ?_)
      obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h).2)
      exact ⟨a, (coprodEquiv A B).injective
        (by rw [map_mul, map_inv, ← ha]; exact coprodEquiv_inl A B a)⟩
    · exact absurd (congrArg Sigma.fst h) Sum.inl_ne_inr
    · exact absurd (congrArg Sigma.fst h) Sum.inr_ne_inl
    · induction q, q' using Quotient.inductionOn₂' with | _ g g'
      refine congrArg Sum.inr (QuotientGroup.eq.2 ?_)
      obtain ⟨b, hb⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h).2)
      exact ⟨b, (coprodEquiv A B).injective
        (by rw [map_mul, map_inv, ← hb]; exact coprodEquiv_inr A B b)⟩
  · rintro ⟨v | v, q⟩
    · induction q using Quotient.inductionOn' with | _ g
      obtain ⟨g, rfl⟩ := (coprodEquiv A B).surjective g
      exact ⟨.inl g, rfl⟩
    · induction q using Quotient.inductionOn' with | _ g
      obtain ⟨g, rfl⟩ := (coprodEquiv A B).surjective g
      exact ⟨.inr g, rfl⟩

/-- **The tree of a free product is a Bass–Serre tree.**  Two vertices are joined by an edge of the
tree of the free product exactly if they are neighbours in the tree of the graph of groups. -/
theorem tree_adj_treeVertex_iff {x y : Published2.BassSerreTree.Vertex A B} :
    (tree Set.univ).Adj (treeVertex A B x) (treeVertex A B y) ↔
      ∃ e, (Published2.BassSerreTree.tree A B).source e = x ∧
        (Published2.BassSerreTree.tree A B).target e = y := by
  have key (x y) : (∃ (e : (segment A B).E) (g : FundamentalGroup (segment A B) Set.univ),
      treeVertex A B x = ⟨(segment A B).tail e, g⟩ ∧ treeVertex A B y = ⟨(segment A B).head e,
        (g * stableLetter Set.univ (e, true) : FundamentalGroup (segment A B) Set.univ)⟩) ↔
      ∃ g : A ∗ B, x = .inl g ∧ y = .inr g := by
    constructor
    · rintro ⟨e, g, hx, hy⟩
      obtain ⟨g, rfl⟩ := (coprodEquiv A B).surjective g
      rw [stableLetter_of_mem _ (Set.mem_univ e), mul_one] at hy
      exact ⟨g, (bijective_treeVertex A B).1 hx, (bijective_treeVertex A B).1 hy⟩
    · rintro ⟨g, rfl, rfl⟩
      have e : (segment A B).E := PUnit.unit
      refine ⟨e, coprodEquiv A B g, rfl, ?_⟩
      rw [stableLetter_of_mem _ (Set.mem_univ e), mul_one]
      rfl
  rw [tree, SimpleGraph.fromRel_adj, key, key]
  constructor
  · rintro ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩
    · exact ⟨.inl g, rfl, rfl⟩
    · exact ⟨.inr g, rfl, rfl⟩
  · rintro ⟨g | g, rfl, rfl⟩
    · exact ⟨fun h => Sum.inl_ne_inr ((bijective_treeVertex A B).1 h), .inl ⟨g, rfl, rfl⟩⟩
    · exact ⟨fun h => Sum.inr_ne_inl ((bijective_treeVertex A B).1 h), .inr ⟨g, rfl, rfl⟩⟩

end FreeProduct

namespace HNN

variable (A : Type u) [Group A]

/-- The graph of groups with one vertex, which has the group `A`, and one edge, a loop with the
trivial group. -/
def loop : BassSerre.GraphOfGroups.{u} where
  V := PUnit
  E := PUnit
  tail := id
  head := id
  nonempty := ⟨⟨⟩⟩
  connected _ _ := .refl
  vertexGroup _ := A
  edgeGroup _ := PUnit
  α _ := 1
  ω _ := 1
  α_injective _ := Function.injective_of_subsingleton _
  ω_injective _ := Function.injective_of_subsingleton _

/-- The vertex. -/
def vertex : (loop A).V := PUnit.unit

/-- The edge. -/
def edge : (loop A).E := PUnit.unit

/-- The inclusion of `A` in the fundamental group. -/
def ofA : A →* FundamentalGroup (loop A) ∅ := ofVertex ∅ (vertex A)

/-- The inclusion of the stable letter. -/
def ofLetter : Multiplicative ℤ →* FundamentalGroup (loop A) ∅ :=
  zpowersHom _ (stableLetter ∅ (edge A, true))

/-- The generator goes to the stable letter. -/
theorem ofLetter_one : ofLetter A (.ofAdd 1) = stableLetter ∅ (edge A, true) := by
  simp [ofLetter]

/-- The homomorphism from the fundamental group to the free product. -/
def loopLift : FundamentalGroup (loop A) ∅ →* A ∗ Multiplicative ℤ :=
  lift (fun _ => (inl : A →* A ∗ Multiplicative ℤ)) (fun _ => inr (.ofAdd 1)) (fun e c => by
    refine (congrArg (_ * · * _) (map_one (inl : A →* A ∗ Multiplicative ℤ))).trans ?_
    rw [mul_one, mul_inv_cancel]
    exact (map_one (inl : A →* A ∗ Multiplicative ℤ)).symm) fun _ h => h.elim

/-- It is the identity on `A`. -/
theorem loopLift_ofA (a : A) : loopLift A (ofA A a) = inl a :=
  lift_ofVertex (Γ := loop A) _ _ _ _ (vertex A) a

/-- It sends the stable letter to the generator of the infinite cyclic group. -/
theorem loopLift_letter : loopLift A (stableLetter ∅ (edge A, true)) = inr (.ofAdd 1) :=
  lift_stableLetter (Γ := loop A) _ _ _ _ (edge A)

/-- The free product of `A` and an infinite cyclic group is the fundamental group of this graph of
groups. -/
def coprodEquiv : A ∗ Multiplicative ℤ ≃* FundamentalGroup (loop A) ∅ :=
  MonoidHom.toMulEquiv (Monoid.Coprod.lift (ofA A) (ofLetter A)) (loopLift A)
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun a => (congrArg (loopLift A) (lift_apply_inl (ofA A) (ofLetter A) a)).trans
        (loopLift_ofA A a))
      (MonoidHom.ext_mint <| (congrArg (loopLift A) ((lift_apply_inr (ofA A) (ofLetter A) _).trans
        (ofLetter_one A))).trans (loopLift_letter A)))
    (hom_ext (fun _ g =>
        (congrArg (Monoid.Coprod.lift (ofA A) (ofLetter A)) (loopLift_ofA A g)).trans
          (lift_apply_inl (ofA A) (ofLetter A) g)) fun _ =>
        (congrArg (Monoid.Coprod.lift (ofA A) (ofLetter A)) (loopLift_letter A)).trans
          ((lift_apply_inr (ofA A) (ofLetter A) _).trans (ofLetter_one A)))

/-- The isomorphism on `A`. -/
theorem coprodEquiv_inl (a : A) : coprodEquiv A (inl a) = ofA A a :=
  lift_apply_inl (ofA A) (ofLetter A) a

/-- The isomorphism on the generator of the infinite cyclic group. -/
theorem coprodEquiv_letter :
    coprodEquiv A (inr (.ofAdd 1)) = stableLetter ∅ (edge A, true) :=
  (lift_apply_inr (ofA A) (ofLetter A) _).trans (ofLetter_one A)

/-- The vertex `g A` of the tree of the HNN extension, as a vertex of the tree of the graph of
groups. -/
def treeVertex (q : (A ∗ Multiplicative ℤ) ⧸ (inl : A →* A ∗ Multiplicative ℤ).range) :
    TreeVertex (Γ := loop A) ∅ :=
  ⟨vertex A, Quotient.map' (coprodEquiv A) (fun g h H => by
      rw [QuotientGroup.leftRel_apply] at H ⊢
      obtain ⟨a, ha⟩ := H
      exact ⟨a, by rw [← map_inv, ← map_mul, ← ha, coprodEquiv_inl]; rfl⟩) q⟩

/-- This is a bijection of the vertices. -/
theorem bijective_treeVertex : Function.Bijective (treeVertex A) := by
  constructor
  · rintro q q' h
    induction q, q' using Quotient.inductionOn₂' with | _ g g'
    refine QuotientGroup.eq.2 ?_
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h).2)
    exact ⟨a, (coprodEquiv A).injective
      (by rw [map_mul, map_inv, ← ha]; exact coprodEquiv_inl A a)⟩
  · rintro ⟨v, q⟩
    induction q using Quotient.inductionOn' with | _ g
    obtain ⟨g, rfl⟩ := (coprodEquiv A).surjective g
    exact ⟨g, rfl⟩

/-- **The tree of `A ∗ ℤ` as an HNN extension is a Bass–Serre tree.**  Two vertices are joined by an
edge of the tree of the HNN extension exactly if they are neighbours in the tree of the graph of
groups. -/
theorem tree_adj_treeVertex_iff
    {x y : (A ∗ Multiplicative ℤ) ⧸ (inl : A →* A ∗ Multiplicative ℤ).range} :
    (tree ∅).Adj (treeVertex A x) (treeVertex A y) ↔
      ∃ e, (Published2.BassSerreTree.hnnTree A).source e = x ∧
        (Published2.BassSerreTree.hnnTree A).target e = y := by
  have key (x y) : (∃ (e : (loop A).E) (g : FundamentalGroup (loop A) ∅),
      treeVertex A x = ⟨(loop A).tail e, g⟩ ∧ treeVertex A y = ⟨(loop A).head e,
        (g * stableLetter ∅ (e, true) : FundamentalGroup (loop A) ∅)⟩) ↔
      ∃ g : A ∗ Multiplicative ℤ, x = g ∧ y = (g * inr (.ofAdd 1) : A ∗ Multiplicative ℤ) := by
    constructor
    · rintro ⟨e, g, hx, hy⟩
      obtain ⟨g, rfl⟩ := (coprodEquiv A).surjective g
      refine ⟨g, (bijective_treeVertex A).1 hx, (bijective_treeVertex A).1 (hy.trans ?_)⟩
      change _ = (⟨vertex A, (coprodEquiv A (g * inr (.ofAdd 1)) : _)⟩ : TreeVertex (Γ := loop A) ∅)
      rw [map_mul, coprodEquiv_letter]
      rfl
    · rintro ⟨g, rfl, rfl⟩
      refine ⟨edge A, coprodEquiv A g, rfl, ?_⟩
      rw [← coprodEquiv_letter, ← map_mul]
      rfl
  have hne (g : A ∗ Multiplicative ℤ) : (g : (A ∗ Multiplicative ℤ) ⧸
      (inl : A →* A ∗ Multiplicative ℤ).range) ≠ (g * inr (.ofAdd 1) : A ∗ Multiplicative ℤ) := by
    rw [Ne, QuotientGroup.eq, inv_mul_cancel_left]
    rintro ⟨a, ha⟩
    have h : (1 : Multiplicative ℤ) = .ofAdd 1 := by simpa using congrArg Monoid.Coprod.snd ha
    exact one_ne_zero (ofAdd_eq_one.1 h.symm)
  rw [tree, SimpleGraph.fromRel_adj, key, key]
  constructor
  · rintro ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩
    · exact ⟨.inl g, rfl, rfl⟩
    · exact ⟨.inr g, rfl, rfl⟩
  · rintro ⟨g | g, rfl, rfl⟩
    · exact ⟨fun h => hne g ((bijective_treeVertex A).1 h), .inl ⟨g, rfl, rfl⟩⟩
    · exact ⟨fun h => hne g ((bijective_treeVertex A).1 h).symm, .inr ⟨g, rfl, rfl⟩⟩

end HNN

end Published3.BassSerre
