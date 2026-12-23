import Canon.Jacobi.TangleSpace
import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# Parts of a Jacobi diagram on a skeleton

A set of vertices and legs of a diagram that contains, with one end of an edge, the other end is
a union of connected components of the graph; the diagram restricted to it is again a diagram on
the same sites, the legs at each site keeping their order. A colouring of the vertices and legs
that is constant along the edges cuts a diagram into such parts, one for each colour.

For a function `g` of diagrams, the sum over the colourings with `k` colours of the products of
the values of `g` on the parts is the `k`-fold convolution power of `g` for the coproduct that
splits a diagram into two unions of components; no tensor product is needed to write it down.

## Main definitions

* `Jacobi.TangleDiagram.IsPart`: a set of vertices and legs closed under the edges.
* `Jacobi.TangleDiagram.restrict`: the diagram restricted to a part.
* `Jacobi.TangleDiagram.IsNodeColoring`, `Jacobi.TangleDiagram.part`: colourings constant along
  the edges, and the part of one colour.
* `Jacobi.TangleDiagram.partSum g k`: the sum over the colourings with `k` colours of the
  products of `g` over the parts.
* `Jacobi.TangleDiagram.partSeries g`: the sum of the `partSum g k` over all `k`.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- A set `P` of vertices and legs of a diagram is a part when it contains the two ends of an
edge or none of them: it is a union of connected components of the graph. -/
def IsPart (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) : Prop :=
  ∀ x : HalfEdge D.V D.L, P (Diagram.vertexOf (D.graph.pair x)) ↔ P (Diagram.vertexOf x)

/-- The half-edges at the vertices and legs of a set `P`, as the half-edges of a graph whose
trivalent vertices and legs are those of `P`. -/
def partEquiv (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) :
    {x : HalfEdge D.V D.L // P (Diagram.vertexOf x)} ≃
      HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)} where
  toFun
    | ⟨Sum.inl (v, i), h⟩ => Sum.inl (⟨v, h⟩, i)
    | ⟨Sum.inr l, h⟩ => Sum.inr ⟨l, h⟩
  invFun
    | Sum.inl (v, i) => ⟨Sum.inl (v.1, i), v.2⟩
    | Sum.inr l => ⟨Sum.inr l.1, l.2⟩
  left_inv := by rintro ⟨⟨v, i⟩ | l, h⟩ <;> rfl
  right_inv := by rintro (⟨v, i⟩ | l) <;> rfl

/-- The inclusion of the half-edges of a part into the half-edges of the diagram. -/
def partIncl (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) :
    HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)} → HalfEdge D.V D.L :=
  fun x => ((D.partEquiv P).symm x).1

@[simp]
theorem partIncl_inl (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) (v : {v : D.V // P (Sum.inl v)})
    (i : Fin 3) : D.partIncl P (Sum.inl (v, i)) = Sum.inl (v.1, i) := rfl

@[simp]
theorem partIncl_inr (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop)
    (l : {l : D.L // P (Sum.inr l)}) : D.partIncl P (Sum.inr l) = Sum.inr l.1 := rfl

theorem partIncl_injective (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) :
    Function.Injective (D.partIncl P) := fun _ _ h =>
  (D.partEquiv P).symm.injective (Subtype.ext h)

/-- The inclusion of the vertices and legs of a part into those of the diagram. -/
def partNode (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) :
    {v : D.V // P (Sum.inl v)} ⊕ {l : D.L // P (Sum.inr l)} → D.V ⊕ D.L :=
  Sum.map Subtype.val Subtype.val

theorem vertexOf_partIncl (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop)
    (x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)}) :
    Diagram.vertexOf (D.partIncl P x) = D.partNode P (Diagram.vertexOf x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

theorem partNode_mem (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop)
    (a : {v : D.V // P (Sum.inl v)} ⊕ {l : D.L // P (Sum.inr l)}) : P (D.partNode P a) := by
  rcases a with v | l
  · exact v.2
  · exact l.2

/-- The graph of a diagram restricted to a part. -/
def restrictGraph (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P) :
    Diagram {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)} :=
  Diagram.ofPerm (D.partEquiv P) (D.graph.pair.subtypePerm hP)
    (fun a => Subtype.ext (D.graph.pair_pair a.1))
    (fun a h => D.graph.pair_ne a.1 (congrArg Subtype.val h))

/-- The edges of the restricted graph are the edges of the diagram. -/
theorem partIncl_restrictGraph_pair (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P)
    (x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)}) :
    D.partIncl P ((D.restrictGraph P hP).pair x) = D.graph.pair (D.partIncl P x) := by
  unfold restrictGraph partIncl Diagram.ofPerm
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- A chain of edges that starts in a part stays in it, and is a chain of edges of the restricted
graph. -/
theorem linked_restrictGraph (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P)
    {a b : D.V ⊕ D.L} (h : D.graph.Linked a b)
    (a' : {v : D.V // P (Sum.inl v)} ⊕ {l : D.L // P (Sum.inr l)}) (ha : D.partNode P a' = a) :
    ∃ b', D.partNode P b' = b ∧ (D.restrictGraph P hP).Linked a' b' := by
  induction h with
  | refl => exact ⟨a', ha, Diagram.Linked.refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨b', hb', hab'⟩ := ih
    obtain ⟨x, hx, hxc⟩ := hbc
    have hPx : P (Diagram.vertexOf x) := by rw [hx, ← hb']; exact D.partNode_mem P b'
    set y := D.partEquiv P ⟨x, hPx⟩ with hy
    have hyx : D.partIncl P y = x := by
      unfold partIncl
      rw [hy, Equiv.symm_apply_apply]
    refine ⟨Diagram.vertexOf ((D.restrictGraph P hP).pair y), ?_, hab'.trans ?_⟩
    · rw [← vertexOf_partIncl, partIncl_restrictGraph_pair, hyx, hxc]
    · have hvy : Diagram.vertexOf y = b' := by
        have h1 : D.partNode P (Diagram.vertexOf y) = D.partNode P b' := by
          rw [← vertexOf_partIncl, hyx, hx, hb']
        have hinj : Function.Injective (D.partNode P) :=
          Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
        exact hinj h1
      rw [← hvy]
      exact Diagram.linked_pair _ y

/-- The diagram restricted to a part `P`: its trivalent vertices and legs are those of `P`, its
edges are the edges of the diagram between them, and the legs of each site are listed in the
order that they have in the diagram. -/
def restrict (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P) :
    TangleDiagram S where
  V := {v : D.V // P (Sum.inl v)}
  L := {l : D.L // P (Sum.inr l)}
  graph := D.restrictGraph P hP
  legs := fun s => (D.legs s).filterMap fun l => if h : P (Sum.inr l) then some ⟨l, h⟩ else none
  legs_nodup := fun s => by
    refine (D.legs_nodup s).filterMap ?_
    intro a a' b hb hb'
    by_cases ha : P (Sum.inr a) <;> by_cases ha' : P (Sum.inr a') <;> simp_all
    · rw [← hb'] at hb; exact congrArg Subtype.val hb
  legs_disjoint := fun s t hst => by
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp hb
    by_cases h : P (Sum.inr x) <;> by_cases h' : P (Sum.inr y) <;> simp_all
    · rw [← hya] at hxa
      have : x = y := congrArg Subtype.val hxa
      subst this
      exact D.legs_disjoint s t hst hx hy
  legs_cover := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l.1
    exact ⟨s, List.mem_filterMap.mpr ⟨l.1, hs, by simp [l.2]⟩⟩
  linked_leg := fun v => by
    obtain ⟨l, hl⟩ := D.linked_leg v.1
    obtain ⟨b', hb', hlink⟩ := D.linked_restrictGraph P hP hl (Sum.inl v) rfl
    rcases b' with w | l'
    · exact absurd hb' (by simp [partNode])
    · exact ⟨l', hlink⟩

/-- A colouring of the vertices and legs of a diagram that gives the two ends of every edge the
same colour; it is constant on the connected components of the graph. -/
def IsNodeColoring (D : TangleDiagram S) {ι : Type*} (c : D.V ⊕ D.L → ι) : Prop :=
  ∀ x : HalfEdge D.V D.L, c (Diagram.vertexOf (D.graph.pair x)) = c (Diagram.vertexOf x)

instance (D : TangleDiagram S) {ι : Type*} [DecidableEq ι] (c : D.V ⊕ D.L → ι) :
    Decidable (D.IsNodeColoring c) := by
  unfold IsNodeColoring
  infer_instance

/-- The vertices and legs of one colour form a part. -/
theorem IsNodeColoring.isPart {D : TangleDiagram S} {ι : Type*} {c : D.V ⊕ D.L → ι}
    (hc : D.IsNodeColoring c) (i : ι) : D.IsPart fun a => c a = i := fun x => by
  change c _ = i ↔ c _ = i
  rw [hc x]

/-- The part of colour `i` of a diagram with a colouring that is constant along the edges. -/
def part (D : TangleDiagram S) {ι : Type*} [DecidableEq ι] (c : D.V ⊕ D.L → ι)
    (hc : D.IsNodeColoring c) (i : ι) : TangleDiagram S :=
  D.restrict (fun a => c a = i) (hc.isPart i)

variable {R : Type*} [CommRing R]

/-- The `k`-fold part sum of a function `g` of diagrams: the sum, over the colourings of the
vertices and legs with `k` colours that are constant along the edges, of the product of the
values of `g` on the `k` parts. -/
def partSum (g : TangleDiagram S → R) (k : ℕ) (D : TangleDiagram S) : R :=
  ∑ c : D.V ⊕ D.L → Fin k, if h : D.IsNodeColoring c then ∏ i, g (D.part c h i) else 0

/-- The sum of the `k`-fold part sums of a function `g` of diagrams over all `k` up to the
number of vertices and legs. For a function that vanishes on the empty diagram the later part
sums vanish, a colouring with more colours than vertices and legs having an empty part. -/
def partSeries (g : TangleDiagram S → R) (D : TangleDiagram S) : R :=
  ∑ k ∈ Finset.range (Fintype.card (D.V ⊕ D.L) + 1), partSum g k D

end TangleDiagram

end Jacobi
