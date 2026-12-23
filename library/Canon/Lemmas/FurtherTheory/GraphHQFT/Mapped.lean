/-
G-graphs with a map in their homotopy class.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing

/-!
# `G`-graphs with a map in their homotopy class

A `G`-graph has a homotopy class of maps.  Proofs choose a map in this class and work with it.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph`, `ColouredMappedGraph`: (coloured) `G`-graphs with a map in
  their homotopy class.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.toColouredXGraph`: the coloured `G`-graph.
* `FurtherTheory.GraphHQFT.ColouredXGraph.withMap`: a coloured `G`-graph with a map in its class.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.ofXCobordism`: cobordisms without graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W} {j : V.W → W.W}

/-- A map that carries a thickened stratum to another one carries its parallel copy, too. -/
theorem copyPoint_of_eqOn {e' : Γ'.Stratum} {e : Γ.Stratum}
    (h : EqOn (Γ'.thick e') (j ∘ Γ.thick e) box) (a : unitSquare) :
    (Γ'.copyPoint e' a : W.W) = j (Γ.copyPoint e a) :=
  h ⟨a.2.1, a.2.2, by norm_num⟩

theorem copyPath_of_eqOn {e' : Γ'.Stratum} {e : Γ.Stratum}
    (h : EqOn (Γ'.thick e') (j ∘ Γ.thick e) box) {a' b' a b : unitSquare} (ha : a' = a)
    (hb : b' = b) (s : I) : (Γ'.copyPath e' a' b' s : W.W) = j (Γ.copyPath e a b s) := by
  subst ha hb
  exact copyPoint_of_eqOn h _

/-- A map that carries the thickened strata to others carries the paths from a coupon to its arcs,
too. -/
theorem legPath_of_eqOn {c' : Fin Γ'.coupons} {c : Fin Γ.coupons} {top : Bool}
    {f : Fin Γ.arcs → Fin Γ'.arcs}
    (hl : Γ'.legs c' top = (Γ.legs c top).map (Prod.map f id))
    (hc : EqOn (Γ'.coupon c') (j ∘ Γ.coupon c) box)
    (ha : ∀ r, EqOn (Γ'.arc (f r)) (j ∘ Γ.arc r) box) (i : Fin (Γ'.legs c' top).length) (s : I) :
    (Γ'.legPath c' top i s : W.W) = j (Γ.legPath c top (i.cast (length_of_eq_map hl)) s) := by
  have hi := get_of_eq_map hl i
  rw [legPath, legPath, Path.trans_apply, Path.trans_apply]
  split_ifs
  · refine copyPath_of_eqOn (e' := .inr c') (e := .inr c) hc rfl (Subtype.ext ?_) _
    simp only [legPlace, length_of_eq_map hl, Fin.val_cast]
  · refine copyPath_of_eqOn (e := .inl _) ?_ (Subtype.ext ?_) rfl _
    · rw [hi]
      exact ha _
    · rw [hi]
      rfl

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

variable (X x) in
/-- A `G`-graph with a map in its homotopy class. -/
structure MappedGraph extends GGraph X x where
  /-- The map on the complement of the graph. -/
  map : C(↥graph.supportᶜ, X)
  map_basepoint : ∀ p : ↥graph.supportᶜ, (p : space.W) ∈ boundaryPoints space ∪ points → map p = x
  mk_map : .mk ⟨map, map_basepoint⟩ = mapClass

namespace MappedGraph

variable {P Q : MappedGraph X x}

/-- The map as an element of the class. -/
def rep (P : MappedGraph X x) : P.mapClass.Rep :=
  ⟨⟨P.map, P.map_basepoint⟩, P.mk_map⟩

/-- The image in the target of a class of paths from a base point. -/
abbrev image {p : P.Point} {w : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w) :
    Path.Homotopic.Quotient x (P.map w) :=
  GGraph.image P.rep γ

theorem image_trans {p : P.Point} {w v : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w)
    (δ : Path.Homotopic.Quotient w v) : image (γ.trans δ) = (image γ).trans (δ.map P.map) :=
  GGraph.image_trans P.rep γ δ

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem elem_eq {p q : P.Point} (β : P.Detour p q) : GGraph.elem φ β =
    φ (.op (FundamentalGroup.fromPath ((image β).cast rfl (P.map_basepoint q.1 q.2).symm))) := by
  rw [GGraph.elem, ← P.mk_map]
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
    (Path.Homotopic.Quotient.cast_cast (β.map P.map) _ _ _ _).symm

/-- The images in the target of the class `γ'` and of the class `γ` end at the same point and
differ by the element `a`. -/
abbrev DiffersBy {q : Q.Point} {w' : ↥Q.graph.supportᶜ} (γ' : Path.Homotopic.Quotient q.1 w')
    {p : P.Point} {w : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient p.1 w) (a : G) : Prop :=
  GGraph.DiffersBy φ Q.rep P.rep γ' γ a

end MappedGraph

/-- The manifold has no incoming end and the graph is upright, so they fill a surface. -/
def GGraph.IsFilling (P : GGraph X x) : Prop :=
  IsEmpty P.space.base₀.M ∧ P.graph.IsUpright

theorem GGraph.exists_mappedGraph (P : GGraph X x) : ∃ Q : MappedGraph X x, Q.toGGraph = P := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
  exact ⟨{ P with map := f.1, map_basepoint := f.2, mk_map := hf }, rfl⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable (S φ) in
/-- A coloured `G`-graph with a map in its homotopy class. -/
structure ColouredMappedGraph extends MappedGraph X x where
  /-- The colouring. -/
  colouring : Colouring S φ toGGraph

/-- The coloured `G`-graph. -/
def ColouredMappedGraph.toColouredXGraph (P : ColouredMappedGraph S φ) : ColouredXGraph S φ where
  toXGraph := P.toGGraph
  colouring := P.colouring

/-- A cobordism without graph, with its map. -/
def ColouredMappedGraph.ofXCobordism (S : BraidedGCrossed k G C)
    (φ : FundamentalGroup.Concat X x ≃* G) (W : HQFT.XCobordism.{0} X x 2) :
    ColouredMappedGraph S φ where
  toGGraph := .ofXCobordism W
  map := W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  map_basepoint := by
    rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
    exacts [W.charMap_basepoint₀ m hm, W.charMap_basepoint₁ m hm, hp.elim]
  mk_map := rfl
  colouring := (ColouredXGraph.ofXCobordism S φ W).colouring

/-- The coloured `G`-graph `P` with the map `g` in its class. -/
def ColouredXGraph.withMap (P : ColouredXGraph S φ) (g : P.mapClass.Rep) :
    ColouredMappedGraph S φ where
  toGGraph := P.toXGraph
  map := g.1.1
  map_basepoint := g.1.2
  mk_map := g.2
  colouring := P.colouring

/-- **Every coloured `G`-graph** comes from one with a map. -/
theorem ColouredXGraph.exists_mapped (P : ColouredXGraph S φ) :
    ∃ P' : ColouredMappedGraph S φ, P'.toColouredXGraph = P := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  exact ⟨P.withMap ⟨g, hg⟩, rfl⟩

end FurtherTheory.GraphHQFT
