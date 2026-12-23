/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Sheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Region

/-!
# The weight of the sheets of a coloured graph with cut arcs

Labels and states on the sheets of a graph have a weight, for slits chosen at all strands: a strand
asks for the labels at the halves of its slit, and a coupon weighs its two sheets.  At the cut
strands slits are given.  The colour of an uncut arc splits into colours of slits, and the weight is
the sum over the summands.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph`: coloured graphs with cut arcs.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.slitWeight`: the weight for slits at all strands.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.weight`: the weight for slits at the cut strands.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.region`: the exterior of the graph with triangles on the
  boundary of the manifold.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value`: its state sum with this weight.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isWeight_weight`: the weight sees the triangles only.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem (edgeMiddle)
open FieldTheoryResults.DeltaSurface
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

/-- A **coloured graph with cut arcs** in a compact oriented 3-manifold with a map to `X` off the
graph. -/
structure ColouredCutGraph {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] (S : BraidedGCrossed k G B) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The manifold. -/
  space : HQFT.Cobordism.{0} 2
  /-- The graph. -/
  graph : CutGraph space
  /-- The map off the graph. -/
  map : C(↥graph.supportᶜ, X)
  /-- The colouring. -/
  colouring : graph.Colouring S φ map

/-- **The exterior of a coloured graph with cut arcs**, with triangles on its sheets and on the
boundary of the manifold. -/
def ColouredCutGraph.region {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
    (P : ColouredCutGraph S φ) {T : Type} (f : T → C(stdSimplex ℝ (Fin 3), P.space.W))
    (η : ∀ q, Path (P.map q) x) : Region X x where
  around := P.space
  carrier := P.graph.exterior
  graph := P.graph.support
  map := P.map
  path := η
  Index := P.graph.Cell ⊕ T
  face := Sum.elim P.graph.cellFace f

attribute [local instance] leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCutGraph

variable (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)

section Weight

variable (m : ∀ r, SlitMap R (P.colouring.colour r)) (χ : P.space.W → R.Label)
  (s : P.space.W → ℕ)

open scoped Classical in
/-- The weight of a strand: the labels at the halves of its slit are the given ones.  The second
part of a cut arc leaves the rest of the factor to the first one. -/
def strandWeight (r : P.graph.Strand) : k :=
  if χ (P.graph.slitSide r.1.1 r.1.2 true) = (m r).hi ∧
      χ (P.graph.slitSide r.1.1 r.1.2 false) = (m r).lo then
    cond r.1.2 1 (categoryDim k (R.S 1) ^ 2 * (R.weight (m r).hi * R.weight (m r).lo)⁻¹)
  else 0

open scoped Classical in
/-- **The weight of labels and states on the sheets** for slits at all strands. -/
def slitWeight : k :=
  (∏ r, P.strandWeight m χ r) *
    ∏ c, pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c)
      (fun b => χ ∘ P.graph.sheet c b) fun b => s ∘ P.graph.sheet c b

end Weight

/-- Slits for the colours of the cut strands. -/
abbrev CutSlits (R : Reps k γ)
    [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] : Type _ :=
  ∀ r, r.1.1 ∈ P.graph.cut → SlitMap R (P.colouring.colour r)

/-- Splittings of the colours of the uncut arcs. -/
abbrev Splits (R : Reps k γ)
    [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] : Type _ :=
  ∀ r : {r : P.graph.Strand // r.1.1 ∉ P.graph.cut},
    ColourSplit R (P.colouring.degree r.1) (P.colouring.colour r.1)

variable (D : P.Splits R)

open scoped Classical in
/-- The slits of chosen summands, and those given at the cut strands. -/
def slits (m : P.CutSlits R) (κ : ∀ r, (D r).ι) (r : P.graph.Strand) :
    SlitMap R (P.colouring.colour r) :=
  if h : r.1.1 ∈ P.graph.cut then m r h else splitMap (D ⟨r, h⟩) (κ ⟨r, h⟩)

open scoped Classical in
/-- **The weight of labels and states on the sheets** for slits at the cut strands: the sum over the
summands of the colours of the uncut arcs. -/
def weight (m : P.CutSlits R) (χ : P.space.W → R.Label) (s : P.space.W → ℕ) : k :=
  ∑ κ : ∀ r, (D r).ι, P.slitWeight (P.slits D m κ) χ s

variable {D}

/-- The weight for slits at all strands sees the labels and states at the middles of the triangles
on the sheets. -/
theorem slitWeight_congr (m : ∀ r, SlitMap R (P.colouring.colour r)) {χ χ' : P.space.W → R.Label}
    {s s' : P.space.W → ℕ}
    (h : ∀ i l, χ (P.graph.cellFace i (sideMiddlePoint l)) =
      χ' (P.graph.cellFace i (sideMiddlePoint l)))
    (h' : ∀ i, s (P.graph.cellMiddle i) = s' (P.graph.cellMiddle i)) :
    P.slitWeight m χ s = P.slitWeight m χ' s' := by
  have hside : ∀ i (l l' : Fin 3), l < l' → χ (P.graph.cellSide i l l') =
      χ' (P.graph.cellSide i l l') := fun i l l' hl => by
    obtain ⟨n, hn⟩ := FieldTheoryResults.RimSystem.exists_sideMiddlePoint_eq hl
    rw [CutGraph.cellSide, ← hn]
    exact h i n
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ => ?_) (Finset.prod_congr rfl fun c _ =>
    pageWeight_congr _ _ _ _ _ (fun b j n l l' hl => hside ⟨c, b, j, n⟩ l l' hl)
      fun b j n => h' ⟨c, b, j, n⟩)
  have : ∀ d, χ (P.graph.slitSide r.1.1 r.1.2 d) = χ' (P.graph.slitSide r.1.1 r.1.2 d) :=
    fun d => by cases d <;> exact hside _ _ _ (by decide)
  rw [strandWeight, strandWeight, this, this]

/-- **The weight sees the triangles only.** -/
theorem isWeight_weight [Nonempty R.Label] (m : P.CutSlits R) {T : Type}
    (f : T → C(stdSimplex ℝ (Fin 3), P.space.W)) (η : ∀ q, Path (P.map q) x) :
    (P.region f η).IsWeight R (P.weight D m) := fun _ _ _ _ h h' =>
  Finset.sum_congr rfl fun _ _ => P.slitWeight_congr _ (fun i => h (.inl i)) fun i => h' (.inl i)

variable (D) in
/-- **The state sum of the exterior of a coloured graph with cut arcs**, with slits for the colours
of the cut strands and a functional `Φ` of the labels and states on the boundary of the manifold. -/
def value [Nonempty R.Label] (m : P.CutSlits R) {T : Type}
    (f : T → C(stdSimplex ℝ (Fin 3), P.space.W)) (η : ∀ q, Path (P.map q) x)
    (Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k) : k :=
  (P.region f η).sum φ R fun χ s => Φ χ s * P.weight D m χ s

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
