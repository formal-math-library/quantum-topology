/-
The tori of the circles of a short neck and the splitting of their tuples.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckPieces

/-!
# The tori of a short neck

A tuple on the circles of a short neck consists of a tuple on the old circles and of a point of the
new one, which lies on a circle of the torus.

## Main definitions

* `FurtherProofs.FloerNaturality.ShortNeck.tuples`: the tuples on circles of the two pieces.
* `FurtherProofs.FloerNaturality.ShortNeck.generator`: the generators over those of the diagram.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.exists_of_mem_tuples`: the tuples on the circles.
* `FurtherProofs.FloerNaturality.ShortNeck.coe_generator`: the tuple of a generator.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (N : NeckPlace D)

/-- The circles of the diagram are off the disc of the neck. -/
theorem NeckPlace.notMem_source : (∀ i s, D.lower i s ∉ (N.coord.coord 0).source) ∧
    (∀ i s, D.upper i s ∉ (N.coord.coord 0).source) ∧ ∀ i, D.w i ∉ (N.coord.coord 0).source :=
  ⟨fun i s h => disjoint_left.1 N.disjoint h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩))),
    fun i s h => disjoint_left.1 N.disjoint h (Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩))),
    fun i h => disjoint_left.1 N.disjoint h (Or.inr ⟨i, rfl⟩)⟩

/-- The points of a tuple on circles off the disc are off the disc. -/
theorem NeckPlace.notMem_of_mem_torus {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i s, γ i s ∉ (N.coord.coord 0).source) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ γ)) {a : D.Surface} (ha : a ∈ points x) :
    a ∉ (N.coord.coord 0).source := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  obtain ⟨r, hr⟩ := hp k
  exact hr ▸ hγ k r

namespace ShortNeck

variable {N} {A : AnalyticData D} {J : D.target.Path D.d} {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (M : ShortNeck N A J U K b P)

/-- The tuples on the circles `γ` of the diagram and the circle `δ` of the torus. -/
def tuples (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus) :
    Set (SymmetricProductSpace M.marking.Carrier (D.d + 1)) :=
  torus fun i => range (M.marking.map ∘ modelCircles D M.small γ δ i)

/-- Tuples off the disc of the neck and points of the torus off its disc are split. -/
theorem mem_split_source {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∉ (N.coord.coord 0).source) {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).source) : (x, M.torusPart e) ∈ M.split.source := by
  refine (mem_splitChart_source _ _ _).2 ⟨fun a ha => M.mem_outer_source_of_notMem (hx a ha), ?_⟩
  show M.torusPart e ∈ M.inner
  rw [M.torusPart_apply (M.mem_newMap_source he)]
  exact M.map_newMap_mem_inner (M.mem_newMap_source he)

/-- **The tuples on circles of the neck.** -/
theorem exists_of_mem_tuples {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hγ : ∀ i s, γ i s ∉ (N.coord.coord 0).source)
    (hδ : ∀ s, δ s ∉ (torusCoordinates.coord 0).source)
    {y : SymmetricProductSpace M.marking.Carrier (D.d + 1)} (hy : y ∈ M.tuples γ δ) :
    IsNeckEdge N.coord M.marking.map.toHomeomorph y ∧ ∃ x ∈ torus (range ∘ γ), ∃ s,
      (x, M.torusPart (δ s)) ∈ M.split.source ∧ y = M.split (x, M.torusPart (δ s)) := by
  have h : M.tuples γ δ =
      torus (Fin.cons (range (M.torusPart ∘ δ)) fun j => M.outer '' range (γ j)) := by
    rw [tuples, ← torus_snoc]
    refine congrArg _ (funext fun i => ?_)
    refine i.lastCases ?_ fun j => ?_
    · simp only [modelCircles, Fin.snoc_last]
      exact congrArg range (funext fun s => (M.torusPart_apply (M.mem_newMap_source (hδ s))).symm)
    · simp only [modelCircles, Fin.snoc_castSucc]
      rw [range_comp, range_comp, image_image]
      rfl
  rw [h, torus_cons] at hy
  obtain ⟨⟨x, e⟩, ⟨hx, s, rfl⟩, rfl⟩ := hy
  have hx' := fun a => N.notMem_of_mem_torus hγ hx (a := a)
  refine ⟨⟨δ s, hδ s, points x, fun a ha => ⟨M.shrunk.mem_oldMap_source fun h => hx' a ha h.1,
    hx' a ha⟩, ?_⟩, x, hx, s, M.mem_split_source hx' (hδ s), rfl⟩
  exact (points_gluePoint _).trans
    (congrArg₂ Multiset.cons (M.torusPart_apply (M.mem_newMap_source (hδ s))) rfl)

/-- **Glued tuples** are split ones. -/
theorem map_gluePoint (x : SymmetricProductSpace D.Surface D.d) {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).source) :
    SymmetricProductSpace.map M.marking.map (gluePoint (oldMap M.small) (x, newMap M.small e)) =
      M.split (x, M.torusPart e) := by
  refine SymmetricProductSpace.ext (Eq.trans ?_ (points_gluePoint _).symm)
  rw [points_map, points_gluePoint, Multiset.map_cons, Multiset.map_map,
    M.torusPart_apply (M.mem_newMap_source he)]
  rfl

/-- The generator over a generator of the diagram. -/
def generator (x : D.Generator) : M.diagram.Generator :=
  markedGenerator (N.model M.shrunk) M.marking
    (modelGenerator M.shrunk.target (disjoint_source_of_shrunk M.shrunk N.disjoint) x)

/-- **The tuple** of a generator. -/
theorem coe_generator (x : D.Generator) :
    (M.generator x).1 = M.split (x.1, M.torusPart (AngleTorus.mk 1 1)) :=
  M.map_gluePoint x.1 (mk_notMem_torusCoord_source 1).1

end ShortNeck

end FurtherProofs.FloerNaturality
