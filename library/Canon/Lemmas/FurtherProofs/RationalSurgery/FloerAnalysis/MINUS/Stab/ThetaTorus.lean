/-
The tori of the disjoint union and of the model of a long neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathBase

/-!
# The tori of a long neck

Let a tuple of the surface avoid the shrunk coordinate disc and let a point of the torus be near
the cross.  The glued tuple is in a torus of the model exactly when the tuple is in that of the
diagram and the point is on the new circle, as for the disjoint union.  A tuple of a torus of
the model has exactly one point inside a circle of the neck.

## Main results

* `FloerAnalysis.Stab.sumTuple_mem_torus_sumCurves_iff`: the tori of the disjoint union.
* `FloerAnalysis.Stab.gluePoint_mem_torus_model_lower_iff` and its upper form: those of the
  model, compared with those of the disjoint union.
* `FloerAnalysis.Stab.countP_innerSide_of_mem_torus_model`: one point is inside.
* `FloerAnalysis.Stab.coe_modelGenerator_oldMap`: the generators.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram}

/-- A tuple of the disjoint union with one point in the torus is in the torus of the families
exactly when both parts are. -/
theorem sumTuple_mem_torus_sumCurves_iff {γ : Fin D.d → Circle → D.Surface}
    {δ : Circle → AngleTorus} {x : SymmetricProductSpace D.Surface D.d} {e : AngleTorus} :
    sumTuple x e ∈ torus (sumCurves D γ δ) ↔ x ∈ torus (range ∘ γ) ∧ e ∈ range δ := by
  refine ⟨fun h => ?_, fun h => mem_torus_sumCurves h.1 h.2⟩
  rw [show sumCurves D γ δ = Fin.cons (Sum.inr '' range δ)
    fun i => sumOld D.Surface '' (range ∘ γ) i from rfl, torus_cons] at h
  obtain ⟨⟨x', p⟩, ⟨hx', e', he', rfl⟩, he⟩ := h
  have := injOn_gluePoint (disjoint_sumOld D.Surface)
    (x₁ := (x', Sum.inr e')) ⟨fun a _ => mem_sumOld_source a, ⟨e', rfl⟩⟩
    (x₂ := (x, Sum.inr e)) ⟨fun a _ => mem_sumOld_source a, ⟨e, rfl⟩⟩ he
  obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 this
  obtain rfl : e' = e := Sum.inr_injective h₂
  exact ⟨hx', he'⟩

variable {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

include hc in
/-- A tuple off the coordinate with a point off the puncture is in a torus of the families of the
model exactly when both parts are in those it comes from. -/
theorem gluePoint_mem_torus_modelCircles_iff {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i, range (γ i) ⊆ (oldPiece c).source) {δ : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∉ (c.coord 0).source) {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).source) :
    gluePoint (oldMap c) (x, newMap c e) ∈
        torus (fun i => range (modelCircles D c γ δ i)) ↔
      x ∈ torus (range ∘ γ) ∧ e ∈ range δ := by
  rw [torus_modelCircles, torus_cons, show gluePoint (d := D.d) (oldMap c) (x, newMap c e) =
    gluePoint (oldPiece c) (x, newMap c e) from rfl, range_comp (newMap c) δ]
  refine ⟨?_, fun h => ⟨(x, newMap c e), ⟨h.1, mem_image_of_mem _ h.2⟩, rfl⟩⟩
  rintro ⟨⟨x', p⟩, ⟨hx', e', he', rfl⟩, heq⟩
  obtain ⟨t, rfl⟩ := he'
  have := injOn_gluePoint (disjoint_oldPiece_torusBand c)
    (x₁ := (x', newMap c (δ t)))
    (mem_piece_of_mem_torus hγ hx' (newMap_mem_torusBand c hc (hδ t)))
    (x₂ := (x, newMap c e))
    ⟨fun a ha => mem_oldPiece_source c hc (hx a ha), newMap_mem_torusBand c hc he⟩ heq
  obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 this
  refine ⟨hx', t, (newMap c).injOn ?_ ?_ h₂⟩
  · rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ t)
  · rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates he

variable {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {S : StabSetup D A J} {l : ℝ}
  (hs : IsShrunkCoordinate c S.coord l)

include hs

/-- A point outside `‖ζ‖ < 4 l` is outside the shrunk coordinate. -/
theorem IsShrunkCoordinate.notMem_source_of_le {a : D.Surface}
    (ha : a ∈ (S.coord.coord 0).source → 4 * l ≤ ‖S.coord.coord 0 a‖) :
    a ∉ (c.coord 0).source := fun h =>
  ((hs.mem_source a).1 h).2.not_ge (ha ((hs.mem_source a).1 h).1)

/-- **The lower torus of the model** on such tuples is that of the disjoint union. -/
theorem gluePoint_mem_torus_model_lower_iff {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∈ (S.coord.coord 0).source → 4 * l ≤ ‖S.coord.coord 0 a‖)
    {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    gluePoint (oldMap c) (x, newMap c e) ∈
        torus (range ∘ (modelDiagram D c hc hdis).lower) ↔
      sumTuple x e ∈ torus (sumCurves D D.lower torusLower) :=
  (gluePoint_mem_torus_modelCircles_iff (hc := hc)
    (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1
    (fun t => (mk_notMem_torusCoord_source t).1) (fun a ha => hs.notMem_source_of_le (hx a ha))
    (disjoint_right.1 (disjoint_torusCoord_source_crossNbhd one_le_two) he)).trans
    sumTuple_mem_torus_sumCurves_iff.symm

/-- **The upper torus of the model** on such tuples is that of the disjoint union. -/
theorem gluePoint_mem_torus_model_upper_iff {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∈ (S.coord.coord 0).source → 4 * l ≤ ‖S.coord.coord 0 a‖)
    {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    gluePoint (oldMap c) (x, newMap c e) ∈
        torus (range ∘ (modelDiagram D c hc hdis).upper) ↔
      sumTuple x e ∈ torus (sumCurves D D.upper torusUpper) :=
  (gluePoint_mem_torus_modelCircles_iff (hc := hc)
    (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).2.1
    (fun t => (mk_notMem_torusCoord_source t).2) (fun a ha => hs.notMem_source_of_le (hx a ha))
    (disjoint_right.1 (disjoint_torusCoord_source_crossNbhd one_le_two) he)).trans
    sumTuple_mem_torus_sumCurves_iff.symm

omit hs in
variable (S) in
/-- The circles avoid the coordinate of a set-up. -/
theorem StabSetup.circle_notMem (i : Fin D.d) (t : Circle) :
    D.lower i t ∉ (S.coord.coord 0).source ∧ D.upper i t ∉ (S.coord.coord 0).source :=
  ⟨fun h => disjoint_left.1 S.disjoint h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))),
    fun h => disjoint_left.1 S.disjoint h (Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)))⟩

omit hs in
variable (S) in
/-- A tuple with a point in the coordinate of a set-up is in neither torus of the diagram. -/
theorem StabSetup.notMem_torus {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source) :
    x ∉ torus (range ∘ D.lower) ∧ x ∉ torus (range ∘ D.upper) := by
  obtain ⟨a, ha, has⟩ := hx
  constructor <;> rintro ⟨q, hq, rfl⟩ <;> obtain ⟨k, rfl⟩ := mem_points_mk.1 ha <;>
    obtain ⟨t, ht⟩ := hq k
  exacts [(S.circle_notMem k t).1 (ht ▸ has), (S.circle_notMem k t).2 (ht ▸ has)]

omit hs in
variable (S) in
/-- Nor is the tuple with a point of the torus added in the tori of the disjoint union. -/
theorem StabSetup.sumTuple_notMem_torus {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source) (e : AngleTorus) :
    sumTuple x e ∉ torus (sumCurves D D.lower torusLower) ∧
      sumTuple x e ∉ torus (sumCurves D D.upper torusUpper) :=
  ⟨fun h => (S.notMem_torus hx).1 (sumTuple_mem_torus_sumCurves_iff.1 h).1,
    fun h => (S.notMem_torus hx).2 (sumTuple_mem_torus_sumCurves_iff.1 h).1⟩

omit hs in
variable (S) in
/-- The points of a generator avoid the coordinate of a set-up. -/
theorem StabSetup.generator_notMem_source (x : D.Generator) :
    ∀ a ∈ points x.1, a ∉ (S.coord.coord 0).source := fun a ha has =>
  (S.notMem_torus ⟨a, ha, has⟩).1 x.2.1

open Classical in
/-- A tuple of a torus of the families of the model has one point inside each circle of the neck
of radius at least `4 l`, when the old circles avoid the coordinate. -/
theorem countP_innerSide_of_mem_torus_modelCircles {ρ : ℝ} (hρ : 4 * l ≤ ρ)
    {γ : Fin D.d → Circle → D.Surface} (hγ : ∀ i t, γ i t ∉ (S.coord.coord 0).source)
    {δ : Circle → AngleTorus} (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ torus (fun i => range (modelCircles D c γ δ i))) :
    (points y).countP (· ∈ innerSide c S.coord ρ) = 1 := by
  rw [torus_modelCircles, torus_cons, range_comp (newMap c) δ] at hy
  obtain ⟨⟨x, p⟩, ⟨⟨q, hq, rfl⟩, e, ⟨t, rfl⟩, rfl⟩, rfl⟩ := hy
  have hnew : newMap c (δ t) ∈ innerSide c S.coord ρ := Or.inl ((newMap c).map_source (by
    rw [newMap_source c hs.target]; exact notMem_small_disc torusCoordinates (hδ t)))
  rw [points_gluePoint, Multiset.countP_cons_of_pos _ hnew, add_eq_right, Multiset.countP_eq_zero]
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  obtain ⟨s, hs'⟩ := hq k
  have hk : q k ∉ (S.coord.coord 0).source := hs' ▸ hγ k s
  have hko : q k ∈ (oldMap c).source := oldPiece_source_subset c (mem_oldPiece_source c hs.target
    fun h => hk ((hs.mem_source _).1 h).1)
  exact fun h => hk ((hs.oldMap_mem_innerSide_iff hρ hko).1 h).1

open Classical in
/-- **A tuple of a torus of the model has one point inside.** -/
theorem countP_innerSide_of_mem_torus_model {ρ : ℝ} (hρ : 4 * l ≤ ρ)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ∨
      y ∈ torus (range ∘ (modelDiagram D c hc hdis).upper)) :
    (points y).countP (· ∈ innerSide c S.coord ρ) = 1 :=
  hy.elim
    (countP_innerSide_of_mem_torus_modelCircles hs hρ (fun i t => (S.circle_notMem i t).1)
      fun t => (mk_notMem_torusCoord_source t).1)
    (countP_innerSide_of_mem_torus_modelCircles hs hρ (fun i t => (S.circle_notMem i t).2)
      fun t => (mk_notMem_torusCoord_source t).2)

open Classical in
/-- A tuple with two points inside `‖ζ‖ < 1` is in neither torus of the model. -/
theorem notMem_torus_model_of_countP_eq_two (hl : 4 * l ≤ 1)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : (points y).countP (· ∈ innerSide c S.coord 1) = 2) :
    y ∉ torus (range ∘ (modelDiagram D c hc hdis).lower) ∧
      y ∉ torus (range ∘ (modelDiagram D c hc hdis).upper) :=
  ⟨fun h => absurd (hy ▸ countP_innerSide_of_mem_torus_model hs hl (Or.inl h)) (by decide),
    fun h => absurd (hy ▸ countP_innerSide_of_mem_torus_model hs hl (Or.inr h)) (by decide)⟩

omit hs in
/-- A generator of the model glues an old one to the crossing of the torus. -/
theorem coe_modelGenerator_oldMap (x : D.Generator) :
    (modelGenerator hc hdis x).1 =
      gluePoint (oldMap c) (x.1, newMap c (AngleTorus.mk 1 1)) :=
  rfl

omit hs in
/-- The crossing of the torus is near the cross. -/
theorem mk_one_mem_crossNbhd {η : ℝ} (hη : 0 < η) : AngleTorus.mk 1 1 ∈ crossNbhd η :=
  (torusCircles_subset_crossNbhd hη).1 ⟨1, rfl⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
