/-
A pointed triple with three circles of a handle on the sewn surface.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Handle
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple

/-!
# A triple with a handle

A pointed triple on the surface of a diagram is stabilised by three circles of a handle at a
coordinate disc that lies in the region of the basepoint of the triple and does not contain it.
The circles of the new families are those of `FloerAnalysis.Stab.modelCircles`, the new basepoint
is the old one on the sewn surface.  Interchanging the last two old families keeps the data.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsHandleSetting C z a b c δ`: the data.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleSetting.swap`: the last two old families interchanged.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.notMem_source`: the circles avoid the disc.
-/

open Set Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- A pointed triple, three circles of a handle, and a coordinate disc of radius four in the
region of the basepoint that does not contain it. -/
structure IsHandleSetting (C : BoundaryCoordinates D.Surface 1) (z : D.Surface)
    (a b c : Fin D.d → Circle → D.Surface) (δ : Fin 3 → Circle → AngleTorus) : Prop where
  /-- The circles of the handle. -/
  handle : IsHandleTriple δ
  /-- The old triple. -/
  triple : IsPointedTriple a b c z
  /-- The disc has radius four. -/
  target : (C.coord 0).target = ball 0 4
  /-- It lies in the region of the basepoint. -/
  subset : (C.coord 0).source ⊆ connectedComponentIn (offTriple a b c) z
  /-- It does not contain the basepoint. -/
  basepoint_notMem : z ∉ (C.coord 0).source

/-- The last two old families may be interchanged. -/
theorem IsHandleSetting.swap (h : IsHandleSetting C z a b c δ) :
    IsHandleSetting C z a c b δ where
  handle := h.handle
  triple := by
    obtain ⟨hS, ha, hb, hc, hab, hac, hbc, ht⟩ := h.triple
    refine ⟨hS, ha, hc, hb, hac, hab, ?_, by rwa [inter_right_comm]⟩
    intro i j s t e he
    refine hbc j i t s e.symm ?_
    rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, he, neg_zero]
  target := h.target
  subset := by
    rw [show offTriple a c b = offTriple a b c by simp only [offTriple, union_right_comm]]
    exact h.subset
  basepoint_notMem := h.basepoint_notMem

/-- The old circles avoid the disc. -/
theorem IsHandleSetting.notMem_source (h : IsHandleSetting C z a b c δ) (i : Fin D.d)
    (t : Circle) :
    a i t ∉ (C.coord 0).source ∧ b i t ∉ (C.coord 0).source ∧ c i t ∉ (C.coord 0).source := by
  have hsub : ∀ p ∈ (C.coord 0).source, p ∈ offTriple a b c := fun p hp =>
    connectedComponentIn_subset _ _ (h.subset hp)
  refine ⟨fun hp => hsub _ hp (Or.inl (Or.inl ?_)), fun hp => hsub _ hp (Or.inl (Or.inr ?_)),
    fun hp => hsub _ hp (Or.inr ?_)⟩
  all_goals exact mem_iUnion.2 ⟨i, t, rfl⟩

end FloerTheory.AbsoluteGrading

end
