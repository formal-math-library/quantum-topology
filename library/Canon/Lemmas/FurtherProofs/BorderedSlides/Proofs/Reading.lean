/-
Bordered diagrams read on maps with curves.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Isos

/-!
# Diagrams read on maps

A bordered diagram is read on a map with curves when its generators are the tuples of the map and
its rigid domains, without chords and with one chord, are counted on the darts.

## Main definitions

* `FurtherProofs.BorderedSlides.IsReading`: such a diagram.

## Main results

* `FurtherProofs.BorderedSlides.IsReading.comap`: along isomorphisms of maps.
-/

open BorderedFloer FloerTheory.BorderedPairing Canon.Floer.Heegaard

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : SquareMap} {ι κ : Type}

/-- The diagram `D` is read on a map with curves.  By `g` its generators are the tuples, `a i` is
the curve of the arc `i`, and the dart `z j` lies in the sector `j` at the puncture.  The rigid
domains without chords and with one chord are as many as the domains of the weights four and two
that have the values of the chords at these darts. -/
structure IsReading (D : AnalyticBorderedDiagram Z) (C : Curves M ι κ)
    (g : D.Generator ≃ {X // IsTuple C X}) (a : Fin (2 * k) → ι) (z : Fin (4 * k + 1) → M.Dart) :
    Prop where
  /-- The darts of the sectors are off the free crossings. -/
  notMem_free : ∀ j, z j ∉ C.free
  /-- The occupied arcs are the curves with a point. -/
  mem_occupied_iff : ∀ x i, i ∈ D.occupied x ↔ ∃ d ∈ (g x).1, C.alpha d = a i
  /-- The rigid domains without chords. -/
  ncard_nil : ∀ x y, (rigidDomains D x y []).ncard = (rigid C.free z 0 4 (g x).1 (g y).1).ncard
  /-- The rigid domains with one chord. -/
  ncard_singleton : ∀ x y, ∀ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 →
    (rigidDomains D x y [{c}]).ncard =
      (rigid C.free z (fun j => (sectorProfile [{c}] j : ℤ)) 2 (g x).1 (g y).1).ncard

/-- A diagram read on a map is read on every map that is isomorphic by an isomorphism that keeps the
parity and the curves. -/
theorem IsReading.comap {D : AnalyticBorderedDiagram Z} {φ : M.Iso N} {C : Curves M ι κ}
    {C' : Curves N ι κ} (hφ : KeepsCurves φ C C') {g : D.Generator ≃ {X // IsTuple C' X}}
    {a : Fin (2 * k) → ι} {z : Fin (4 * k + 1) → M.Dart}
    (h : IsReading D C' g a (φ.toEquiv ∘ z)) :
    IsReading D C (g.trans hφ.tupleEquiv.symm) a z := by
  have himage : ∀ x, φ.toEquiv '' ((g.trans hφ.tupleEquiv.symm) x).1 = (g x).1 := fun x =>
    congrArg Subtype.val (hφ.tupleEquiv.apply_symm_apply (g x))
  refine ⟨fun j hj => h.notMem_free j ((hφ.free _).2 hj), fun x i => ?_, fun x y => ?_,
    fun x y c hc => ?_⟩
  · rw [h.mem_occupied_iff, ← himage, Set.exists_mem_image]
    simp only [hφ.alpha]
  · rw [h.ncard_nil, ← himage, ← himage, hφ.ncard_rigid]
  · rw [h.ncard_singleton x y c hc, ← himage, ← himage, hφ.ncard_rigid]

end FurtherProofs.BorderedSlides
