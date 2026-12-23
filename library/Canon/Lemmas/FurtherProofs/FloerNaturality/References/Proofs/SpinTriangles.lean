/-
The triangles of a triangle step at a torsion corner keep the structure.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.Proofs.TriangleClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Structures along the triangles of a step

A triangle of the triple of a triangle step whose corner between the two equivalent families is a
torsion generator joins tuples of the two diagrams with one `Spin^c` structure.  For a change of
the lower circles the sides are exchanged, which conjugates the structures.

## Main results

* `FurtherProofs.FloerNaturality.mem_spinGenerators_upper`: a change of the upper circles.
* `FurtherProofs.FloerNaturality.mem_spinGenerators_lower`: a change of the lower circles.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {fl : Flavour} {s : X.SpinClass}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Generators have one structure when each of the first is one of the second. -/
private theorem mem_spinGenerators_iff_of_forall {x : D.Generator} {v : D'.Generator}
    (h : ∀ t, x ∈ D.spinGenerators t → v ∈ D'.spinGenerators t) (t : X.SpinClass) :
    x ∈ D.spinGenerators t ↔ v ∈ D'.spinGenerators t := by
  refine ⟨h t, fun hv => ?_⟩
  obtain ⟨t', ht', -⟩ := SpinClass.existsUnique_mem_spinGenerators' D x
  exact (SpinClass.existsUnique_mem_spinGenerators' D' v).unique (h t' ht') hv ▸ ht'

/-- The structure with the sides exchanged. -/
theorem isGeneratorSpinClass_swap {g : ℕ} {H₁ H₂ : Set X.carrier}
    {α β : Fin g → Circle → X.carrier} {z : X.carrier} {x : Fin g → X.carrier} {t : X.SpinClass}
    (h : IsGeneratorSpinClass H₁ H₂ α β z x t) :
    IsGeneratorSpinClass H₂ H₁ β α z x (SmoothEulerStructure.conj t) :=
  h.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl

variable (hd : 0 < D.genus + 1 - 1)

/-- **The triangles of a change of the upper circles** at a torsion corner keep the structure. -/
theorem mem_spinGenerators_upper (σ : UpperTriangleStep fl s D J D' J')
    {x : (triple σ.toTripleData hd).Generator 0 1}
    {y : (triple σ.toTripleData hd).Generator 1 2}
    {v : (triple σ.toTripleData hd).Generator 0 2}
    (hy : y ∈ torsionGenerators (triple σ.toTripleData hd) 0 1 2)
    (ψ : (triple σ.toTripleData hd).TriClass x y v) (t : X.SpinClass) :
    x ∈ D.spinGenerators t ↔ v ∈ (upperOutput hd σ).spinGenerators t := by
  refine mem_spinGenerators_iff_of_forall ?_ t
  rintro t ⟨p, hp, hpt⟩
  obtain ⟨t', ⟨q, hq, hqt⟩, -⟩ := SpinClass.existsUnique_mem_spinGenerators' (upperOutput hd σ) v
  obtain ⟨e, he⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
  have hC := D.isDiagram.complexStructure
  exact ⟨q, hq, isGeneratorSpinClass_of_torsion (T := triple σ.toTripleData hd) (i := 0) he
    D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ hC.contMDiff hC.isEmbedding
    hC.injective_mfderiv hC.range_eq rfl 0 (by decide) (by decide) (by decide)
    (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) hy (p := p) (q := q)
    (by rw [hp, hq]; exact ⟨ψ⟩) hpt hqt⟩

/-- **The triangles of a change of the lower circles** at a torsion corner keep the structure. -/
theorem mem_spinGenerators_lower (σ : LowerTriangleStep fl s D J D' J')
    {x : (triple σ.toTripleData hd).Generator 2 0}
    {y : (triple σ.toTripleData hd).Generator 0 1}
    {v : (triple σ.toTripleData hd).Generator 2 1}
    (hx : x ∈ torsionGenerators (triple σ.toTripleData hd) 0 2 0)
    (ψ : (triple σ.toTripleData hd).TriClass x y v) (t : X.SpinClass) :
    y ∈ D.spinGenerators t ↔ v ∈ (lowerOutput hd σ).spinGenerators t := by
  refine mem_spinGenerators_iff_of_forall ?_ t
  rintro t ⟨p, hp, hpt⟩
  obtain ⟨t', ⟨q, hq, hqt⟩, -⟩ := SpinClass.existsUnique_mem_spinGenerators' (lowerOutput hd σ) v
  obtain ⟨e, he⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
  have hC := D.isDiagram.complexStructure
  have hx' := (swapGenerator_mem_torsionGenerators_iff (D := triple σ.toTripleData hd) 0
    (show (2 : Fin 3) ≠ 0 by decide)).2 hx
  obtain ⟨u, -⟩ := Quot.exists_rep ψ
  have h := isGeneratorSpinClass_swap <| isGeneratorSpinClass_of_torsion
    (T := triple σ.toTripleData hd) (i := 1) he
    ((union_comm _ _).trans D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ)
    hC.contMDiff hC.isEmbedding hC.injective_mfderiv (hC.range_eq.trans (inter_comm _ _)) rfl 0
    (by decide) (by decide) (by decide) (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent)
    hx' (p := p) (q := q) (by
      rw [hp, hq]
      exact ⟨rotateClass (rotateClass (Quot.mk _ ⟨_, HS.isWhitneyTriangle_comp_conjDisk u.2⟩))⟩)
    (isGeneratorSpinClass_swap hpt) (isGeneratorSpinClass_swap hqt)
  exact ⟨q, hq, SmoothEulerStructure.conj_conj_of_boundaryless t ▸ h⟩

end FurtherProofs.FloerNaturality
