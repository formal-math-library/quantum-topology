/-
Diagrams without components round the punctures.
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Skein.RogerYang.Independence.TraceExponent
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Published2.PeripheralFreeDiagram

/-!
# Diagrams without components round the punctures

A threaded diagram on a punctured surface is `Skein.ThreadedDiagram.IsPeripheralFree` when the class
of none of its components is the class of a loop round a puncture.  These are the diagrams none of
whose components is a loop round a puncture, the official `Published2.IsPeripheralFree`: classes of
curves which bound no disc are equal only for isotopic curves, and isotopies fix the punctures.

## Main results

* `Published2.Links.RogerYang.isPeripheralFree_iff`
-/

open Set Surface
open scoped Manifold ContDiff

namespace Published2.Links.RogerYang

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar] {ι : F → Sbar} {g s : ℕ}

/-- On a punctured surface, the diagrams none of whose components has the class of a loop round a
puncture are the official diagrams without peripheral components. -/
theorem isPeripheralFree_iff {R : Type*} [CommRing R] [Nontrivial R]
    (o : Manifold.Orientation (𝓡∂ 2) F) (A : Rˣ) (hS : IsPuncturedSurface ι g s)
    {P : ↥(range ι)ᶜ → Skein.SkeinModule (Skein.thickenedOrientation o) R A}
    (hP : ∀ v : ↥(range ι)ᶜ, ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
      IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' C) ∧ P v = Skein.curveClass o R A C)
    (d : Skein.ThreadedDiagram F) :
    d.IsPeripheralFree o A P ↔ Published2.IsPeripheralFree d := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  constructor
  · intro h i hi
    obtain ⟨v, hv, hv'⟩ := hi.exists_isPeripheralLoopAround hS.2.1 hS.2.2.1
    obtain ⟨C, hC, hCv, hPC⟩ := hP ⟨v, hv⟩
    exact h i ⟨v, hv⟩ (hPC.trans
      (Skein.KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o R A hS hC
        (d.isSmoothSimpleClosedCurve_range i) hCv hv'))
  · intro h i v hv
    obtain ⟨C, hC, hCv, hPC⟩ := hP v
    have hd := d.isSmoothSimpleClosedCurve_range i
    have hd' := d.not_boundsSmoothDisk_range i
    have he : Skein.curveClass o R A C = Skein.curveClass o R A (range (d.curves i)) :=
      hPC.symm.trans hv
    by_cases hC' : BoundsSmoothDisk C
    · rw [Skein.curveClass_of_boundsSmoothDisk o R A hC'] at he
      have h' := Skein.ThreadedDiagram.aeval_curveClass_injective o R A hd hd'
        (a₁ := Polynomial.X) (a₂ := Polynomial.C
          (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))) (by
          rw [Polynomial.aeval_X, Polynomial.aeval_C, ← he, Algebra.algebraMap_eq_smul_one,
            neg_smul])
      exact Polynomial.X_ne_C _ h'
    · obtain ⟨Φ, h₁, h₀, hΦ⟩ :=
        (Skein.ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o R A hC hC' hd hd').1 he
      have hv' := hCv.image_isotopy hS.2.1 hS.2.2.1 Φ.toHomeomorph h₁ h₀
      exact h i ((hΦ ▸ hv').isPeripheralLoop hS.2.1.isEmbedding)

end Published2.Links.RogerYang
