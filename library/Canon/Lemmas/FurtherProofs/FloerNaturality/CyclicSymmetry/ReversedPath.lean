/-
Discs of positive index for the reversed path and the two families interchanged.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Chains
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential

/-!
# Discs of positive index for the reversed path

The half turn of the disc carries the holomorphic discs of a path for two tori to those of the
reversed path for the tori interchanged and keeps the index.  So where non-constant discs have
positive index for the path, they have it for the reversed one.

## Main results

* `FurtherProofs.FloerNaturality.hasPositiveIndexOn_reverse`: the reversed path.
-/

open Function Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N}

/-- **The reversed path** has discs of positive index where the path has. -/
theorem hasPositiveIndexOn_reverse (hab : a ≠ b)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {s : Set (D.Generator a b)} (h : HasPositiveIndexOn D P s) :
    HasPositiveIndexOn D (fun t => P (1 - t)) {q : D.Generator b a | ⟨q.1, q.2.2, q.2.1⟩ ∈ s} where
  mem_iff φ := (h.mem_iff (Duality.classEquiv φ)).symm
  one_le {p q} hp φ w hw hne μ hμ := by
    obtain ⟨z, z', hz⟩ := hne
    have hq := (h.mem_iff (p := ⟨q.1, q.2.2, q.2.1⟩) (q := ⟨p.1, p.2.2, p.2.1⟩)
      (Duality.classEquiv φ)).2 hp
    have hmem := Duality.halfTurn_mem_moduliSpace 𝓘(ℝ, Fin D.d → ℂ) hw
    rw [show Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) (fun t => P (1 - t)) = P from
      Duality.reversePath_reversePath 𝓘(ℝ, Fin D.d → ℂ) P] at hmem
    refine h.one_le (p := ⟨q.1, q.2.2, q.2.1⟩) (q := ⟨p.1, p.2.2, p.2.1⟩) hq _ _ hmem
      ⟨Duality.negDisk z, Duality.negDisk z', fun he => hz ?_⟩ μ
      ((Duality.hasClassMaslovIndex_classEquiv_iff
        (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve b)
        (D.isCurveFamily_curve a) (D.transverse b a hab.symm) φ μ).2 hμ)
    have h2 : ∀ z : closedBall (0 : ℂ) 1, Duality.negDisk (Duality.negDisk z) = z := fun z =>
      Subtype.ext (neg_neg (z : ℂ))
    have he' : w (Duality.negDisk (Duality.negDisk z)) = w (Duality.negDisk (Duality.negDisk z')) :=
      he
    rwa [h2, h2] at he'

end FurtherProofs.FloerNaturality
