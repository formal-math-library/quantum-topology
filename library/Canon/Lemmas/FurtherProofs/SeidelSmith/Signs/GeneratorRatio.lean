/-
Two systems of orientations of simply connected subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ConstantBoundary
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SimplyConnected
import Canon.Lemmas.Sutured.Orientations.Equivalent

/-!
# Systems of orientations of simply connected subsets

Between closed simply connected subsets a class from a common point to itself has a disc that is
constant on the circle, and there two systems of orientations agree.  So they differ by signs of the
common points.

## Main results

* `SeidelSmith.IsStraightPair.exists_differsAtGenerators`
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis.Orientation
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped Manifold ContDiff

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Two systems of orientations of simply connected subsets differ by signs of the common points. -/
theorem IsStraightPair.exists_differsAtGenerators (h : IsStraightPair (d := d) Tα Tβ)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hJ : IsTamedPath Tα Tβ J)
    {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ} (hν : IsPhasedPair ν Tα Tβ gα gβ)
    [SimplyConnectedSpace Tα] [SimplyConnectedSpace Tβ]
    (o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ) :
    ∃ f, DiffersAtGenerators o o' f := by
  have hI := hJ.complex.1
  refine FloerAnalysis.Orientation.exists_differsAtGenerators
    (fun x y ⟨φ⟩ => ⟨(classEquiv y.2 x.2).symm (classEquiv x.2 y.2 φ).symm⟩)
    (fun x y φ => h.exists_sign_ratio hα hβ hI hJ o o' φ) (fun x y φ ε ε' hε hε' => ?_)
    (fun x y z φ φ' ε ε' hε hε' => h.hasSignRatio_juxtapose hα hβ hI hJ hε hε') fun x φ => ?_
  · obtain ⟨r, -, -, hr, -⟩ := h.exists_isOver_still hα hβ hJ x.2 y.2 φ
    obtain ⟨b, hb⟩ := h.exists_framing hI hJ hr
    exact (hε J r rfl hr).unique (hε' J r rfl hr) rfl hr hb
  · obtain ⟨w, hw, hwx, rfl⟩ := exists_eq_mk_of_simplyConnected x.2 φ
    exact h.hasSignRatio_one hα hβ hJ hν hw hwx

end SeidelSmith
