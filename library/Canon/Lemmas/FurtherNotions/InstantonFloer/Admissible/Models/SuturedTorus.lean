/-
The sutured instanton homology of the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.EigenParts
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.InstantonFloer.Admissible.TorusGrading
import Canon.Lemmas.FurtherNotions.InstantonFloer.Admissible.Models.KnotTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue

/-!
# Sutured instanton homology of the flat three-torus

The flat three-torus closes up the exterior of the great circle.  On its instanton homology the
operators `μ(R)` of surfaces vanish, and `μ(point)` has the eigenvalues `2` and `-2`, each once.  So
the sutured instanton homology is a line.  Without perturbation all generators are odd.

## Main results

* `FurtherNotions.KnotTorus.values_of_meetsOddly`: the operators, for every odd curve and all data.
* `FurtherNotions.KnotTorus.suturedHomology_eq`: the sutured homology is the eigenspace of `μ(point)`
  for the eigenvalue `2`.
* `FurtherNotions.KnotTorus.nonempty_orientationData`: the generators can be oriented.
* `FurtherNotions.KnotTorus.parityPart_zero`, `FurtherNotions.KnotTorus.parityPart_one`: the canonical
  grading without perturbation.
-/

open scoped Manifold ContDiff
open Module Set InstantonFloer.Admissible Manifold.FlatTorus
open Manifold (FlatTorus)
open GaugeAnalysis.TwistedTorus (dualCircle)

noncomputable section

namespace FurtherNotions.KnotTorus

/-- The surface of the closure has genus one. -/
theorem genus_fibreSurface : flatClosure.closure.fibreSurface.genus = 1 := by
  rw [FibreSurface.genus, Sutured.SuturedManifold.Closure.carrier_fibreSurface]
  exact genus_flatClosure

section Values

variable {w : Set flatClosure.Y} (hw : MeetsOddly flatClosure.closure.fibreSurface w)
  {a : FloerData flatClosure.orientation w} (d : OrientationData a)

include hw

/-- **The values of the three-torus** for every odd curve and all data: the homology has dimension
two, the operators of surfaces vanish, and the eigenvalue `2` of `μ(point)` is simple. -/
theorem values_of_meetsOddly : finrank ℂ d.homology = 2 ∧ (∀ R, d.mu R = 0) ∧
    finrank ℂ (End.maxGenEigenspace d.muPoint 2) = 1 := by
  have h : IsTransverseCurve (𝓡 3) (torusPhase (Pi.single 2 1)) w := dual_flatClosure ▸ hw.1
  have e : flatClosure.closure.fibreSurface.carrier = {y | torusPhase (Pi.single 2 1) y = 1} :=
    flatClosure.closure.fibreSurface.2.1.trans (dual_flatClosure ▸ rfl)
  obtain ⟨h2, h0, -, h1⟩ := FurtherProofs.InstantonKnot.values_flatTorus h (e ▸ hw.2) d
  exact ⟨h2, fun R => h0 R.map ⟨R.2.2.1, R.2.2.2.1⟩, h1⟩

/-- **The sutured instanton homology** of the closure is the eigenspace of `μ(point)` for `2`. -/
theorem suturedHomology_eq : d.suturedHomology flatClosure.closure.fibreSurface =
    End.maxGenEigenspace d.muPoint 2 := by
  rw [d.suturedHomology_eq hw, topEigenspace, (values_of_meetsOddly hw d).2.1, genus_fibreSurface]
  simp [maxGenEigenspace_zero]

/-- It is a line. -/
theorem finrank_suturedHomology :
    finrank ℂ (d.suturedHomology flatClosure.closure.fibreSurface) = 1 := by
  rw [suturedHomology_eq hw, (values_of_meetsOddly hw d).2.2]

end Values

/-- **The generators can be oriented**, for all data on the flat three-torus. -/
theorem nonempty_orientationData {w : Set (FlatTorus 3)}
    (a : FloerData (FlatTorus.orientation 3) w) : Nonempty (OrientationData a) :=
  have ⟨e⟩ := FurtherProofs.InstantonKnot.isProductOf_threeTorus.nonempty_orientedFrame
  FurtherProofs.InstantonKnot.nonempty_orientationData e a

variable (d : OrientationData (TorusModel.data TorusModel.isGood))

/-- Without perturbation the even part is zero. -/
theorem parityPart_zero : d.parityPart 0 = ⊥ := by
  have e : {x | ∃ ε, GaugeAnalysis.IsCanonicalParity d ε ∧ ε x = 0} = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨ε, hε, hx⟩ =>
      one_ne_zero ((congrFun ((TorusModel.isCanonicalParity_iff d).1 hε) x).symm.trans hx)
  rw [OrientationData.parityPart, e, Finsupp.supported_empty, classesIn, Submodule.comap_bot,
    Submodule.ker_subtype, Submodule.map_bot]

/-- Without perturbation everything is odd. -/
theorem parityPart_one : d.parityPart 1 = ⊤ := by
  have e : {x | ∃ ε, GaugeAnalysis.IsCanonicalParity d ε ∧ ε x = 1} = univ :=
    eq_univ_of_forall fun x => ⟨_, (TorusModel.isCanonicalParity_iff d).2 rfl, rfl⟩
  rw [OrientationData.parityPart, e, Finsupp.supported_univ, classesIn, Submodule.comap_top,
    Submodule.map_top, Submodule.range_mkQ]

end FurtherNotions.KnotTorus
