/-
Cubes of resolutions have perturbations over their families of metrics.
-/
import Canon.InstantonFloer.CubeSpectralSequence.Proofs.UnreducedHomology

/-!
# Perturbations over the families of metrics of a cube

The cube of resolutions of every link diagram has perturbations over its families of metrics with
regular moduli spaces, whatever the metrics and the perturbations of its links and cobordisms.

## Main result

* `SingularInstanton.exists_isFamilyPerturbation`
-/

open Diagram Knot

noncomputable section

namespace SingularInstanton

/-- **Every cube of resolutions has perturbations over its families of metrics**, which extend those
of its links and of the cobordisms along its edges and have regular moduli spaces up to dimension
one. -/
theorem exists_isFamilyPerturbation {P : PD} {o : P.Orientation} (X : ResolutionCubeData P o) :
    ∃ f χ, IsPieceFunctions (fun i => crossingBalls X.chart {i}) χ ∧
      IsFamilyPerturbation X.aux (fun v u h => X.cobordism v u h.le)
        (fun i => crossingBalls X.chart {i}) χ 1 f := by
  obtain ⟨D, comp, par, -, hD, hL, -⟩ := X.isDirectedCube.1
  obtain ⟨⟨B⟩, hB, -⟩ := exists_spectralSequence_khovanov_unreducedHomology_proved
    (X.link fun _ => 2).toSphere
  obtain ⟨⟨A₀, ⟨a⟩⟩, ⟨J⟩⟩ := hB B
  obtain ⟨_, _, _, _, _, ⟨-, _, f, χ, -, hχ, hf, -⟩, -⟩ :=
    (FurtherProofs.SingularCube.exists_pages X).2
      ⟨_, Link.IsotopicB.refl _, D, ⟨comp, par, hD⟩, _, Link.IsotopicB.refl _, hL⟩ B a J
  exact ⟨f, χ, hχ, hf⟩

end SingularInstanton
