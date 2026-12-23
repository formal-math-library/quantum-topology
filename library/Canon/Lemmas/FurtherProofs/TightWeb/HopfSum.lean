/-
Disjoint unions of a closed three-manifold and copies of the three-sphere with a Hopf link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.TorusLine
import Canon.Lemmas.FurtherProofs.TightWeb.TorusCut

/-!
# Sums with Hopf links

A closed three-manifold `Z` contains disjoint tori.  For each of them take a copy of the
three-sphere, an orbifold with the angle `π` along a Hopf link.  When both are cut along a torus and
glued crosswise, then each side of the torus in `Z` is filled by a solid torus with the angle `π`
along its core.

## Main definitions

* `FurtherProofs.TightWeb.IsHopfSphere F U`: the orbifold of the Hopf link and its bundle.
* `FurtherProofs.TightWeb.IsHopfSum F₀ o P U F a b u`: the disjoint union.
-/

open Set
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold

/-- The three-sphere as a part of the plane `ℂ × ℂ`. -/
def sphereMap (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ :=
  (⟨x.1 0, x.1 1⟩, ⟨x.1 2, x.1 3⟩)

variable [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}

/-- The three-sphere is the orbifold of the Hopf link, and `F` is its bundle.  Off the link this is
the bundle of the lines over the torus. -/
structure IsHopfSphere (F : QuaternionBundle T₀)
    (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isHopfOver : F.IsHopfOver (Manifold.sphereOrientation 3) sphereMap U
  eq_torusTurn : ∀ p, U (hopfCollar p) = torusTurn p.1

/-- The closed orbifold `Y` with the bundle `F` consists of the closed manifold `Z`, with the bundle
of the line `P`, and of copies of the three-sphere with the bundle `F₀` of the Hopf link, one for
each of the tori `U i` in `Z`.  The maps `u` are the collars of these tori and of those round the
links. -/
structure IsHopfSum {Z Y ι : Type} (F₀ : QuaternionBundle T₀) [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    (o : Manifold.Orientation (𝓡 3) Z) (P : Z → Matrix (Fin 2) (Fin 2) ℂ)
    (U : ι → (Circle × Circle) × ℝ → Z) [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} (F : QuaternionBundle T) (a : Z → Y)
    (b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y)
    (u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y) : Prop where
  isWindow : ∃ (TZ : InstantonKnot.MetricFrame (𝓡 3) Z 3) (FZ : InstantonKnot.QuaternionBundle TZ),
    TZ.IsOriented o ∧ FZ.ConsistsOf P ∧ F.IsWindow FZ.toMetricBundle a
  source_eq (i : ι) : (b i).source = univ
  agreesAlong (i : ι) : F₀.AgreesAlong F.toMetricBundle (b i)
  disjoint : Pairwise fun i j => Disjoint (b i).target (b j).target
  compl_range : (range a)ᶜ = ⋃ i, (b i).target
  apply_true (x : ℝ) (i : ι) (z : Circle × Circle) : u true (x, ⟨i, z⟩) = a (U i (z, x))
  apply_false (x : ℝ) (i : ι) (z : Circle × Circle) : u false (x, ⟨i, z⟩) = b i (hopfCollar (z, x))

end FurtherProofs.TightWeb

end
