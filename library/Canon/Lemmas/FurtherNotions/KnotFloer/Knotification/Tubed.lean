/-
Pointed diagrams with a tube between two marked points.
-/
import Canon.FloerAnalysis.Moves

/-!
# Diagrams with a tube

A diagram with basepoints and further points is changed at one basepoint and one further point: both
are removed from the surface, and a tube joins the two holes.  The circles stay.  This happens to
the diagram of a link when two components of the link are joined through a one-handle.

## Main definitions

* `FurtherNotions.KnotFloer.IsTubed D z E y`: the diagram `E` with the points `y` is `D` with the points
  `z`, changed in this way.
* `FurtherNotions.KnotFloer.IsTubedChain P Q`: the same, any number of times.
-/

open Set Metric
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- The discs `b true` and `b false` on the surface `S` are the ends of the tube `ν` on the surface
`S'`, by the map `f` off their centres: `f` carries the circle of radius `t` about the centre of
`b true` to the circle `ν (·, t)`, and that about the centre of `b false` to `ν (·, -t)`. -/
structure IsTube {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] (f : OpenPartialHomeomorph S S') (b : Bool → ℂ → S)
    (ν : ℝ × Circle → S') : Prop where
  source_eq : f.source = (range fun c => b c 0)ᶜ
  target_eq : f.target = (range fun u => ν (0, u))ᶜ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  isOrientationPreservingOn : IsOrientationPreservingOn f f.source
  contMDiffOn_disc : ∀ c, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b c) (ball 0 1)
  bijective_mfderiv_disc : ∀ c, ∀ v ∈ ball (0 : ℂ) 1,
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (b c) v)
  injOn_disc : ∀ c, InjOn (b c) (ball 0 1)
  disjoint_disc : Disjoint (b true '' ball 0 1) (b false '' ball 0 1)
  contMDiffOn_tube : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ ν (Ioo (-1) 1 ×ˢ univ)
  injOn_tube : InjOn ν (Ioo (-1) 1 ×ˢ univ)
  apply_disc : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : Circle,
    f (b true (t * u)) = ν (t, u) ∧ f (b false (t * u)) = ν (-t, u)

/-- The points of the discs other than the centres stay. -/
theorem IsTube.disc_mem_source {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {b : Bool → ℂ → S}
    {ν : ℝ × Circle → S'} (h : IsTube f b ν) (c : Bool) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : b c z ∈ f.source := by
  rw [h.source_eq]
  rintro ⟨c', hc⟩
  have h1 := mem_ball_self (x := (0 : ℂ)) one_pos
  cases c <;> cases c'
  · exact hz0 (h.injOn_disc _ h1 hz hc).symm
  · exact disjoint_left.1 h.disjoint_disc ⟨0, h1, rfl⟩ ⟨z, hz, hc.symm⟩
  · exact disjoint_left.1 h.disjoint_disc ⟨z, hz, rfl⟩ ⟨0, h1, hc⟩
  · exact hz0 (h.injOn_disc _ h1 hz hc).symm

/-- The diagram `E` with the further points `y` is the diagram `D` with the further points `z`,
*with a tube* from a basepoint to a further point. -/
def IsTubed (D : PointedDiagram) (z : Set D.Surface) (E : PointedDiagram) (y : Set E.Surface) :
    Prop :=
  ∃ (f : OpenPartialHomeomorph D.Surface E.Surface) (b : Bool → ℂ → D.Surface)
    (ν : ℝ × Circle → E.Surface), IsTube f b ν ∧
    b true 0 ∈ range D.w ∧ b false 0 ∈ z ∧
    (∀ c, Disjoint (b c '' ball 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ ((range D.w ∪ z) \ {b c 0}))) ∧
    (range fun i => range (E.lower i)) = (range fun i => range (f ∘ D.lower i)) ∧
    (range fun i => range (E.upper i)) = (range fun i => range (f ∘ D.upper i)) ∧
    range E.w = f '' (range D.w \ {b true 0}) ∧ y = f '' (z \ {b false 0})

/-- The diagram `Q` with its further points is the diagram `P` with its further points, with any
number of tubes, one after another. -/
def IsTubedChain (P Q : (D : PointedDiagram) × Set D.Surface) : Prop :=
  Relation.ReflTransGen (fun P Q : (D : PointedDiagram) × Set D.Surface =>
    IsTubed P.1 P.2 Q.1 Q.2) P Q

end FurtherNotions.KnotFloer
