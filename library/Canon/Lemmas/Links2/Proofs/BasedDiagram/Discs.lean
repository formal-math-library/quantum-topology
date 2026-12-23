/-
The tori of a based diagram and its holomorphic discs.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.Links2.Proofs.DiagramTorus.Circles

/-!
# Tori and discs of a based diagram

The proofs use the two tori of a based diagram, `FarFloer.Based.TR.lowerTorus` and
`FarFloer.Based.TR.upperTorus`, and the holomorphic discs between two of its generators,
`FarFloer.Based.TR.IsDisc`. The tori are the official tori `HeegaardFloer.torus` of the two families
of circles, and the discs are the elements of the official moduli spaces.

## Main results

* `Published2.Links.BasedDiagram.torus_eq_lowerTorus_iff`, `torus_eq_upperTorus_iff`: the tori.
* `Published2.Links.BasedDiagram.isDisc_iff`: the discs.
-/

open FarFloer.Based Function HeegaardFloer Set
open scoped Manifold

namespace Published2.Links.BasedDiagram

variable {D : BasedDiagram}

/-- **The torus of the lower circles.** The official torus of a family of disjoint nonempty subsets
of the surface of a based diagram is the torus of the lower circles in the proofs exactly when the
family consists of the lower circles, in some order. -/
theorem torus_eq_lowerTorus_iff {γ : Fin D.d → Set D.Surface} (hγ : Pairwise (Disjoint on γ))
    (hγ' : ∀ k, (γ k).Nonempty) :
    torus γ = TR.lowerTorus D ↔ ∃ σ : Equiv.Perm (Fin D.d), ∀ k, γ k = range (D.lower (σ k)) :=
  DiagramTorus.torus_eq_torus_iff hγ hγ' (fun _ _ h => D.lower_disjoint h) fun _ => range_nonempty _

/-- **The torus of the upper circles.** The official torus of a family of disjoint nonempty subsets
of the surface of a based diagram is the torus of the upper circles in the proofs exactly when the
family consists of the upper circles, in some order. -/
theorem torus_eq_upperTorus_iff {γ : Fin D.d → Set D.Surface} (hγ : Pairwise (Disjoint on γ))
    (hγ' : ∀ k, (γ k).Nonempty) :
    torus γ = TR.upperTorus D ↔ ∃ σ : Equiv.Perm (Fin D.d), ∀ k, γ k = range (D.upper (σ k)) :=
  DiagramTorus.torus_eq_torus_iff hγ hγ' (fun _ _ h => D.upper_disjoint h) fun _ => range_nonempty _

/-- **Discs.** The holomorphic discs of the proofs between two generators are the elements of the
official moduli spaces of the classes of discs between them, for every path of the data. -/
theorem isDisc_iff (A : AnalyticData D) (J : A.PathsOf) (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :
    TR.IsDisc A J x y u ↔ ∃ φ, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ :=
  ⟨fun h => ⟨_, J.2.1, h.1, rfl, h.2⟩, fun ⟨_, _, h, _, h'⟩ => ⟨h, h'⟩⟩

end Published2.Links.BasedDiagram
