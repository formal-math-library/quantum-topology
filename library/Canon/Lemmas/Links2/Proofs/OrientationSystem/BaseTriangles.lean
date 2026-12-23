/-
Base systems for triangles are systems for the triangles of three single paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BaseSystems
import Canon.Published2.OrientationSystem.Triangle

/-!
# Base systems for triangles

The lemmas on signed triangle maps ask for systems of orientations for all tamed paths of three
pairs that have a system for the triangles at three given paths.  A system for many paths can be
read on one path, and then this is the official condition.

## Main results

* `Published2.Links.OrientationSystem.hasTriangleSystem_singleton_iff`: the case of three paths.
* `Published2.Links.OrientationSystem.hasBaseTriangleSystems_iff`: the condition of the lemmas.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence
open FarFloer.Signs Published2.OrientationSystem
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.OrientationSystem

section Restrict

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- At three single paths, a system for triangles is one that is compatible with the systems for
all paths. -/
theorem hasTriangleSystem_singleton_iff (hab : Jab ∈ 𝒥ab) (hbc : Jbc ∈ 𝒥bc) (hac : Jac ∈ 𝒥ac)
    (oab : CoherentOrientation 𝒥ab Tα Tβ) (obc : CoherentOrientation 𝒥bc Tβ Tγ)
    (oac : CoherentOrientation 𝒥ac Tα Tγ) (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X))
    (G : Set ↥(Tα ∩ Tβ)) :
    HasTriangleSystem (restrictPaths oab (singleton_subset_iff.2 hab))
      (restrictPaths obc (singleton_subset_iff.2 hbc))
      (restrictPaths oac (singleton_subset_iff.2 hac)) 𝒦 G ↔
      Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  constructor
  · intro h
    obtain ⟨o⟩ := h Jab rfl Jbc rfl Jac rfl
    obtain ⟨_, h⟩ := o.exists_isTriangleDegree
    exact ⟨.ofDegree o.toTriangleDeterminantOrientation
      { of_framing := h.of_framing
        incoming := fun _ _ _ _ φ ψ K r' r b' b R _ => h.incoming φ ψ K r' r b' b R rfl
        outgoing := fun _ _ _ _ ψ φ K r r' b b' R _ => h.outgoing ψ φ K r r' b b' R rfl
        corner := fun x _ _ _ ψ φ K r r' b b' R _ => h.corner x ψ φ K r r' b b' R rfl }
      fun _ hx _ _ _ ψ φ K r r' b b' R _ => o.hasCornerLaw_zero hx ψ φ K r r' b b' R rfl⟩
  · rintro ⟨o⟩ _ rfl _ rfl _ rfl
    obtain ⟨_, h⟩ := o.exists_isTriangleDegree
    exact ⟨.ofDegree o.toTriangleDeterminantOrientation
      { of_framing := h.of_framing
        incoming := fun _ _ _ _ φ ψ K r' r b' b R _ => h.incoming φ ψ K r' r b' b R hab
        outgoing := fun _ _ _ _ ψ φ K r r' b b' R _ => h.outgoing ψ φ K r r' b b' R hac
        corner := fun x _ _ _ ψ φ K r r' b b' R _ => h.corner x ψ φ K r r' b b' R hbc }
      fun _ hx _ _ _ ψ φ K r r' b b' R _ => o.hasCornerLaw_zero hx ψ φ K r r' b b' R hbc⟩

end Restrict

/-- The paths of the data of a multi-diagram are tamed. -/
theorem isTamedPath_of_isPath {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j : Fin n}
    (hij : i ≠ j) {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (h : (Δ.pairData i j hij).IsPath J) :
    IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J := by
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, -, hdiag, -, hV, hg⟩ := (hF i j).1
  have hang : ∀ m k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => N.curve m k (Circle.exp θ) :=
    fun m k => (N.curve_isSmoothEmbedding m k).contMDiff.comp contMDiff_circleExp
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (hang i) (hang j) hV h

/-- **Base systems for triangles.**  The condition of the lemmas says that, for any three paths of
the data of a multi-diagram, systems for all tamed paths have a system for the triangles there. -/
theorem hasBaseTriangleSystems_iff :
    HasBaseTriangleSystems ↔ ∀ (n : ℕ) (N : MultiDiagram n) (Δ : MultiAnalyticData N)
      (i j l : Fin n) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
      (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
      (hab : (Δ.pairData i j hij).IsPath Jab) (hbc : (Δ.pairData j l hjl).IsPath Jbc)
      (hac : (Δ.pairData i l hil).IsPath Jac),
      ∃ (Oab : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J}
          (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
        (Obc : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J}
          (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
        (Oac : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J}
          (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)))
        (G : Set (N.Generator i j)),
        (∀ (T : ℝ) (K), 1 ≤ T → IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
          (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K → K ∈ 𝒦) ∧
        HasTriangleSystem
          (restrictPaths Oab (singleton_subset_iff.2 (isTamedPath_of_isPath Δ hij hab)))
          (restrictPaths Obc (singleton_subset_iff.2 (isTamedPath_of_isPath Δ hjl hbc)))
          (restrictPaths Oac (singleton_subset_iff.2 (isTamedPath_of_isPath Δ hil hac))) 𝒦 G := by
  refine forall₄_congr fun n N Δ i => forall₄_congr fun j l hij hjl => forall₄_congr
    fun hil Jab Jbc Jac => forall₃_congr fun hab hbc hac => exists₅_congr
      fun Oab Obc Oac 𝒦 G => and_congr_right' ?_
  exact (hasTriangleSystem_singleton_iff (by exact isTamedPath_of_isPath Δ hij hab)
    (by exact isTamedPath_of_isPath Δ hjl hbc) (by exact isTamedPath_of_isPath Δ hil hac)
    Oab Obc Oac 𝒦 G).symm

end Published2.Links.OrientationSystem

end
