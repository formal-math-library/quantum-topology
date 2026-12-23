/-
The diagram of genus zero of the three-sphere as a vertex of the system of its based manifold.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GenusZeroDiagram
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# A vertex of genus zero

The three-sphere, based at the basepoint of its diagram of genus zero, has for the minus flavour
a vertex on that diagram.  It has a generator, and
every integer function on its generators is a relative grading.  A diagram of genus zero has no
class of index one, so its differential vanishes in every flavour.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.HeegaardFloer.SphereDiagram

open _root_.HeegaardFloer

/-- Without circles no class has index one, so the differential of every flavour vanishes. -/
theorem levelDifferential_levelCount_eq_zero {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hD : D.genus = 0)
    (J : D.StructurePath) (G : Set D.Generator) (L : Set ℤ) :
    levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1) L = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  have hc : (fun (x y : G) => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1) = fun _ _ _ => 0 := by
    funext x y k
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key D.Surface _ (by omega) _ _ _ _ φ h.1
  rw [hc]
  exact Finsupp.lhom_ext fun p r => by simp [levelDifferential]

end FurtherProofs.RationalSurgery.HeegaardFloer.SphereDiagram
