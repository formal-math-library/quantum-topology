/-
The knot-filtered complex of the unknot on its diagram of genus zero.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.VanishingDifferential

/-!
# The unknot on the Riemann sphere

With the basepoints `0` and `∞` and no curve the Riemann sphere is a diagram of the unknot.  Its
complex has one generator, of bidegree `(0, 0)`, for every path.

## Main results

* `FurtherNotions.KnotFloer.isKnotFilteredComplex_sphere`: the complex.
* `FurtherNotions.KnotFloer.meetsEveryRegion_sphere`: the point `0` lies in the only region.
-/

namespace FurtherNotions.KnotFloer

open HeegaardFloer IsKnotFilteredComplex

open scoped Manifold ContDiff

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- Without curves no class has Maslov index one. -/
theorem not_hasClassMaslovIndex_sphere {a b : Fin 0 → Set (OnePoint ℂ)}
    {x y : ↥(torus a ∩ torus b)} (φ : WhitneyClass (torus a) (torus b) x.1 y.1) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
  fun h => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)

/-- **The complex of the unknot** on the Riemann sphere, for every path. -/
theorem isKnotFilteredComplex_sphere (a b : Fin 0 → Set (OnePoint ℂ))
    (J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    IsKnotFilteredComplex a b ((0 : ℂ) : OnePoint ℂ) OnePoint.infty J Knot.unknot.toSphere 0 0 0
      (maslovPiece 0) (level 0) := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  have hU' : Unique ↥(torus.model (SymmetricProductSpace.mk :
      (Fin 0 → OnePoint ℂ) → SymmetricProductSpace (OnePoint ℂ) 0) a ∩
      torus.model SymmetricProductSpace.mk b) := hU
  have hidx : ∀ (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
    fun _ _ φ => not_hasClassMaslovIndex_sphere φ
  refine ⟨SphereDiagram.exists_diagram a b,
    (VanishingDifferential.minusDifferential_eq_zero _ hidx _).symm,
    ⟨PointModel.isAlmostComplexPath _, fun x y φ h1 => absurd h1 (hidx x y φ)⟩,
    fun x y φ h1 => absurd h1 (hidx x y φ),
    ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ,
      (PointModel.hasClassMultiplicity_iff _ a b _ φ n).1 hn]
    rfl
  · rw [(PointModel.hasClassMultiplicity_iff _ a b _ φ nw).1 hw,
      (PointModel.hasClassMultiplicity_iff _ a b _ φ nz).1 hz]
    rfl
  · rw [show hatDifferential SymmetricProductSpace.mk a b ((0 : ℂ) : OnePoint ℂ) J = 0 from
      VanishingDifferential.linearCombination_diskCount_eq_zero _ hidx
        fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk a b _ φ 0]
    exact VanishingDifferential.exists_cycle_of_unique rfl
  · have he : eulerSum (0 : ↥(torus a ∩ torus b) → ℤ) 0 = 1 := by
      rw [eulerSum, finsum_unique]
      simp
    rw [he]
    exact (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff 1).2 rfl

/-- The point `0` lies in the only region. -/
theorem meetsEveryRegion_sphere (a b : Fin 0 → Set (OnePoint ℂ)) :
    MeetsEveryRegion a b {((0 : ℂ) : OnePoint ℂ)} := fun x _ => by
  refine ⟨_, rfl, ?_⟩
  rw [show (⋃ k : Fin 0, a k ∪ b k)ᶜ = (Set.univ : Set (OnePoint ℂ)) from by simp,
    connectedComponentIn_univ]
  exact PreconnectedSpace.connectedComponent_eq_univ x ▸ Set.mem_univ _

end FurtherNotions.KnotFloer
