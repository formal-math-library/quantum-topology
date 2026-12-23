/-
Exact motions of a subset, and smooth families of tamed structures.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# Motions and tamed structures

A manifold in a Hermitian space carries the restrictions of the Kähler form and of the Liouville
form.  Floer cohomology does not change when one of two exact submanifolds moves through exact
submanifolds, transverse to the other one or not, and the almost complex structures change within
those that the Kähler form tames and that are multiplication by `i` off a compact set.

## Main definitions

* `SeidelSmith.IsExactMotion ι F F' L`: diffeomorphisms that move `L` through exact subsets.
* `SeidelSmith.IsTamedStructure ι K J`: a path of tamed structures, standard off `K`.
* `SeidelSmith.IsTamedFamily ι K J`: a smooth family of such paths.
-/

open Set HeegaardFloer EmbeddedKahler Function
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The diffeomorphisms `F r`, with the inverses `F' r`, carry the subset `L` to subsets to which
the Liouville form restricts as a differential, smoothly in `r`. -/
structure IsExactMotion (ι : M → E) (F F' : ℝ → M → M) (L : Set M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F)
  contMDiff_inv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F')
  leftInverse : ∀ r, LeftInverse (F' r) (F r)
  rightInverse : ∀ r, RightInverse (F' r) (F r)
  exact : ∃ k : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ (uncurry k) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ m ∈ L, ∀ v ∈ tangentVectors L m,
      liouvilleForm (ι (F r m)) (differentialAt (d := d) (fun m => ι (F r m)) m v) =
        derivAt (k r) m v

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The path `J` of structures is tamed by the Kähler form and is the complex structure off `K`. -/
structure IsTamedStructure (ι : M → E) (K : Set M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    Prop where
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v : Fin d → ℂ), v ≠ 0 → 0 < inducedForm ι p v (J s p v)
  eq_complexStructure : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, J s p = complexStructure M p

/-- The paths `J r` of tamed structures depend smoothly on `r`. -/
structure IsTamedFamily (ι : M → E) (K : Set M) (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    Prop where
  contDiffOn : ∀ x₀ : M, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (J q.1) x₀ q.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
  isTamedStructure : ∀ r, IsTamedStructure ι K (J r)

end SeidelSmith
