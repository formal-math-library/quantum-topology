/-
Regularity in low index on the surfaces of a trivialised family.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.CarriedDiscs
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Regular

/-!
# Regularity in low index is carried to nearby surfaces

The diffeomorphism `Φ a` of a trivialised family carries the discs of a path to the discs of the
carried path, in the classes that the map of the surfaces gives, and so with the same indices.
Hence regularity in index at most one is carried as well.  For a path of the data it says that the
moduli spaces of these classes are cut out transversally, constant discs included.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegular.carried`: the carried path.
* `FurtherTheory.FloerNaturality.IsLowRegular.hasRegularLowDiscs`: the moduli spaces.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hreg : IsLowRegular p S J)
include hreg

/-- **Transversally cut out moduli spaces.**  If the discs of index at most one of a path of the
data are regular, their moduli spaces are cut out transversally. -/
theorem IsLowRegular.hasRegularLowDiscs (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) :
    HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' S) J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ1 hμ
  exact isTransverseClass_of_isRegularDisc hp hp' hJ (hreg x hx y hy φ μ hμ hμ1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {r : ℝ}

/-- **Regularity in low index is carried.**  The diffeomorphism of a nearby parameter carries a path
with regular discs of index at most one to such a path of the image diagram. -/
theorem IsLowRegular.carried (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal) (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r)
    (hh : IsOrientationPreservingOn (h a) univ) :
    IsLowRegular (D := D.pushforward (h a) hh) p (D.pushGenerator (h a) hh '' S)
      (pullbackPath (Φ a).symm J) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ' μ hμ hμ1 u' hu' ⟨c, c', hne⟩
  obtain ⟨φ, rfl, u, hu, hΦ, hreg'⟩ :=
    exists_mem_moduliSpace_of_carried (p := p) hF hWV hr ha hh hu'
  exact hreg' (hreg x hx y hy φ μ ((D.isMaslovIndex_pushClass_iff (h a) hh x y φ μ).1 hμ) hμ1 u hu
    ⟨c, c', fun e => hne (by rw [← hΦ c, e, hΦ])⟩)

end FurtherTheory.FloerNaturality
