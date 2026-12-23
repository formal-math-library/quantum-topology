/-
Paths and families over the triangle of the data, read at the base parameter.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Continuation

/-!
# Paths and families at the base parameter

When the map of the surfaces for the base parameter is a biholomorphism, the paths and the families
over the triangle for the data are those that are nearly symmetric through the identification.

## Main results

* `isNearlySymmetricThrough_base_iff`: paths.
* `isTriangleFamilyThrough_base`: families.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis FloerAnalysis.Transport HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} (hσ : ∀ x, h a₀ x = σ x)

include hF hσ

/-- **Paths at the base parameter.** -/
theorem isNearlySymmetricThrough_base_iff
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} :
    IsNearlySymmetricThrough (Φ a₀) Δ.nearDiagonal Δ.metric J ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J := by
  refine ⟨isNearlySymmetricPathFor_of_base hF hσ, fun hJ => ⟨hJ.1, fun s hs x hx => ?_, hJ.2.2⟩⟩
  have hΦ : Φ a₀ = realDiffeomorph (symMap (d := D.d) σ) := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    rw [hF.apply_base, realDiffeomorph_apply, symMap_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => hσ (p k))
  refine ContinuousLinearMap.ext fun v => (hJ.2.1 s hs x hx v).trans ?_
  rw [hΦ]
  exact ContinuousLinearMap.ext_iff.1 (congrFun (congrFun (eq_pullbackPath
    (J' := complexStructurePath _) (intertwines_smul_I (symMap (d := D.d) σ))) s) x) v

/-- **Families at the base parameter.** -/
theorem isTriangleFamilyThrough_base {i j l : Fin N}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTriangleFamilyThrough (Φ a₀) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K where
  contMDiffOn := hK.1
  isNearlySymmetricThrough z hz :=
    (isNearlySymmetricThrough_base_iff hF hσ).2 (hK.2.1 z hz).1.2
  incoming := hK.2.2.1
  corner := hK.2.2.2.1
  outgoing := hK.2.2.2.2

end FurtherTheory.FloerNaturality
