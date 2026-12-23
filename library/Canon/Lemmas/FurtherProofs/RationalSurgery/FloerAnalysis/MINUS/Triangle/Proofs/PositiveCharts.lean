/-
Triangles of small index do not bubble on a diagram with one basepoint.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.BoundedCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex

/-!
# Bounded charts with one basepoint

Triangles that bubble leave a composite whose maps to the circle dual to the curves turn as along
one of the triangles.  So their domains differ by a constant and their indices by twice that
constant, with no assumption on the periodic domains.  As the constant is at least one, triangles
of index at most one and bounded energy have bounded charts.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasBoundedCharts_of_positiveIndex`: bounded charts.
* `FloerAnalysis.MultiAnalyticData.hasBoundedCharts_of_isRegularFamily`: at regular paths and a
  regular family.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open FloerAnalysis.FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **Bounded charts with one basepoint.**  Where discs have positive index and triangles
non-negative index, triangles of index at most one of bounded energy have bounded charts. -/
theorem hasBoundedCharts_of_positiveIndex [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {i j l : Fin N}
    {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
    (h1ac : D.HasPositiveIndex i l Jac)
    (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {μ₀ : ℤ} (hμ₀ : μ₀ ≤ 1) : D.HasBoundedCharts i j l G e Jab Jbc Jac J μ₀ := by
  obtain ⟨h, hh⟩ := MultiDiagram.exists_turn_maps hij hjl hil m₀
  intro x y v ψ u b A hu hμ hb hA
  by_contra hnot
  obtain ⟨k, c, ⟨ν, hν, hν0⟩, ⟨n, a, hn, ha, hlt⟩, uc, huc, rfl, hturn⟩ :=
    Δ.exists_deficit_class hij hjl hil hab hbc hac hfam he h1ab h1bc h1ac h0 h G hu hb hA hnot
  obtain ⟨μ, hle, hμk⟩ := hμ k
  obtain ⟨huk, hψk, -, -⟩ := hu k
  rw [← hψk] at hμk ha
  have := hh x y v uc (u k) huc huk ν μ (n m₀) (a m₀) hν hμk (hn m₀) (ha m₀) hturn
  rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀] at hlt
  omega

/-- **Bounded charts at regular paths and a regular family.**  With one basepoint they need no
admissibility. -/
theorem hasBoundedCharts_of_isRegularFamily [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {μ₀ : ℤ} (hμ₀ : μ₀ ≤ 1) :
    D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K μ₀ := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact Δ.hasBoundedCharts_of_positiveIndex m₀ hij hjl hil hJij.path hJjl.path hJil.path hfam he
    (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp') (hJil.hasPositiveIndex hp hp')
    (fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil hne hμ) G hμ₀

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData
