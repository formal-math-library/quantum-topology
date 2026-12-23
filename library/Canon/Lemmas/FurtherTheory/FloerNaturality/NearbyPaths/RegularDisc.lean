/-
Discs of nearby paths that converge to a regular disc are regular.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceDisc
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen

/-!
# Regularity persists at discs of nearby paths

Paths `J i` of almost complex structures tend to a path `J₀` of the data of a diagram; they need
not be paths of the data.  Discs of the `J i` that tend to a disc of `J₀`, smooth up to the
boundary and with exponential ends, have sections in a chart family along it, which converge in
the Sobolev norm.  So the linearisations converge, and where the limit is onto they are, eventually.

## Main result

* `FurtherTheory.FloerNaturality.eventually_isRegularDisc_of_tendsto`: regularity persists.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
  {l : Filter ι} {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : A.PathsOf} {x y : D.Generator}

/-- **Regularity persists.**  Discs of paths tending to a path of the data are eventually regular
if they tend to a regular disc of that path. -/
theorem eventually_isRegularDisc_of_tendsto (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i))
    (ht : Tendsto J l (𝓝 J₀.1))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : TR.IsDisc A J₀ x y u)
    (hreg : TR.IsRegularDisc p J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    {v : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Tendsto v l (𝓝 u))
    (hvd : ∀ᶠ i in l, IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 (v i) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (J i) (v i) ∧
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (v i) ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) (v i) x.1 y.1) :
    ∀ᶠ i in l, TR.IsRegularDisc p (J i) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 (v i) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀, -, hsurj⟩ := hreg
  obtain ⟨hfred, -⟩ := hindex J₀ x y u hu Φ Ψ V W ρ R h ξ₀ hξ₀
  have := hfred.finite_ker
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨η, hη, hηs⟩ := Persistence.exists_tendsto_sections hp hp' h hJ J₀.2.1 ht hu.1 hξ₀ hu.2
    hfred.isClosed_range hv hvd
  have hopen := eventually_surjective_of_closedComplemented
    (T := TR.linearisation Φ J₀.1 ξ₀) hsurj (Submodule.ClosedComplemented.of_finiteDimensional _)
  obtain ⟨ε, hε, hball⟩ := (Metric.eventually_nhds_iff
    (α := TR.StripSections D.d p →L[ℝ] Lp (Fin D.d → ℂ) p (volume.restrict strip))).1 hopen
  obtain ⟨δ, hδ, hclose⟩ := Persistence.exists_deriv_close hp hp' h hJ J₀.2.1 ht hξ₀.1 (half_pos hε)
  filter_upwards [hηs, hclose, hη.eventually (Metric.closedBall_mem_nhds ξ₀ hδ)] with i hi hc hb
  obtain ⟨T, hT, hTε⟩ := hc (η i - ξ₀) (by rwa [← dist_eq_norm])
  rw [add_sub_cancel] at hT
  refine ⟨Φ, Ψ, V, W, ρ, R, h, η i, hi.1, hi.2, ?_⟩
  have hlin : TR.linearisation Φ (J i) (η i) = T :=
    (TR.linearisation_eq_fderiv Φ (J i) (η i) hT.differentiableAt).trans hT.fderiv
  have hsurj' := hball ((dist_eq_norm (E := TR.StripSections D.d p →L[ℝ]
    Lp (Fin D.d → ℂ) p (volume.restrict strip)) T _).trans_lt (hTε.trans_lt (half_lt_self hε)))
  rw [← hlin] at hsurj'
  exact hsurj'

end FurtherTheory.FloerNaturality
