/-
The tautological maps of the late terms of a perturbation of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedReference

/-!
# The maps of the late terms of a perturbation of a twisted curve

Tautological maps depend continuously on the deformation and the map to the surface, so those of
the terms of a perturbation of a twisted curve converge, and terms that are curves have the domain
of the limit.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedReference.exists_tautological`: late terms have tautological
  maps.
* `BorderedFloer.Isotopy.IsEmbeddedReference.tendsto_tautological`: they converge.
* `BorderedFloer.Isotopy.IsEmbeddedReference.eventually_isDomain`: late curves have the domain of
  the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

namespace IsEmbeddedReference

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
  (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp E' P b U)
include hR hU

/-- Late terms have tautological maps. -/
theorem exists_tautological : ∀ᶠ n in atTop,
    ∃ w, IsTautological H.toAnalyticBorderedDiagram Pm Pp (U n) (D.deform (b n)) w := by
  have := hR.source.1
  filter_upwards [hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap)]
    with n hn
  have hc := hU.continuous n
  have hPm : Pm.ncard = H.genus := by
    rw [← hR.asymptotic.1.1.ncard_image, hR.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨C, hC, hvC⟩ := hn
  obtain ⟨G, -, -, h2⟩ := @exists_tuple_of_isStripMap k Z H X _ C
    (@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC) _ _ _ _ hvC hPm
  exact (h2 _ hc).imp fun _ h => h.1

/-- **The tautological maps converge.** -/
theorem tendsto_tautological
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.toAnalyticBorderedDiagram Pm Pp u v w)
    (hwn : ∀ᶠ n in atTop,
      IsTautological H.toAnalyticBorderedDiagram Pm Pp (U n) (D.deform (b n)) (wn n)) :
    Tendsto wn atTop (𝓝 w) := by
  have := hR.source.1
  have hPm : Pm.ncard = H.genus := by
    rw [← hR.asymptotic.1.1.ncard_image, hR.asymptotic.1.2, CurveProjection.ncard_generator]
  have hadapt := D.eventually_exists_adapted hR.isStripMap
  exact D.tendsto_tautological_deform (u₁ := u) hR.isStripMap hPm hadapt.self_of_nhds
    hU.tendsto_param (hU.tendsto_param.eventually hadapt) hR.continuous (.of_forall hU.continuous)
    hU.tendsto (by simpa using hw) hwn

/-- **Late curves have the domain of the limit.** -/
theorem eventually_isDomain {J : H.StructureFamily} (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {n₀ : H.Surface → ℤ} (hn₀ : H.IsDomain Pm Pp u v n₀)
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hcur : ∀ᶠ n in atTop, ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      @TwistedDiagram.IsCurve k Z H X _ C (P n) x y ρs' Pm Pp (E' n) (U n)
        (@DeformationData.deform X _ cs v ι κ _ D (b n))) :
    ∀ᶠ n in atTop, H.IsDomain Pm Pp (U n) (D.deform (b n)) n₀ := by
  have := hR.source.1
  obtain ⟨w, hw, -⟩ := h.exists_isTautological
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) := ⟨w⟩
  obtain ⟨wn, hwn⟩ := (hR.exists_tautological hU).choice
  filter_upwards [hcur, hwn, (hR.tendsto_tautological hU hw hwn).eventually
    (h.eventually_isDomain hw hn₀)] with n ⟨C, hC⟩ hwnn hdom
  exact @hdom X _ C H.twist H.connected_support H.free_below (P n) x y ρs' Pm Pp (E' n) (U n) _
    (@isSimpleCurve_of_isCurve k Z H X _ C _ _ _ _ _ _ _ _ _ hC) hwnn

end IsEmbeddedReference

end BorderedFloer.Isotopy
