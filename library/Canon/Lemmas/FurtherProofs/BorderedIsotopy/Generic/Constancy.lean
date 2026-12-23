/-
Domains of twisted curves near a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerAnalysis.CLS.WindingStable
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Approximation

/-!
# Constancy of domains

The multiplicity of the domain of a twisted curve at a point off the curves of the diagram is a
winding of its tautological map, and windings are stable.  So the domain is locally constant in the
tautological map, for all structures and all twists at once.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_isDomain`: a simple curve has a domain.
* `BorderedFloer.Isotopy.IsSimpleCurve.eventually_isDomain`: domains are locally constant.
* `BorderedFloer.Isotopy.IsApproximation.eventually_isDomain`: late curves have the domain of the
  limit.
* `BorderedFloer.Isotopy.eventually_mem_tautMaps`: so the classes are open among all of them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {n : H.Surface → ℤ}

/-- A simple curve has a domain. -/
theorem IsSimpleCurve.exists_isDomain (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ n : H.Surface → ℤ, H.IsDomain Pm Pp u v n := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have := h.source.1
  have := h.source.2
  obtain ⟨w, hw, -⟩ := h.exists_isTautological
  choose! n hn using fun a (ha : a ∉ H.alphaSet ∪ H.betaSet) =>
    FloerAnalysis.exists_hasWindingAt (u := w) (w := a) fun z hz p hp i hi =>
      Adjunction.notMem_points_sphere h hw ha hz
        (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩)
  exact ⟨n, w, hw, hn⟩

/-- **Domains are locally constant.**  The simple curves for any twist of the diagram whose
tautological maps are near that of a simple curve have its domain. -/
theorem IsSimpleCurve.eventually_isDomain (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) (hn : H.IsDomain Pm Pp u v n) :
    ∀ᶠ w' in 𝓝 w, ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
      (T : Twist H.1) c f (J' : H.StructureFamily) (x' y' : H.Generator)
      (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm' Pp' E' : Set Y) (u' : Y → H.Surface)
      (v' : Y → ℂ), IsSimpleCurve ⟨H.1, T, c, f⟩ J' x' y' ρs' Pm' Pp' E' u' v' →
      IsTautological H.1 Pm' Pp' u' v' w' → H.IsDomain Pm' Pp' u' v' n := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨P, hP, hPoff, hPmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H.1
  have hoff : ∀ a ∈ P, a ∉ H.alphaSet ∪ H.betaSet := fun a ha hh => disjoint_left.1 hPoff ha hh
  filter_upwards [hP.eventually_all.2 fun a ha =>
    HasWindingAt.eventually_nhds (Adjunction.hasWindingAt_domain hw hn (hoff a ha)) fun z hz =>
      Adjunction.notMem_points_sphere h hw (hoff a ha) hz] with w' hwind Y _ _ T c f J' x' y' ρs'
    Pm' Pp' E' u' v' hc hw'
  obtain ⟨n', hn'⟩ := hc.exists_isDomain
  refine ⟨w', hw', fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hPmeet a ha
  have h1 := Adjunction.hasWindingAt_domain hw' hn' ha
  rwa [← Adjunction.domain_eq_of_mem hc hn' ha hab,
    ← HasWindingAt.unique (hwind b hb) (Adjunction.hasWindingAt_domain hw' hn' (hoff b hb)),
    Adjunction.domain_eq_of_mem h hn ha hab] at h1

/-- **The classes are open.**  Near a tautological map of one class those for any structure and any
class are of that class. -/
theorem eventually_mem_tautMaps (hw : w ∈ tautMaps H J x y n ρs) :
    ∀ᶠ w' in 𝓝 w, ∀ (J' : H.StructureFamily) (n' : H.Surface → ℤ)
      (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      w' ∈ tautMaps H J' x y n' ρs' → w' ∈ tautMaps H J' x y n ρs' := by
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := hw
  filter_upwards [(isSimpleCurve_of_isCurve hc).eventually_isDomain hw ⟨w, hw, hn⟩]
    with w' hev J' n' ρs' hw'
  obtain ⟨-, Y, _, _, Pm', Pp', E', u', v', hc', hT'⟩ := hw'
  refine ⟨fun a ha => ?_, Y, _, _, Pm', Pp', E', u', v', hc', hT'⟩
  exact Adjunction.hasWindingAt_domain hT' (hev Y H.twist H.connected_support H.free_below J' x y ρs'
    Pm' Pp' E' u' v' (isSimpleCurve_of_isCurve hc') hT') ha

variable {H : TwistedSequence Z} {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily}
  {x y : H.Generator} {u : X → H.Surface}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {n : H.Surface → ℤ}
  {Xn : ℕ → Type} [∀ j, TopologicalSpace (Xn j)]
  [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xn j)] {Pmn Ppn En : ∀ j, Set (Xn j)}
  {un : ∀ j, Xn j → H.Surface} {vn : ∀ j, Xn j → ℂ}

/-- **Late curves have the domain of the limit.** -/
theorem IsApproximation.eventually_isDomain
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hn : H.IsDomain Pm Pp u v n) : ∀ᶠ j in atTop, H.IsDomain (Pmn j) (Ppn j) (un j) (vn j) n := by
  obtain ⟨wn, hwn, hlim⟩ := hA.converges
  exact (hlim.eventually (hA.curve.eventually_isDomain hA.tautological hn)).mono fun j hj =>
    hj (Xn j) _ _ _ (Jn j) x y ρs (Pmn j) (Ppn j) (En j) (un j) (vn j) (hA.curves j) (hwn j)

end BorderedFloer.Isotopy
