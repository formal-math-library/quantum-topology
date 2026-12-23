/-
Sums of a cylinder and the projective plane along thin tubes about the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OnlySolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumVariation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeMotion
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Sums along the circles of latitude

The cylinder over a closed three-manifold with a knot is joined to the projective plane along a
circle of latitude.  All circles give the same manifold, but the metrics, which have a thin tube
about the circle, are different.  They form a family of metrics on one manifold, as the tubes are
moved to one place by diffeomorphisms of the plane.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLatitudeMotion ψ R`: such diffeomorphisms.
* `FurtherProofs.InstantonKnot.IsLatitude F k ψ t R`: the plane with the metric and the bundle
  which belong to the circle of latitude `t`.
* `FurtherProofs.InstantonKnot.LatitudeSum W`: the family of metrics and terms.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin`: the tube is so thin that the side of the plane
  has one solution for each metric.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsJoined`: how the metrics and the bundle are made.

## Main result

* `FurtherProofs.InstantonKnot.exists_isLatitudeMotion`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The diffeomorphism `ψ t` carries the tube of radius `R` about the middle circle of latitude to
the tube about the circle `t`, with the coordinates.  It multiplies the homogeneous coordinates by
positive numbers, which are those of `latitudeRate t` up to factors that stay bounded with all
derivatives. -/
structure IsLatitudeMotion (ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane) (R : ℝ) :
    Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
    (fun q : ℝ × ProjectivePlane => ψ q.1 q.2) (Ioo 0 1 ×ˢ univ)
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
    (fun q : ℝ × ProjectivePlane => (ψ q.1).symm q.2) (Ioo 0 1 ×ˢ univ)
  apply_latitudeMap {t : ℝ} (ht : t ∈ Ioo 0 1) {v : ℝ × EuclideanSpace ℝ (Fin 3)} :
    ‖v.2‖ ≤ R → ψ t (latitudeMap (1 / 2) v) = latitudeMap t v
  exists_eq_monomial : ∃ κ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
    (∀ t p, ψ t p = monomial (.refl _) (latitudeRate t) (κ t p)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × ProjectivePlane => κ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ℝ × ProjectivePlane => (κ q.1).symm q.2) ∧
      ∃ r : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ t x j, |r t x j| ≤ 1) ∧
        ∀ t p, κ t p = monomial (.refl _) (r t fun j => share j p) p

theorem exists_isLatitudeMotion : ∃ R > 0, ∃ ψ, IsLatitudeMotion ψ R := by
  obtain ⟨R, hR, -, ψ, κ, h1, h2, h3, h4⟩ := exists_latitudeMotion
  exact ⟨R, hR, ψ, h1, h2, fun ht v => h3 _ ht v, κ, h4⟩

/-- The diffeomorphism `ψ` carries the metric of `T` and the bundle `F` on the projective plane to
the odd bundle and the metric which is flat near the circle of latitude `t`, divided by the square
of the scale of the tube.  In the tube the gauge `k` is that of the circle. -/
structure IsLatitude {T : MetricFrame (𝓡 4) ProjectivePlane 4} (F : QuaternionBundle T)
    (k : T.Index) (ψ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane) (t R : ℝ) : Prop where
  exists_isIsometry : ∃ G₀ G : latitudeFrame.Stretch, IsFrozen t R G₀ ∧
    (∀ p, G.toFun p = √(latitudeScale t) • G₀.toFun p) ∧
      T.IsIsometry (latitudeFrame.stretch G) ψ.toHomeomorph.toOpenPartialHomeomorph
  exists_isCovered : ∃ U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, U x (p * q) = U x p * U x q) ∧ F.IsCovered latitudeBundle.toMetricBundle
      ψ.toHomeomorph.toOpenPartialHomeomorph U ∧ ∀ x p, ψ x ∈ latitudeTube t R →
        latitudeBundle.turn (none : latitudeCover.Index) (ψ x) (U x p) = F.turn k x p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}

/-- The cobordism `W` is joined from the cylinder over `N` and the projective plane, with one metric
for each real number `s`.  There the tube about the circle of latitude `sigmoid s` is thin. -/
structure LatitudeSum (W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N) where
  /-- The two sides. -/
  sum : CircleSum N.Slice ProjectivePlane M (latitudeMap (1 / 2)) Real.pi
  /-- The width of the tube in the plane. -/
  width : ℝ
  width_lt : width < 1 / 32
  radius_lt : sum.radius 2 < width / 4
  /-- The motion of the tubes to one place. -/
  motion : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane
  isLatitudeMotion : IsLatitudeMotion motion (4 * width)
  /-- Frames of the plane. -/
  frame : MetricFrame (𝓡 4) ProjectivePlane 4
  /-- The bundle on the plane. -/
  bundle : QuaternionBundle frame
  /-- The metrics on the plane. -/
  planeMetric : ℝ → frame.Stretch
  /-- The gauge of the tube. -/
  gauge : frame.Index
  isLatitude (s : ℝ) :
    IsLatitude (bundle.stretch (planeMetric s)) gauge (motion s.sigmoid) s.sigmoid width
  /-- The flat tube. -/
  tube (s : ℝ) : FlatTube (frame.stretch (planeMetric s)) Real.pi 1 (-1) (2 * width)
  map_tube (s : ℝ) : (tube s).map = latitudeMap (1 / 2)
  gauge_tube (s : ℝ) : (tube s).gauge = gauge
  /-- The metrics on the cobordism. -/
  metric : ℝ → T.Stretch
  /-- The metrics and the terms, which depend on the number `r` where the axis of the holonomies is
  cut off. -/
  family (r : ℝ) : Family F ℝ
  metric_family (r : ℝ) : (family r).metric = metric
  /-- The perturbation on the side of the cylinder. -/
  fixedTerm : Perturbation F
  isOver (r : ℝ) : (family r).IsOver W fixedTerm
  isSplit {r : ℝ} (hr : 0 < r) (s : ℝ) : sum.IsSplit W (metric s) ((family r).term s)
    (bundle.stretch (planeMetric s)) fun A p => latitudeScale s.sigmoid •
      (tube s).circleTerm (bundle.stretch (planeMetric s)) width r A p
  isSplit_fixedTerm (s : ℝ) : sum.IsSplit W (metric s) fixedTerm.toFun
    (bundle.stretch (planeMetric s)) fun _ _ => 0
  metric_congr (s s' : ℝ) {x : M} : x ∉ sum.inner '' ((tube 0).core (2 * width))ᶜ →
    (metric s).toFun x = (metric s').toFun x

namespace LatitudeSum

variable {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} (D : LatitudeSum W)

/-- The bundle on the projective plane with the metric for the parameter `s`. -/
abbrev side (s : ℝ) : QuaternionBundle (D.frame.stretch (D.planeMetric s)) :=
  D.bundle.stretch (D.planeMetric s)

/-- The term of the equation on the projective plane. -/
def sideTerm (r s : ℝ) (A : ProjectivePlane → FormSpace) (p : ProjectivePlane) : FormSpace :=
  latitudeScale s.sigmoid • (D.tube s).circleTerm (D.side s) D.width r A p

/-- The tube is so thin that for each metric there is one solution on the side of the plane. -/
def IsThin [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] : Prop :=
  ∃ r₁ > D.sum.radius 0, 16 * r₁ < D.sum.radius 1 ∧ ∃ η > 0, ∃ C : ℝ,
    r₁ ≤ thinRatio (𝓡 4) ProjectivePlane η C * (D.width / 4) ∧
      ∀ s, ∀ r ∈ Ioc 0 (Real.sin (Real.pi * s.sigmoid) / 2), ∃ B,
        (D.tube s).IsOnlySolution (D.side s) (D.sideTerm r s) B (D.width / 4) r₁ η C
          (Real.pi * s.sigmoid)

/-- Along `j` the bundle is that of the plane, and the metrics come from it by the cut-off function
`φ`.  The isomorphism `V` carries the odd bundle to it, with the gauge of the circles of latitude to
that of the tube. -/
structure IsJoined (j : OpenPartialHomeomorph ProjectivePlane M)
    (V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (φ : ProjectivePlane → ℝ) : Prop where
  isIdentification : D.bundle.IsIdentification F.toMetricBundle j
  turn_gauge {p : ProjectivePlane} (v : ℍ[ℝ]) : p ∈ j.source →
    D.bundle.turn D.gauge p (V p v) = latitudeBundle.turn (none : latitudeCover.Index) p v
  posDef (s : ℝ) (p : ProjectivePlane) : ((D.planeMetric s).toFun p).PosDef
  metric_apply (s : ℝ) {p : ProjectivePlane} : p ∈ j.source →
    (D.metric s).toFun (j p) = φ p • (D.planeMetric s).toFun p + (1 - φ p) • 1
  metric_eq_one (s : ℝ) {x : M} : x ∉ j.target → (D.metric s).toFun x = 1

end LatitudeSum

end FurtherProofs.InstantonKnot
