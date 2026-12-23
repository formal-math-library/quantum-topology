/-
The picture of a knot on a Heegaard surface from which the surgery triangle is built.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TorusModel

/-!
# The frame of a surgery triangle

The Heegaard surface of all the fillings of a knot is the boundary torus of a tube with tubes of
tunnels attached at small feet.  On it the lower circles bound discs of the exterior, every tunnel
has a band, and the torus is seen in coordinates `(u, v)` modulo one outside a middle square with
the feet.  The upper circles of the three fillings are the tunnels' circles, next to their cores,
with one circle of the torus: the meridian `u = 0`, the longitude `v = 0`, or the middle curve,
the squeezed diagonal next to both.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame`: the frame.
* `FloerAnalysis.Surgery.TriangleFrame.meridianSystem`, `middleSystem`, `longitudeSystem`: the
  three upper families, and `coreLongitude`: the cores with the longitude.
* `FloerAnalysis.Surgery.isSmoothEmbedding_graphCircle`: graphs are embedded circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open FloerAnalysis.Isotopy (IsBand)

/-- The cross of width `r` about the two axes of the torus, periodic in both coordinates. -/
@[reducible] def cross (r : ℝ) : Set (ℝ × ℝ) :=
  TorusModel.bands (1 / 2 - r)

/-- A point is in the cross when one of its coordinates is within `r` of an integer. -/
theorem mem_cross {r : ℝ} {x : ℝ × ℝ} :
    x ∈ cross r ↔ (∃ m : ℤ, |x.1 - m| < r) ∨ ∃ m : ℤ, |x.2 - m| < r := by
  simp [cross, TorusModel.bands]

/-- The closed curve on which `G` has the graph of `h`. -/
def graphCircle {X : Type*} (G : ℝ × ℝ → X) (h : ℝ → ℝ) : Circle → X :=
  circleDescent fun s => G (s, h s)

/-- A *frame for the surgery triangle* on the surface `S` with `t` tunnels: the lower circles, the
bands of the tunnels, the coordinates of the torus on the cross of width `radius`, and the
basepoint.  All the pieces are positively oriented. -/
structure TriangleFrame (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] (t : ℕ) where
  /-- The lower circles. -/
  lower : Fin (t + 1) → Circle → S
  /-- The bands of the tunnels. -/
  band : Fin t → ℝ × ℝ → S
  /-- The coordinates of the torus. -/
  torus : ℝ × ℝ → S
  /-- The width of the cross. -/
  radius : ℝ
  /-- The basepoint. -/
  base : S
  /-- The width is positive. -/
  radius_pos : 0 < radius
  /-- The cross leaves out a middle square. -/
  radius_lt : radius < 1 / 2
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lower k)
  /-- The lower circles are disjoint. -/
  lower_disjoint : Pairwise fun k k' => Disjoint (range (lower k)) (range (lower k'))
  /-- The bands are bands. -/
  isBand : ∀ i, IsBand (band i)
  /-- The bands are positive. -/
  band_pos : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band i) p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band i) p ((0 : ℝ), (1 : ℝ)))
  /-- The strips of two tunnels are disjoint. -/
  band_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → band i p = band j q → i = j
  /-- The coordinates of the torus are periodic. -/
  torus_periodic : ∀ (x : ℝ × ℝ) (m n : ℤ), torus (x.1 + m, x.2 + n) = torus x
  /-- On the cross they are coordinates. -/
  torus_isLocalDiffeomorphAt : ∀ x ∈ cross radius,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ torus x
  /-- Only translations by integers identify points of the cross. -/
  torus_injective : ∀ x ∈ cross radius, ∀ y ∈ cross radius, torus x = torus y →
    (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n
  /-- The coordinates of the torus are positive. -/
  torus_pos : ∀ x ∈ cross radius,
    0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) torus x ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) torus x ((0 : ℝ), (1 : ℝ)))
  /-- The tunnels miss the cross. -/
  band_ne_torus : ∀ i (p : ℝ × ℝ), |p.2| < 1 → ∀ x ∈ cross radius, band i p ≠ torus x
  /-- The lower circles are transverse to the cores of the tunnels. -/
  lower_transverse_core : ∀ k θ i s, lower k (Circle.exp θ) = band i (s, 0) →
    signedArea (curveVelocity (fun φ => lower k (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band i) (s, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0
  /-- The lower circles are transverse to the meridian. -/
  lower_transverse_meridian : ∀ k θ v, lower k (Circle.exp θ) = torus (0, v) →
    signedArea (curveVelocity (fun φ => lower k (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) torus (0, v) ((0 : ℝ), (1 : ℝ))) ≠ 0
  /-- The lower circles are transverse to the longitude. -/
  lower_transverse_longitude : ∀ k θ u, lower k (Circle.exp θ) = torus (u, 0) →
    signedArea (curveVelocity (fun φ => lower k (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) torus (u, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0
  /-- The lower circles avoid the square about the crossing of meridian and longitude. -/
  lower_avoids : ∀ x : ℝ × ℝ, |x.1| ≤ radius → |x.2| ≤ radius → torus x ∉ circleSet lower
  /-- The lower circles miss the points of the cores at the phases at which the thin graphs meet
  the cores or one another. -/
  lower_avoids_phases : ∀ i s,
    Real.sin s = 0 ∨ Real.cos s = 0 ∨ Real.sin (s - Real.pi / 3) = 0 →
      band i (s, 0) ∉ circleSet lower
  /-- The lower circles do not disconnect the surface. -/
  lower_isPreconnected : IsPreconnected (circleSet lower)ᶜ
  /-- The basepoint is off the lower circles. -/
  base_notMem : base ∉ circleSet lower
  /-- The basepoint is outside the tunnels' inner bands and the inner cross. -/
  base_outside : base ∉ (⋃ i, band i '' {p | |p.2| < 1 / 2}) ∪ torus '' cross (radius / 2)
  /-- The outside of the inner bands and the inner cross is connected. -/
  outside_isPreconnected :
    IsPreconnected ((⋃ i, band i '' {p | |p.2| < 1 / 2}) ∪ torus '' cross (radius / 2))ᶜ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Graphs are embedded circles.**  A smooth periodic graph along which the coordinates are
local diffeomorphisms, and injective up to the period, is a smoothly embedded circle. -/
theorem isSmoothEmbedding_graphCircle [RiemannSurface S] {G : ℝ × ℝ → S} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hloc : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (s, h s))
    (hper : Periodic (fun s => G (s, h s)) (2 * Real.pi))
    (hinj : ∀ s t, G (s, h s) = G (t, h t) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G h) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hgr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s => (s, h s) :=
    (contDiff_id.prodMk hh).contMDiff
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s => G (s, h s) := fun s =>
    (hloc s).contMDiffAt.comp s (hgr s)
  refine isSmoothEmbedding_circleDescent (by simp) hsm hper (fun s h0 => ?_) hinj
  have hd : HasFDerivAt (fun u => (u, h u))
      ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ h s)) s :=
    (hasFDerivAt_id s).prodMk ((hh.differentiable (by simp)) s).hasFDerivAt
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ fun u => (u, h u)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, h s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (u, h u)) s (1 : ℝ)) :=
    mfderiv_comp_apply s ((hloc s).mdifferentiableAt (by simp))
      hd.hasMFDerivAt.mdifferentiableAt _
  rw [hd.hasMFDerivAt.mfderiv, show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ fun u => (u, h u)) s = 0 from h0]
    at hc
  have h1 := ((hloc s).bijective_mfderiv (by simp)).1 (hc.symm.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h1)

namespace TriangleFrame

variable {t : ℕ} (F : TriangleFrame S t)

/-- The coordinates of the torus along the longitude, with period `2 π`. -/
def longitudeChart (p : ℝ × ℝ) : S :=
  F.torus (p.1 / (2 * Real.pi), p.2)

/-- The coordinates of the torus along the meridian, with period `2 π`. -/
def meridianChart (p : ℝ × ℝ) : S :=
  F.torus (p.2, p.1 / (2 * Real.pi))

/-- The cores of the tunnels with the meridian: the upper circles of the knot's manifold. -/
def meridianSystem : Fin (t + 1) → Circle → S :=
  Fin.snoc (α := fun _ => Circle → S) (fun i => graphCircle (F.band i) 0)
    (graphCircle F.meridianChart 0)

/-- The cores of the tunnels with the longitude. -/
def coreLongitude : Fin (t + 1) → Circle → S :=
  Fin.snoc (α := fun _ => Circle → S) (fun i => graphCircle (F.band i) 0)
    (graphCircle F.longitudeChart 0)

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
