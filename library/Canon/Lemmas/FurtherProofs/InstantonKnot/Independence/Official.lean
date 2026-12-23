/-
Closures of sutured manifolds and of knot exteriors as marked manifolds.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official.Basic

/-!
# Closures as marked manifolds

A closure of a balanced sutured manifold is a connected closed 3-manifold with a surface, and data
for its instanton homology contain a closed curve.  So it is a marked manifold, and what is proved
of the summands of marked manifolds holds for sutured instanton homology and for instanton knot
homology.

## Main definitions

* `InstantonKnot.Marked.ofClosure`: a closure with a curve and a grading.
* `InstantonKnot.Marked.ofKnotData D`: the closure that belongs to data for the instanton homology
  of a knot.

## Main results

* `InstantonKnot.nonempty_khi_equiv`, `InstantonKnot.exists_khiEuler_eq`: the official summands.
* `InstantonKnot.nonempty_suturedHomology_equiv`: sutured instanton homology.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible Sutured
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Knots

section General

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

theorem isCircleMap_cappedDual (G : KnotClosure K oZ) : IsCircleMap G.cappedDual := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨_, _, -, -, -, ⟨h, h', -⟩, -⟩ := G.isSeifertCapping
    exact ⟨h, h'⟩
  · rw [funext (G.eq_empty (not_exists.1 hK)).2]
    exact isCircleMap_neg_one

/-- The summands of instanton knot homology are those of the closure, as a marked manifold graded by
the capped Seifert surface. -/
theorem khi_eq_closure (D : KnotData K oZ) [ConnectedSpace D.geometry.Y] (i : ℤ) :
    D.khi i = doubledEigenPart (topEigenspace (D.orientations.muOfMap (Marked.ofClosure
      D.geometry.closure D.meetsOddly (isCircleMap_cappedDual D.geometry)).surface)
        D.orientations.muPoint (Marked.ofClosure D.geometry.closure D.meetsOddly
          (isCircleMap_cappedDual D.geometry)).genus)
      (D.orientations.muOfMap D.geometry.cappedDual) i :=
  congrArg (doubledEigenPart · _ i) (D.knotHomology_eq.trans
    (D.orientations.suturedHomology_closure (C := D.geometry.closure) D.meetsOddly))

/-- **Instanton knot homology does not depend on the data** if the closures have the same
summands. -/
theorem nonempty_khi_equiv_of_closure {L : Laws} {D D' : KnotData K oZ}
    [ConnectedSpace D.geometry.Y] [ConnectedSpace D'.geometry.Y]
    (h : (Marked.ofClosure D.geometry.closure D.meetsOddly
      (isCircleMap_cappedDual D.geometry)).HasSameSummands (.ofClosure D'.geometry.closure
        D'.meetsOddly (isCircleMap_cappedDual D'.geometry)) L) (i : ℤ) :
    Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)) := by
  obtain ⟨e⟩ := h.nonempty_equiv D.orientations D'.orientations i
  exact ⟨(LinearEquiv.ofEq _ _ (khi_eq_closure D i)).trans
    (e.trans (LinearEquiv.ofEq _ _ (khi_eq_closure D' i)).symm)⟩

end General

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The closure that belongs to data for the instanton homology of a knot, graded by the capped
Seifert surface. -/
def Marked.ofKnotData (D : KnotData K) : Marked :=
  haveI := connectedSpace_knotClosure D.geometry
  .ofClosure D.geometry.closure D.meetsOddly (isCircleMap_cappedDual D.geometry)

variable (D : KnotData K) in
/-- The summands of instanton knot homology are those of the marked manifold. -/
theorem khi_eq (i : ℤ) :
    D.khi i = doubledEigenPart (topEigenspace (D.orientations.muOfMap (Marked.ofKnotData D).surface)
      D.orientations.muPoint (Marked.ofKnotData D).genus)
        (D.orientations.muOfMap (Marked.ofKnotData D).grading) i :=
  have := connectedSpace_knotClosure D.geometry
  khi_eq_closure D i

variable {L : Laws} {D D' : KnotData K}

/-- **Instanton knot homology does not depend on the data** if the closures have the same
summands. -/
theorem nonempty_khi_equiv (h : (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L) (i : ℤ) :
    Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)) :=
  have := connectedSpace_knotClosure D.geometry
  have := connectedSpace_knotClosure D'.geometry
  nonempty_khi_equiv_of_closure h i

/-- **The Euler characteristics do not depend on the data** up to one sign, if the closures have
the same summands. -/
theorem exists_khiEuler_eq (h : (Marked.ofKnotData D).HasSameSummands (.ofKnotData D') L)
    {ε : D.floerData.CriticalClass → ZMod 2} {ε' : D'.floerData.CriticalClass → ZMod 2}
    (hε : D.orientations.IsParity ε) (hε' : D'.orientations.IsParity ε') :
    ∃ s : ℤ, IsUnit s ∧ ∀ i, gradedDifference (D.khi i) (D.orientations.degreePart ε) =
      s * gradedDifference (D'.khi i) (D'.orientations.degreePart ε') := by
  obtain ⟨s, hs⟩ := h D.orientations hε D'.orientations hε'
  have key (i : ℤ) {q r : ZMod 2} (hr : q + s = r) :
      finrank ℂ ↥(D.khi i ⊓ D.orientations.degreePart ε q) =
        finrank ℂ ↥(D'.khi i ⊓ D'.orientations.degreePart ε' r) := by
    subst hr
    exact (congrArg (fun V : Submodule ℂ D.orientations.homology =>
      finrank ℂ ↥(V ⊓ D.orientations.degreePart ε q)) (khi_eq D i)).trans ((hs i q).trans
        (congrArg (fun V : Submodule ℂ D'.orientations.homology =>
          finrank ℂ ↥(V ⊓ D'.orientations.degreePart ε' (q + s))) (khi_eq D' i)).symm)
  obtain rfl | rfl := eq_zero_or_eq_one s
  · exact ⟨1, isUnit_one, fun i => (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (key i (add_zero 0))
      (key i (add_zero 1))).trans (one_mul _).symm⟩
  · exact ⟨-1, isUnit_one.neg, fun i => (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (key i (zero_add 1))
      (key i rfl)).trans ((neg_sub _ _).symm.trans (neg_one_mul _).symm)⟩

end Knots

end FurtherProofs.InstantonKnot
