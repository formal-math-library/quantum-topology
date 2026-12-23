/-
The further points of a diagram of a link with tubes filter its hat complex.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubePeriodic

/-!
# Filtrations of diagrams with tubes

A periodic domain of a diagram of a link in the three-sphere, with one pair of basepoints on every
component, has the same value at the two points of a pair.  So the diagrams with tubes from it are
admissible, and their further points filter the hat complex.

## Main results

* `FurtherNotions.KnotFloer.vanishAt_of_isDiagramOfLink`: the periodic domains of a diagram of a link.
* `FurtherNotions.KnotFloer.IsTubedChain.isFiltered`: the diagrams with tubes are filtered.
* `FurtherNotions.KnotFloer.IsTubedChain.exists_singleton_isFiltered`: the same for one basepoint.
-/

open Set Metric Manifold3
open scoped Manifold

namespace FurtherNotions.KnotFloer

open FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP

variable {l : ℕ} {P : LinkPointed l}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- The periodic domains of a diagram of a link that vanish at the basepoints vanish at the further
points. -/
theorem vanishAt_of_isDiagramOfLink (hP : P.IsDiagramOfLink o L id) : VanishAt P.D (range P.z) := by
  classical
  rintro φ hφ _ ⟨j, rfl⟩
  have h := alexander_rigid hP Diag.isNull_sphere_three ⟨hφ.1, by simp, hφ.2.2⟩ j
  simp only [id_eq, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton] at h
  rw [sub_eq_zero.1 h]
  exact hφ.2.1 _ (P.range_w ▸ mem_range_self j)

/-- The basepoints of a diagram of a link and its further points are different. -/
theorem disjoint_range_w_of_isDiagramOfLink (hP : P.IsDiagramOfLink o L id) :
    Disjoint (range P.D.w) (range P.z) := by
  obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
  rw [← P.range_w]
  exact disjoint_left.2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => disjoint_left.1 hL.disjoint_basepoints ⟨i, rfl⟩
    ⟨j, congrArg ι (hj.trans hi.symm)⟩

variable (hP : P.IsDiagramOfLink o L id) (hA : P.D.IsAdmissible) {E : PointedDiagram}

include hP hA

/-- **The further points of a diagram with tubes** filter its hat complex. -/
theorem IsTubedChain.isFiltered {y : Finset E.Surface}
    (h : IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩) : IsFiltered ⟨E, y⟩ := by
  obtain ⟨-, hE, hv, -⟩ := h.isAdmissible (finite_range P.z)
    (disjoint_range_w_of_isDiagramOfLink hP) hA (vanishAt_of_isDiagramOfLink hP)
  exact ⟨hE, fun φ hφ => Finset.sum_eq_zero fun p hp => hv φ hφ p hp⟩

/-- **A diagram with tubes and one basepoint** has one further point, which filters its hat
complex. -/
theorem IsTubedChain.exists_singleton_isFiltered {y : Set E.Surface}
    (h : IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩) (hk : E.k = 1) :
    ∃ p, y = {p} ∧ IsFiltered ⟨E, {p}⟩ := by
  have hz : Function.Injective P.z := by
    obtain ⟨H₁, H₂, ι, -, hL, -⟩ := hP
    exact hL.isPointed.2.basepoint_injective.of_comp
  obtain ⟨-, -, -, hn⟩ := h.isAdmissible (finite_range P.z)
    (disjoint_range_w_of_isDiagramOfLink hP) hA (vanishAt_of_isDiagramOfLink hP)
  obtain ⟨p, rfl⟩ : ∃ p : E.Surface, y = {p} := ncard_eq_one.1 ((hn (by
    rw [← image_univ, ncard_image_of_injective _ hz, ncard_univ, Nat.card_fin]
    exact P.k_eq.symm)).trans hk)
  exact ⟨p, rfl, isFiltered hP hA (y := {p}) (by rwa [Finset.coe_singleton])⟩

end FurtherNotions.KnotFloer
