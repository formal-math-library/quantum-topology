/-
Lemmas only: signed discs and signed grids for data that do not mark the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.RigidKnotDiagram
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.LevelComparison

/-!
# Data that do not mark the basepoints

Data for nearly symmetric structures on a doubly pointed diagram have a marked point in the region
of every basepoint, but need not mark the basepoint itself.  With the basepoint moved there the
generators, the bigradings and the signed counts are the same.  So a path of data that mark both
points compares the groups of the bidegrees with those of a grid.

## Main results

* `FurtherNotions.SignedKnotFloer.holdsForGenericPath_bidegreeGroup_of_nearlySymmetricData`.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

section Moved

variable {D : PointedDiagram} {w' : Fin D.k → D.Surface}
  (hw' : ∀ i, w' i ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
  {z : Finset D.Surface}

/-- Basepoints moved inside their regions have the same bigradings. -/
theorem isBigrading_moveBasepoints {N : D.Generator → ℤ × ℤ} :
    IsBigrading (Grid.moveBasepoints D w' hw') z N ↔ IsBigrading D z N := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [Grid.hasDegreeDifference_moveBasepoints] at h₁
    exact ⟨h₁, (Grid.isLevel_moveBasepoints D w' hw' z _).1 h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, (Grid.isLevel_moveBasepoints D w' hw' z _).2 h₂⟩
    rw [Grid.hasDegreeDifference_moveBasepoints]
    exact h₁

/-- Basepoints moved inside their regions have the same signed counts. -/
theorem blockedDifferential_moveBasepoints
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    blockedDifferential (D := Grid.moveBasepoints D w' hw') z o J = blockedDifferential z o J := by
  refine congrArg (Finsupp.linearCombination ℤ) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (congrArg (o.signedCount J x y) (funext fun φ => propext ?_)))
  exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun i n =>
    iff_congr (Grid.isClassMultiplicity_moved D w' hw' i φ n) Iff.rfl

end Moved

/-- **Data that do not mark the basepoint.**  For a generic path of any data on a doubly pointed
diagram of a knot, every system of orientations and every bigrading, the groups of the bidegrees are
the hat groups of every grid of the knot, up to one shift. -/
theorem holdsForGenericPath_bidegreeGroup_of_nearlySymmetricData
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : PointedDiagram} (z : Fin D.k → D.Surface) (hk : D.k = 1)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J =>
      ∀ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper))) (N : D.Generator → ℤ × ℤ),
        IsBigrading D (Set.finite_range z).toFinset N → ∀ {m : ℕ} (G : Diagram (m + 1)),
          G.Presents K → ∀ (S : SignAssignment (m + 1)) (i : Fin (m + 1)), ∃ c : ℤ × ℤ, ∀ b,
            Nonempty (bidegreeGroup D (Set.finite_range z).toFinset o J N (b + c) ≃+
              gridGroup G S i b) := by
  set Z := (Set.finite_range z).toFinset
  obtain ⟨w', hwA, hw'⟩ := Grid.exists_marked_mem_region D A
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A₃, hA₃, hV₃, -, -⟩ := A.exists_refinement A₀.toNearlySymmetricData
  have hcl : Disjoint (closure A₃.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [hV₃, closure_union]
    exact disjoint_union_left.2 ⟨hA, A₀.disjoint_closure⟩
  let D' := Grid.moveBasepoints D w' hw'
  let a : AnalyticData D' :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hwA }
  let a₃ : AnalyticData D' :=
    { marked := A₃.marked
      nearDiagonal := A₃.nearDiagonal
      metric := A₃.metric
      isData := A₃.isData
      meetsEveryRegion := A₃.meetsEveryRegion
      disjoint_closure := hcl
      w_mem := fun i => hA₃.symm ▸ Or.inl (hwA i) }
  let d₃ : AnalyticData D :=
    { A₃ with disjoint_closure := hcl, w_mem := fun i => hA₃.symm ▸ Or.inr (A₀.w_mem i) }
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  have hR' : IsRigid D' Z :=
    ⟨(Grid.vanishesOnPeriodic_moveBasepoints D w' hw' _).2 hR.vanishes,
      fun Q hQ => hR.eq_zero Q ((Grid.isPeriodicDomain_moved D w' hw' Q).1 hQ)⟩
  obtain ⟨Good₃, Good, hG₃, hG, hiso⟩ := carriesBidegrees_self ⟨D', Z⟩ hR' a₃ a
  obtain ⟨J₃, hJ₃, h₃⟩ := Grid.exists_and_of_holdsForGenericPath A₃ hG₃
    (holdsForGenericPath_bidegreeGroup_addEquiv_gridGroup z hk hK d₃)
  obtain ⟨U, hU, hUd, hUG⟩ := hG
  refine ⟨U, hU, hUd, fun J hJ o N hN m G hGK S i => ?_⟩
  obtain ⟨o₃, N₃, hN₃, e⟩ := hiso J₃ J.1 hJ₃ (hUG J hJ) o N ((isBigrading_moveBasepoints hw').2 hN)
  obtain ⟨c, hc⟩ := h₃ o₃ N₃ ((isBigrading_moveBasepoints hw').1 hN₃) G hGK S i
  refine ⟨c, fun b => ?_⟩
  have h := e (b + c)
  have hdiff := blockedDifferential_moveBasepoints hw' (z := Z) o J.1
  have hdiff₃ := blockedDifferential_moveBasepoints hw' (z := Z) o₃ J₃
  change Nonempty (Finsupp.supportedHomology (blockedDifferential (D := D') Z o₃ J₃) _ _ ≃+
    Finsupp.supportedHomology (blockedDifferential (D := D') Z o J.1) _ _) at h
  rw [hdiff, hdiff₃] at h
  exact ⟨h.some.symm.trans (hc b).some⟩

end FurtherNotions.SignedKnotFloer

end
