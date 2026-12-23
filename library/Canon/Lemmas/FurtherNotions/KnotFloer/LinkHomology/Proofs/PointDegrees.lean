/-
Lemmas only: the degrees of the homology of the discs off a point do not depend on the path.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.PathDegrees
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.HatAtBasepoints

/-!
# The degrees of the homology at any point

On a diagram with one basepoint the discs that avoid another point off the circles give the hat
complex of the diagram with its basepoint moved there.  The degrees of its homology are the same for
all generic paths.

## Main results

* `FurtherNotions.KnotFloer.hatDifferential_atPoint`: the hat complex at a point.
* `FurtherNotions.KnotFloer.exists_generic_classDegrees_eq`: independence of the path.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherNotions.LinkKnotFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A point that filters an admissible diagram with one basepoint can be its basepoint instead. -/
theorem isAdmissible_atPoint {E : PointedDiagram} (hk : E.k = 1) {z : E.Surface}
    (hz : z ∈ offCurves (range ∘ E.lower) (range ∘ E.upper)) (h : BP.IsFiltered ⟨E, {z}⟩) :
    (E.atPoint hk hz).IsAdmissible := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  let m : Fin E.k := ⟨0, by omega⟩
  intro φ hφ h0
  -- less its value at the basepoint, the domain vanishes at the point
  have hw := h.2 _ (Link.LinkPointed.isPeriodicDomain_add_const (b := range E.w) (s := -φ (E.w m))
    ⟨hφ.1, fun _ h => h.elim, hφ.2.2⟩ (by
      rintro _ ⟨i, rfl⟩
      rw [Subsingleton.elim i m, add_neg_cancel]))
  rw [Finset.sum_singleton, hφ.2.1 z ⟨m, rfl⟩, zero_add, neg_eq_zero] at hw
  exact h.1 φ ⟨hφ.1, by rintro _ ⟨i, rfl⟩; rwa [Subsingleton.elim i m], hφ.2.2⟩ h0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
  (hd : 0 < D.genus + 1 - 1) {p : D.Surface}
  (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))

/-- The discs that avoid a point give the hat complex of the diagram with its basepoint there. -/
theorem hatDifferential_atPoint (J : D.StructurePath) :
    ((AnalyticBridge.pointed D hd).atPoint rfl hp).hatDifferential J = hatAt D J p :=
  (Grid.hatDifferential_eq_one (D := (AnalyticBridge.pointed D hd).atPoint rfl hp)
    (0 : Fin 1)).trans (Grid.knotHatDifferential_eq
      (D := (AnalyticBridge.pointed D hd).atPoint rfl hp) (0 : Fin 1)).symm

/-- **Independence of the path at a point.**  Generic paths give homology in the same degrees. -/
theorem exists_generic_classDegrees_eq (or : D.Orientations)
    (hadm : ((AnalyticBridge.pointed D hd).atPoint rfl hp).IsAdmissible) :
    ∃ P, D.HoldsForGenericPath P ∧ ∀ J J', P J → P J' → ∀ M : D.Generator → ℤ,
      (∀ x y m, ((AnalyticBridge.pointed D hd).atPoint rfl hp).HasDegreeDifference x y m →
        M x - M y = m) → classDegrees (hatAt D J p) M = classDegrees (hatAt D J' p) M := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by simp
  let E := (AnalyticBridge.pointed D hd).atPoint rfl hp
  let 𝒟 := AnalyticBridge.data D hd
  let B : NearlySymmetricData E := ⟨𝒟.marked, 𝒟.nearDiagonal, 𝒟.metric, 𝒟.isData,
    𝒟.meetsEveryRegion⟩
  obtain ⟨w', hm, hr⟩ := Grid.exists_marked_mem_region E B
  let F := Grid.moveBasepoints E w' hr
  let A : AnalyticData F := ⟨⟨𝒟.marked, 𝒟.nearDiagonal, 𝒟.metric, 𝒟.isData, 𝒟.meetsEveryRegion⟩,
    𝒟.disjoint_closure, hm⟩
  have hreg : 𝒟.HoldsForGenericPath (F.IsHatRegular 3) := A.holdsForGenericPath_isHatRegular h3 h3'
  refine ⟨_, AnalyticBridge.holdsForGenericPath_of_data D hd
    (𝒟.toNearlySymmetricData.holdsForGenericPath_isPath_and hreg), fun J J' hJ hJ' M hM => ?_⟩
  have key := classDegrees_hatDifferential_eq (M := M) A h3 h3'
    ((Grid.isAdmissible_moveBasepoints E w' hr).2 hadm) hJ.1 hJ.2 hJ'.1 hJ'.2 or fun x y m h =>
      hM x y m (by rwa [← Grid.hasDegreeDifference_moveBasepoints E w' hr])
  have e : ∀ J : D.StructurePath, F.hatDifferential J = hatAt D J p := fun J =>
    (Grid.hatDifferential_moveBasepoints E w' hr J).trans (hatDifferential_atPoint D hd hp J)
  rwa [e, e] at key

end FurtherNotions.KnotFloer

end
