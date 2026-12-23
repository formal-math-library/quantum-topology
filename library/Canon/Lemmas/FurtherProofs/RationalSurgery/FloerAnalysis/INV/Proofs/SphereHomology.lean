/-
The hat homology of a sphere pair.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDifferential
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# The homology of a sphere pair

A sphere pair is a band pair with one band: it is nice and admissible, has two generators and,
where the path counts as in a nice diagram, two bigons that cancel modulo two.  So its hat
homology has dimension two.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis

/-- A band pair is admissible: a periodic domain has opposite values on the lenses of a band. -/
theorem isAdmissible_of_pairRealisation {D : PointedDiagram} (R : Isotopy.PairRealisation D) :
    D.IsAdmissible := by
  intro φ hφ hpos
  obtain ⟨hconst, hw, halt⟩ := hφ
  have hoff : (univ : Set D.Surface) \
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) =
        offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [← compl_eq_univ_sdiff]; rfl
  rw [hoff] at hconst hpos ⊢
  have heq := R.table.eqOn_spread (fun z hz => hconst z hz) hw
  set v := fun n => regionValue φ (R.table.region n)
  have hv : ∀ n, 0 ≤ v n := fun n => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
    rw [← R.table.spread_apply v hp, ← heq hpo]
    exact hpos p hpo
  have hsum : ∀ i, Isotopy.pairValue v i = 0 := fun i => by
    have hc := R.table.isCrossingChart (i, true)
    have h := halt _ (R.table.crossing (i, true)).2 _ hc
      (fun j => quadrantPoint (CornerChart.onUniv (R.table.chart (i, true))) j)
      fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have hval : ∀ j, φ (quadrantPoint (CornerChart.onUniv (R.table.chart (i, true))) j) =
        R.table.quarterValue v (i, true) j := fun j => by
      rw [← R.table.spread_quadrantPoint]
      refine heq ?_
      have h' := (hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
      exact h'
    have hs := (R.quarterValue_sums v (i, true)).1
    simp only [hval] at h
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl] at h
    simp only [if_true, one_mul] at hs
    linarith
  have hv0 : ∀ n, v n = 0 := fun n => by
    obtain ⟨i, s⟩ := n
    have h := hsum i
    rw [Isotopy.pairValue] at h
    cases s <;> linarith [hv (i, true), hv (i, false)]
  intro y hy
  rw [heq hy, RegionTable.spread]
  split_ifs with h
  exacts [hv0 _, rfl]

end FurtherProofs.RationalSurgery.FloerAnalysis.INV
