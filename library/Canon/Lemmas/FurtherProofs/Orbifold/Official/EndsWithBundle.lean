/-
Bifolds with ends and another bundle which is the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel

/-!
# Ends with another bundle

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.turn_eq`: on the ends the change of the fibres
  is that of the pieces.
* `FurtherProofs.Orbifold.Official.BifoldEnds.withBundle`: the same ends with another bundle.
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (imQuaternion_vecPart vecPart)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (imTurn quaternionTurn_imTurn quaternionTurn_mul)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Official

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- On the ends the change of the fibres is that of the pieces. -/
theorem Model.turn_eq (m : D.Model ho hA S δ) (e : κ) {q : ℝ × (N e).Slice}
    (hq : ρ e + δ < ε e * q.1) (hT : ρ e < ε e * q.1) (hS : q.2 ∉ (N e).singular) :
    m.turn ((D.isPiece e).map q) = pieceTurn P (D.index e) q := by
  obtain ⟨t, ht, ht'⟩ := D.exists_time_eq δ e q.1
  obtain ⟨p, hp⟩ : ∃ p : ℝ × (N e).Slice, p = (t, q.2) := ⟨_, rfl⟩
  have h0 : 0 < ε e * p.1 := by
    rw [hp]
    linarith
  have hpq : ((m.ends.endAt e).map p : Bifold A) = (D.isPiece e).map q :=
    (m.map_eq e p h0).trans (by rw [hp, ht]; rfl)
  set y : Over (N e).atlas := lift q.2 with hy
  have h1 (w : EuclideanSpace ℝ (Fin 3)) : pieceTurn P (D.index e) q (imQuaternion w) =
      m.turn ((D.isPiece e).map q) (imQuaternion w) := by
    obtain ⟨γ, hγ, h1⟩ := exists_isZeroForm_apply_eq g ho hA m.isConnection
      ((D.isPiece e).timeCons_mem hT y.coord_mem) (by
        rw [(D.isPiece e).axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
        exact mem_regular_iff.1 ((lift_mem_regular_iff_notMem q.2).2 hS)) (imQuaternion w)
    have h2 : toSection (fun i x => γ (D.index e i) (timeCons q.1 x)) q.2 = imQuaternion w := by
      rw [toSection, ← hy, h1, spinValue_skewOf, imQuaternion_vecPart (FlatModel.im_re w)]
    have h3 := m.turn_toSection e p hγ h0
    rw [hpq, (D.isPiece e).toSection_eq hγ hT, hp, ht, h2] at h3
    exact (LinearIsometryEquiv.symm_apply_eq _).1 h3
  refine LinearIsometryEquiv.ext fun v => ?_
  have h2 : imTurn (m.turn ((D.isPiece e).map q)) = imTurn (pieceTurn P (D.index e) q) :=
    ContinuousLinearMap.ext fun w => (congrArg vecPart (h1 w)).symm
  rw [← quaternionTurn_imTurn (m.isBundleMap.map_mul _), h2]
  exact quaternionTurn_imTurn (quaternionTurn_mul _) v

omit [LindelofSpace W] [T2Space W] in
/-- The same ends with another bundle. -/
def withBundle (D : BifoldEnds g P N ε ρ) {Q : BifoldBundle A}
    (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)) :
    BifoldEnds g Q N ε ρ :=
  { D with isPullBack := hQ }

end BifoldEnds

end Official

end FurtherProofs.Orbifold
