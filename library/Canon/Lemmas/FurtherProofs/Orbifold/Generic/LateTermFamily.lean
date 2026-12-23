/-
Perturbations over orbifolds which begin late, in other frames and as constant families.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies

/-!
# Late terms

A perturbation which begins late on the ends does so in the frames of a metric which is one there,
and for each order of the ends.  As a constant family it is cylindrical.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLateTerm.inFrames`: late terms in other frames.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLateTerm.isIn_family`: constant families.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ κ' : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {G : T.Stretch}

namespace Ends

variable {W : F.Ends N ε} {V : F.Ends N' ε'} {e : κ' ≃ κ} {Q : Perturbation F} {R : ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- **Late terms** for the ends in another order. -/
theorem IsReindexed.isLateTerm (h : V.IsReindexed W e) (hQ : W.IsLateTerm Q R) :
    V.IsLateTerm Q R :=
  h.elim (motive := fun V => V.IsLateTerm Q R) ⟨hQ.le_time, hQ.isLocalOver,
    ⟨hQ.isLate.eq_zero, fun k => hQ.isLate.eq_of_slice (e k)⟩,
    hQ.exists_isSliceTermAfter.imp fun _ h k => h (e k)⟩

namespace IsLateTerm

variable (hQ : W.IsLateTerm Q R)
include hQ

/-- **Late terms** in other frames. -/
theorem inFrames (hG : ∀ x, 0 < W.time x → G.toFun x = 1) :
    (W.inFrames hG).IsLateTerm (Q.inFrames W hG) R := by
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  have h1 {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) :
      F.IsConnection (G.inv.components A) := by
    rwa [← F.isConnection_components G, G.components_components_inv]
  have h2 (A : M → FormSpace) : (Q.inFrames W hG).toFun A = Q.toFun (G.inv.components A) := by
    conv_lhs => rw [← G.components_components_inv A]
    exact Q.stretch_toFun _ _ _
  have h3 {k : κ} {x : M} (hx : x ∈ ((W.inFrames hG).endAt k).map.target) :
      x ∈ (W.endAt k).map.target ∧ (((W.inFrames hG).endAt k).map.symm x).1 =
        ((W.endAt k).map.symm x).1 := by
    obtain ⟨h3, -, h4⟩ := W.symm_stretch le_rfl hG hx
    exact ⟨h3, by rw [h4, mul_zero, add_zero]⟩
  obtain ⟨R', h4⟩ := hQ.exists_isSliceTermAfter
  refine ⟨ht ▸ hQ.le_time, ht ▸ hQ.isLocalOver.stretch _ _, ⟨fun {A x} hA hx => ?_,
    fun k A B x hA hB hx hAB => ?_⟩, _, fun k => Perturbation.isSliceTermAfter_inFrames hG (h4 k)⟩
  · rw [h2]
    exact hQ.isLate.eq_zero (h1 hA) (by rwa [ht] at hx)
  · rw [h2, h2]
    refine hQ.isLate.eq_of_slice k (h1 hA) (h1 hB) (h3 hx).1 fun y hy hyx => ?_
    have h5 : y ∈ ((W.inFrames hG).endAt k).map.target :=
      (W.target_stretch le_rfl hG k).superset ⟨hy, W.isEndSystem.iUnion_target.subset
        (mem_iUnion.2 ⟨k, hy⟩)⟩
    rw [← G.inv.componentMap_apply, ← G.inv.componentMap_apply, hAB y h5]
    rwa [(h3 h5).2, (h3 hx).2]

omit [I.Boundaryless] [T2Space M] in
/-- A late term as a constant family is cylindrical as soon as it is that of the slices. -/
theorem isCylindricalAfter_family {R' : ℝ} (hR' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') :
    (Q.family Unit).IsCylindricalAfter W R' :=
  ⟨fun _ _ => .one, False.elim, hR', fun f g x hfg => hQ.isLocalOver f g x fun y hy =>
    hfg y (congrArg (max R') hy), Empty.rec⟩

omit [I.Boundaryless] [T2Space M] in
/-- **A late term** as a constant family. -/
theorem isOver_family : (Q.family Unit).IsOver W Q :=
  have ⟨_, h⟩ := hQ.exists_isSliceTermAfter
  ⟨(hQ.isCylindricalAfter_family h).isCylindrical, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩

omit [T2Space M] in
/-- The data of a late term. -/
theorem isIn_family [∀ k, PreconnectedSpace (N k).Slice] (hR : 0 < R) :
    (Q.family Unit).IsIn W Q (W.cylindricalData R) := by
  refine ⟨hQ.isOver_family, fun l => (isLateClosed_cylindricalData hR).lateData_subset ?_⟩
  rw [Q.family_term]
  exact ⟨fun _ _ => rfl, fun A x hx => Q.eq_zero fun h => (hQ.le_time x h).not_gt hx, hQ.isLate⟩

end IsLateTerm

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
