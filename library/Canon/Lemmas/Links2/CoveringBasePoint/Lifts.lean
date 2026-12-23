/-
The action of the loops of a space on a covering space through their lifts.
-/
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.CWComplex.TorusPiece
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops acting on a covering space through their lifts

Let `p : E → X` be a connected covering whose group is the abelianised fundamental group at `x`,
acting through the lifts of loops: a lift of a loop `L` at `x` runs from a point to its translate by
the class of `L`.  If the abelianised fundamental group at `y` acts in the same way, the actions
correspond to each other under the isomorphism given by a path from `x` to `y`.

## Main definitions and results

* `Published2.CoveringBasePoint.ActsByLifts p x`: the loops at `x` act through their lifts.
* `Published2.CoveringBasePoint.smul_eq`: the actions for two base points correspond to each other.
* `Published2.CoveringBasePoint.lineAction x`: the loops of the circle at `x` act in this way on the
  line, by translations.
-/

open CategoryTheory Topology FundamentalGroup

namespace Published2.CoveringBasePoint

universe u

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- The classes of the loops at `x` act on `E` through the lifts of these loops: a lift of a loop
`L` ends at the translate of its start by the class of `L`. -/
def ActsByLifts (p : E → X) (x : X) [MulAction (Abelianization (FundamentalGroup X x)) E] : Prop :=
  ∀ (L : Path x x) (a b : E) (P : Path a b), (∀ t, p (P t) = L t) →
    b = Abelianization.of (fromPath (Path.Homotopic.Quotient.mk L)) • a

/-- The isomorphism of fundamental groups along a path, backwards, on the class of a loop. -/
theorem fundamentalGroupMulEquivOfPath_symm_mk {x y : X} (γ : Path x y) (L : Path y y) :
    (fundamentalGroupMulEquivOfPath γ).symm (fromPath (Path.Homotopic.Quotient.mk L)) =
      fromPath (Path.Homotopic.Quotient.mk ((γ.trans L).trans γ.symm)) := by
  let a := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm
    (Path.Homotopic.Quotient.mk γ)
  have h : fromPath (Path.Homotopic.Quotient.mk ((γ.trans L).trans γ.symm)) =
      (a.hom ≫ fromPath (Path.Homotopic.Quotient.mk L)) ≫ a.inv := rfl
  rw [h, Category.assoc]
  rfl

/-- Two paths with the same ends induce the same isomorphism of the abelianised groups. -/
theorem abelianizationCongr_eq {x y : X} (γ δ : Path x y) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr =
      (fundamentalGroupMulEquivOfPath δ).abelianizationCongr := by
  refine MulEquiv.toMonoidHom_injective (Abelianization.hom_ext _ _ (MonoidHom.ext fun g => ?_))
  let a := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm
    (Path.Homotopic.Quotient.mk γ)
  let b := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm
    (Path.Homotopic.Quotient.mk δ)
  let c : FundamentalGroup X y := b.inv ≫ a.hom
  have h : a.conj g * c = c * b.conj g := by
    simp [c, End.mul_def, Iso.conj_apply]
  have h' := congrArg (Abelianization.of (G := FundamentalGroup X y)) h
  rw [map_mul, map_mul, mul_comm] at h'
  exact mul_left_cancel h'

section Lift

variable {p : E → X} (hp : IsCoveringMap p)
include hp

/-- Paths lift to a covering space. -/
theorem exists_lift {x y : X} (γ : Path x y) {a : E} (ha : p a = x) :
    ∃ (b : E) (P : Path a b), ∀ t, p (P t) = γ t := by
  have h0 : γ.toContinuousMap 0 = p a := γ.source.trans ha.symm
  exact ⟨_, ⟨hp.liftPath γ.toContinuousMap a h0, hp.liftPath_zero _ a h0, rfl⟩,
    fun s => congrFun (hp.liftPath_lifts γ.toContinuousMap a h0) s⟩

/-- Two lifts of a path with the same start have the same end. -/
theorem end_eq_of_lift {a b b' : E} (P : Path a b) (P' : Path a b')
    (h : ∀ t, p (P t) = p (P' t)) : b = b' := by
  have h' := hp.eq_of_comp_eq P.continuous P'.continuous (funext h) 0 (by simp)
  simpa using congrFun h' 1

omit hp in
/-- The concatenation of two lifts is a lift of the concatenation. -/
theorem apply_trans_eq {x y z : X} {a b c : E} {γ : Path x y} {δ : Path y z} {P : Path a b}
    {Q : Path b c} (hP : ∀ t, p (P t) = γ t) (hQ : ∀ t, p (Q t) = δ t) (t : unitInterval) :
    p (P.trans Q t) = γ.trans δ t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

end Lift

section Comparison

variable [PathConnectedSpace E] {p : E → X} {x y : X}
  [MulAction (Abelianization (FundamentalGroup X x)) E]
  [MulAction (Abelianization (FundamentalGroup X y)) E]
  (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)))
  (hq : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X y)))
  (hx : ActsByLifts p x) (hy : ActsByLifts p y) (γ : Path x y)

include hp hq hx hy in
/-- A class of loops at `y` acts on the covering space as the class at `x` that corresponds to it
along a path from `x` to `y`. -/
theorem smul_eq (g : Abelianization (FundamentalGroup X y)) (e : E) :
    g • e = (fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm g • e := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨L, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let M : Path x x := (γ.trans L).trans γ.symm
  have hM : (fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk L))) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk M)) :=
    congrArg (Abelianization.of (G := FundamentalGroup X x))
      (fundamentalGroupMulEquivOfPath_symm_mk γ L)
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  obtain ⟨a, ha⟩ := hp.surjective x
  obtain ⟨b, P, hP⟩ := exists_lift hp.isCoveringMap γ ha
  have hb : p b = y := by simpa using hP 1
  obtain ⟨c, Q, hQ⟩ := exists_lift hp.isCoveringMap L hb
  have hc : p c = y := by simpa using hQ 1
  obtain ⟨d, R, hR⟩ := exists_lift hp.isCoveringMap γ.symm hc
  have h1 := hy L b c Q hQ
  have h2 := hx M a d ((P.trans Q).trans R) (apply_trans_eq (apply_trans_eq hP hQ) hR)
  -- the translate of `P` and the path `R` backwards are lifts of `γ` with the same start
  let P' : Path d (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk M)) • b) :=
    (P.map (continuous_const_smul (Abelianization.of
      (fromPath (Path.Homotopic.Quotient.mk M))))).cast h2 rfl
  have h3 := end_eq_of_lift hp.isCoveringMap R.symm P' fun t => by
    refine (hR _).trans ?_
    refine Eq.trans ?_ (hp.map_smul _).symm
    rw [hP]
    simp
  have h4 := hp.isCoveringMap.eq_of_comp_eq
    (continuous_const_smul (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk L))))
    (continuous_const_smul (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk M))))
    (funext fun e => (hq.map_smul _).trans (hp.map_smul _).symm) b (h1.symm.trans h3)
  exact (congrFun h4 e).trans (congrArg (fun z => z • e) hM.symm)

end Comparison

end General

section Line

open UnitAddCircle

/-- The abelianised fundamental group of the circle is the group of the translations by integers. -/
noncomputable def lineEquiv (x : UnitAddCircle) :
    Abelianization (FundamentalGroup UnitAddCircle x) ≃*
      Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
  ((isQuotientCoveringMap_coe.fundamentalGroupEquiv
    ⟨_, (isQuotientCoveringMap_coe.surjective x).choose_spec⟩).trans
      MulOpposite.opMulEquiv.symm).abelianizationCongr.trans Abelianization.equivOfComm.symm

/-- The action of the loop classes of the circle on the line by translations. -/
@[reducible]
noncomputable def lineAction (x : UnitAddCircle) :
    MulAction (Abelianization (FundamentalGroup UnitAddCircle x)) ℝ :=
  MulAction.compHom ℝ (lineEquiv x).toMonoidHom

attribute [local instance] lineAction

/-- The line is a covering of the circle with this group. -/
theorem isQuotientCoveringMap_line (x : UnitAddCircle) :
    IsQuotientCoveringMap ((↑) : ℝ → UnitAddCircle)
      (Abelianization (FundamentalGroup UnitAddCircle x)) :=
  isQuotientCoveringMap_coe.compHom_mulEquiv (lineEquiv x)

/-- The loops of the circle act on the line through their lifts. -/
theorem actsByLifts_line (x : UnitAddCircle) : ActsByLifts ((↑) : ℝ → UnitAddCircle) x := by
  intro L a b P hP
  let e : ((↑) : ℝ → UnitAddCircle) ⁻¹' {x} :=
    ⟨_, (isQuotientCoveringMap_coe.surjective x).choose_spec⟩
  have hp := isQuotientCoveringMap_coe
  have h := hp.unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := fromPath (Path.Homotopic.Quotient.mk L))
  have ha : (a : UnitAddCircle) = (e.1 : ℝ) := by
    rw [e.2, ← P.source, hP, L.source]
  obtain ⟨k, hk⟩ := exists_eq_add_intCast ha
  have hb : ((b - k : ℝ) : UnitAddCircle) = x := by
    rw [← L.target, ← hP, P.target, ← coe_add_intCast (b - k) k, sub_add_cancel]
  have h2 := hp.isCoveringMap.monodromy_eq_of_map_eq (ex := e) (ey := ⟨b - k, hb⟩)
    (γ := Path.Homotopic.Quotient.mk L)
    (Path.Homotopic.Quotient.mk ((P.map (continuous_sub_right (k : ℝ))).cast
      (by rw [hk, add_sub_cancel_right]) rfl))
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
      refine Eq.trans ?_ (hP t)
      exact ((coe_add_intCast (P t - k) k).symm.trans (congrArg _ (sub_add_cancel _ _))))))
  have h3 : lineEquiv x (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk L))) • e.1 =
      b - k := h.trans (congrArg Subtype.val h2)
  have h4 : ∀ (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (r s : ℝ),
      g • (r + s) = g • r + s := fun g r s => (add_assoc _ r s).symm
  refine Eq.symm ((congrArg (fun z : ℝ => lineEquiv x (Abelianization.of
    (fromPath (Path.Homotopic.Quotient.mk L))) • z) hk).trans ?_)
  rw [h4, h3, sub_add_cancel]

/-- The loop at `y` that runs once around the circle. -/
def once (y : UnitAddCircle) : Path y y where
  toFun t := y + ((t : ℝ) : UnitAddCircle)
  continuous_toFun := continuous_const.add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The class of the loop once around translates the line by `1`. -/
theorem once_smul (y : UnitAddCircle) (r : ℝ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (once y))) • r = r + 1 := by
  obtain ⟨s, hs⟩ := isQuotientCoveringMap_coe.surjective y
  have h := actsByLifts_line y (once y) s (s + 1)
    { toFun := fun t => s + t
      continuous_toFun := continuous_const.add continuous_subtype_val
      source' := by simp
      target' := by simp } fun t => by rw [← hs]; rfl
  have h4 : ∀ (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (a b : ℝ),
      g • (a + b) = g • a + b := fun g a b => (add_assoc _ a b).symm
  have h5 := h4 (lineEquiv y (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (once y)))))
    s (r - s)
  rw [add_sub_cancel] at h5
  refine h5.trans ((congrArg (· + (r - s)) h.symm).trans ?_)
  ring

end Line

end Published2.CoveringBasePoint
