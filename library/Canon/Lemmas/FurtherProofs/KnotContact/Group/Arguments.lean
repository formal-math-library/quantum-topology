/-
Arguments of maps to the circle on unions of lifted balls.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Group.BallLift
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing arguments

A map from a union of lifted balls to the circle has a continuous argument on each ball.  These
arguments fit together if they agree somewhere on any two balls that meet.

## Main results

* `Manifold3.exists_lift_of_convex`: maps from convex sets lift through covering maps.
* `Manifold3.IsBallLift.exists_argument`: gluing arguments over lifted balls.
-/

open Set Topology Metric

namespace Manifold3

/-- A map from a convex set lifts through a covering map, with a given value at a point. -/
theorem exists_lift_of_convex {E X Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace X] [TopologicalSpace Y]
    {q : Y → X} (hq : IsCoveringMap q) {B : Set E} (hB : Convex ℝ B) {w : E → X}
    (hw : ContinuousOn w B) {p : E} (hp : p ∈ B) {t : Y} (ht : q t = w p) :
    ∃ F : E → Y, ContinuousOn F B ∧ F p = t ∧ ∀ y ∈ B, q (F y) = w y := by
  classical
  let H : C(unitInterval × B, X) := ⟨fun a => w (p + (a.1 : ℝ) • ((a.2 : E) - p)),
    hw.comp_continuous (by fun_prop) fun a => hB.add_smul_sub_mem hp a.2.2 a.1.2⟩
  have H0 : ∀ b : B, H (0, b) = q (ContinuousMap.const B t b) := fun b => by
    simp [H, ht]
  let L := hq.liftHomotopy H (.const B t) H0
  have hL : ∀ a, q (L a) = H a := congrFun (hq.liftHomotopy_lifts H (.const B t) H0)
  have hLp : L (1, ⟨p, hp⟩) = t := by
    refine (hq.const_of_comp (g := fun s : unitInterval => L (s, ⟨p, hp⟩))
      (by fun_prop) (fun s s' => ?_) 1 0).trans (hq.liftHomotopy_zero H (.const B t) H0 ⟨p, hp⟩)
    simp [hL, H]
  obtain ⟨F, hF⟩ : ∃ F : E → Y, ∀ y : B, F y = L (1, y) :=
    ⟨fun y => if hy : y ∈ B then L (1, ⟨y, hy⟩) else t, fun y => dif_pos y.2⟩
  refine ⟨F, ?_, (hF ⟨p, hp⟩).trans hLp, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, show B.domRestrict F = fun y => L (1, y) from
      funext hF]
    fun_prop
  · rw [hF ⟨y, hy⟩, hL]
    simp [H]

/-- **Gluing arguments.**  A map to the circle on a union of lifted balls has an argument if it has
arguments over smaller concentric balls which agree somewhere on any two balls that meet. -/
theorem IsBallLift.exists_argument {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
    {δ : M → EuclideanSpace ℝ (Fin 3)} (hδ : IsLocalHomeomorph δ)
    {v : ι → EuclideanSpace ℝ (Fin 3)} {s' s : ℝ} (hs' : 0 ≤ s') (h : s' ≤ s)
    {σ : ι → EuclideanSpace ℝ (Fin 3) → M} (hσ : IsBallLift δ v s σ)
    (u : C(liftedUnion v s σ, Circle)) (g : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : ∀ a, ContinuousOn (g a) (closedBall (v a) s'))
    (hgu : ∀ a y (hy : y ∈ closedBall (v a) s'), Circle.exp (g a y) =
      u ⟨σ a y, apply_mem_liftedUnion a (closedBall_subset_closedBall h hy)⟩)
    (hgg : ∀ a b, (a, b) ∈ overlaps v s σ → ∃ y ∈ closedBall (v a) s' ∩ closedBall (v b) s',
      g a y = g b y) :
    ∃ k : C(liftedUnion v s σ, ℝ), ∀ x, Circle.exp (k x) = u x := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : M → Circle, ∀ x : liftedUnion v s σ, w x = u x :=
    ⟨fun x => if hx : x ∈ liftedUnion v s σ then u ⟨x, hx⟩ else 1, fun x => dif_pos x.2⟩
  have hwc : ContinuousOn w (liftedUnion v s σ) := by
    rw [continuousOn_iff_continuous_domRestrict, show (liftedUnion v s σ).domRestrict w = u from
      funext hw]
    exact u.continuous
  have hsub : ∀ a, closedBall (v a) s' ⊆ closedBall (v a) s := fun a =>
    closedBall_subset_closedBall h
  have hwg : ∀ a, ∀ y ∈ closedBall (v a) s', Circle.exp (g a y) = w (σ a y) := fun a y hy =>
    (hgu a y hy).trans (hw ⟨σ a y, _⟩).symm
  have hv : ∀ a, v a ∈ closedBall (v a) s' := fun a => mem_closedBall_self hs'
  choose F hFc hFv hF using fun a => exists_lift_of_convex Circle.isCoveringMap_exp
    (convex_closedBall (v a) s)
    (hwc.comp (hσ.continuousOn a) fun y hy => apply_mem_liftedUnion a hy) (hsub a (hv a))
    (hwg a (v a) (hv a))
  have hFg : ∀ a, EqOn (F a) (g a) (closedBall (v a) s') := fun a =>
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (convex_closedBall _ _).isPreconnected
      ((hFc a).mono (hsub a)) (hg a)
      (fun y hy => (hF a y (hsub a hy)).trans (hwg a y hy).symm) (hv a) (hFv a)
  -- where two lifted balls meet, their arguments agree
  have hFF : ∀ a b y, y ∈ closedBall (v a) s → y ∈ closedBall (v b) s → σ a y = σ b y →
      F a y = F b y := fun a b y ha hb hab => by
    have hc : IsPreconnected (closedBall (v a) s ∩ closedBall (v b) s) :=
      ((convex_closedBall _ _).inter (convex_closedBall _ _)).isPreconnected
    have hσσ : EqOn (σ a) (σ b) (closedBall (v a) s ∩ closedBall (v b) s) :=
      (T2Space.isSeparatedMap δ).eqOn_of_comp_eqOn hδ.isLocallyInjective hc
        ((hσ.continuousOn a).mono inter_subset_left) ((hσ.continuousOn b).mono inter_subset_right)
        (fun z hz => (hσ.apply_eq a hz.1).trans (hσ.apply_eq b hz.2).symm) ⟨ha, hb⟩ hab
    obtain ⟨z, hz, hzz⟩ := hgg a b ⟨y, ⟨ha, hb⟩, hab⟩
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hc ((hFc a).mono inter_subset_left)
      ((hFc b).mono inter_subset_right) (fun x hx => ?_) ⟨hsub a hz.1, hsub b hz.2⟩
      (by rw [hFg a hz.1, hFg b hz.2, hzz]) ⟨ha, hb⟩
    exact (hF a x hx.1).trans ((congrArg w (hσσ hx)).trans (hF b x hx.2).symm)
  obtain ⟨k, hk⟩ : ∃ k : liftedUnion v s σ → ℝ, ∀ a x, x.1 ∈ σ a '' closedBall (v a) s →
      k x = F a (δ x) := by
    choose a ha using fun x : liftedUnion v s σ => mem_iUnion.1 x.2
    refine ⟨fun x => F (a x) (δ x), fun b x hb => ?_⟩
    have hx : ∀ c, x.1 ∈ σ c '' closedBall (v c) s → δ x ∈ closedBall (v c) s ∧ σ c (δ x) = x := by
      rintro c ⟨y, hy, hyx⟩
      rw [← hyx, hσ.apply_eq c hy]
      exact ⟨hy, rfl⟩
    exact hFF _ _ _ (hx _ (ha x)).1 (hx _ hb).1 ((hx _ (ha x)).2.trans (hx _ hb).2.symm)
  refine ⟨⟨k, ?_⟩, fun x => ?_⟩
  · refine (locallyFinite_of_finite fun a : ι => ((↑) : liftedUnion v s σ → M) ⁻¹'
      (σ a '' closedBall (v a) s)).continuous (eq_univ_of_forall fun x => by
        simpa using mem_iUnion.1 x.2) (fun a => ?_) fun a => ?_
    · exact ((isCompact_closedBall _ _).image_of_continuousOn (hσ.continuousOn a)).isClosed.preimage
        continuous_subtype_val
    · refine ((hFc a).comp (hδ.continuous.comp continuous_subtype_val).continuousOn ?_).congr
        fun x hx => hk a x hx
      rintro x ⟨y, hy, hyx⟩
      simpa [← hyx, hσ.apply_eq a hy] using hy
  · obtain ⟨a, y, hy, hyx⟩ := mem_iUnion.1 x.2
    have hkx : k x = F a y := by rw [hk a x ⟨y, hy, hyx⟩, ← hyx, hσ.apply_eq a hy]
    exact (congrArg Circle.exp hkx).trans ((hF a y hy).trans ((congrArg w hyx).trans (hw x)))

end Manifold3
