/-
Families of Seiberg-Witten equations on a four-manifold whose ends are put in another order.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily

/-!
# Ends in another order

If the ends of a four-manifold are put in another order, the same families are regular over them,
with the same limits.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.reorder`: families over given ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.withLimits_reorder`: fields with given limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsRegularOver.reorder`: regular families.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ κ' : Type*}
  {N : κ → SliceDatum} {N' : κ' → SliceDatum} {ε : κ → ℝ} {ε' : κ' → ℝ} {W : S.Ends N ε}
  {W' : S.Ends N' ε'} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}

/-- The perturbation of an end depends only on the end. -/
theorem Ends.endTerm_congr {k : κ} {k' : κ'} (h : W'.toEnd k' = W.toEnd k) :
    W'.endTerm k' = W.endTerm k :=
  (NeckTerm.mk.injEq ..).mpr ⟨congrArg End.toNeck h, congrArg
    (fun (e : S.End) (t : ℝ) => Real.smoothTransition (e.sign * t - 1)) h⟩

variable {f : κ' → κ} (hf : f.Bijective) (hW : ∀ k, W'.toEnd k = W.toEnd (f k))
include hf hW

/-- **Families over given ends** do not see the order of the ends. -/
theorem Family.IsOver.reorder (h : P.IsOver W) : P.IsOver W' where
  posDef := h.posDef
  exists_endTerm k := Ends.endTerm_congr (hW k) ▸ h.exists_endTerm (f k)
  isInner m hm := h.isInner m <| hf.2.forall.2 fun k => Ends.endTerm_congr (hW k) ▸ hm k
  disjoint := h.disjoint

/-- Limits at the ends in another order are limits at the ends. -/
theorem exists_heq_limits (x : ∀ k, (N' k).CriticalClass) :
    ∃ y : ∀ k, (N k).CriticalClass, ∀ k, HEq (x k) (y (f k)) := by
  have h (k) : N' k = N (f k) := congrArg (fun e : S.End => e.datum) (hW k)
  choose g hg using hf.2
  refine ⟨fun k => cast (congrArg SliceDatum.CriticalClass ((h _).trans (congrArg N (hg k))))
    (x (g k)), fun k => ?_⟩
  refine .trans ?_ (cast_heq _ _).symm
  rw [hf.1 (hg (f k))]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The fields with given limits** do not see the order of the ends. -/
theorem withLimits_reorder {x : ∀ k, (N' k).CriticalClass} {y : ∀ k, (N k).CriticalClass}
    (h : ∀ k, HEq (x k) (y (f k))) : withLimits W'.toEnd x = withLimits W.toEnd y := by
  have key (e' : κ' → S.End) (he : e' = fun k => W.toEnd (f k))
      (x : ∀ k, (e' k).datum.CriticalClass) (h : ∀ k, HEq (x k) (y (f k))) :
      withLimits e' x = withLimits W.toEnd y := by
    subst he
    obtain rfl : x = fun k => y (f k) := funext fun k => eq_of_heq (h k)
    exact ext fun _ => exists_congr fun v₀ => exists_congr fun _ => exists_congr fun R =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        (hf.2.forall (p := fun k => (W.toEnd k).IsConstantAfter v₀ (y k) R)).symm
  exact key _ (funext hW) x h

theorem Ends.ofDimension_reorder [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (p : Problem S.theory Λ Φ) (d : ℤ) {x : ∀ k, (N' k).CriticalClass}
    {y : ∀ k, (N k).CriticalClass} (h : ∀ k, HEq (x k) (y (f k))) :
    W'.ofDimension p x d = W.ofDimension p y d := by
  rw [ofDimension, ofDimension, withLimits_reorder hf hW h]

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Λ → (M → PairSpace) → Φ} {U : Set Λ} {k : ℤ}
  (ht : W'.time = W.time)
include ht

/-- **Families with regular ends** do not see the order of the ends. -/
theorem Family.HasRegularEnds.reorder (h : P.HasRegularEnds W C) : P.HasRegularEnds W' C where
  posDef := h.posDef
  hasEnds := by
    refine ⟨h.hasEnds.isAdapted.imp fun R hR k => ?_, fun {v x R} hv => ?_⟩
    · rw [hW k]
      exact hR (f k)
    · obtain ⟨y, hy⟩ := exists_heq_limits hf hW x
      refine h.hasEnds.isConstantFarOut (a := y) (R := R) (hf.2.forall.2 fun k => ?_)
      have key (e e' : S.End) (he : e' = e) (a : e'.datum.CriticalClass) (b : e.datum.CriticalClass)
          (h : HEq a b) (hv : e'.IsConstantAfter v a R) : e.IsConstantAfter v b R := by
        subst he
        exact eq_of_heq h ▸ hv
      exact key _ _ (hW k) _ _ (hy k) (hv k)
  isPerturbation_or_disjoint := h.isPerturbation_or_disjoint
  isRegular k := by
    rw [show N' k = N (f k) from congrArg (fun e : S.End => e.datum) (hW k)]
    exact h.isRegular (f k)
  keepsAllowed l v x hv := by
    have key (e' : κ' → S.End) (he : e' = fun k => W.toEnd (f k))
        (x : ∀ k, MonopoleFloer.Field (e' k).datum.Slice) (hx : IsAsymptotic e' v x)
        (hs : ∀ k, IsStationary (e' k).datum.isLocalFrameOn (e' k).datum.field
          (e' k).datum.perturbation (x k))
        (h' : ∀ k, (e' k).sign < 0 → x k ∈ (e' k).datum.allowed) (k) :
        x k ∈ (e' k).datum.allowed := by
      subst he
      let F := Equiv.ofBijective f hf
      let X (k : κ) : Type := MonopoleFloer.Field (N k).Slice
      obtain ⟨y, rfl⟩ : ∃ y : ∀ k, X k, x = fun k => y (f k) :=
        ⟨F.piCongrLeft X x, funext fun k => (F.piCongrLeft_apply_apply X x k).symm⟩
      exact h.keepsAllowed l v y hv ⟨hx.1, hf.2.forall.2 hx.2⟩ (hf.2.forall.2 hs)
        (hf.2.forall.2 h') (f k)
    exact key _ (funext hW) x
  exists_lt_time := ht ▸ h.exists_lt_time
  isCondition := h.isCondition

/-- **Regular families** do not see the order of the ends. -/
theorem Family.IsRegularOver.reorder (h : P.IsRegularOver W C U k) : P.IsRegularOver W' C U k where
  hasRegularEnds := h.hasRegularEnds.reorder hf hW ht
  isOpen := h.isOpen
  isCompact_closure := h.isCompact_closure
  isRegularTo x := by
    obtain ⟨y, hy⟩ := exists_heq_limits hf hW x
    exact withLimits_reorder hf hW hy ▸ h.isRegularTo y
  notMem_frontier x := by
    obtain ⟨y, hy⟩ := exists_heq_limits hf hW x
    rw [Ends.ofDimension_reorder hf hW (P.problem C) 0 hy]
    exact h.notMem_frontier y

end FurtherProofs.MonopoleKnot.SpincBundle
