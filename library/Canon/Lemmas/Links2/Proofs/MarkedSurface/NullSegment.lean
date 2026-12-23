/-
Null segments of the loops of a curve diagram.
-/
import Canon.Bridge.Proofs.Export.Skein.LoopPowerModel
import Canon.Lemmas.MarkedSurface.NullSegment
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains

/-!
# Null segments

The proofs on positive bases of skein algebras ask that no closed segment of a curve of a diagram is
null-homotopic.  For a diagram that consists of loops this is the official condition on each of the
loops, in the interior of the surface without the marked points.

## Main statements

* `Published2.Links.NullSegment.hasNoNullSegment_iff`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.NullSegment

/-- A segment of a curve that runs in a set is a null segment exactly when it is a loop which
contracts in this set. -/
theorem isNullSegment_iff {Y : Type*} [TopologicalSpace Y] {W : Set Y} (F : C(ℝ, W)) {s t : ℝ} :
    Canon.IsNullSegment W (fun r => (F r : Y)) s t ↔ ∃ P : Path (F s) (F s),
      (∀ u : unitInterval, P u = F (s + u * (t - s))) ∧ P.Homotopic (Path.refl (F s)) := by
  constructor
  · intro h
    by_contra! hP
    exact Export.Skein.not_isNullSegment_of_not_homotopic F hP h
  · rintro ⟨P, hP, hh⟩
    have he : F t = F s := by simpa using (hP 1).symm
    have hr := Export.Skein.runsIn_val F (Joined.refl (F s))
    have hjoin : ∀ r, Joined (F s) (F r) := fun r => ⟨(Path.segment s r).map F.continuous⟩
    refine ⟨F s, hr.mono (subset_univ _), congrArg Subtype.val he.symm, ?_⟩
    rw [← inv_inj, inv_one, ← Canon.segmentValue_swap (hr.mono (subset_univ _)),
      Canon.segmentValue_eq (hr.mono (subset_univ _)) F hjoin fun _ _ => rfl,
      ← (Canon.throughLoop_eq_one_iff (hjoin s) P).2 hh]
    refine Canon.throughLoop_congr fun u => ?_
    rw [hP]
    show F (AffineMap.lineMap s t (u : ℝ)) = _
    rw [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add, add_comm]

variable {S : Canon.MarkedSurface} (D : Canon.MarkedSurface.CurveDiagram S)

/-- A loop of a diagram as a periodic curve in the interior of the surface without the marked
points. -/
def line {i : Fin D.numCurves} (hi : D.isArc i = false) : C(ℝ, S.freePoints) where
  toFun t := ⟨D.curve i t, D.isTransverse.2.2.2.2.1 i t (by rw [hi]; trivial)⟩
  continuous_toFun := by
    have h := D.isTransverse.2.1 i
    rw [hi] at h
    exact (contMDiffOn_univ.1 h).continuous.subtype_mk _

/-- A loop of a diagram as a closed curve in the interior of the surface without the marked
points. -/
def closedCurve {i : Fin D.numCurves} (hi : D.isArc i = false) :
    C(AddCircle (1 : ℝ), S.freePoints) where
  toFun := Periodic.lift (f := line D hi) fun t => Subtype.ext (D.isTransverse.1 i hi t)
  continuous_toFun := (line D hi).continuous.quotient_liftOn' _

/-- A loop of a diagram is generic. -/
theorem isGenericLoop_closedCurve {i : Fin D.numCurves} (hi : D.isArc i = false) :
    Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp (closedCurve D hi)) := by
  obtain ⟨-, h1, h2, -, -, h3, h4, -⟩ := D.isTransverse
  replace h1 := h1 i
  replace h2 := h2 i
  replace h3 := h3 i i
  replace h4 := h4 i i i
  simp only [hi, Canon.MarkedSurface.paramDomain, Canon.MarkedSurface.innerDomain, cond_false,
    mem_univ, true_imp_iff, Canon.MarkedSurface.curveVelocityWithin,
    mfderivWithin_univ, true_and] at h1 h2 h3 h4
  have hcoe : ∀ {s t : ℝ}, (∃ m : ℤ, t = s + m) → (s : AddCircle (1 : ℝ)) = t := by
    rintro s _ ⟨m, rfl⟩
    rw [AddCircle.coe_add, left_eq_add, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  refine ⟨contMDiffOn_univ.1 h1, h2, fun a b c hab hbc => ?_, fun s t hne hst => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (h4 a b c hab hbc).imp hcoe (Or.imp hcoe hcoe)
  · exact h3 s t hst fun h => hne (hcoe h)

/-- **Null segments agree**: a diagram that consists of loops has no null segment in the proofs
exactly when none of its loops has one in the official sense, as a closed curve in the interior of
the surface without the marked points. -/
theorem hasNoNullSegment_iff (hD : ∀ i, D.isArc i = false) :
    D.HasNoNullSegment ↔ ∀ i, MarkedSurface.HasNoNullSegment (closedCurve D (hD i)) := by
  refine forall_congr' fun i => ?_
  have hs : ∀ r, r ∈ Canon.MarkedSurface.innerDomain (D.isArc i) := fun r => by
    rw [hD i]
    trivial
  refine Iff.trans ?_ (MarkedSurface.hasNoNullSegment_iff_of_isGenericLoop
    (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff S.marked.finite_toSet.isClosed) sdiff_subset
    (isGenericLoop_closedCurve D (hD i))).symm
  refine forall₄_congr fun s t hst hts => ?_
  have h := isNullSegment_iff (line D (hD i)) (s := s) (t := t)
  constructor
  · intro h1 P hP hh
    exact h1 (hs s) (hs t) (h.2 ⟨P, hP, hh⟩)
  · rintro h1 - - h2
    obtain ⟨P, hP, hh⟩ := h.1 h2
    exact h1 P hP hh

end Published2.Links.NullSegment
