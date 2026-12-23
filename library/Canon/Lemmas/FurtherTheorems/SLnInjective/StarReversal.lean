/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LocalWebs
import Canon.Lemmas.SLnSkein.Reversal

/-!
# Reversed directions are local

A set of oriented framed points that is a web near a point is one with the directions reversed.

## Main results

* `FurtherTheorems.SLnInjective.IsWebAt.reversed`: the reversed web near a point.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {V : Set (S × ℝ)}
  {T : Fin n → Set (S × ℝ)} {p : S × ℝ}

/-- The other end of an edge traversed backwards. -/
theorem one_sub_endTime_not (b : Bool) : 1 - endTime (!b) = endTime b := by
  cases b <;> simp [endTime]

/-- The star with all arcs traversed backwards. -/
def Star.reversed (s : Star A p) : Star (reverseDirection A) p where
  num := s.num
  side k := !s.side k
  arm k := backwards 1 (s.arm k)
  regular k := (s.framed k).backwards mapsTo_one_sub (uniqueDiffOn_Icc zero_lt_one)
  proj_end k := by
    rw [backwards, one_sub_endTime_not]
    exact s.proj_end k
  arm_end k k' := by
    rw [backwards, backwards, one_sub_endTime_not, one_sub_endTime_not]
    exact s.arm_end k k'
  embedded k k' t ht t' ht' he := by
    refine (s.embedded k k' _ (mapsTo_one_sub ht) _ (mapsTo_one_sub ht') he).imp
      (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨?_, ?_⟩
    · have := one_sub_endTime_not (!s.side k)
      rw [Bool.not_not] at this
      linarith [h.1]
    · have := one_sub_endTime_not (!s.side k')
      rw [Bool.not_not] at this
      linarith [h.2]
  near := by
    refine s.near.mono fun q hq x hx => ?_
    have h1 : (⋃ k, framedPoints (backwards 1 (s.arm k)) (Icc 0 1)) =
        reverseDirection (⋃ k, framedPoints (s.arm k) (Icc 0 1)) := by
      ext x
      simp only [mem_iUnion, framedPoints_backwards mapsTo_one_sub (uniqueDiffOn_Icc zero_lt_one)
        ((s.framed _).1.mdifferentiableOn (by simp))]
      simp [reverseDirection]
    rw [h1]
    exact hq ⟨x.1, -x.2.1, x.2.2⟩ hx

/-- The velocities at the centre change their sign. -/
theorem Star.velocity_reversed (s : Star A p) (k : Fin s.num) :
    @Eq (E × ℝ) (s.reversed.velocity k) (-s.velocity k) := by
  have h := curveVelocity_backwards (F := s.arm k) (a := 1) mapsTo_one_sub
    (uniqueDiffOn_Icc zero_lt_one) (endTime_mem_Icc (!s.side k))
    ((s.framed k).1.mdifferentiableOn (by simp) _ (mapsTo_one_sub (endTime_mem_Icc _)))
  rw [one_sub_endTime_not] at h
  exact h

/-- The framing at the centre does not change. -/
theorem Star.framing_reversed (s : Star A p) (k : Fin s.num) :
    @Eq (E × ℝ) (s.reversed.framing k) (s.framing k) :=
  congrArg (fun t => ((s.arm k t).2 : E × ℝ)) (one_sub_endTime_not (s.side k))

/-- A strand traversed backwards. -/
theorem Star.IsJoint.reversed {s : Star A p} (h : s.IsJoint) : s.reversed.IsJoint := by
  refine ⟨(Equiv.boolNot.bijective.comp h.bijective :), fun i j hi hj => ?_⟩
  have hi' : s.side i = false := by simpa [Star.reversed] using hi
  have hj' : s.side j = true := by simpa [Star.reversed] using hj
  have h1 := h.smooth j i hj' hi'
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) 0 :=
    contDiff_neg.contMDiff.contMDiffAt
  refine (ContMDiffAt.comp (f := fun t : ℝ => -t) 0 (by rwa [neg_zero]) h2).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  show (if t ≤ 0 then (s.arm i (1 - (1 + t))).proj else (s.arm j (1 - t)).proj) =
    if -t ≤ 0 then (s.arm j (1 + -t)).proj else (s.arm i (-t)).proj
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [if_pos ht.le, if_neg (by linarith), sub_add_cancel_left]
  · have e1 := s.proj_end i
    have e2 := s.proj_end j
    rw [hi'] at e1
    rw [hj'] at e2
    simp only [endTime] at e1 e2
    simp [e1, e2]
  · rw [if_neg ht.not_ge, if_pos (by linarith), sub_eq_add_neg]

/-- A source traversed backwards is a sink. -/
theorem Star.IsVertex.reversed {s : Star A p} (h : s.IsVertex n) : s.reversed.IsVertex n := by
  refine ⟨h.num_eq, fun k k' => congrArg (!·) (h.side_eq k k'), fun k k' hk a r ha he => ?_⟩
  refine h.direction k k' hk a (-r) ha ?_
  have h1 : @Eq (E × ℝ) (-s.velocity k) (a • -s.velocity k' + r • s.framing k') :=
    (s.velocity_reversed k).symm.trans (he.trans (congrArg₂ (fun v f : E × ℝ => a • v + r • f)
      (s.velocity_reversed k') (s.framing_reversed k')))
  have h2 : ∀ u v f : E × ℝ, -u = a • -v + r • f → u = a • v + -r • f := fun u v f h => by
    rw [← neg_neg u, h, smul_neg, neg_add, neg_neg, neg_smul]
  exact h2 _ _ _ h1

/-- **Being a web near a point does not depend on the directions.** -/
theorem IsWebAt.reversed (h : IsWebAt A V T p) : IsWebAt (reverseDirection A) V T p := by
  rcases h with ⟨h1, h2, s, h3⟩ | ⟨h1, h2, h3, s, h4⟩
  · exact Or.inl ⟨h1, h2, s.reversed, h3.imp (And.imp_right Star.IsJoint.reversed)
      (And.imp_right Star.IsVertex.reversed)⟩
  · exact Or.inr ⟨h1, h2, h3, s.reversed, h4.num_eq, fun k =>
      (h4.vertical k).imp fun r => And.imp_right (s.framing_reversed k).trans⟩

end FurtherTheorems.SLnInjective
