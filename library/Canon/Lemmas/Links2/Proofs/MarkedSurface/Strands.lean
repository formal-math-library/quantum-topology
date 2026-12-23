/-
Families of strands on a marked surface and the official transverse multicurves.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Multicurve
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Strands
import Canon.Published2.MarkedSurface.TransverseMulticurve

/-!
# Strands and transverse multicurves

The state sums of the proofs run over families of strands on a marked surface: smooth paths, each
an arc between marked points or a path off the marked points, two of them being nowhere tangent.
The official notion is the transverse multicurve.

A finite family of official curves is a transverse multicurve exactly when it is a family of
strands, no curve is tangent to itself, and an unmarked point lies on at most two strands.  So the
strands of the proofs are more general in three ways: three of them may meet in one point, a loop
may be run several times, and a strand off the marked points need not close up.

## Main results

* `Published2.Links.MarkedSurface.isTransverseMulticurve_iff_strands`: the comparison;
* `Published2.Links.MarkedSurface.exists_strands`: the strands of a transverse multicurve, which
  have the same points.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon.MarkedSurface (Strands paramDomain endParam endVelocity curveVelocityWithin)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

attribute [local instance] finrank_plane

variable {S : Canon.MarkedSurface} {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}

/-- The parameters of an official curve are those of a curve of the proofs. -/
theorem domain_eq (a : Bool) : MarkedCurve.domain a = paramDomain (!a) := by
  cases a <;> simp [MarkedCurve.domain, paramDomain]

/-- The unit interval consists of parameters. -/
theorem Icc_subset_domain (a : Bool) : Icc (0 : ℝ) 1 ⊆ MarkedCurve.domain a := by
  cases a <;> simp [MarkedCurve.domain]

/-- On the unit interval the velocity of a curve is its one-sided velocity there. -/
theorem velocity_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true c.toFun t =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) :=
  DFunLike.congr_fun (mfderivWithin_subset (Icc_subset_domain _)
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    ((c.2.2.2.1 t (Icc_subset_domain _ ht)).mdifferentiableWithinAt (by simp))) (1 : ℝ)

/-- The velocity of a curve vanishes nowhere on the unit interval. -/
theorem velocity_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true c.toFun t ≠ 0 := by
  rw [velocity_eq ht]
  refine fun h => c.2.2.2.2.1 t (Icc_subset_domain _ ht) (ContinuousLinearMap.ext_ring ?_)
  exact h

/-- The parameters with a marked point are the ends of the arcs. -/
theorem mem_marked_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c.toFun t ∈ S.marked ↔ (!c.loop) = true ∧ ∃ b, t = endParam b := by
  have hmem := c.2.2.2.2.2.2
  constructor
  · intro h
    have hl : c.loop ≠ true := fun hl => hmem t (.inl hl) h
    refine ⟨by simpa using hl, ?_⟩
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨false, h0.symm⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨true, h1⟩
    exact absurd h (hmem t (.inr ⟨h0, h1⟩))
  · rintro ⟨hl, b, rfl⟩
    have hl' : c.loop = false := by simpa using hl
    have h := c.2.2.2.2.2.1 hl'
    cases b
    exacts [h.1, h.2]

/-- At an end of an arc the official outward vector is the end velocity of the proofs. -/
theorem outward_endParam_eq_endVelocity (b : Bool) :
    c.outward (endParam b) = endVelocity S c.toFun b := by
  have h := velocity_eq (c := c) (Canon.MarkedSurface.endParam_mem_paramDomain b)
  rw [endVelocity, h]
  cases b
  · exact (if_neg zero_ne_one).trans (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
  · exact (if_pos rfl).trans (neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm

/-- The end velocities are not zero. -/
theorem endVelocity_ne_zero (b : Bool) : endVelocity S c.toFun b ≠ 0 :=
  smul_ne_zero (by cases b <;> norm_num)
    (velocity_ne_zero (Canon.MarkedSurface.endParam_mem_paramDomain b))

/-- At an unmarked point of the unit interval the official strand has the velocity of the curve;
for the final parameter of a loop it is the strand with the parameter zero. -/
theorem exists_strand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : c.toFun t ∉ S.marked) :
    ∃ t' ∈ MarkedCurve.params c.loop, c.toFun t' = c.toFun t ∧
      c.outward t' = curveVelocityWithin S true c.toFun t ∧ (t ≠ 1 → t' = t) := by
  rcases eq_or_ne t 1 with rfl | h1
  · have hl : c.loop = true := by
      by_contra hl
      have hl' : c.loop = false := by simpa using hl
      exact hm (c.2.2.2.2.2.1 hl').2
    have hp : Function.Periodic c.toFun 1 := c.2.1 hl
    have h0 : c.toFun 1 = c.toFun 0 := by simpa using hp 0
    refine ⟨0, by simp [MarkedCurve.params, hl], h0.symm, ?_, fun h => absurd rfl h⟩
    have hd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c.toFun (paramDomain false) := by
      have := c.2.2.2.1
      rwa [show c.1.1 = true from hl] at this
    have e := Canon.MarkedSurface.curveVelocityWithin_add_intCast hd hp 0 1
    rw [Int.cast_one, zero_add] at e
    rw [velocity_eq ht]
    refine (if_neg zero_ne_one).trans ?_
    rw [hl]
    exact e.symm
  · refine ⟨t, ?_, rfl, ?_, fun _ => rfl⟩
    · cases hl : c.loop
      · simpa [MarkedCurve.params] using ht
      · simpa [MarkedCurve.params] using ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    · exact (if_neg h1).trans (velocity_eq ht).symm

/-- A multiple of a vector which is not zero spans the same line. -/
theorem span_eq {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {r : ℝ} (h : v = r • w) :
    Submodule.span ℝ {v} = Submodule.span ℝ {w} := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact hv (h.trans (zero_smul ℝ w))
  exact h ▸ Submodule.span_singleton_smul_eq hr.isUnit w

/-- The strands are taken at parameters of the unit interval. -/
theorem params_subset_Icc (a : Bool) : MarkedCurve.params a ⊆ Icc (0 : ℝ) 1 := by
  cases a
  · simp [MarkedCurve.params]
  · simpa [MarkedCurve.params] using Ico_subset_Icc_self

/-- At an unmarked point the outward vector of a strand is its velocity. -/
theorem outward_eq_velocity {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop)
    (hm : c.toFun t ∉ S.marked) : c.outward t = curveVelocityWithin S true c.toFun t := by
  obtain ⟨t', -, -, h, h1⟩ := exists_strand (params_subset_Icc _ ht) hm
  rwa [h1] at h
  rintro rfl
  cases hl : c.loop
  · exact hm (c.2.2.2.2.2.1 hl).2
  · simp [MarkedCurve.params, hl] at ht

open Classical in
/-- **Strands and transverse multicurves.**  A finite collection of official curves is a transverse
multicurve exactly when its members are a family of strands of the proofs, no curve is tangent to
itself at an unmarked point, and an unmarked point lies on at most two strands. -/
theorem isTransverseMulticurve_iff_strands
    (X : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))) :
    IsTransverseMulticurve X ↔
      (∃ F : Strands S X, ∀ x, F.isArc x = !x.1.loop ∧ F.curve x = x.1.toFun) ∧
      ∀ p ∉ S.marked, (∀ x t t', (x, t) ∈ multicurveStrands X p → (x, t') ∈ multicurveStrands X p →
        t ≠ t' → ∀ r : ℝ, x.1.outward t ≠ r • x.1.outward t') ∧
        (multicurveStrands X p).encard ≤ 2 := by
  constructor
  · intro h
    refine ⟨⟨⟨fun x => !x.1.loop, fun x => x.1.toFun, fun x =>
      ⟨x.1.2.2.2.1.mono (Icc_subset_domain _), fun t ht => velocity_ne_zero ht⟩,
      fun x t ht => mem_marked_iff ht, fun p hp x y s hs t ht r hsp htp hv => ?_,
      fun x y a b r hx hy hab hr hv => ?_⟩, fun x => ⟨rfl, rfl⟩⟩, fun p hp => ⟨?_, (h p).2 hp⟩⟩
    · change x.1.toFun s = p at hsp
      change y.1.toFun t = p at htp
      obtain ⟨s', hs', hsp', hsv, -⟩ := exists_strand hs (hsp ▸ hp)
      obtain ⟨t', ht', htp', htv, -⟩ := exists_strand ht (htp ▸ hp)
      by_cases he : (x, s') = (y, t')
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        refine ⟨rfl, ?_⟩
        have hv' : (1 : ℝ) • curveVelocityWithin S true x.1.toFun s =
            r • curveVelocityWithin S true x.1.toFun s := by
          rw [one_smul]
          exact hv.trans (congrArg (r • ·) (htv.symm.trans hsv))
        exact (smul_left_injective ℝ (velocity_ne_zero hs) hv').symm ▸ one_pos
      · refine absurd ?_ (((h p).1 (x, s') ⟨hs', hsp'.trans hsp⟩ (y, t') ⟨ht', htp'.trans htp⟩
          he).2 hp)
        exact span_eq (hsv ▸ velocity_ne_zero hs)
          (hsv.trans (hv.trans (congrArg (r • ·) htv.symm)))
    · change x.1.toFun (endParam a) = y.1.toFun (endParam b) at hab
      have hm := (mem_marked_iff (Canon.MarkedSurface.endParam_mem_paramDomain a)).2 ⟨hx, a, rfl⟩
      have hpar : ∀ (z : X) (d : Bool), (!z.1.loop) = true →
          endParam d ∈ MarkedCurve.params z.1.loop := fun z d hz => by
        have hz' : z.1.loop = false := by simpa using hz
        rw [hz']
        exact Canon.MarkedSurface.endParam_mem_paramDomain d
      by_contra hne
      refine ((h _).1 (x, endParam a) ⟨hpar x a hx, rfl⟩ (y, endParam b) ⟨hpar y b hy, hab.symm⟩
        fun he => hne ?_).1 hm ?_
      · obtain ⟨hxy, hab'⟩ := Prod.ext_iff.1 he
        refine ⟨hxy, ?_⟩
        cases a <;> cases b <;> simp [endParam] at hab' ⊢
      · show SameRay ℝ (x.1.outward (endParam a)) (y.1.outward (endParam b))
        rw [outward_endParam_eq_endVelocity, outward_endParam_eq_endVelocity]
        exact .inr (.inr ⟨1, r, one_pos, hr, (one_smul ℝ _).trans hv⟩)
    · intro x t t' ht ht' hne r hv
      refine ((h p).1 (x, t) ht (x, t') ht' fun he => hne (Prod.ext_iff.1 he).2).2 hp ?_
      have hne0 : (x.1.outward t : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        rw [outward_eq_velocity ht.1 (ht.2 ▸ hp)]
        exact velocity_ne_zero (params_subset_Icc _ ht.1)
      exact span_eq hne0 hv
  · rintro ⟨⟨F, hF⟩, hX⟩ p
    refine ⟨fun ⟨x, s⟩ hs ⟨y, t⟩ ht hne => ⟨fun hp hray => hne ?_, fun hp hspan => ?_⟩,
      fun hp => (hX p hp).2⟩
    · obtain ⟨hx, a, rfl⟩ := (mem_marked_iff (params_subset_Icc _ hs.1)).1 (hs.2 ▸ hp)
      obtain ⟨hy, b, rfl⟩ := (mem_marked_iff (params_subset_Icc _ ht.1)).1 (ht.2 ▸ hp)
      replace hray : SameRay ℝ (endVelocity S x.1.toFun a) (endVelocity S y.1.toFun b) := by
        rw [← outward_endParam_eq_endVelocity, ← outward_endParam_eq_endVelocity]
        exact hray
      obtain ⟨r, hr, hv⟩ := hray.exists_pos_right (endVelocity_ne_zero a) (endVelocity_ne_zero b)
      have h := F.end_unique x y a b r ((hF x).1.trans hx) ((hF y).1.trans hy)
        (by rw [(hF x).2, (hF y).2]; exact hs.2.trans ht.2.symm) hr
        (by rw [(hF x).2, (hF y).2]; exact hv)
      rw [h.1, h.2]
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
        (hspan ▸ Submodule.mem_span_singleton_self (x.1.outward s))
      have h := F.isSeparatedAt p hp x y s (params_subset_Icc _ hs.1) t (params_subset_Icc _ ht.1) r
        (by rw [(hF x).2]; exact hs.2) (by rw [(hF y).2]; exact ht.2) (by
          rw [(hF x).2, (hF y).2, ← outward_eq_velocity hs.1 (hs.2 ▸ hp),
            ← outward_eq_velocity ht.1 (ht.2 ▸ hp)]
          exact hr.symm)
      obtain rfl := h.1
      exact (hX p hp).1 x s t hs ht (fun e => hne (e ▸ rfl)) r hr.symm

/-- An official curve takes all its values on the unit interval. -/
theorem image_Icc (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) :
    c.toFun '' Icc 0 1 = range c.toFun := by
  cases hl : c.loop
  · refine (image_subset_range _ _).antisymm (range_subset_iff.2 fun t => ?_)
    rw [show c.toFun t = c.toFun (projIcc 0 1 zero_le_one t) from c.2.2.1 hl t]
    exact mem_image_of_mem _ (projIcc 0 1 zero_le_one t).2
  · simpa using (show Function.Periodic c.toFun 1 from c.2.1 hl).image_Icc one_pos 0

open Classical in
/-- **The strands of a transverse multicurve.**  The curves of an official transverse multicurve are
a family of strands of the proofs, which covers the drawing of the multicurve. -/
theorem exists_strands (X : TransverseMulticurve (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ F : Strands S X.curves, (∀ x, F.isArc x = !x.1.loop ∧ F.curve x = x.1.toFun) ∧
      F.image = X.drawing := by
  obtain ⟨F, hF⟩ := ((isTransverseMulticurve_iff_strands X.curves).1 X.transverse).1
  refine ⟨F, hF, ?_⟩
  have h : F.image = ⋃ x : X.curves, range x.1.toFun :=
    iUnion_congr fun x => by rw [(hF x).2, image_Icc]
  rw [h]
  ext p
  simp only [TransverseMulticurve.drawing, mem_iUnion]
  exact ⟨fun ⟨x, hx⟩ => ⟨x.1, Multiset.coe_mem, hx⟩, fun ⟨c, hc, hp⟩ =>
    ⟨X.curves.mkToType c ⟨0, Multiset.count_pos.2 hc⟩, hp⟩⟩

end Published2.Links.MarkedSurface
