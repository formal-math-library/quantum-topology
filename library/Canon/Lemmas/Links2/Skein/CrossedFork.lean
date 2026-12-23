/-
Two arcs of the half-plane which leave one marked point and cross once.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.CrossArcs
import Canon.Skein.MulticurveLink
import Mathlib.Topology.Separation.Connected

/-!
# Two crossed arcs from a boundary point

In the closed half-plane `{x | 0 ≤ x 0}` the boundary points `(0, 0)` and `(0, ±3)` are marked.
The two arcs `t ↦ (t (1 - t), ± t (1 - 4 t))` leave the origin, cross once, at the parameter
`1 / 4`, and end at the other two marked points.  They carry a link, in which the arc that leaves
the origin below the axis passes over the other one, at the origin and at the crossing.

## Main definitions and results

* `Published2.CrossedFork.link`: the link.
* `Published2.CrossedFork.mem_strands_origin`: its ends at the origin.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.CrossedFork

open Skein Skein.HomotopicMulticurves

noncomputable section

/-- The model vector space of the half-plane is a plane. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The side of the axis to which an arc leaves the origin: the arc `true` leaves it downwards. -/
def side (b : Bool) : ℝ := if b then -1 else 1

/-- The square of a side is one. -/
theorem side_mul_self (b : Bool) : side b * side b = 1 := by
  cases b <;> norm_num [side]

/-- The points of an arc, as points of the plane. -/
def point (b : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (t * (1 - t)) • !₂[1, 0] + (side b * (t * (1 - 4 * t))) • !₂[0, 1]

/-- The velocity of an arc. -/
def velocity (b : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - 2 * t) • !₂[1, 0] + (side b * (1 - 8 * t)) • !₂[0, 1]

/-- The coordinates of a point of an arc. -/
theorem point_apply (b : Bool) (t : ℝ) :
    point b t 0 = t * (1 - t) ∧ point b t 1 = side b * (t * (1 - 4 * t)) := by
  simp [point]

/-- The coordinates of the velocity. -/
theorem velocity_apply (b : Bool) (t : ℝ) :
    velocity b t 0 = 1 - 2 * t ∧ velocity b t 1 = side b * (1 - 8 * t) := by
  simp [velocity]

/-- The velocity does not vanish. -/
theorem velocity_ne_zero (b : Bool) (t : ℝ) : velocity b t ≠ 0 := fun h => by
  have h0 := (velocity_apply b t).1
  have h1 := (velocity_apply b t).2
  rw [h] at h0 h1
  have h2 := side_mul_self b
  have h3 : side b * (side b * (1 - 8 * t)) = 0 := by rw [← h1]; simp
  rw [← mul_assoc, h2] at h3
  simp at h0
  linarith

/-- The points of an arc depend smoothly on the parameter. -/
theorem contDiff_point (b : Bool) : ContDiff ℝ ∞ (point b) :=
  ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_id.mul (contDiff_const.sub
      (contDiff_const.mul contDiff_id)))).smul contDiff_const)

/-- The velocity is the derivative. -/
theorem hasDerivAt_point (b : Bool) (t : ℝ) : HasDerivAt (point b) (velocity b t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => side b * (t * (1 - 4 * t))) (side b * (1 - 8 * t)) t :=
    (((hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul 4).const_sub 1)).const_mul
      (side b)).congr_deriv (by ring)
  exact (h1.smul_const _).add (h2.smul_const _)

/-- The marked points: the boundary points with the second coordinates `0`, `3` and `-3`. -/
def marked : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 3 ∨ x.val 1 = -3)}

/-- The path of an arc, constant outside `[0, 1]`. -/
def path (b : Bool) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨point b (projIcc (0 : ℝ) 1 zero_le_one t), by
    have h := (projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [(point_apply b _).1]
    exact mul_nonneg h.1 (sub_nonneg.2 h.2)⟩

/-- The points of the path. -/
theorem path_val (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (path b t).val = point b t := by
  simp [path, projIcc_of_mem zero_le_one ht]

/-- The derivative of the path. -/
theorem hasMFDerivWithinAt_path (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (path b) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (velocity b t)) := by
  refine ⟨(Continuous.subtype_mk ((contDiff_point b).continuous.comp
    (continuous_subtype_val.comp continuous_projIcc)) _).continuousWithinAt, ?_⟩
  have h := (hasDerivAt_point b t).hasFDerivAt.hasFDerivWithinAt (s := Icc 0 1)
  have h' : HasFDerivWithinAt (fun u => (path b u).val) (ContinuousLinearMap.toSpanSingleton ℝ
      (velocity b t)) (Icc 0 1) t :=
    HasFDerivWithinAt.congr h (fun u hu => path_val b hu) (path_val b ht)
  exact h'.mono fun u hu => hu.1

/-- The path is smooth. -/
theorem contMDiffOn_path (b : Bool) : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (path b) (Icc 0 1) := by
  refine (((𝓡∂ 2).contMDiffOn_symm).comp (contDiff_point b).contMDiff.contMDiffOn
    fun t ht => ?_).congr fun t ht => ?_
  · exact ⟨path b t, path_val b ht⟩
  · show path b t = (𝓡∂ 2).symm (point b t)
    rw [← path_val b ht]
    exact ((𝓡∂ 2).left_inv (path b t)).symm

/-- The velocity of the path. -/
theorem mfderivWithin_path (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (path b) (Icc 0 1) t (1 : ℝ) = velocity b t := by
  rw [(hasMFDerivWithinAt_path b ht).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  exact one_smul ℝ (velocity b t)

/-- Of the points of the path exactly the two ends lie on the boundary, and these are marked. -/
theorem path_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((path b t).val 0 = 0 ↔ t = 0 ∨ t = 1) ∧ (path b t ∈ marked ↔ t = 0 ∨ t = 1) := by
  have h0 : (path b t).val 0 = 0 ↔ t = 0 ∨ t = 1 := by
    rw [path_val b ht, (point_apply b t).1, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  refine ⟨h0, fun h => h0.1 h.1, fun h => ⟨h0.2 h, ?_⟩⟩
  rw [path_val b ht, (point_apply b t).2]
  rcases h with rfl | rfl
  · exact Or.inl (by ring)
  · refine Or.inr ?_
    cases b
    · exact Or.inr (by norm_num [side])
    · exact Or.inl (by norm_num [side])

/-- The path as an arc. -/
def arc (b : Bool) : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked :=
  ⟨(false, path b), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
    · simp [path, projIcc_val]
    · exact contMDiffOn_path b
    · intro t ht h
      refine velocity_ne_zero b t ((mfderivWithin_path b ht).symm.trans ?_)
      change mfderivWithin _ _ _ (Icc 0 1) t = 0 at h
      rw [h]
      rfl
    · exact (path_mem b (left_mem_Icc.2 zero_le_one)).2.2 (Or.inl rfl)
    · exact (path_mem b (right_mem_Icc.2 zero_le_one)).2.2 (Or.inr rfl)
    · rintro t (h | ht) hm
      · exact Bool.false_ne_true h
      · rcases (path_mem b (Ioo_subset_Icc_self ht)).2.1 hm with h | h
        exacts [ht.1.ne' h, ht.2.ne h]⟩

/-- The points of an arc. -/
theorem arc_apply (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((arc b).toFun t).val = point b t :=
  path_val b ht

/-- The vector along which an arc leaves. -/
theorem outward_arc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arc b).outward t = if t = 1 then -velocity b t else velocity b t := by
  have key : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (arc b).toFun (MarkedCurve.domain (arc b).loop) t
      (1 : ℝ) = velocity b t :=
    mfderivWithin_path b ht
  by_cases h1 : t = 1
  · rw [if_pos h1]
    exact (if_pos h1).trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v) key)
  · rw [if_neg h1]
    exact (if_neg h1).trans key

/-- The arcs are different. -/
theorem arc_ne : arc true ≠ arc false := fun e => by
  have h := congrArg (fun c : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked =>
    (c.toFun 1).val 1) e
  simp only [arc_apply _ (right_mem_Icc.2 zero_le_one), (point_apply _ _).2] at h
  norm_num [side] at h

/-- The arcs meet at the origin and at the crossing. -/
theorem eq_of_arc_eq {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (arc true).toFun t = (arc false).toFun u) : t = u ∧ (t = 0 ∨ t = 1 / 4) := by
  have h' := congrArg Subtype.val h
  rw [arc_apply _ ht, arc_apply _ hu] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp only [(point_apply _ _).1, (point_apply _ _).2, side] at h0 h1
  have h2 : (t - u) * (1 - t - u) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · obtain rfl : t = u := by linarith
    refine ⟨rfl, ?_⟩
    have h4 : t * (1 - 4 * t) = 0 := by simp at h1; linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  · exfalso
    obtain rfl : u = 1 - t := by linarith
    simp at h1
    nlinarith [sq_nonneg (t - 1 / 2)]

/-- An arc does not meet itself. -/
theorem injOn_arc (b : Bool) : InjOn (arc b).toFun (Icc 0 1) := by
  intro t ht u hu h
  have h' := congrArg Subtype.val h
  rw [arc_apply _ ht, arc_apply _ hu] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => side b * v 1) h'
  simp only [(point_apply _ _).1, (point_apply _ _).2, ← mul_assoc, side_mul_self] at h0 h1
  linarith

/-- The two arcs leave the origin along different rays and cross with different tangent lines. -/
theorem outward_ne {t : ℝ} (h : t = 0 ∨ t = 1 / 4) :
    ¬SameRay ℝ ((arc true).outward t) ((arc false).outward t) ∧
      Submodule.span ℝ {(arc true).outward t} ≠ Submodule.span ℝ {(arc false).outward t} := by
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    rcases h with rfl | rfl <;> constructor <;> norm_num
  have h1 : t ≠ 1 := by
    rcases h with rfl | rfl <;> norm_num
  rw [outward_arc _ ht, outward_arc _ ht, if_neg h1, if_neg h1]
  have key : ∀ c : ℝ, c • velocity false t = velocity true t → False := by
    intro c e
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    simp only [PiLp.smul_apply, (velocity_apply _ _).1, (velocity_apply _ _).2, smul_eq_mul,
      side] at h0 h1
    rcases h with rfl | rfl <;> norm_num at h0 h1 <;> linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, -, hc⟩ := h.symm.exists_nonneg_left (velocity_ne_zero _ _)
    exact key c hc
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self (velocity true t))
    exact key c hc

open Classical in
/-- The two arcs form a transverse multicurve. -/
theorem transverse : IsTransverseMulticurve
    ({arc true, arc false} : Multiset (MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked)) := by
  intro p
  have hinj := CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => le_trans (encard_le_encard_of_injOn
    (t := ({arc true, arc false} : Set _)) (fun s _ => CrossArcs.eq_or_eq_of_pair s.1) hinj)
    (le_of_eq (encard_pair arc_ne))⟩
  have key : ∀ {x y : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked} {t u : ℝ}, x = arc true →
      y = arc false → t ∈ MarkedCurve.params x.loop → u ∈ MarkedCurve.params y.loop →
      x.toFun t = p → y.toFun u = p → ¬SameRay ℝ (x.outward t) (y.outward u) ∧
        Submodule.span ℝ {x.outward t} ≠ Submodule.span ℝ {y.outward u} := by
    intro x y t u hx hy ht hu htp hup
    subst hx hy
    obtain ⟨rfl, h⟩ := eq_of_arc_eq ht hu (htp.trans hup.symm)
    exact outward_ne h
  have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
  rcases CrossArcs.eq_or_eq_of_pair s.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair s'.1 with e' | e'
  · exact absurd (e.trans e'.symm) hdiff
  · have h := key e e' hs.1 hs'.1 hs.2 hs'.2
    exact ⟨fun _ => h.1, fun _ => h.2⟩
  · have h := key e' e hs'.1 hs.1 hs'.2 hs.2
    exact ⟨fun _ h' => h.1 h'.symm, fun _ => h.2.symm⟩
  · exact absurd (e.trans e'.symm) hdiff

open Classical in
/-- The link on the two arcs in which the arc `true` passes over the arc `false`, both at the
origin and at the crossing. -/
def link : MulticurveLink (𝓡∂ 2) marked where
  curves := {arc true, arc false}
  transverse := transverse
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    (b.1.1 = arc true → a.1.1 = arc true)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : b.1.1 = arc true → a.1.1 = arc true
    · exact Or.inl ⟨⟨p, ha, hb⟩, h⟩
    · push Not at h
      exact Or.inr ⟨⟨p, hb, ha⟩, fun _ => h.1⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, fun h => h₁ (h₂ h)⟩
  over_antisymm p hp a ha b hb h₁ h₂ := by
    refine CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) p ha hb ?_
    rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
    · exact e.trans e'.symm
    · exact e.trans (h₂.2 e).symm
    · exact (h₁.2 e').trans e'.symm
    · exact e.trans e'.symm

/-- There are finitely many marked points. -/
theorem finite_marked : marked.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => x.val 1) (({0, 3, -3} : Set ℝ).toFinite.subset ?_)
    fun x hx y hy h => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [hx.1.trans hy.1.symm, h]

/-- The marked points are isolated. -/
theorem isTotallyDisconnected_marked : IsTotallyDisconnected marked := by
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact fun t ht hp => not_nontrivial_iff.1 fun hn =>
    IsPreconnected.infinite_of_nontrivial hp hn (finite_marked.subset ht)

/-- The curves of the link meet the boundary of the half-plane exactly in the marked points. -/
theorem mem_boundary_iff {x : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked}
    (hx : x ∈ link.curves) (t : ℝ) :
    x.toFun t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.toFun t ∈ marked := by
  have key : ∀ b, (arc b).toFun t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
      (arc b).toFun t ∈ marked := fun b => by
    rw [show (arc b).toFun t = path b (projIcc (0 : ℝ) 1 zero_le_one t) from (arc b).2.2.1 rfl t]
    have h := path_mem b (projIcc (0 : ℝ) 1 zero_le_one t).2
    exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).trans (h.1.trans h.2.symm)
  have hx' : x ∈ ({arc true, arc false} : Multiset _) := hx
  rcases Multiset.mem_cons.1 hx' with rfl | hx'
  · exact key true
  · rw [Multiset.mem_singleton.1 hx']
    exact key false

/-- The origin. -/
def origin : EuclideanHalfSpace 2 := (arc true).toFun 0

/-- The arcs leave the origin. -/
theorem arc_zero (b : Bool) : (arc b).toFun 0 = origin := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [origin, arc_apply _ (left_mem_Icc.2 zero_le_one), arc_apply _ (left_mem_Icc.2 zero_le_one)]
  fin_cases i <;> simp [(point_apply _ _).1, (point_apply _ _).2]

/-- The origin is marked. -/
theorem origin_mem : origin ∈ marked :=
  (path_mem true (left_mem_Icc.2 zero_le_one)).2.2 (Or.inl rfl)

open Classical in
/-- The strands at the origin are the starts of the two arcs. -/
theorem mem_strands_origin {x : link.curves × ℝ} :
    x ∈ multicurveStrands link.curves origin ↔ x.2 = 0 := by
  have key : ∀ (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (arc b).toFun t = origin → t = 0 :=
    fun b t ht h => injOn_arc b ht (left_mem_Icc.2 zero_le_one) (h.trans (arc_zero b).symm)
  rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e <;>
    refine ⟨fun h => key _ x.2 (show x.2 ∈ MarkedCurve.params (arc _).loop from e ▸ h.1) (e ▸ h.2),
      fun h => ⟨?_, ?_⟩⟩
      <;> rw [e, h]
  all_goals first | exact arc_zero _ | exact left_mem_Icc.2 zero_le_one

end

end Published2.CrossedFork
