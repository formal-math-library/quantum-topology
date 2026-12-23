/-
The twice twisted positive double of the trefoil has the diagram code.
-/
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.TrefoilDouble.Meetings

/-!
# The drawing of the double

Every twice twisted positive Whitehead double of the trefoil is isotopic to the drawn pattern in a
thin tube along the blackboard framing of a projection of the trefoil, whose vertical projection
has the code `Knot.TrefoilDouble.code`.

* `Knot.TrefoilDouble.isDiagramOfSphere_code`: the code is a diagram of every such double.
-/

open scoped Manifold ContDiff
open Real Diagram

namespace Knot.TrefoilDouble

variable {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {Dg : PlaneDiagram 1} {p : Fin 6 → ℝ} {η δ ε m k : ℝ} {F : Fin 6 → Fin 2 → Fin 2 → ℝ}

/-- The horizontal part of a point of the blackboard tube lies on a parallel. -/
theorem tube_apply_eq (hD : Dg.IsProjectionOf M) (a b t : ℝ) :
    (M 0 t + a • leftNormal (deriv (M 0) t) + b • EuclideanSpace.single 2 1) =
      !₂[parallel (Dg 0) a t 0, parallel (Dg 0) a t 1, M 0 t 2 + b] := by
  have hM := ((M.contDiff 0).differentiable (by simp) t).hasDerivAt
  have hfun : ∀ u, Dg 0 u = !₂[M 0 u 0, M 0 u 1] := fun u => by
    rw [hD.1 0 u]
    rfl
  have hder : HasDerivAt (Dg 0) !₂[deriv (M 0) t 0, deriv (M 0) t 1] t := by
    refine hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i <;>
      refine ((hasDerivAt_euclidean_iff.1 hM _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ?_)) <;>
      simp [hfun u]
  ext i
  fin_cases i <;> simp [parallel, hder.deriv, hfun t]

/-- The velocities of the plane curve at two parameters over one point of the circle with one
level form a pair with the sign of the velocities of the pattern. -/
theorem planeDet_pos_of_pattern (hF : IsFrame p δ m k) (hε : 0 < ε) (hεη : ε ≤ η)
    (hη : ∀ l t, |l| ≤ η → 0 < planeDet (deriv (parallel (Dg 0) l) t) (quarter (deriv (Dg 0) t)))
    {s t : ℝ} {n : ℤ} (hsw : swing s - swing t = n * (2 * π)) (hlev : level s = level t)
    (h : 0 < 101 * π / 100 * cos s * deriv level t - deriv level s * (101 * π / 100 * cos t)) :
    planeCurve (Dg 0) ε m k s = planeCurve (Dg 0) ε m k t ∧
      0 < planeDet (deriv (planeCurve (Dg 0) ε m k) s) (deriv (planeCurve (Dg 0) ε m k) t) := by
  have hk := hF.abs_lt_one
  have hpos : position m k s = position m k t + n * (2 * π) := by
    rw [position, position, show swing s = swing t + n * (2 * π) by linarith, squeeze_add_int_mul]
    ring
  have hpar := parallel_periodic (Dg.periodic 0) (ε * level t)
  have hdpar : Function.Periodic (deriv (parallel (Dg 0) (ε * level t))) (2 * π) := fun u => by
    rw [← deriv_comp_add_const, funext hpar]
  have hd : Function.Periodic (deriv (Dg 0)) (2 * π) := fun u => by
    rw [← deriv_comp_add_const, funext (Dg.periodic 0)]
  refine ⟨by rw [planeCurve, planeCurve, hlev, hpos, hpar.int_mul n], ?_⟩
  rw [(hasDerivAt_planeCurve (Dg.contDiff 0) ε m hk s).deriv,
    (hasDerivAt_planeCurve (Dg.contDiff 0) ε m hk t).deriv, hlev, hpos, hdpar.int_mul n,
    hd.int_mul n, positionSpeed, positionSpeed, deriv_squeeze_congr hk hsw]
  set A := deriv (parallel (Dg 0) (ε * level t)) (position m k t)
  set Q := quarter (deriv (Dg 0) (position m k t))
  set g := deriv (squeeze k) (swing t)
  have hA : 0 < planeDet A Q := hη _ _ (by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le (abs_level_le t)).trans hεη)
  have hg : 0 < g := deriv_squeeze_pos hk _
  calc (0 : ℝ) < g * ε * (101 * π / 100 * cos s * deriv level t -
      deriv level s * (101 * π / 100 * cos t)) * planeDet A Q :=
        mul_pos (mul_pos (mul_pos hg hε) h) hA
    _ = _ := by simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The crossings over the crossings of the trefoil: the upper strand and the sign. -/
theorem meeting_spec (hT : IsDrawnTrefoil M Dg p)
    (hG : IsParallelGrid (Dg 0) (fun t => M 0 t 2) η δ) (hk : |k| < 1) (hε : 0 < ε) (hεη : ε ≤ η)
    (hF : IsMeetings (Dg 0) p ε δ m k F) {j : Fin 6} (hj : j.val % 2 = 0) (a b : Fin 2) :
    M 0 (position m k (F (j + 3) b a)) 2 + ε * height (F (j + 3) b a) <
        M 0 (position m k (F j a b)) 2 + ε * height (F j a b) ∧
      (a = b → 0 < planeDet (deriv (planeCurve (Dg 0) ε m k) (F j a b))
        (deriv (planeCurve (Dg 0) ε m k) (F (j + 3) b a))) ∧
      (a ≠ b → planeDet (deriv (planeCurve (Dg 0) ε m k) (F j a b))
        (deriv (planeCurve (Dg 0) ε m k) (F (j + 3) b a)) < 0) := by
  obtain ⟨ha, ha', -⟩ := hF.on_arm j a b
  obtain ⟨hb, hb', -⟩ := hF.on_arm (j + 3) b a
  obtain ⟨la, za, da⟩ := values_arm a ha ha'
  obtain ⟨lb, zb, db⟩ := values_arm b hb hb'
  refine ⟨?_, ?_⟩
  · rw [za, zb, mul_zero, add_zero, add_zero]
    exact (hG.height _ _ (hT.double j).symm _ _ (hF.mem_window _ _ _) (hF.mem_window _ _ _)).2
      (hT.height_lt j hj)
  have hlev : ∀ c, |ε * level c| ≤ η := fun c => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le (abs_level_le c)).trans hεη
  have hdet := hG.planeDet_pos _ _ (hT.double j) _ _ _ _ (hlev (F j a b)) (hlev (F (j + 3) b a))
    (hF.mem_window j a b) (hF.mem_window (j + 3) b a)
  have hdet' := (pos_iff_pos_of_mul_pos hdet).2 (hT.planeDet_pos j hj)
  rw [(hasDerivAt_planeCurve (Dg.contDiff 0) ε m hk _).deriv,
    (hasDerivAt_planeCurve (Dg.contDiff 0) ε m hk _).deriv, da, db, mul_zero, zero_smul, zero_smul,
    add_zero, add_zero]
  set A := deriv (parallel (Dg 0) (ε * level (F j a b))) (position m k (F j a b))
  set B := deriv (parallel (Dg 0) (ε * level (F (j + 3) b a))) (position m k (F (j + 3) b a))
  set c := deriv (squeeze k) (swing (F j a b)) * (101 * π / 100) *
    (deriv (squeeze k) (swing (F (j + 3) b a)) * (101 * π / 100)) * planeDet A B
  have hc : 0 < c := mul_pos (mul_pos (mul_pos (deriv_squeeze_pos hk _) (by positivity))
    (mul_pos (deriv_squeeze_pos hk _) (by positivity))) hdet'
  have hval : planeDet (positionSpeed k (F j a b) • A) (positionSpeed k (F (j + 3) b a) • B) =
      c * (cos (F j a b) * cos (F (j + 3) b a)) := by
    simp only [c, planeDet, positionSpeed, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hval]
  constructor
  · rintro rfl
    refine mul_pos hc ?_
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals simp [armSign] at ha' hb' ⊢; nlinarith
  · intro hab
    refine mul_neg_of_pos_of_neg hc ?_
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    all_goals simp [armSign] at ha' hb' ⊢; nlinarith

/-- **The code is a diagram of every twice twisted positive double of the trefoil.** -/
theorem isDiagramOfSphere_code (h : Int.gcd 2 3 = 1)
    {D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) :
    code.IsDiagramOfSphere direction D := by
  obtain ⟨M, Dg, p, hiso, hT⟩ := exists_drawnTrefoil h
  have hne : ∀ a b, IsDoubleParam (Dg 0) a b → M 0 a 2 ≠ M 0 b 2 := fun a b hab => by
    obtain ⟨he, hne⟩ := (isDoubleParam_iff Dg a b).1 hab
    rcases hT.projection.height_lt_or he hne with ⟨-, hlt⟩ | ⟨-, hlt⟩
    · exact hlt.ne'
    · exact hlt.ne
  obtain ⟨η₁, δ, hG⟩ := Dg.exists_isParallelGrid (z := fun t => M 0 t 2)
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (M.contDiff 0).continuous)
    (fun t => by simp only [M.periodic 0 t]) hne
  obtain ⟨η₂, hη₂, hdet⟩ := exists_pos_planeDet_parallel_quarter (Dg.contDiff 0) (Dg.periodic 0)
    (Dg.deriv_ne_zero 0)
  obtain ⟨η₃, hη₃, htube⟩ := IsSatelliteLink.exists_blackboard_tube hT.projection
  obtain ⟨ε, hε, hε₁, hε₂, hε₃⟩ : ∃ ε > 0, ε ≤ η₁ ∧ ε ≤ η₂ ∧ ε ≤ η₃ :=
    ⟨min η₁ (min η₂ η₃), lt_min hG.ε_pos (lt_min hη₂ hη₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨m, k, hframe⟩ := exists_frame hT hG
  obtain ⟨F, hF⟩ := exists_meetings hT hG hframe hε hε₁
  have hk := hframe.abs_lt_one
  obtain ⟨C, hC, hDC⟩ := htube ε hε hε₃ (hD.isSatelliteLink_drawn m hk) hiso
  refine ⟨C, hDC, ?_⟩
  set cv := planeCurve (Dg 0) ε m k with hcv
  have hC' : ∀ s, C 0 s = !₂[cv s 0, cv s 1,
      M 0 (position m k s) 2 + ε * height s] := fun s => by
    rw [hC, hT.writhe_eq, Tube.twistMap_neg_twistMap, re_drawn, im_drawn]
    exact tube_apply_eq hT.projection _ _ _
  have hcd : ∀ (i : Fin 2) s, HasDerivAt (fun u => cv u i) (deriv cv s i) s := fun i s =>
    hasDerivAt_euclidean_iff.1
      (hasDerivAt_planeCurve (Dg.contDiff 0) ε m hk s).differentiableAt.hasDerivAt i
  obtain ⟨hmono, hspan⟩ := hF.strictMono_params
  have hsame : ∀ {s x : ℝ}, (∃ i : ℤ, s - x = i * (2 * π)) → sin s = sin x ∧ cos s = cos x := by
    rintro s x ⟨i, hi⟩
    rw [show s = x + i * (2 * π) by linarith]
    exact ⟨sin_add_int_mul_two_pi x i, cos_add_int_mul_two_pi x i⟩
  have hcases : ∀ i, isUpper i = true →
      (params F i, params F (partner i)) ∈ overPairs ∧ isPositive i = true ∨ ∃ j a b,
        j.val % 2 = 0 ∧ params F i = F j a b ∧ params F (partner i) = F (j + 3) b a ∧
          isPositive i = decide (a = b) := by
    intro i hi
    rcases exists_of_isUpper i hi with hi' | ⟨j, a, b, hj, rfl⟩
    · exact Or.inl ⟨overPairs_eq_map F ▸ List.mem_map_of_mem hi', (extra_spec i hi').2⟩
    · exact Or.inr ⟨j, a, b, hj, params_passageIndex F j a b,
        by rw [(passageIndex_spec j a b).1, params_passageIndex], (passageIndex_spec j a b).2.2⟩
  have hmap : ∀ q ∈ overPairs, ∃ i, params F i = q.1 ∧ params F (partner i) = q.2 := fun q hq => by
    rw [overPairs_eq_map F, List.mem_map] at hq
    obtain ⟨i, -, rfl⟩ := hq
    exact ⟨i, rfl, rfl⟩
  have hxy : ∀ i, isUpper i = true → cv (params F i) = cv (params F (partner i)) := fun i hi => by
    rcases hcases i hi with ⟨hq, -⟩ | ⟨j, a, b, -, e1, e2, -⟩
    · obtain ⟨⟨n, hn⟩, hl, -, hd⟩ := overPairs_spec _ hq
      exact (planeDet_pos_of_pattern hframe hε hε₂ hdet hn hl hd).1
    · rw [e1, e2]
      exact hF.apply_eq j a b
  refine PD.isDiagramOf_of_slots C (x := fun s => cv s 0) (y := fun s => cv s 1)
    (z := fun s => M 0 (position m k s) 2 + ε * height s)
    (dx := fun s => deriv cv s 0) (dy := fun s => deriv cv s 1) hC' (hcd 0) (hcd 1) ?_ hmono hspan
    (τ := partner) (fun i => (partner_spec i).1) ?_ (ov := isUpper) (sgn := isPositive)
    (fun i => (partner_spec i).2.1) (fun i => (partner_spec i).2.2)
    (fun i hi => ⟨congrArg (fun v => v.ofLp 0) (hxy i hi),
      congrArg (fun v => v.ofLp 1) (hxy i hi)⟩)
    ?_ ?_ (slot := dartIndex) dartIndex_spec.1
    (fun c => (dartIndex_spec.2 c).1) (fun c => (dartIndex_spec.2 c).2.1)
    (fun c => (dartIndex_spec.2 c).2.2) eq_of_dartIndex_eq exists_dartIndex_eq dartIndex_edge rfl
    (by decide)
  · intro s
    by_contra hzero
    push Not at hzero
    exact planeCurve_deriv_ne_zero (Dg.contDiff 0) hε hε₂ hdet m hk s
      (by ext i; fin_cases i <;> simp [← hcv, hzero.1, hzero.2])
  · intro s t hx hy hst
    have he : cv s = cv t := by ext i; fin_cases i <;> assumption
    rcases hF.exists_eq s t he fun hi => hst (hsame hi) with
      ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, a, b, h1, h2⟩
    · obtain ⟨i, e1, e2⟩ := hmap q hq
      exact ⟨i, e1 ▸ hsame h1, e2 ▸ hsame h2⟩
    · obtain ⟨i, e1, e2⟩ := hmap q hq
      refine ⟨partner i, e2 ▸ hsame h1, ?_⟩
      rw [(partner_spec i).1]
      exact e1 ▸ hsame h2
    · refine ⟨passageIndex j a b, ?_⟩
      rw [(passageIndex_spec j a b).1, params_passageIndex, params_passageIndex]
      exact ⟨hsame h1, hsame h2⟩
  · intro i hi
    rcases hcases i hi with ⟨hq, -⟩ | ⟨j, a, b, hj, e1, e2, -⟩
    · obtain ⟨⟨n, hn⟩, -, hh, -⟩ := overPairs_spec _ hq
      have hpos : position m k (params F i) =
          position m k (params F (partner i)) + n * (2 * π) := by
        rw [position, position, show swing (params F i) = swing (params F (partner i)) + n * (2 * π)
          by linarith, squeeze_add_int_mul]
        ring
      rw [hpos, (M.periodic 0).int_mul n]
      linarith [mul_lt_mul_of_pos_left hh hε]
    · rw [e1, e2]
      exact (meeting_spec hT hG hk hε hε₁ hF hj a b).1
  · intro i hi
    rcases hcases i hi with ⟨hq, hpos⟩ | ⟨j, a, b, hj, e1, e2, e3⟩
    · obtain ⟨⟨n, hn⟩, hl, -, hd⟩ := overPairs_spec _ hq
      have hp := (planeDet_pos_of_pattern hframe hε hε₂ hdet hn hl hd).2
      exact ⟨fun _ => hp, fun hc => absurd (hpos.symm.trans hc) (by decide)⟩
    · obtain ⟨-, h1, h2⟩ := meeting_spec hT hG hk hε hε₁ hF hj a b
      rw [e1, e2, e3]
      exact ⟨fun hab => h1 (by simpa using hab), fun hab => h2 (by simpa using hab)⟩

end Knot.TrefoilDouble
