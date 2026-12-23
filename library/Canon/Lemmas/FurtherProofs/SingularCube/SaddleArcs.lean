/-
The arcs of a saddle at a fixed time run to the sphere.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface

/-!
# The arcs of a saddle

At each time the surface of a change is a set of arcs in the unit ball, or a cross at the time of
the saddle.  Each point of it can be joined within the surface to the unit sphere: the curve is
explicit, with the squared distance from the axis of the saddle as its parameter.

## Main result

* `FurtherProofs.SingularCube.exists_isPreconnected_turnEquation`: the part of the surface at a
  fixed time joins each of its points to the unit sphere.
-/

open Set Metric Topology
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

private theorem monotone_bend : Monotone bend := fun u v h => by
  rcases le_or_gt u (1 / 4) with hu | hu
  · rw [bend_of_le hu]
    exact bend_nonneg v
  · exact mul_le_mul h (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

/-- A real number is a sign times the root of its square. -/
private theorem exists_sign (x : ℝ) : ∃ e : ℝ, e ^ 2 = 1 ∧ x = e * √(x ^ 2) := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h | h
  · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩

/-- The point at the parameter `s` of the curve with the signs `e` and `e'`, where the time
function has the value `T`. -/
private def arcPoint (T e e' s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let a := e * √((s - T * bend (2 - s)) / 2)
  let b := e' * √((s + T * bend (2 - s)) / 2)
  !₂[a, a * b * shear s, b]

private theorem arcPoint_sq {T e e' s : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1)
    (h : |T * bend (2 - s)| ≤ s) : arcPoint T e e' s 0 ^ 2 = (s - T * bend (2 - s)) / 2 ∧
      arcPoint T e e' s 2 ^ 2 = (s + T * bend (2 - s)) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · show (e * √((s - T * bend (2 - s)) / 2)) ^ 2 = _
    rw [mul_pow, he, one_mul, Real.sq_sqrt (by linarith)]
  · show (e' * √((s + T * bend (2 - s)) / 2)) ^ 2 = _
    rw [mul_pow, he', one_mul, Real.sq_sqrt (by linarith)]

private theorem radSq_arcPoint {T e e' s : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1)
    (h : |T * bend (2 - s)| ≤ s) : radSq (arcPoint T e e' s) = s := by
  obtain ⟨h1, h2⟩ := arcPoint_sq he he' h
  rw [radSq, h1, h2]
  ring

/-- The curve lies on the surface. -/
private theorem saddleEquation_arcPoint {t e e' s : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1)
    (h : |saddleTime t * bend (2 - s)| ≤ s) :
    saddleEquation (t, arcPoint (saddleTime t) e e' s) = 0 := by
  obtain ⟨h1, h2⟩ := arcPoint_sq he he' h
  rw [saddleEquation_eq_zero, planeEquation, levelEquation, radSq_arcPoint he he' h, h1, h2]
  refine ⟨sub_eq_zero.2 ?_, by ring⟩
  rfl

/-- The curve ends on the sphere. -/
private theorem norm_sq_arcPoint_two {T e e' : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    ‖arcPoint T e e' 2‖ ^ 2 = 3 := by
  have h0 : bend (2 - 2) = 0 := bend_of_le (by norm_num)
  have h1 : |T * bend (2 - 2)| ≤ 2 := by
    rw [h0]
    norm_num
  have h2 : shear 2 ^ 2 = 1 := by
    rw [shear_sq zero_le_two, h0]
    norm_num
  obtain ⟨h3, h4⟩ := arcPoint_sq he he' h1
  have h5 : arcPoint T e e' 2 1 = arcPoint T e e' 2 0 * arcPoint T e e' 2 2 * shear 2 := rfl
  rw [norm_sq_eq_radSq, radSq_arcPoint he he' h1, h5, mul_pow, mul_pow, h2, h3, h4, h0]
  norm_num

private theorem continuousOn_arcPoint (T e e' : ℝ) : ContinuousOn (arcPoint T e e') (Ici 0) := by
  have h1 : Continuous fun s : ℝ => bend (2 - s) :=
    contDiff_bend.continuous.comp (continuous_const.sub continuous_id)
  have h2 : ContinuousOn shear (Ici 0) := fun s hs =>
    (contDiffAt_shear hs).continuousAt.continuousWithinAt
  have h3 : Continuous fun s : ℝ => e * √((s - T * bend (2 - s)) / 2) := by fun_prop
  have h4 : Continuous fun s : ℝ => e' * √((s + T * bend (2 - s)) / 2) := by fun_prop
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  fin_cases k
  exacts [h3.continuousOn, (h3.mul h4).continuousOn.mul h2, h4.continuousOn]

private theorem exists_isPreconnected_saddleEquation {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ^ 2 ≤ 3) (h : saddleEquation (t, p) = 0) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected A ∧ p ∈ A ∧
      (∀ q ∈ A, ‖q‖ ^ 2 ≤ 3 ∧ saddleEquation (t, q) = 0) ∧ ∃ q ∈ A, ‖q‖ ^ 2 = 3 := by
  obtain ⟨e, he, e0⟩ := exists_sign (p 0)
  obtain ⟨e', he', e2⟩ := exists_sign (p 2)
  set T := saddleTime t
  set s := radSq p
  have hs0 : 0 ≤ s := radSq_nonneg p
  have hs1 : s = p 0 ^ 2 + p 2 ^ 2 := rfl
  have h0 := saddleEquation_eq_zero.1 h
  have h1 : p 2 ^ 2 - p 0 ^ 2 = T * bend (2 - s) := sub_eq_zero.1 h0.2
  -- the curve is defined from the point on
  have h2 : ∀ s' ∈ Ici s, |T * bend (2 - s')| ≤ s' := fun s' hs' => by
    calc |T * bend (2 - s')| ≤ |T * bend (2 - s)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (bend_nonneg _), abs_of_nonneg (bend_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (monotone_bend (by linarith [mem_Ici.1 hs'])) (abs_nonneg _)
      _ ≤ s := by
          rw [← h1, hs1, abs_le]
          constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
      _ ≤ s' := hs'
  have h3 : arcPoint T e e' s = p := by
    have h4 : e * √((s - T * bend (2 - s)) / 2) = p 0 := by
      rw [← h1, hs1]
      nth_rw 3 [e0]
      ring_nf
    have h5 : e' * √((s + T * bend (2 - s)) / 2) = p 2 := by
      rw [← h1, hs1]
      nth_rw 3 [e2]
      ring_nf
    ext k
    fin_cases k
    · exact h4
    · show e * √((s - T * bend (2 - s)) / 2) * (e' * √((s + T * bend (2 - s)) / 2)) * shear s = p 1
      rw [h4, h5]
      exact (sub_eq_zero.1 h0.1).symm
    · exact h5
  have h4 : s ≤ 2 := by
    by_contra h5
    obtain ⟨h6, h7, -⟩ := (zero_of_seven_fourths_le (t := t) (by linarith)).1 h0
    rw [norm_sq_eq_radSq] at hp
    linarith
  have h5 : ContinuousOn (fun s' => ‖arcPoint T e e' s'‖ ^ 2) (Icc s 2) :=
    ((continuousOn_arcPoint T e e').mono fun s' hs' => hs0.trans hs'.1).norm.pow 2
  have h6 : ‖arcPoint T e e' 2‖ ^ 2 = 3 := norm_sq_arcPoint_two he he'
  obtain ⟨s₁, ⟨h7, h8⟩, h9⟩ : ∃ s₁, IsLeast {s' ∈ Icc s 2 | ‖arcPoint T e e' s'‖ ^ 2 = 3} s₁ := by
    refine IsCompact.exists_isLeast ?_ ⟨2, ⟨h4, le_rfl⟩, h6⟩
    exact isCompact_Icc.of_isClosed_subset
      (h5.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun s' hs' => hs'.1
  refine ⟨arcPoint T e e' '' Icc s s₁, isPreconnected_Icc.image _
    ((continuousOn_arcPoint T e e').mono fun s' hs' => hs0.trans hs'.1), ⟨s, ⟨le_rfl, h7.1⟩, h3⟩,
    ?_, _, ⟨s₁, ⟨h7.1, le_rfl⟩, rfl⟩, h8⟩
  rintro _ ⟨s', hs', rfl⟩
  refine ⟨?_, saddleEquation_arcPoint he he' (h2 s' hs'.1)⟩
  by_contra h10
  obtain ⟨r, hr, h11⟩ := intermediate_value_Icc hs'.1
    (h5.mono (Icc_subset_Icc_right (hs'.2.trans h7.2))) ⟨by rwa [h3], (not_le.1 h10).le⟩
  have h12 : s₁ ≤ r := h9 ⟨⟨hr.1, hr.2.trans (hs'.2.trans h7.2)⟩, h11⟩
  have h13 : s' = s₁ := le_antisymm hs'.2 (h12.trans hr.2)
  exact h10 (h13 ▸ h8.le)

/-- The part of the surface at a fixed time joins each of its points to the unit sphere. -/
theorem exists_isPreconnected_turnEquation (j : ZMod 3) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 1) (h : turnEquation j (t, q) = 0) :
    ∃ A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, IsPreconnected A ∧ q ∈ A ∧
      (∀ p ∈ A, turnEquation j (t, p) = 0) ∧ ∃ p ∈ A, ‖p‖ = 1 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  obtain ⟨A, h4, h5, h6, p, h7, h8⟩ := exists_isPreconnected_saddleEquation
    (p := √3 • (Knot.saddleTurn j).symm q) (by
      rw [norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs, sq_abs, h3]
      nlinarith [norm_nonneg q]) h
  have h9 : ∀ p : EuclideanSpace ℝ (Fin 3),
      3 * ‖Knot.saddleTurn j ((√3)⁻¹ • p)‖ ^ 2 = ‖p‖ ^ 2 := fun p => by
    rw [LinearIsometryEquiv.norm_map, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, h3]
    ring
  refine ⟨(fun p => Knot.saddleTurn j ((√3)⁻¹ • p)) '' A, ?_,
    h4.image _ (by fun_prop), ⟨_, h5, ?_⟩, ?_, _, ⟨p, h7, rfl⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
    linarith [h9 p, (h6 p hp).1]
  · simp [inv_smul_smul₀ h0]
  · rintro _ ⟨p, hp, rfl⟩
    rw [turnEquation, ballEquation]
    simpa [smul_inv_smul₀ h0] using (h6 p hp).2
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    linarith [h9 p]

end FurtherProofs.SingularCube
