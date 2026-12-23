/-
The odd neck is transverse to surfaces which stand still near it.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface

/-!
# Surfaces which stand still near the neck

Near the ball the odd neck is a paraboloid in the product of the line with the space.  A surface in
this product which does not depend on the time near the neck, and consists of rays off the unit
ball, is transverse to it.

## Main definitions

* `FurtherProofs.SingularCube.IsStillNearNeck P`: the surface `P` stands still near the neck.
* `FurtherProofs.SingularCube.ballPoint K x`: the point of the neck with the coordinates `x`.

## Main results

* `FurtherProofs.SingularCube.isStillNearNeck_turnEquation`: the saddles are examples.
* `FurtherProofs.SingularCube.IsStillNearNeck.surjective_fderiv`: transversality.
-/

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The surface `P` in the line times the space changes only in a small cylinder.  Off the unit ball
it consists of rays, which are not steep. -/
structure IsStillNearNeck (P : Set (ℝ × EuclideanSpace ℝ (Fin 3))) : Prop where
  early {s t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : s ≤ -(3 / 4) → t ≤ -(3 / 4) →
    ((s, q) ∈ P ↔ (t, q) ∈ P)
  late {s t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : 3 / 4 ≤ s → 3 / 4 ≤ t → ((s, q) ∈ P ↔ (t, q) ∈ P)
  smul {s t r : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : 7 / 8 ≤ ‖q‖ ^ 2 → 0 < r → 7 / 8 ≤ ‖r • q‖ ^ 2 →
    ((s, q) ∈ P ↔ (t, r • q) ∈ P)
  sq_le {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : 7 / 8 ≤ ‖q‖ ^ 2 → (s, q) ∈ P →
    q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2

/-- A saddle, from the time `1` to the time `-1`. -/
theorem isStillNearNeck_turnEquation (j : ZMod 3) :
    IsStillNearNeck {x | turnEquation j ((1 - x.1) / 2, x.2) = 0} := by
  have key {s t : ℝ} (h : saddleTime s = saddleTime t) (q : EuclideanSpace ℝ (Fin 3)) :
      turnEquation j (s, q) = 0 ↔ turnEquation j (t, q) = 0 := by
    simp only [turnEquation, ballEquation, saddleEquation, levelEquation, h]
  refine ⟨fun hs ht => key ?_ _, fun hs ht => key ?_ _, fun {s t r q} hq hr hq' => ?_,
    fun {s q} hq h => ?_⟩
  · rw [saddleTime_of_ge (by linarith), saddleTime_of_ge (by linarith)]
  · rw [saddleTime_of_le (by linarith), saddleTime_of_le (by linarith)]
  · exact (turnEquation_eq_zero_iff_ray j (x := ((1 - s) / 2, q)) hq).trans
      ((isRayPoint_smul hr q).symm.trans
        (turnEquation_eq_zero_iff_ray j (x := ((1 - t) / 2, r • q)) hq').symm)
  · rw [((turnEquation_eq_zero_iff_ray j (x := ((1 - s) / 2, q)) hq).1 h).1]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The point of the neck with the coordinates `x`, which are the time and two coordinates of the
ball. -/
def ballPoint (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (x 0, (√3)⁻¹ • !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2])

/-- The derivative of the coordinates of the neck. -/
theorem exists_hasFDerivAt_ballPoint (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (ballPoint K) A x ∧
        ∀ v, A v = (v 0, (√3)⁻¹ • !₂[v 1, -(2 * inner ℝ x v) / K, v 2]) := by
  have h (i : Fin 3) : ∃ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ![x 1, (9 - ‖x‖ ^ 2) / K, x 2] i) φ x ∧
        ∀ v, φ v = ![v 1, -(2 * inner ℝ x v) / K, v 2] i := by
    fin_cases i
    · exact ⟨_, (EuclideanSpace.proj 1 : _ →L[ℝ] ℝ).hasFDerivAt, fun _ => rfl⟩
    · refine ⟨_, ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 9).mul_const K⁻¹, fun v => ?_⟩
      simp [div_eq_inv_mul]
    · exact ⟨_, (EuclideanSpace.proj 2 : _ →L[ℝ] ℝ).hasFDerivAt, fun _ => rfl⟩
  choose φ hφ hφ' using h
  exact ⟨_, (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).hasFDerivAt.prodMk
    (((PiLp.hasFDerivAt_toLp 2 _).comp x (hasFDerivAt_pi.2 hφ)).const_smul (√3)⁻¹), fun v =>
      Prod.ext rfl (congrArg (fun w => (√3)⁻¹ • WithLp.toLp 2 w) (funext fun i => hφ' i v))⟩

/-- In the middle of the time the neck lies off the unit ball. -/
theorem lt_norm_ballPoint_sq {K : ℝ} (hK : 0 < K) (hK' : K ≤ 1) {x : EuclideanSpace ℝ (Fin 3)}
    (h : |x 0| ≤ 3 / 4) : 7 / 8 < ‖(ballPoint K x).2‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = (9 - ‖x‖ ^ 2) / K := ⟨_, rfl⟩
  have h1 : ‖(ballPoint K x).2‖ ^ 2 = (x 1 ^ 2 + y ^ 2 + x 2 ^ 2) / 3 := by
    rw [ballPoint, ← hy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [mul_pow]
    ring
  rw [eq_div_iff hK.ne', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hy
  have h2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  rw [h1]
  nlinarith [sq_nonneg (y - K), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg y]

/-- **The neck is transverse to the surface.** -/
theorem IsStillNearNeck.surjective_fderiv {P : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hP : IsStillNearNeck P) {K : ℝ} (hK : 0 < K) (hK' : K ≤ 1)
    {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hh : DifferentiableAt ℝ h (ballPoint K x))
    (h0 : ∀ᶠ z in 𝓝 (ballPoint K x), h z = 0 ↔ z ∈ P) (hx : ballPoint K x ∈ P)
    (hs : Surjective (fderiv ℝ h (ballPoint K x))) :
    Surjective (fderiv ℝ (h ∘ ballPoint K) x) := by
  have hz {γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3)} {v : ℝ × EuclideanSpace ℝ (Fin 3)} {s : ℝ}
      (hγ : HasDerivAt γ v s) (hs : γ s = ballPoint K x) (hP : ∀ᶠ r in 𝓝 s, γ r ∈ P) :
      fderiv ℝ h (ballPoint K x) v = 0 := by
    rw [← hs] at hh h0 ⊢
    refine (hh.hasFDerivAt.comp_hasDerivAt s hγ).unique
      ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hP, hγ.continuousAt.tendsto.eventually h0] with r h2 h3 using h3.2 h2
  obtain ⟨p, hp⟩ : ∃ p, ballPoint K x = (x 0, p) := ⟨_, rfl⟩
  have h1 (h : |x 0| ≤ 3 / 4) : 7 / 8 < ‖p‖ ^ 2 := by
    simpa only [hp] using lt_norm_ballPoint_sq hK hK' h
  rw [hp] at hx
  have h10 : fderiv ℝ h (ballPoint K x) (1, 0) = 0 := by
    refine hz ((hasDerivAt_id (x 0)).prodMk (hasDerivAt_const _ p)) hp.symm ?_
    rcases lt_or_ge (3 / 4) |x 0| with h | h
    · rcases lt_abs.1 h with h | h
      · filter_upwards [lt_mem_nhds h] with s hs using (hP.late h.le hs.le).1 hx
      · filter_upwards [gt_mem_nhds (lt_neg.1 h)] with s hs using
          (hP.early (le_neg.1 h.le) hs.le).1 hx
    · refine .of_forall fun s => ?_
      simpa only [id, one_smul, hx, true_iff] using hP.smul (s := x 0) (t := s) (h1 h).le one_pos
        (by rw [one_smul]; exact (h1 h).le)
  have h01 (h' : x 0 = 0) : fderiv ℝ h (ballPoint K x) (0, p) = 0 := by
    have h2 : HasDerivAt (fun r : ℝ => (x 0, r • p)) (0, p) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (x 0)).prodMk ((hasDerivAt_id _).smul_const p)
    refine hz h2 (by rw [one_smul, hp]) ?_
    have h3 := h1 (by rw [h']; norm_num)
    have h4 : ∀ᶠ r : ℝ in 𝓝 1, 7 / 8 < ‖r • p‖ ^ 2 :=
      continuousAt_const.eventually_lt (by fun_prop) (by rwa [one_smul])
    filter_upwards [h4, lt_mem_nhds one_pos] with r h4 h5 using (hP.smul h3.le h5 h4.le).1 hx
  obtain ⟨A, hA, hA'⟩ := exists_hasFDerivAt_ballPoint K x
  intro w
  obtain ⟨u, hu⟩ := hs w
  obtain ⟨c, v, hc, hv⟩ : ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      c • fderiv ℝ h (ballPoint K x) (0, p) = 0 ∧
        (√3)⁻¹ • !₂[v 1, -(2 * inner ℝ x v) / K, v 2] = u.2 + c • p := by
    have h3 : √3 ≠ 0 := by positivity
    by_cases h : x 0 = 0
    · obtain ⟨c, hc⟩ : ∃ c, c = -√3 * (K * u.2 1 + 2 * (x 1 * u.2 0 + x 2 * u.2 2)) /
        (9 + x 1 ^ 2 + x 2 ^ 2) := ⟨_, rfl⟩
      rw [eq_div_iff (by positivity)] at hc
      refine ⟨c, !₂[0, √3 * u.2 0 + c * x 1, √3 * u.2 2 + c * x 2], by rw [h01 h, smul_zero], ?_⟩
      rw [← show (ballPoint K x).2 = p from congrArg Prod.snd hp, ballPoint,
        EuclideanSpace.real_norm_sq_eq]
      ext i
      fin_cases i <;> simp [h, PiLp.inner_apply, Fin.sum_univ_three] <;> field_simp
      linear_combination -hc
    · refine ⟨0, !₂[-(K * √3 * u.2 1 / 2 + √3 * (x 1 * u.2 0 + x 2 * u.2 2)) / x 0, √3 * u.2 0,
        √3 * u.2 2], zero_smul _ _, ?_⟩
      ext i
      fin_cases i <;> simp [h3, PiLp.inner_apply, Fin.sum_univ_three]
      field_simp
      ring
  refine ⟨v, ?_⟩
  have h2 : A v = u + (v 0 - u.1) • (1, 0) + c • (0, p) := by
    rw [hA', hv]
    ext <;> simp
  rw [(hh.hasFDerivAt.comp x hA).fderiv, ContinuousLinearMap.comp_apply, h2, map_add, map_add,
    map_smul, map_smul, h10, hc, smul_zero, add_zero, add_zero, hu]

end FurtherProofs.SingularCube
