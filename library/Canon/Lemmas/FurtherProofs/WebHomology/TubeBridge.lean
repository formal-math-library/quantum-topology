/-
The tubes about both circles of the Hopf link are turned inside out near the middle torus.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeMap
import Canon.Lemmas.FurtherProofs.WebHomology.TubeHeight

/-!
# Turning both tubes

The tubes about the two circles of the Hopf link at the time zero can be turned inside out.  Near
the middle torus and for small times, the two maps differ only by factors of the time.  So there is
one map which agrees with the first one on one side of the torus, and with the second one on the
other side.

## Main results

* `FurtherProofs.WebHomology.tubeHeight_hopfCollar`: the height in the collar of the torus.
* `FurtherProofs.WebHomology.exists_bridge`: **the common map**.
-/

open scoped Manifold ContDiff Quaternion
open Set Real

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (ThreeSphere)
open Orbifold TightWeb
open SeibergWitten.TorsionSide.Unknot

/-- The points off the great circles lie in the collar of the middle torus. -/
theorem exists_hopfCollar_eq_of_abs_lt {x : ThreeSphere} (hx : |torusHeight x| < 1) :
    ∃ p, hopfCollar p = x := by
  change x ∈ range hopfCollar
  rw [range_hopfCollar, mem_compl_iff, mem_hopfLink_iff]
  have h1 := norm_sq_add_norm_sq x
  have h2 := abs_lt.1 hx
  change -1 < ‖(sphereMap x).1‖ ^ 2 - ‖(sphereMap x).2‖ ^ 2 ∧
    ‖(sphereMap x).1‖ ^ 2 - ‖(sphereMap x).2‖ ^ 2 < 1 at h2
  change ‖(sphereMap x).1‖ ^ 2 + ‖(sphereMap x).2‖ ^ 2 = 1 at h1
  rintro (h | h)
  · change (sphereMap x).1 = 0 at h
    rw [h, norm_zero] at h1 h2
    linarith [h2.1]
  · change (sphereMap x).2 = 0 at h
    rw [h, norm_zero] at h1 h2
    linarith [h2.2]

/-- The height in the collar of the middle torus for small times. -/
theorem tubeHeight_hopfCollar {b : Bool} {t u : ℝ} (z : Circle × Circle)
    (h : |t| ≤ exp (bif b then u else -u)) :
    tubeHeight b (t, hopfCollar (z, u)) = bif b then -tanh u else tanh u := by
  rw [← torusHeight_hopfCollar (z, u)]
  refine tubeHeight_eq (p := (t, _)) ?_
  have h1 := norm_orderedMap b (hopfCollar (z, u))
  have h2 : ‖(orderedMap b (hopfCollar (z, u))).1‖ ^ 2 -
      ‖(orderedMap b (hopfCollar (z, u))).2‖ ^ 2 = tanh (bif b then -u else u) := by
    have h3 := torusHeight_hopfCollar (z, u)
    cases b
    · exact h3
    · rw [cond, tanh_neg, ← h3]
      exact (neg_sub _ _).symm
  set r := ‖(orderedMap b (hopfCollar (z, u))).1‖
  set s := ‖(orderedMap b (hopfCollar (z, u))).2‖
  set v := bif b then -u else u with hv
  have h4 : exp (bif b then u else -u) = exp (-v) := by cases b <;> simp [hv]
  rw [h4] at h
  rw [tanh_eq, eq_div_iff (by positivity)] at h2
  have h5 : r ^ 2 * exp (-v) = s ^ 2 * exp v := by
    linear_combination (h2 - (exp v - exp (-v)) * h1) / 2
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  refine le_of_eq ((pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_)
  change (exp (-v) * r) ^ 2 = s ^ 2
  rw [mul_pow, sq (exp (-v)), mul_assoc, mul_comm (exp (-v)) (r ^ 2), h5, mul_left_comm,
    ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- The factors of the time by which the two maps differ, cut off at the height `α`. -/
private theorem exists_factor {α : ℝ} (hα : 0 < α) : ∃ ν : ℝ → ℝ, ContDiffOn ℝ ∞ ν {r | |r| < 1} ∧
    (∀ r, |r| < 1 → 0 < ν r) ∧ (∀ r, α < r → ν r = 1) ∧
      (∀ u, tanh u < -α → ν (tanh u) = exp (4 * u)) ∧ ∀ u, ν (tanh u) ≤ exp (4 * |u|) := by
  let χ (r : ℝ) := smoothTransition ((α - r) / (2 * α))
  let q (r : ℝ) := ((1 + r) / (1 - r)) ^ 2
  have hq (u : ℝ) : q (tanh u) = exp (4 * u) := by
    have h1 : (1 + tanh u) / (1 - tanh u) = exp (2 * u) := by
      have h2 := tanh_lt_one u
      rw [div_eq_iff (by linarith), tanh_eq, exp_neg, two_mul, exp_add]
      field_simp
      ring
    show ((1 + tanh u) / (1 - tanh u)) ^ 2 = _
    rw [h1, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h0 (r) : 0 ≤ χ r ∧ χ r ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine ⟨fun r => (1 - χ r) + χ r * q r, ?_, fun r hr => ?_, fun r hr => ?_, fun u hu => ?_,
    fun u => ?_⟩
  · have h1 : ContDiff ℝ ∞ χ := smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiffOn ℝ ∞ q {r | |r| < 1} := fun r hr => by
      refine (ContDiffAt.pow (ContDiffAt.div (by fun_prop) (by fun_prop) ?_) 2).contDiffWithinAt
      linarith [(abs_lt.1 (show |r| < 1 from hr)).2]
    exact (contDiffOn_const.sub h1.contDiffOn).add (h1.contDiffOn.mul h2)
  · have h1 := abs_lt.1 hr
    have h2 : 0 < q r := pow_pos (div_pos (by linarith) (by linarith)) 2
    rcases (h0 r).2.eq_or_lt with h5 | h5
    · show 0 < (1 - χ r) + χ r * q r
      rw [h5]
      linarith
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (h0 r).1 h2.le)
  · have h1 : χ r = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [h1]
  · have h1 : χ (tanh u) = 1 :=
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    show (1 - χ (tanh u)) + χ (tanh u) * q (tanh u) = _
    rw [h1, hq, sub_self, zero_add, one_mul]
  · have h1 : exp (4 * u) ≤ exp (4 * |u|) := exp_le_exp.2 (by linarith [le_abs_self u])
    have h2 : 1 ≤ exp (4 * |u|) := one_le_exp (by positivity)
    show (1 - χ (tanh u)) + χ (tanh u) * q (tanh u) ≤ _
    rw [hq]
    nlinarith [h0 (tanh u)]

variable [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
  {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

theorem isSmoothFunction_torusHeight (h₀ : IsHopfSphere F₀ U₀) :
    IsSmoothFunction (𝓡 3) torusHeight := by
  have h1 (x : ThreeSphere) : torusHeight x = x.1 0 ^ 2 + x.1 1 ^ 2 - (x.1 2 ^ 2 + x.1 3 ^ 2) := by
    simp only [torusHeight, sphereMap, Complex.sq_norm, Complex.normSq_mk]
    ring
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ torusHeight := by
    rw [funext h1]
    have h3 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        x 0 ^ 2 + x 1 ^ 2 - (x 2 ^ 2 + x 3 ^ 2) := by fun_prop
    exact h3.contMDiff.comp contMDiff_coe_sphere
  exact h2.comp h₀.isHopfOver.isHopfSpace.contMDiff_proj

/-- **Both tubes** are turned inside out at once, near the middle torus and for small times. -/
theorem exists_bridge (h₀ : IsHopfSphere F₀ U₀)
    {e : Bool → OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)}
    (he : ∀ b, (e b).source = {p | |tubeHeight b p| < 1} ∧
      F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle (e b) ∧
      ∀ t z u, |t| ≤ exp (bif b then u else -u) → e b (t, hopfCollar (z, u)) =
        (-(exp (bif b then -2 * u else 2 * u) * t), hopfCollar (z, -u))) {α β : ℝ}
    (hα : 0 < α) (hβ : β < 1) :
    ∃ (η : ℝ) (P : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)), 0 < η ∧ η < 1 ∧
      P.source = {p | |p.1| < η ∧ |torusHeight p.2| < β} ∧
      F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle P ∧
      (∀ p ∈ P.source, |(P p).1| < 1 ∧ SignType.sign (P p).1 = -SignType.sign p.1 ∧
        torusHeight (P p).2 = -torusHeight p.2) ∧
      (∀ b, ∀ p ∈ P.source, tubeHeight b p = bif b then -torusHeight p.2 else torusHeight p.2) ∧
      (∀ b, ∀ p ∈ P.source, tubeHeight b p < -α → P p = e b p) ∧
      ∀ x, |torusHeight x| < β → ∃ y, |torusHeight y| < β ∧ P (0, y) = (0, x) := by
  obtain ⟨ν, hν, hν0, hν1, hν2, hν3⟩ := exists_factor hα
  have hi : InjOn (fun p : ℝ × ℝ => (ν p.2 * p.1, p.2)) {p | |p.2| < 1} := fun p hp q _ hpq => by
    obtain ⟨h2, h1⟩ : ν p.2 * p.1 = ν q.2 * q.1 ∧ p.2 = q.2 := Prod.ext_iff.1 hpq
    rw [← h1] at h2
    exact Prod.ext (mul_left_cancel₀ (hν0 _ hp).ne' h2) h1
  obtain ⟨j, hjs, hj, hj'⟩ := MetricBundle.exists_agreesAlong_timeMap F₀.toMetricBundle
    (isSmoothFunction_torusHeight h₀) (g := fun p => ν p.2 * p.1) (S := {p | |p.2| < 1})
    (isOpen_lt continuous_snd.abs continuous_const)
    ((hν.comp contDiffOn_snd fun _ hp => hp).mul contDiffOn_fst) hi fun p hp => by
      have h1 : HasDerivAt (fun t => ν p.2 * t) (ν p.2) p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul (ν p.2)
      exact (hν0 _ hp).trans_eq h1.deriv.symm
  -- the size of the collar
  let L := max (artanh β) 1
  have hL : 1 ≤ L := le_max_right _ _
  set D : Set (ℝ × ThreeSphere) := {p | |p.1| < exp (-6 * L) ∧ |torusHeight p.2| < β}
  have key (p) (hp : p ∈ D) : ∃ z u, p = (p.1, hopfCollar (z, u)) ∧ |p.1| < exp (-6 * |u|) := by
    obtain ⟨⟨z, u⟩, hz⟩ := exists_hopfCollar_eq_of_abs_lt (hp.2.trans hβ)
    refine ⟨z, u, Prod.ext rfl hz.symm, hp.1.trans_le (exp_le_exp.2 ?_)⟩
    have h1 := abs_lt.1 hp.2
    rw [← hz, torusHeight_hopfCollar] at h1
    have h2 (v : ℝ) (hv : tanh v < β) : v < L := by
      refine lt_max_of_lt_left ?_
      rw [← artanh_tanh v]
      exact artanh_lt_artanh (neg_one_lt_tanh v) hβ hv
    have h3 := h2 (-u) (by rw [tanh_neg]; linarith)
    have h4 := abs_lt.2 ⟨neg_lt.1 h3, h2 u h1.2⟩
    linarith
  have hb {b : Bool} {t u : ℝ} (ht : |t| < exp (-6 * |u|)) : |t| ≤ exp (bif b then u else -u) := by
    refine ht.le.trans (exp_le_exp.2 ?_)
    cases b
    · rw [cond_false]
      linarith [le_abs_self u, abs_nonneg u]
    · rw [cond_true]
      linarith [neg_abs_le u, abs_nonneg u]
  have hf {t u : ℝ} (z) (ht : |t| < exp (-6 * |u|)) : j (e false (t, hopfCollar (z, u))) =
      (-(ν (tanh (-u)) * exp (2 * u) * t), hopfCollar (z, -u)) := by
    rw [(he false).2.2 t z u (hb ht), hj, torusHeight_hopfCollar, mul_neg, ← mul_assoc]
    rfl
  have hD : D ⊆ ((e false).trans j).source := fun p hp => by
    obtain ⟨z, u, hz, ht⟩ := key p hp
    have h1 : p ∈ (e false).source := by
      rw [(he false).1, hz]
      show |tubeHeight false _| < 1
      rw [tubeHeight_hopfCollar z (hb ht)]
      exact abs_lt.2 ⟨neg_one_lt_tanh u, tanh_lt_one u⟩
    refine ⟨h1, ?_⟩
    show e false p ∈ j.source
    rw [hjs, hz, (he false).2.2 _ z u (hb ht)]
    show |torusHeight (hopfCollar (z, -u))| < 1
    rw [torusHeight_hopfCollar]
    exact abs_lt.2 ⟨neg_one_lt_tanh _, tanh_lt_one _⟩
  let P := ((e false).trans j).restrOpen D ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt (continuous_torusHeight.comp continuous_snd).abs continuous_const))
  have hP : P.source = D := inter_eq_right.2 hD
  refine ⟨exp (-6 * L), P, exp_pos _, (exp_lt_exp.2 (by linarith)).trans_eq exp_zero, hP, .of_eqOn
    ((he false).2.1.trans hj') inter_subset_left fun _ _ => rfl, fun p hp => ?_, fun b p hp => ?_,
    fun b p hp h => ?_, fun x hx => ?_⟩
  · obtain ⟨z, u, hz, ht⟩ := key p (hP.le hp)
    have h1 : P p = (-(ν (tanh (-u)) * exp (2 * u) * p.1), hopfCollar (z, -u)) := by
      rw [← hf z ht, ← hz]
      rfl
    have h2 : 0 < ν (tanh (-u)) * exp (2 * u) :=
      mul_pos (hν0 _ (abs_lt.2 ⟨neg_one_lt_tanh _, tanh_lt_one _⟩)) (exp_pos _)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, abs_neg, abs_mul, abs_of_pos h2]
      calc _ < exp (4 * |u|) * exp (2 * |u|) * exp (-6 * |u|) := by
            refine mul_lt_mul' (mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le) ht
              (abs_nonneg _) (by positivity)
            · exact (hν3 (-u)).trans_eq (by rw [abs_neg])
            · linarith [le_abs_self u]
        _ = 1 := by
          rw [← exp_add, ← exp_add, ← exp_zero]
          congr 1
          ring
    · rw [h1, Left.sign_neg, sign_mul, sign_pos h2, one_mul]
    · rw [h1, hz]
      simp only [torusHeight_hopfCollar, tanh_neg]
  · obtain ⟨z, u, hz, ht⟩ := key p (hP.le hp)
    rw [hz, tubeHeight_hopfCollar z (hb ht)]
    simp only [torusHeight_hopfCollar]
  · obtain ⟨z, u, hz, ht⟩ := key p (hP.le hp)
    rw [hz, tubeHeight_hopfCollar z (hb ht)] at h
    rw [hz, (he b).2.2 _ z u (hb ht)]
    refine (hf z ht).trans (congrArg (fun s => (-(s * p.1), hopfCollar (z, -u))) ?_)
    cases b
    · rw [cond_false] at h
      rw [cond_false, hν1 _ (by rw [tanh_neg]; linarith), one_mul]
    · rw [cond_true, ← tanh_neg] at h
      rw [cond_true, hν2 _ h, ← exp_add]
      congr 1
      ring
  · obtain ⟨⟨z, u⟩, rfl⟩ := exists_hopfCollar_eq_of_abs_lt (hx.trans hβ)
    refine ⟨hopfCollar (z, -u), ?_, ?_⟩
    · rwa [torusHeight_hopfCollar, tanh_neg, abs_neg, ← torusHeight_hopfCollar (z, u)]
    · refine (hf z (by rw [abs_zero]; exact exp_pos _)).trans ?_
      rw [mul_zero, neg_zero, neg_neg]

end FurtherProofs.WebHomology
