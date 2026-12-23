/-
Lemmas only: the labels of the generators of the wound family of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Rungs

/-!
# Labels of the wound generators

The longitude that winds forth and back has degree zero under the map of the frame.  So the map has
periodic lifts along the wound family, and their sum at a generator after `k` full turns is that of
the generator of the cores below it less `k` turns.  At the distinguished point it is the sum of
the lifts along the cores, cut just below the angle of the longitude.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsWoundLifts`: the lifts.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_woundLifts`: they exist.
* `FloerAnalysis.Surgery.WindingFrame.IsWoundLifts.pointSum_eq`, `pointSum_theta`: their sums.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ} {n : ℕ} {Hw : Fin d → ℝ → ℝ}

variable (F) in
/-- The functions `Hw` are periodic lifts along the wound family that agree with `M` in the
bands. -/
structure IsWoundLifts (n : ℕ) (M : Fin d → ℝ × ℝ → ℝ) (Hw : Fin d → ℝ → ℝ) : Prop where
  /-- They are lifts. -/
  isLift : ∀ j, IsCircleLift F.map (F.wound (bumpShift n) j) (Hw j)
  /-- They are periodic. -/
  periodic : ∀ j, Periodic (Hw j) (2 * π)
  /-- In the band of the meridian. -/
  apply_band : ∀ θ : ℝ, |θ| < 1 → Hw F.μ θ = M F.μ (F.s₀ + bumpShift n θ, θ)
  /-- Along the translates. -/
  apply_translate : ∀ j, j ≠ F.μ → ∀ s, Hw j s = M j (s, translateHeight s)

/-- The lift along the shifted longitude. -/
theorem exists_woundLift [RiemannSurface S] (hM : F.IsBandLifts Hb M) (n : ℕ) :
    ∃ L, IsCircleLift F.map (F.wound (bumpShift n) F.μ) L ∧ Periodic L (2 * π) ∧
      ∀ θ : ℝ, |θ| < 1 → L θ = M F.μ (F.s₀ + bumpShift n θ, θ) := by
  have hf := isShift_bumpShift n
  have hπ := Real.pi_gt_three
  obtain ⟨L₀, hL₀⟩ := exists_isCircleLift F.map
    (F.isSmoothEmbedding_wound hf F.μ).contMDiff.continuous
  obtain ⟨m, hm⟩ : ∃ m : ℤ, M F.μ (F.s₀ + bumpShift n 0, 0) = L₀ 0 + m * (2 * π) :=
    Circle.exp_eq_exp.1 (by rw [hM.exp_eq, hL₀.2, F.wound_self_exp _ (by simp)])
  set L : ℝ → ℝ := fun θ => L₀ θ + m * (2 * π) with hLd
  have hL : IsCircleLift F.map (F.wound (bumpShift n) F.μ) L :=
    ⟨hL₀.1.add continuous_const, fun θ => by
      rw [hLd, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hL₀.2]⟩
  have hband : ∀ θ : ℝ, |θ| < 1 → L θ = M F.μ (F.s₀ + bumpShift n θ, θ) := fun θ hθ => by
    have := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := 0) (b := θ)
      (P := L) (Q := fun u => M F.μ (F.s₀ + bumpShift n u, u)) hL.1.continuousOn
      ((hM.continuous F.μ).comp ((continuous_const.add hf.contDiff.continuous).prodMk
        continuous_id)).continuousOn
      (fun u hu => by rw [hL.2, F.wound_self_exp _ (abs_lt.2 hu), hM.exp_eq]) (by norm_num)
      (abs_lt.1 hθ)
    linarith
  refine ⟨L, hL, ?_, hband⟩
  obtain ⟨H, hH⟩ := exists_isCircleLift F.map F.isRadius.isSmoothEmbedding.contMDiff.continuous
  obtain ⟨k, hk⟩ := hL.exists_degree
  have h1 := sub_eq_sub_of_exp_eq isPreconnected_Icc (a := (7 / 8 : ℝ)) (b := 2 * π - 7 / 8)
    (s := Icc (7 / 8 : ℝ) (2 * π - 7 / 8)) hL.1.continuousOn hH.1.continuousOn (fun u hu => by
      rw [hL.2, hH.2, F.wound_self_eq_long hf fun φ hφ he => ?_]
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 he
      rw [abs_lt] at hφ
      have h1 : (0 : ℝ) < l := by nlinarith [hu.1]
      have h2 : (l : ℝ) < 1 := by nlinarith [hu.2]
      have h1' : (0 : ℤ) < l := by exact_mod_cast h1
      have h2' : l < 1 := by exact_mod_cast h2
      omega) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have h2 := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := -(7 / 8))
    (b := 7 / 8) (P := H) (Q := fun u => M F.μ (F.s₀, u)) hH.1.continuousOn
    ((hM.continuous F.μ).comp (by fun_prop)).continuousOn
    (fun u hu => by rw [hH.2, F.isRadius.apply_exp u (abs_lt.2 hu), hM.exp_eq]) (by norm_num)
    (by norm_num)
  have h3 := hband (7 / 8) (by norm_num [abs_of_pos])
  have h4 := hband (-(7 / 8)) (by norm_num [abs_neg])
  rw [bumpShift, bumpTurns_of_seven_eighths_le n le_rfl, mul_zero, neg_zero, add_zero] at h3
  rw [bumpShift, bumpTurns_of_nonpos n (by norm_num), mul_zero, neg_zero, add_zero] at h4
  have h5 := F.degree_long H hH (-(7 / 8))
  have h6 := hk (-(7 / 8))
  rw [show -(7 / 8 : ℝ) + 2 * π = 2 * π - 7 / 8 by ring] at h5 h6
  have h7 : (k : ℝ) * (2 * π) = 0 := by linarith
  exact fun θ => by rw [hk, h7, add_zero]

/-- **Lifts along the wound family.** -/
theorem exists_woundLifts [RiemannSurface S] (hM : F.IsBandLifts Hb M) (n : ℕ) :
    ∃ Hw, F.IsWoundLifts n M Hw := by
  obtain ⟨L, hL, hper, hband⟩ := exists_woundLift hM n
  refine ⟨update (fun j s => M j (s, translateHeight s)) F.μ L, fun j => ?_, fun j θ => ?_,
    fun θ hθ => by rw [update_self, hband θ hθ], fun j hj s => by rw [update_of_ne hj]⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rwa [update_self]
    · rw [update_of_ne hj]
      exact ⟨(hM.continuous j).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
        fun s => by rw [hM.exp_eq, F.wound_exp _ hj]⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, hper]
    · simp [hj, translateHeight_spec.2.1 θ, hM.add_two_pi, coreDegree]

variable [RiemannSurface S] (hM : F.IsBandLifts Hb M) (hHw : F.IsWoundLifts n M Hw)
include hM hHw

/-- **At a generator of the wound family** the sum of the lifts is that of the generator of the
cores below it less the full turns. -/
theorem IsWoundLifts.pointSum_eq {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {t : ℝ} (ht : |t| < 1) {k : ℕ}
    (hk : bumpTurns n t = F.turnsAt (σ F.μ) k) :
    pointSum (F.wound (bumpShift n)) Hw (SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (update σ F.μ (Circle.exp t) j)) =
        (baseTurns F.s₀ F.μ Hb σ - k : ℤ) * (2 * π) := by
  obtain ⟨e, he⟩ := hσ
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  rw [Surgery.pointSum_eq hw.injective hw.disjoint hHw.periodic
    (s := fun j => if j = F.μ then t else Complex.arg (σ j)) (congrArg _ (funext fun j => by
      split_ifs with hj
      · subst hj; rw [update_self]
      · rw [update_of_ne hj, Circle.exp_arg])),
    Finset.sum_congr rfl fun j _ => show Hw j (if j = F.μ then t else Complex.arg (σ j)) =
      (turns (Hb j) (F.coreAngle j (σ j)) + if j = F.μ then -(k : ℤ) else 0 : ℤ) * (2 * π) from ?_,
    F.baseTurns_eq_sum]
  · simp only [← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_eq_add_neg]
  · split_ifs with hj
    · subst hj
      have h := hM.apply_crossing F.μ (e F.μ) (σ F.μ) (he F.μ) t ht
      have e1 : F.s₀ + bumpShift n t = F.coreAngle F.μ (σ F.μ) + ((-k : ℤ) : ℝ) * (2 * π) := by
        have := F.sub_turnsAt (σ F.μ) k
        rw [bumpShift, hk, coreAngle, if_pos rfl]
        push_cast
        linarith
      rw [hHw.apply_band t ht, e1, hM.add_int_mul, h, coreDegree, if_pos rfl]
      push_cast
      ring
    · have hsm := (translateHeight_spec.2.2 (Complex.arg (σ j))).trans_lt
        (by norm_num : (1 / 4 : ℝ) < 1)
      have h := hM.apply_crossing j (e j) (σ j) (he j) (translateHeight (Complex.arg (σ j)))
      rw [coreAngle, if_neg hj] at h ⊢
      rw [hHw.apply_translate j hj, h hsm, add_zero]

variable {ε : ℝ} (hε : F.IsGap ε)
include hε

/-- **At the distinguished point** the sum of the lifts along the wound family is that along the
cores, cut in the gap. -/
theorem IsWoundLifts.pointSum_theta :
    pointSum F.core (fun j => cutLift (fun s => M j (s, 0)) (F.coreDegree j)
      (F.s₀ - 2 * π * ε)) (F.woundTheta (bumpShift n)) =
        pointSum (F.wound (bumpShift n)) Hw (F.woundTheta (bumpShift n)) := by
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hπ := Real.two_pi_pos
  rw [Surgery.pointSum_eq hw.injective hw.disjoint hHw.periodic
      (x := F.woundTheta (bumpShift n)) (s := F.thetaAngle) rfl,
    Surgery.pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
      (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) _)
      (x := F.woundTheta (bumpShift n)) (s := fun j => if j = F.μ then F.s₀ else π)
      (congrArg _ (funext fun j => ?_))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [thetaAngle]
    split_ifs with hj
    · subst hj
      rw [hHw.apply_band 0 (by simp), cutLift, sub_sub_cancel, mul_div_cancel_left₀ _ hπ.ne',
        Int.floor_eq_zero_iff.2 ⟨hε.1.1.le, hε.1.2.trans (by norm_num)⟩, bumpShift,
        bumpTurns_of_nonpos n le_rfl]
      simp
    · rw [hHw.apply_translate j hj, coreDegree, if_neg hj, cutLift_zero, translateHeight,
        Real.sin_pi, zero_div]
  · rw [F.core_exp, thetaAngle]
    split_ifs with hj
    · subst hj
      rw [F.wound_self_exp _ (by simp), bumpShift, bumpTurns_of_nonpos n le_rfl]
      simp
    · rw [F.wound_exp _ hj, translateHeight, Real.sin_pi, zero_div]

omit hHw in
/-- The sum along the cores at one of their generators is not changed by the cut. -/
theorem IsGap.pointSum_core {v : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :
    pointSum F.core (fun j => cutLift (fun s => M j (s, 0)) (F.coreDegree j)
      (F.s₀ - 2 * π * ε)) v = (1 - F.coreGrading Hb v : ℤ) * (2 * π) := by
  rw [← coreSum_eq hM hv, coreSum]
  set σ := torusParam F.core v
  have hmk := mk_torusParam hv.2
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hv.1 :
    SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∈ torus (range ∘ F.lower))
  have hs : SymmetricProductSpace.mk (fun j => F.core j (Circle.exp (F.coreAngle j (σ j)))) =
      v := by simpa only [F.exp_coreAngle] using hmk
  rw [Surgery.pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
    (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) _) hs,
    Surgery.pointSum_eq F.isCurveFamily_core.injective F.isCurveFamily_core.disjoint
    (fun j => periodic_cutLift (fun θ => hM.add_two_pi j θ 0) _) hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coreDegree, coreAngle]
  split_ifs with hj
  · subst hj
    obtain ⟨h1, h2⟩ := coreLevel_mem F.s₀ (σ F.μ)
    have hπ := Real.two_pi_pos
    rw [cutLift_of_mem ⟨h1, h2⟩, cutLift_of_mem ⟨by nlinarith [hε.1.1], ?_⟩]
    by_contra! hle
    exact hε.2 (e F.μ) _ ⟨hle, h2.le⟩ (F.core_self_mem_iff.1 (he F.μ))
  · rw [cutLift_zero, cutLift_zero]

end FloerAnalysis.Surgery.WindingFrame

end
