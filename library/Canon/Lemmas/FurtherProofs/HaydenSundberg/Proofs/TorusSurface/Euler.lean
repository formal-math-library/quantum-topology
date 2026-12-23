/-
The Euler characteristic of two discs with bands.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Surface
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Euler characteristic of two discs with bands

By the time and the angle the surface of two discs with `k` bands is a double cover of a disc in the
plane, branched at `k` points.

## Main results

* `FurtherProofs.HaydenSundberg.eulerCharacteristic_of_isBandSurface`.
-/

open scoped Manifold
open Set Filter Topology AlgebraicTopology Polynomial
open Braid.ClosedBraid (cyl cyl_apply_zero cyl_apply_one cyl_apply_two)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

/-- The square of the coordinates over the point of the plane at the distance `t - 1 / 2` in the
direction `θ`. -/
def bandValue (k : ℕ) (w : ℂ) : ℂ := bandRoot k (1 / 2 + ‖w‖) w.arg

theorem exp_arg_mul_I {w : ℂ} (hw : w ≠ 0) : Complex.exp (w.arg * Complex.I) = w / ‖w‖ := by
  rw [eq_div_iff (by simpa using hw), mul_comm, Complex.norm_mul_exp_arg_mul_I]

theorem bandValue_eq {w : ℂ} (hw : w ≠ 0) : bandValue k w =
    restTime (levelTime (1 / 2 + ‖w‖) - 2) * (1 - (w / ‖w‖) ^ k) - 1 := by
  rw [bandValue, bandRoot, ← exp_arg_mul_I hw, ← Complex.exp_nat_mul, mul_assoc]

theorem levelTime_half : levelTime (1 / 2) = 0 := by
  rw [levelTime_eq (by norm_num) (by norm_num)]
  norm_num

theorem continuous_bandValue (k : ℕ) : Continuous (bandValue k) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  have ht : Continuous fun w : ℂ => levelTime (1 / 2 + ‖w‖) :=
    contDiff_levelTime.continuous.comp (by fun_prop)
  rcases eq_or_ne w 0 with rfl | hw
  · refine (continuousAt_const (y := (-1 : ℂ))).congr ?_
    filter_upwards [ht.continuousAt.eventually_lt continuousAt_const (show
      levelTime (1 / 2 + ‖(0 : ℂ)‖) < 2 by rw [norm_zero, add_zero, levelTime_half]; norm_num)]
      with w hw using (bandRoot_of_levelTime_le hw.le).symm
  · have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    refine ContinuousAt.congr (f := fun w : ℂ =>
      (restTime (levelTime (1 / 2 + ‖w‖) - 2) : ℂ) * (1 - (w / ‖w‖) ^ k) - 1) ?_ ?_
    · have h : Continuous fun w : ℂ => ((restTime (levelTime (1 / 2 + ‖w‖) - 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (contDiff_restTime.continuous.comp (ht.sub continuous_const))
      exact (h.continuousAt.mul (continuousAt_const.sub ((continuousAt_id.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt hn).pow k))).sub
          continuousAt_const
    · filter_upwards [isOpen_ne.mem_nhds hw] with w hw using (bandValue_eq hw).symm

/-- The branch points. -/
def branchPoints (k : ℕ) : Finset ℂ := (nthRootsFinset k (1 : ℂ)).image fun u => -(5 / 16) * u

theorem card_branchPoints (hk0 : k ≠ 0) : (branchPoints k).card = k := by
  rw [branchPoints, Finset.card_image_of_injective _ (mul_right_injective₀ (by norm_num)),
    (Complex.isPrimitiveRoot_exp k hk0).card_nthRootsFinset]

theorem mem_branchPoints (hk : Odd k) (w : ℂ) :
    w ∈ branchPoints k ↔ w ∈ Metric.closedBall (0 : ℂ) (1 / 2) ∧ bandValue k w = 0 := by
  have hn : ∀ {w : ℂ}, ‖w‖ = 5 / 16 → w ≠ 0 := fun h h0 => by
    rw [h0, norm_zero] at h
    norm_num at h
  rw [branchPoints, Finset.mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nthRootsFinset hk.pos] at hu
    have hw : ‖-(5 / 16) * u‖ = 5 / 16 := by
      rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hu hk.pos.ne', mul_one]
      norm_num
    refine ⟨by rw [hw]; norm_num, ?_⟩
    rw [bandValue_eq (hn hw), hw, levelTime_eq (by norm_num) (by norm_num),
      restTime_eq_self (by norm_num) (by norm_num),
      show -(5 / 16) * u / ((5 / 16 : ℝ) : ℂ) = -u by push_cast; ring, hk.neg_pow, hu]
    norm_num
  · rintro ⟨-, h⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [bandValue, norm_zero, add_zero, bandRoot_of_levelTime_le (by
        rw [levelTime_half]; norm_num)] at h
      norm_num at h
    rw [bandValue_eq hw0] at h
    set e := (w / ‖w‖) ^ k with he
    have he1 : e.re ^ 2 + e.im ^ 2 = 1 := by
      have : ‖e‖ = 1 := by
        rw [he, norm_pow, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0),
          one_pow]
      rw [← one_pow (M := ℝ) 2, ← this, Complex.sq_norm, Complex.normSq_apply]
      ring
    set c := restTime (levelTime (1 / 2 + ‖w‖) - 2) with hc
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    have him : e.im = 0 := hi.resolve_left fun h0 => by rw [h0] at hr; norm_num at hr
    have hre : e.re = -1 := by
      rw [him] at he1
      have : (e.re - 1) * (e.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rw [show e.re = 1 by linarith] at hr
        norm_num at hr
      · linarith
    have hc2 : c = 1 / 2 := by rw [hre] at hr; linarith
    have h1 : levelTime (1 / 2 + ‖w‖) - 2 = 1 / 2 := by
      rcases restTime_cases (levelTime (1 / 2 + ‖w‖) - 2) with h | h | h <;> linarith [h]
    have h2 : 1 / 2 + ‖w‖ = 13 / 16 := by
      rw [levelTime] at h1
      rcases restTime_cases (1 / 2 + ‖w‖) with h | h | h <;> linarith [h]
    have hw : ‖w‖ = 5 / 16 := by linarith
    refine ⟨-(w / ‖w‖), (mem_nthRootsFinset hk.pos _).2 ?_, ?_⟩
    · rw [hk.neg_pow, ← he, neg_eq_iff_eq_neg]
      exact Complex.ext (by simp [hre]) (by simp [him])
    · rw [hw]
      push_cast
      ring

theorem eq_half_of_levelTime_eq_zero {t : ℝ} (h : levelTime t = 0) : t = 1 / 2 := by
  rw [levelTime] at h
  rcases restTime_cases t with h' | h' | h' <;> linarith [h']

/-- The point of the surface with the given time, angle and coordinate. -/
def coverPoint (p : ℂ × ℂ) : E3 × ℝ :=
  (pagePoint (1 / 2 + ‖p.1‖) p.1.arg p.2, 1 / 2 + ‖p.1‖)

/-- A complex function of given length in a direction that is undetermined only where it
vanishes. -/
theorem continuous_div_norm_smul {Y : Type*} [TopologicalSpace Y] {r : Y → ℝ} {g : Y → ℂ}
    (hr : Continuous r) (hg : Continuous g) (h : ∀ y, g y = 0 → r y = 0) :
    Continuous fun y => (r y / ‖g y‖) • g y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : g y = 0
  · rw [ContinuousAt, hy, smul_zero]
    refine squeeze_zero_norm (a := fun y => |r y|) (fun z => ?_) ?_
    · rcases eq_or_ne (g z) 0 with hz | hz
      · rw [hz, smul_zero, norm_zero]
        exact abs_nonneg _
      · rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
        exact le_rfl
    · have := hr.abs.tendsto y
      rwa [h y hy, abs_zero] at this
  · exact (hr.continuousAt.div hg.norm.continuousAt (norm_ne_zero_iff.2 hy)).smul hg.continuousAt

theorem continuous_coverPoint (k : ℕ) {K : Set ℂ} :
    Continuous fun p : squareRoots K (bandValue k) => coverPoint p := by
  have h1 : Continuous fun p : squareRoots K (bandValue k) => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : squareRoots K (bandValue k) => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have h3 : Continuous fun p : squareRoots K (bandValue k) => 1 / 2 + ‖p.1.1‖ :=
    continuous_const.add h1.norm
  have hr : Continuous fun p : squareRoots K (bandValue k) =>
      √(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) :=
    ((contDiff_levelTime.continuous.comp h3).add (Complex.continuous_re.comp h2)).sqrt
  have h0 : ∀ p : squareRoots K (bandValue k), p.1.1 = 0 →
      √(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) = 0 := fun p hp => by
    have h4 := p.2.2
    rw [hp, bandValue, norm_zero, add_zero, bandRoot_of_levelTime_le (by
      rw [levelTime_half]; norm_num)] at h4
    rw [hp, norm_zero, add_zero, levelTime_half, re_eq_zero_of_sq_eq_neg_one h4, add_zero,
      Real.sqrt_zero]
  have hd := continuous_div_norm_smul hr h1 h0
  refine Continuous.prodMk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) h3
  have hre : ∀ p : squareRoots K (bandValue k), √(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) *
      Real.cos p.1.1.arg = ((√(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) / ‖p.1.1‖) • p.1.1).re :=
    fun p => by
      by_cases hp : p.1.1 = 0
      · rw [h0 p hp, zero_mul, zero_div, zero_smul, Complex.zero_re]
      · rw [Complex.cos_arg hp, Complex.smul_re, smul_eq_mul]
        ring
  have him : ∀ p : squareRoots K (bandValue k), √(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) *
      Real.sin p.1.1.arg = ((√(levelTime (1 / 2 + ‖p.1.1‖) + p.1.2.re) / ‖p.1.1‖) • p.1.1).im :=
    fun p => by
      rw [Complex.sin_arg, Complex.smul_im, smul_eq_mul]
      ring
  fin_cases i
  · exact (Complex.continuous_re.comp hd).congr fun p => (hre p).symm
  · exact (Complex.continuous_im.comp hd).congr fun p => (him p).symm
  · exact (Complex.continuous_im.comp h2).neg

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁}
  {S : Knot.LinkCobordism L₀ L₁}

/-- **Two discs with `k` bands have Euler characteristic `2 - k`.** -/
theorem eulerCharacteristic_of_isBandSurface (hk : Odd k) (hS : IsBandSurface k S) :
    eulerCharacteristic S.surface = 2 - k := by
  set K := Metric.closedBall (0 : ℂ) (1 / 2)
  have hhalf : ∀ w : ℂ, 1 / 2 ≤ 1 / 2 + ‖w‖ := fun w => by linarith [norm_nonneg w]
  have hmem : ∀ p : squareRoots K (bandValue k), coverPoint p ∈ S.surface := fun p =>
    ⟨(hS _ _).2 (bandEq_pagePoint (hhalf _) p.2.2), by
      show 0 ≤ 1 / 2 + ‖p.1.1‖
      positivity, by
      show 1 / 2 + ‖p.1.1‖ ≤ 1
      linarith [mem_closedBall_zero_iff.1 p.2.1]⟩
  have hbij : Function.Bijective fun p : squareRoots K (bandValue k) =>
      (⟨coverPoint p, hmem p⟩ : S.surface) := by
    refine ⟨fun p q h => ?_, fun ⟨⟨x, t⟩, hx, ht⟩ => ?_⟩
    · have ht : 1 / 2 + ‖p.1.1‖ = 1 / 2 + ‖q.1.1‖ := congrArg (fun z => z.1.2) h
      have hn : ‖p.1.1‖ = ‖q.1.1‖ := by linarith
      have hx : pagePoint (1 / 2 + ‖p.1.1‖) p.1.1.arg p.1.2 =
          pagePoint (1 / 2 + ‖q.1.1‖) q.1.1.arg q.1.2 := congrArg (fun z => z.1.1) h
      have hζ : p.1.2 = q.1.2 := by
        rw [← pageCoord_pagePoint (hhalf _) p.2.2, hx, ht, pageCoord_pagePoint (hhalf _) q.2.2]
      refine Subtype.ext (Prod.ext ?_ hζ)
      by_cases hp : p.1.1 = 0
      · rw [hp, norm_zero] at hn
        rw [hp, norm_eq_zero.1 hn.symm]
      · have hq : q.1.1 ≠ 0 := fun h0 => hp (norm_eq_zero.1 (by rw [hn, h0, norm_zero]))
        have hr : ∀ r : squareRoots K (bandValue k), r.1.1 ≠ 0 →
            0 < √(levelTime (1 / 2 + ‖r.1.1‖) + r.1.2.re) := fun r hr => by
          obtain ⟨h0, h1⟩ := levelTime_add_re_nonneg (hhalf r.1.1) r.2.2
          refine Real.sqrt_pos.2 (h0.lt_of_ne fun e => hr (norm_eq_zero.1 ?_))
          linarith [eq_half_of_levelTime_eq_zero (h1 e.symm)]
        have ha := congrArg axisDir hx
        rw [pagePoint, pagePoint, axisDir_cyl (hr p hp), axisDir_cyl (hr q hq), exp_arg_mul_I hp,
          exp_arg_mul_I hq, hn] at ha
        exact (div_left_inj' (by simpa using hq)).1 ha
    · obtain ⟨h2, θ, hθ, ζ, hζ, rfl⟩ := exists_pagePoint_eq ((hS _ _).1 hx)
      have ht1 : t ≤ 1 := ht.2
      set w : ℂ := ((t - 1 / 2 : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) with hw
      have hn : 1 / 2 + ‖w‖ = t := by
        rw [hw, ← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        ring
      have harg : bandRoot k t w.arg = bandRoot k t θ ∧ pagePoint t w.arg ζ = pagePoint t θ ζ := by
        rcases h2.eq_or_lt with h2 | h2
        · have hb : ∀ φ, bandRoot k t φ = -1 := fun φ => bandRoot_of_levelTime_le (by
            rw [← h2, levelTime_half]; norm_num)
          have h0 : √(levelTime t + ζ.re) = 0 := by
            rw [← h2, levelTime_half, re_eq_zero_of_sq_eq_neg_one (hζ.trans (hb θ)), add_zero,
              Real.sqrt_zero]
          refine ⟨(hb _).trans (hb _).symm, ?_⟩
          rw [pagePoint, pagePoint, h0]
          simp [cyl]
        · rw [hw, Complex.arg_mul_cos_add_sin_mul_I (by linarith) hθ]
          exact ⟨rfl, rfl⟩
      refine ⟨⟨(w, ζ), mem_closedBall_zero_iff.2 (by linarith), ?_⟩, Subtype.ext (Prod.ext ?_ hn)⟩
      · show ζ ^ 2 = bandRoot k (1 / 2 + ‖w‖) w.arg
        rw [hn, harg.1, hζ]
      · show pagePoint (1 / 2 + ‖w‖) w.arg ζ = _
        rw [hn, harg.2]
  have := isCompact_iff_compactSpace.1 (isCompact_squareRoots (isCompact_closedBall (0 : ℂ) (1 / 2))
    (continuous_bandValue k))
  rw [← eulerCharacteristic_eq_of_homeomorph (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbij) ((continuous_coverPoint k).subtype_mk _)),
    eulerCharacteristic_squareRoots (convex_closedBall _ _) (isCompact_closedBall _ _)
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_bandValue k) (mem_branchPoints hk),
    card_branchPoints hk.pos.ne']

end FurtherProofs.HaydenSundberg

end
