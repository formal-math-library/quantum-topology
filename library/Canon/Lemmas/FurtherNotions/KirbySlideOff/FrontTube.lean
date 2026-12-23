/-
The tube in front of a standing 1-handle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Shapes
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point

/-!
# The tube in front of a standing 1-handle

The way in front of a standing 1-handle is a tube in the front boundary.

## Main results

* `FurtherNotions.KirbySlideOff.isTube_front`.
-/

open Set Function Manifold Metric TangleB TangleB.Curve
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {f : ℝ → ℝ} {v : ℕ}

/-- The points of the front tube depend smoothly on the coordinates. -/
theorem contDiff_frontPoint (hf : IsIncrDiffeo f) (v : ℕ) : ContDiff ℝ ∞ (frontPoint f v) := by
  have h (a : ℝ) : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => smoothStep (q.2 - 1 / 2 - a) :=
    smoothStep_contDiff.comp ((contDiff_snd.sub contDiff_const).sub contDiff_const)
  have hx : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => 2 * (v : ℝ) - 1 / 2 + q.1.1 :=
    contDiff_const.add contDiff_fst.fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hx.add ((h 2).mul ((contDiff_const.sub
      (hf.contDiff.comp (contDiff_const.sub contDiff_fst.fst))).sub hx))
  · exact contDiff_fst.snd.add (contDiff_const.mul ((h 1).sub (h 3)))
  · exact contDiff_snd.add contDiff_const

/-- Different coordinates give different points of the front tube. -/
theorem injective_frontPoint (hf : IsIncrDiffeo f) (v : ℕ) : Injective (frontPoint f v) := by
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ e
  have e2 : z + 1 / 2 = z' + 1 / 2 := congrArg (fun p : Space => p 2) e
  obtain rfl := add_right_cancel e2
  obtain rfl : y = y' := add_right_cancel (congrArg (fun p : Space => p 1) e)
  have e0 := congrArg (fun p : Space => p 0) e
  have h0 := smoothStep_nonneg (z - 1 / 2 - 2)
  have h1 := smoothStep_le_one (z - 1 / 2 - 2)
  have key : ∀ {a b : ℝ}, a < b → frontPoint f v ((a, y), z) 0 < frontPoint f v ((b, y), z) 0 :=
    fun {a b} hab => by
      have hfab := hf.strictMono (show 2 * (v : ℝ) + 1 / 2 - b < 2 * v + 1 / 2 - a by linarith)
      simp only [frontPoint, frontStrand, Matrix.cons_val_zero, PiLp.toLp_apply]
      rcases h1.eq_or_lt with h | h
      · rw [h]
        linarith
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 hfab.le), mul_pos (sub_pos.2 h) (sub_pos.2 hab)]
  rcases lt_trichotomy x x' with h | rfl | h
  exacts [((key h).ne e0).elim, rfl, ((key h).ne' e0).elim]

/-- The differential of `frontPoint` is bijective. -/
theorem bijective_fderiv_frontPoint (hf : IsIncrDiffeo f) (v : ℕ) (q : (ℝ × ℝ) × ℝ) :
    Bijective (fderiv ℝ (frontPoint f v) q) := by
  have hA : DifferentiableAt ℝ (frontPoint f v) q :=
    (contDiff_frontPoint hf v).differentiable (by simp) q
  have hS (a : ℝ) : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => smoothStep (q.2 - 1 / 2 - a))
      (deriv smoothStep (q.2 - 1 / 2 - a) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) q :=
    (smoothStep_differentiableAt _).hasDerivAt.comp_hasFDerivAt q
      ((hasFDerivAt_snd.sub_const (1 / 2)).sub_const a)
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst
  have hx' := hx.const_add (2 * (v : ℝ) - 1 / 2)
  have hy := ((hf.hasDerivAt _).comp_hasFDerivAt q (hx.const_sub (2 * (v : ℝ) + 1 / 2))).const_sub
    (4 * (v : ℝ) + 2)
  have h0 := hx'.add ((hS 2).mul (hy.sub hx'))
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd.add (((hS 1).sub (hS 3)).const_mul (-(2 / 3)))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const (1 / 2)
  set A := fderiv ℝ (frontPoint f v) q
  have hA' := fun i : Fin 3 =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q hA.hasFDerivAt
  have e0 : ∀ w, A w 0 = _ := fun w => DFunLike.congr_fun ((hA' 0).unique h0) w
  have e1 : ∀ w, A w 1 = _ := fun w => DFunLike.congr_fun ((hA' 1).unique h1) w
  have e2 : ∀ w, A w 2 = w.2 := fun w => DFunLike.congr_fun ((hA' 2).unique h2) w
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun w hw => ?_
    have z2 : w.2 = 0 := (e2 w).symm.trans (by rw [hw]; rfl)
    have z1 : 0 = w.1.2 := by simpa [hw, z2] using e1 w
    have z0 : 0 = w.1.1 + smoothStep (q.2 - 1 / 2 - 2) *
        (deriv f (2 * v + 1 / 2 - q.1.1) * w.1.1 - w.1.1) := by simpa [hw, z2] using e0 w
    have hpos : 0 < 1 - smoothStep (q.2 - 1 / 2 - 2) +
        smoothStep (q.2 - 1 / 2 - 2) * deriv f (2 * v + 1 / 2 - q.1.1) := by
      have h3 := smoothStep_nonneg (q.2 - 1 / 2 - 2)
      have h4 := hf.deriv_pos (2 * v + 1 / 2 - q.1.1)
      rcases (smoothStep_le_one (q.2 - 1 / 2 - 2)).eq_or_lt with h | h
      · rwa [h, sub_self, zero_add, one_mul]
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h3 h4.le)
    have z3 : w.1.1 = 0 := by
      refine (mul_eq_zero.1 (?_ : w.1.1 * _ = 0)).resolve_right hpos.ne'
      linarith
    exact Prod.ext (Prod.ext z3 z1.symm) z2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp)).1 hinj⟩

/-- **The tube in front of a standing 1-handle.** -/
theorem isTube_front {R : Region} (hfree : ∀ p : Space, 2 * (v : ℝ) - 1 < p 0 → 1 / 8 < p 2 →
      p 2 < 7 → p 0 < 2 * v ∨ 3 / 4 < p 2 → p ∈ R.carrier ∧
        ∀ ψ ∈ R.feet, ∀ b, ∀ u ∈ closedBall (0 : Space) 2, ψ b u ≠ p)
    (hf : IsIncrDiffeo f) {w : ℝ} (hw : w < 1 / 2) (hfw : f (2 * v + 1 / 2 + w) < 2 * v + 3 / 4)
    (x₀ : R.Front) :
    (∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) (13 / 2),
      IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ (fun q => R.point x₀ (frontPoint f v q)) q) ∧
    InjOn (fun q : (ℝ × ℝ) × ℝ => R.point x₀ (frontPoint f v q))
      ({x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) (13 / 2)) := by
  have key : ∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) (13 / 2),
      frontPoint f v q ∈ R.carrier ∧
        ∀ ψ ∈ R.feet, ∀ b, ∀ u ∈ closedBall (0 : Space) 2, ψ b u ≠ frontPoint f v q := by
    rintro q ⟨⟨hx, -⟩, hz⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have h2 : frontPoint f v q 2 = q.2 + 1 / 2 := rfl
    have h0 : frontPoint f v q 0 = 2 * v - 1 / 2 + q.1.1 + smoothStep (q.2 - 1 / 2 - 2) *
        (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1) - (2 * v - 1 / 2 + q.1.1)) := rfl
    have hf1 := hf.strictMono (show 2 * (v : ℝ) + 1 / 2 - q.1.1 < 2 * v + 1 / 2 + w by linarith)
    refine hfree _ ?_ (by linarith [hz.1]) (by linarith [hz.2]) ?_
    · have h3 := smoothStep_nonneg (q.2 - 1 / 2 - 2)
      have h4 : 0 ≤ smoothStep (q.2 - 1 / 2 - 2) *
          (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1) - (2 * v - 1 / 2 + q.1.1)) :=
        mul_nonneg h3 (by linarith)
      linarith
    · refine or_iff_not_imp_right.2 fun h => ?_
      rw [h0, smoothStep_of_le (by linarith), zero_mul]
      linarith
  have hout : ∀ q ∈ {x : ℝ × ℝ | |x.1| < w ∧ |x.2| < 1 / 3} ×ˢ Ioo (-3 / 8 : ℝ) (13 / 2),
      frontPoint f v q ∈ R.outside := fun q hq => by
    refine ⟨(key q hq).1, fun h => ?_⟩
    obtain ⟨ψ, hψ, b, u, hu, e⟩ := by simpa only [mem_iUnion, exists_prop] using h
    exact (key q hq).2 ψ hψ b u (closedBall_subset_closedBall (by norm_num) hu) e
  refine ⟨fun q hq => IsLocalDiffeomorphAt.comp (𝓡 3) _
    (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => (contDiff_frontPoint hf v).contDiffAt)
      ((contDiff_frontPoint hf v).differentiable (by simp) q).hasFDerivAt
      (bijective_fderiv_frontPoint hf v q))
    (Region.isLocalDiffeomorphAt_point (hout q hq)), fun q hq q' hq' e => ?_⟩
  obtain e | ⟨ψ, hψ, b, u, hu, e, -⟩ := (Region.point_eq_point_iff (hout q hq) (hout q' hq')).1 e
  · exact injective_frontPoint hf v e
  · exact ((key q hq).2 ψ hψ b u (mem_closedBall_of_mem_shell hu) e.symm).elim

end FurtherNotions.KirbySlideOff

end
