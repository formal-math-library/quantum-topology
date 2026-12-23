/-
The tubes cut out on the sphere by the ends of the tubes around the cylinders of a concordance.
-/
import Canon.Knot.PositiveTube
import Canon.Lemmas.Knot.ConcordanceComplement.Tubes
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Topology.LocalDegree

/-!
# The ends of the tubes of a concordance

Both ends of a tube around a cylinder of a concordance are cones, so that the radial projection
of an end is an open tube in the sphere around a component of the link. It is positive, because
the ends preserve orientation.

## Main definitions and results

* `Knot.CylinderTubes.endTube`: the radial projection of an end.
* `Knot.CylinderTubes.isPositiveTube_endTube`: it is a positive tube.
* `Knot.CylinderTubes.endTube_core_zero`, `Knot.CylinderTubes.endTube_core_one`: its core.
-/

open scoped Topology
open Set Filter Metric

namespace Knot

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C) (i : Fin m)

/-- Discs of radius one shrink into the open disc. -/
theorem norm_inv_sqrt_two_smul_lt {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(√2)⁻¹ • w‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hw) ?_
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_sqrt_two)

/-- Over the collars the tubes are cones. -/
theorem apply_add {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) {z : Circle} {c : ℝ} {w : ℂ}
    (hw : ‖w‖ < 1) (hc : 0 ≤ s * c) :
    T.toFun i (z, u + c, w) = Real.exp c • T.toFun i (z, u, w) := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [zero_add, T.apply_of_nonpos i z c w hw (by linarith)]
  · rw [T.apply_of_one_le i z (1 + c) w hw (by linarith), add_sub_cancel_left]

/-- The radial projection of the shrunk tube at the height `u`. -/
noncomputable def endTube (u : ℝ) (x : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖⁻¹ • T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ)),
    mem_sphere_zero_iff_norm.2 <| by
      have h := T.ne_zero i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))
        (norm_inv_sqrt_two_smul_lt (mem_closedBall_zero_iff.1 x.2.2))
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The projection of an end is continuous. -/
theorem continuous_endTube (u : ℝ) : Continuous (T.endTube i u) := by
  have h : Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ)) := (T.continuous i).comp (by fun_prop)
  exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.2 (T.ne_zero i _
    (norm_inv_sqrt_two_smul_lt (mem_closedBall_zero_iff.1 x.2.2)))).smul h).subtype_mk _

/-- The core of the lower end is the lower curve. -/
theorem endTube_core_zero (t : ℝ) :
    (T.endTube i 0 (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin 4)) = p i t := by
  simp only [endTube, smul_zero, T.core]
  rw [C.apply_of_lt i t 0 C.ε_pos, Real.exp_zero, one_smul, C.norm_bottom, inv_one, one_smul]

/-- The core of the upper end is the upper curve. -/
theorem endTube_core_one (t : ℝ) :
    (T.endTube i 1 (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) :
      EuclideanSpace ℝ (Fin 4)) = q i t := by
  simp only [endTube, smul_zero, T.core]
  rw [C.apply_of_gt i t 1 (by linarith [C.ε_pos]), norm_smul, C.norm_top, mul_one,
    Real.norm_of_nonneg (Real.exp_pos 1).le, inv_smul_smul₀ (Real.exp_pos 1).ne']

/-- The projections of one end of two tubes are disjoint, and each is injective. -/
theorem endTube_injective {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) {j : Fin m}
    {x y : Circle × closedBall (0 : ℂ) 1} (h : T.endTube i u x = T.endTube j u y) :
    i = j ∧ x = y := by
  have hlt : ∀ v : Circle × closedBall (0 : ℂ) 1, ‖(√2)⁻¹ • (v.2 : ℂ)‖ < 1 := fun v =>
    norm_inv_sqrt_two_smul_lt (mem_closedBall_zero_iff.1 v.2.2)
  -- if one point is a multiple of the other on the side of the cone, they agree
  have key : ∀ (a b : Fin m) (v v' : Circle × closedBall (0 : ℂ) 1) (c : ℝ), 0 ≤ s * c →
      T.toFun a (v.1, u, (√2)⁻¹ • (v.2 : ℂ)) =
        Real.exp c • T.toFun b (v'.1, u, (√2)⁻¹ • (v'.2 : ℂ)) → a = b ∧ v = v' := by
    intro a b v v' c hc he
    rw [← T.apply_add b hu (hlt v') hc] at he
    obtain ⟨h1, h2⟩ := T.injective a b _ _ (hlt v) (hlt v') he
    simp only [Prod.ext_iff] at h2
    exact ⟨h1, Prod.ext h2.1
      (Subtype.ext (smul_right_injective ℂ (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)) h2.2.2))⟩
  have he := congrArg Subtype.val h
  simp only [endTube] at he
  set a := T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))
  set b := T.toFun j (y.1, u, (√2)⁻¹ • (y.2 : ℂ))
  have hpos : 0 < ‖a‖ ∧ 0 < ‖b‖ :=
    ⟨norm_pos_iff.2 (T.ne_zero i _ (hlt x)), norm_pos_iff.2 (T.ne_zero j _ (hlt y))⟩
  set c := Real.log (‖a‖ / ‖b‖) with hc
  have hab : a = Real.exp c • b := by
    rw [hc, Real.exp_log (div_pos hpos.1 hpos.2), div_eq_mul_inv, mul_smul, ← he,
      smul_inv_smul₀ hpos.1.ne']
  rcases le_total 0 (s * c) with hsc | hsc
  · exact key i j x y c hsc hab
  · obtain ⟨h1, h2⟩ := key j i y x (-c) (by linarith)
      (by rw [Real.exp_neg]; exact ((inv_smul_eq_iff₀ (Real.exp_pos c).ne').2 hab).symm)
    exact ⟨h1.symm, h2.symm⟩

/-- The projection of an end has local degree one on the cone. -/
theorem isOrientationPreservingAt_endTube {u : ℝ} (hu : u = 0 ∨ u = 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 0) (hx' : x 2 ^ 2 + x 3 ^ 2 < 1) :
    IsOrientationPreservingAt (solidTorusCone (T.endTube i u)) x := by
  let f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun y => T.toFun i (Circle.exp y.1, u, (√2)⁻¹ • y.2)
  have hfc : ContDiff ℝ 1 f :=
    ((T.contDiff_end i u hu).comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).of_le
      (by norm_num)
  let ρ : EuclideanSpace ℝ (Fin 4) → ℝ := fun v => ‖f (Tube.coneProj v)‖
  have hρc : Continuous ρ := (hfc.continuous.comp Tube.coneProj.continuous).norm
  have hxn : ‖(Tube.coneProj x).2‖ < 1 := by
    rw [Tube.coneProj_apply, Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) hx'
  have hnear : ∀ᶠ v in 𝓝 x, ‖(Tube.coneProj v).2‖ < 1 :=
    ((continuous_snd.comp Tube.coneProj.continuous).norm.tendsto x).eventually
      (Iio_mem_nhds hxn)
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → ‖(√2)⁻¹ • w‖ < 1 := fun w hw => norm_inv_sqrt_two_smul_lt hw.le
  have hρ : ∀ᶠ v in 𝓝 x, 0 < ρ v := hnear.mono fun v hv =>
    norm_pos_iff.2 (T.ne_zero i _ (hlt _ hv))
  -- the cone over the unprojected end
  let k : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun v => v 0 • f (Tube.coneProj v)
  -- the radial change
  let S : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
    v + ((v 0 / ρ v - v 0) • EuclideanSpace.single 0 (1 : ℝ))
  have hS : ∀ v, S v 0 = v 0 / ρ v ∧ ∀ j : Fin 4, j ≠ 0 → S v j = v j := fun v => by
    refine ⟨by simp [S], fun j hj => by simp [S, hj]⟩
  have hSproj : ∀ v, Tube.coneProj (S v) = Tube.coneProj v := fun v => by
    simp only [Tube.coneProj_apply, (hS v).2 1 (by decide), (hS v).2 2 (by decide),
      (hS v).2 3 (by decide)]
  have hcomp : solidTorusCone (T.endTube i u) =ᶠ[𝓝 x] k ∘ S := by
    filter_upwards [hnear] with v hv
    have hd : discPoint ⟨v 2, v 3⟩ = ⟨⟨v 2, v 3⟩, mem_closedBall_zero_iff.2 (by
        rw [Tube.coneProj_apply] at hv; exact hv.le)⟩ := by
      refine Subtype.ext ?_
      rw [Tube.coneProj_apply] at hv
      simp [discPoint, max_eq_left hv.le]
    have hv' : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := by
      rw [Tube.coneProj_apply, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos] at hv
      linarith
    rw [solidTorusCone, if_pos hv', hd]
    simp only [k, Function.comp_apply, hSproj, (hS v).1, endTube, ρ]
    simp only [f, Tube.coneProj_apply, smul_smul, div_eq_mul_inv]
  -- the radial change preserves orientation
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hρ
  have hball' : ∀ v ∈ ball x ε, 0 < ρ v := fun v hv => hball hv
  have hSop : IsOrientationPreservingAt S x := by
    refine isOrientationPreservingAt_of_segment hε ?_ fun t ht y hy h => hy.2 ?_
    · have h1 : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 4) => v 0) (ball x ε) :=
        (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousOn
      have h2 : ContinuousOn (fun v => v 0 / ρ v - v 0) (ball x ε) :=
        (h1.div hρc.continuousOn fun v hv => (hball' v hv).ne').sub h1
      exact continuousOn_id.add (h2.smul continuousOn_const)
    have h' : ∀ j, (1 - t) * (S y j - S x j) + t * (y j - x j) = 0 := fun j => by
      simpa using congrArg (fun e : EuclideanSpace ℝ (Fin 4) => e j) h
    have hj : ∀ j, j ≠ 0 → y j = x j := fun j hj0 => by
      have := h' j
      rw [(hS y).2 j hj0, (hS x).2 j hj0] at this
      linarith
    have hρy : ρ y = ρ x := by
      simp only [ρ, Tube.coneProj_apply, hj 1 (by decide), hj 2 (by decide), hj 3 (by decide)]
    have h0 : ((1 - t) / ρ x + t) * (y 0 - x 0) = 0 := by
      have := h' 0
      rw [(hS y).1, (hS x).1, hρy] at this
      linear_combination this
    have hpos : 0 < (1 - t) / ρ x + t := by
      have hr := hball' x (mem_ball_self hε)
      rcases ht.2.lt_or_eq with h1 | h1
      · have : 0 < (1 - t) / ρ x := div_pos (sub_pos.2 h1) hr
        linarith [ht.1]
      · simp [h1]
    show y = x
    ext j
    by_cases hj0 : j = 0
    · subst hj0
      linarith [(mul_eq_zero.1 h0).resolve_left hpos.ne']
    · exact hj j hj0
  -- the cone preserves orientation
  have hkop : IsOrientationPreservingAt k (S x) := by
    set D := fderiv ℝ f (Tube.coneProj (S x)) with hD
    let J : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.of fun (a b : Fin 4) =>
      (![f (Tube.coneProj (S x)), D (1, 0), D (0, 1), D (0, Complex.I)] a) b).transpose *
        Matrix.diagonal ![1, S x 0, S x 0, S x 0]
    have hdet : J.det = S x 0 ^ 3 * Tube.frameDet f (Tube.coneProj (S x)) := by
      simp only [J, Tube.frameDet, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
        Fin.prod_univ_four, ← hD]
      simp
      ring
    have hf : 0 < Tube.frameDet f (Tube.coneProj (S x)) := by
      rw [frameDet_comp_smul (f := fun y : ℝ × ℂ => T.toFun i (Circle.exp y.1, u, y.2)) (√2)⁻¹
        (Tube.coneProj (S x)) ((T.contDiff_end i u hu).differentiable (by simp) _), hSproj]
      exact mul_pos (by positivity) (T.frameDet_pos i u hu _ (hlt _ hxn))
    refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply (A := J) (fun j => ?_)
      (Eventually.of_forall fun y => ((EuclideanSpace.proj (0 : Fin 4)).continuous.smul
        (hfc.continuous.comp Tube.coneProj.continuous)).continuousAt) ?_
    · have hj : HasFDerivAt (fun v => f (Tube.coneProj v) j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (D.comp Tube.coneProj)) (S x) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (S x)
          (((hfc.differentiable (by simp)) _).hasFDerivAt.comp (S x) Tube.coneProj.hasFDerivAt)
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := S x)).mul
        hj).congr_fderiv ?_
      ext h
      have hdec : Tube.coneProj h = h 1 • ((1, 0) : ℝ × ℂ) + h 2 • ((0, 1) : ℝ × ℂ) +
          h 3 • ((0, Complex.I) : ℝ × ℂ) := by
        rw [Tube.coneProj_apply]
        refine Prod.ext ?_ ?_
        · simp
        · apply Complex.ext <;> simp
      have hDh : D (Tube.coneProj h) = h 1 • D (1, 0) + h 2 • D (0, 1) +
          h 3 • D (0, Complex.I) := by
        rw [hdec, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        Fin.sum_univ_four, J, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, hDh,
        PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      ring
    · rw [hdet, (hS x).1]
      exact mul_pos (pow_pos (div_pos hx (hball' x (mem_ball_self hε))) 3) hf
  exact (hkop.comp hSop).congr hcomp.symm

/-- **The projection of an end is a positive tube** of its core. -/
theorem isPositiveTube_endTube {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) :
    IsPositiveTube
      (range fun t => T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩))
      (T.endTube i u) := by
  have hu' : u = 0 ∨ u = 1 := hu.imp And.left And.left
  refine ⟨⟨((T.continuous_endTube i u).isClosedEmbedding
    fun x y h => (T.endTube_injective i hu h).2).isEmbedding, ?_, ?_⟩,
    fun x hx hx' => T.isOrientationPreservingAt_endTube i hu' hx hx'⟩
  · ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨Complex.arg (z : ℂ), by
        simp only [Circle.exp_arg, show w = ⟨0, mem_closedBall_self zero_le_one⟩ from Subtype.ext hw]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl, rfl⟩
  · -- the rays through the open collar of the tube cover a neighbourhood of the core
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨t, rfl⟩
    let U : Set (Circle × ℝ × ℂ) := {x | 0 < s * (x.2.1 - u) ∧ ‖x.2.2‖ < (√2)⁻¹}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (show Continuous fun x : Circle × ℝ × ℂ => s * (x.2.1 - u) by
        fun_prop)).inter
      (isOpen_lt (show Continuous fun x : Circle × ℝ × ℂ => ‖x.2.2‖ by fun_prop) continuous_const)
    have h1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
    have hopen := T.isOpen_image i U hU fun x hx => hx.2.trans h1
    let O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⋃ c ∈ Ioi (0 : ℝ), (fun y => c • (y : EuclideanSpace ℝ (Fin 4))) ⁻¹' (T.toFun i '' U)
    refine Filter.mem_of_superset ((isOpen_biUnion fun c _ => hopen.preimage
      (continuous_subtype_val.const_smul c)).mem_nhds (?_ : _ ∈ O)) ?_
    · -- the core
      have hs : s * s = 1 := by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
      have h0 : ‖(0 : ℂ)‖ < 1 := by simp
      have hne := T.ne_zero i (Circle.exp t, u, 0) h0
      refine mem_biUnion (x := Real.exp s * ‖T.toFun i (Circle.exp t, u, 0)‖)
        (mul_pos (Real.exp_pos s) (norm_pos_iff.2 hne))
        ⟨(Circle.exp t, u + s, 0), ⟨by rw [add_sub_cancel_left, hs]; exact one_pos,
          by rw [norm_zero]; positivity⟩, ?_⟩
      rw [T.apply_add i hu h0 (by rw [hs]; exact zero_le_one)]
      simp only [endTube, smul_zero, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), mul_one]
    · intro y hy
      obtain ⟨c, hc, ⟨⟨z, v, w⟩, ⟨hv, hw⟩, hzv⟩⟩ := mem_iUnion₂.1 hy
      have hw2 : ‖(√2) • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
        exact (le_div_iff₀' (Real.sqrt_pos.2 two_pos)).1 (by rw [one_div]; exact hw.le)
      refine ⟨(z, ⟨(√2) • w, mem_closedBall_zero_iff.2 hw2⟩), Subtype.ext ?_⟩
      simp only [endTube, inv_smul_smul₀ (Real.sqrt_ne_zero'.2 two_pos)]
      have h := T.apply_add i hu (z := z) (c := v - u) (hw.trans h1) hv.le
      rw [add_sub_cancel] at h
      rw [h] at hzv
      set a := T.toFun i (z, u, w)
      have hy1 := congrArg norm hzv
      simp only [Pi.smul_apply] at hy1 hzv
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (le_of_lt hc), norm_eq_of_mem_sphere, mul_one] at hy1
      have hc' : c • (y : EuclideanSpace ℝ (Fin 4)) = Real.exp (v - u) • a := hzv.symm
      have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 (T.ne_zero i _ (hw.trans h1))
      refine smul_right_injective _ (Set.mem_Ioi.1 hc).ne' ?_
      simp only
      rw [hc', smul_smul, ← hy1, mul_assoc, mul_inv_cancel₀ ha, mul_one]

end CylinderTubes

end Knot
