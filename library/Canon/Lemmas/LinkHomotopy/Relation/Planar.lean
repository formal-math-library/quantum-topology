/-
A planar identity: the effect of a full twist on a lasso.
-/
import Canon.Lemmas.LinkHomotopy.Polygon
import Canon.Lemmas.LinkHomotopy.Relation.Algebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The twist of a lasso

In the plane let `La` and `Lc` be small triangular lassos from `-1` around `0` and around `i`.
The twist about `i` that is a full turn inside a circle through neither point and the identity
outside it carries `Lc` to a loop homotopic to `(La Lc) Lc (La Lc)⁻¹` in the disc about `i` of
radius `√2` without the two points.

## Main definitions and results

* `LinkHomotopy.Relation.lassoA`, `LinkHomotopy.Relation.lassoC`: the lassos, with a scale.
* `LinkHomotopy.Relation.twist`: the twist.
* `LinkHomotopy.Relation.twist_lassoC`: the identity.
-/

open Set Complex
open scoped unitInterval

noncomputable section

namespace LinkHomotopy.Relation

/-- The closed disc about `i` of radius `√2` without `0` and `i`. -/
def twoPunctured : Set ℂ :=
  Metric.closedBall Complex.I (Real.sqrt 2) \ {0, Complex.I}

/-- The lowest point of the big circle. -/
def lowPoint : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ) * Complex.I

/-- The rightmost point of the big circle. -/
def rightPoint : ℂ := (Real.sqrt 2 : ℝ) + Complex.I

/-- The highest point of the big circle. -/
def highPoint : ℂ := ((1 + Real.sqrt 2 : ℝ) : ℂ) * Complex.I

/-- The triangle from `-1` through `u` and `v`, with waiting times before and after. -/
def triangleLoop (u v : ℂ) : Path (-1 : ℂ) (-1) :=
  ((Path.refl (-1 : ℂ)).trans (poly (-1) [u, v] (-1))).trans (Path.refl (-1))

/-- The factor of a lasso of scale `s`: it comes down from `1` to `s`, waits and goes up again. -/
def lassoFactor (s : ℝ) : Path (1 : ℝ) 1 :=
  ((Path.segment (1 : ℝ) s).trans (Path.refl s)).trans (Path.segment s 1)

/-- The lasso of scale `s` from `-1` around `c`, shaped like the triangle through `u` and `v`. -/
def lasso (c u v : ℂ) (s : ℝ) : Path (-1 : ℂ) (-1) where
  toFun t := c + lassoFactor s t • (triangleLoop u v t - c)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The value of a lasso. -/
theorem lasso_apply (c u v : ℂ) (s : ℝ) (t : I) :
    lasso c u v s t = c + lassoFactor s t • (triangleLoop u v t - c) :=
  rfl

/-- The lasso around `0`. -/
def lassoA (s : ℝ) : Path (-1 : ℂ) (-1) := lasso 0 lowPoint rightPoint s

/-- The lasso around `i`. -/
def lassoC (s : ℝ) : Path (-1 : ℂ) (-1) := lasso Complex.I rightPoint highPoint s

/-- The factor of a lasso lies between the scale and `1`. -/
theorem lassoFactor_mem {s : ℝ} (hs : s ≤ 1) (t : I) : lassoFactor s t ∈ Icc s 1 :=
  Path.trans_mem
    (Path.trans_mem (Path.segment_mem_of_convex (convex_Icc s 1) ⟨hs, le_rfl⟩ ⟨le_rfl, hs⟩)
      fun _ => ⟨le_rfl, hs⟩)
    (Path.segment_mem_of_convex (convex_Icc s 1) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩) t

/-- The triangle lies in every convex set that holds its vertices. -/
theorem triangleLoop_mem_convex {K : Set ℂ} (hK : Convex ℝ K) {u v : ℂ} (h : (-1 : ℂ) ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) (t : I) : triangleLoop u v t ∈ K :=
  Path.trans_mem (Path.trans_mem (fun _ => h)
    (poly_mem_of_convex hK h (by simp [hu, hv]) h)) (fun _ => h) t

/-- A lasso lies in every convex set that holds the centre and the vertices. -/
theorem lasso_mem_convex {K : Set ℂ} (hK : Convex ℝ K) {c u v : ℂ} (hc : c ∈ K)
    (h : (-1 : ℂ) ∈ K) (hu : u ∈ K) (hv : v ∈ K) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) (t : I) :
    lasso c u v s t ∈ K :=
  hK.add_smul_sub_mem hc (triangleLoop_mem_convex hK h hu hv t)
    ⟨hs0.trans (lassoFactor_mem hs t).1, (lassoFactor_mem hs t).2⟩

/-- The half plane on which an affine function given by coefficients is at most a bound. -/
theorem convex_halfPlane (α β r : ℝ) : Convex ℝ {z : ℂ | α * z.re + β * z.im ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hx hy ⊢
  have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- A segment misses every point that an affine function separates from its end points. -/
theorem not_mem_segment {α β r : ℝ} {x y c : ℂ} (hx : α * x.re + β * x.im ≤ r)
    (hy : α * y.re + β * y.im ≤ r) (hc : r < α * c.re + β * c.im) : c ∉ segment ℝ x y :=
  fun h => hc.not_ge ((convex_halfPlane α β r).segment_subset hx hy h)

/-- A triangle whose sides miss a point misses it. -/
theorem triangleLoop_ne {u v c : ℂ} (h1 : c ∉ segment ℝ (-1 : ℂ) u) (h2 : c ∉ segment ℝ u v)
    (h3 : c ∉ segment ℝ v (-1 : ℂ)) (t : I) : triangleLoop u v t ≠ c := by
  have h0 : c ≠ -1 := fun e => h1 (e ▸ left_mem_segment ℝ _ _)
  refine Path.trans_mem (s := {c}ᶜ) (Path.trans_mem (fun _ => h0.symm) (poly_mem ?_))
    (fun _ => h0.symm) t
  exact ⟨subset_compl_singleton_iff.2 h1, subset_compl_singleton_iff.2 h2,
    subset_compl_singleton_iff.2 h3⟩

/-- A lasso of positive scale avoids its centre when its triangle does. -/
theorem lasso_ne_centre {c u v : ℂ} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) {t : I}
    (h : triangleLoop u v t ≠ c) : lasso c u v s t ≠ c := fun e => by
  rw [lasso_apply, add_eq_left, smul_eq_zero, sub_eq_zero] at e
  exact e.elim (hs0.trans_le (lassoFactor_mem hs t).1).ne' h

/-- Bounds for the square root of two. -/
theorem sqrt_two_bounds : 1.4 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 ∧
    Real.sqrt 2 * Real.sqrt 2 = 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    Real.mul_self_sqrt (by norm_num)⟩

/-- The vertices of the lasso triangles and the centres lie in the disc. -/
theorem vertices_mem : ∀ z ∈ ({-1, lowPoint, rightPoint, highPoint, 0, Complex.I} : Set ℂ),
    z ∈ Metric.closedBall Complex.I (Real.sqrt 2) := by
  intro z hz
  rw [mem_closedBall_iff_norm, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨-, -, h⟩ := sqrt_two_bounds
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [Complex.normSq_apply, lowPoint, rightPoint, highPoint]; try nlinarith)

/-- The lasso around `0` lies in the twice punctured disc. -/
theorem lassoA_mem {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (t : I) : lassoA s t ∈ twoPunctured := by
  obtain ⟨h1, h2, h3⟩ := sqrt_two_bounds
  have hb := vertices_mem
  refine ⟨lasso_mem_convex (convex_closedBall _ _) (hb 0 (by simp)) (hb _ (by simp))
    (hb _ (by simp)) (hb _ (by simp)) hs0.le hs t, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨lasso_ne_centre hs0 hs (triangleLoop_ne ?_ ?_ ?_ t), fun e => ?_⟩
  · exact not_mem_segment (α := Real.sqrt 2 - 1) (β := 1) (r := 1 - Real.sqrt 2)
      (by simp) (by simp [lowPoint]) (by simp; linarith)
  · exact not_mem_segment (α := -1) (β := 1) (r := 1 - Real.sqrt 2)
      (by simp [lowPoint]) (by simp [rightPoint]) (by simp; linarith)
  · exact not_mem_segment (α := 1) (β := -(Real.sqrt 2 + 1)) (r := -1)
      (by simp [rightPoint]) (by simp) (by simp)
  · have hK : lassoA s t ∈ {z : ℂ | -1 * z.re + (Real.sqrt 2 + 1) * z.im ≤ 1} :=
      lasso_mem_convex (convex_halfPlane _ _ _) (by simp) (by simp)
        (by simp [lowPoint]; nlinarith) (by simp [rightPoint]) hs0.le hs t
    rw [e] at hK
    simp at hK
    linarith

/-- The lasso around `i` lies in the twice punctured disc. -/
theorem lassoC_mem {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (t : I) : lassoC s t ∈ twoPunctured := by
  obtain ⟨h1, h2, h3⟩ := sqrt_two_bounds
  have hb := vertices_mem
  refine ⟨lasso_mem_convex (convex_closedBall _ _) (hb _ (by simp)) (hb _ (by simp))
    (hb _ (by simp)) (hb _ (by simp)) hs0.le hs t, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨fun e => ?_, lasso_ne_centre hs0 hs (triangleLoop_ne ?_ ?_ ?_ t)⟩
  · have hK : lassoC s t ∈ {z : ℂ | 1 * z.re + -(Real.sqrt 2 + 1) * z.im ≤ -1} :=
      lasso_mem_convex (convex_halfPlane _ _ _) (by simp) (by simp)
        (by simp [rightPoint]) (by simp [highPoint]; nlinarith) hs0.le hs t
    rw [e] at hK
    simp at hK
    linarith
  · exact not_mem_segment (α := -1) (β := Real.sqrt 2 + 1) (r := 1)
      (by simp) (by simp [rightPoint]) (by simp)
  · exact not_mem_segment (α := -1) (β := -1) (r := -(1 + Real.sqrt 2))
      (by simp [rightPoint]) (by simp [highPoint]) (by simp)
  · exact not_mem_segment (α := 1 + Real.sqrt 2) (β := -1) (r := -(1 + Real.sqrt 2))
      (by simp [highPoint]) (by simp) (by simp)

/-- Lassos of two scales around one centre are homotopic. -/
theorem lasso_homotopicIn {c u v : ℂ} {s s' : ℝ} {S : Set ℂ}
    (h : ∀ r ∈ segment ℝ s s', ∀ t, lasso c u v r t ∈ S) :
    (lasso c u v s).HomotopicIn S (lasso c u v s') := by
  let r : I → ℝ := fun w => (1 - (w : ℝ)) * s + w * s'
  have hr : ∀ w, r w ∈ segment ℝ s s' := fun w =>
    ⟨1 - (w : ℝ), w, by linarith [w.2.2], w.2.1, by ring, rfl⟩
  have hF : Continuous fun z : I × I => lassoFactor (r z.1) z.2 := by
    refine Path.trans_continuous_family (a := fun _ : I => (1 : ℝ)) (b := r) (c := fun _ => 1)
      (fun w => (Path.segment (1 : ℝ) (r w)).trans (Path.refl (r w))) ?_
      (fun w => Path.segment (r w) 1) ?_
    · refine Path.trans_continuous_family (a := fun _ : I => (1 : ℝ)) (b := r) (c := r)
        (fun w => Path.segment (1 : ℝ) (r w)) ?_ (fun w => Path.refl (r w)) ?_
      · show Continuous fun z : I × I => AffineMap.lineMap (1 : ℝ) (r z.1) (z.2 : ℝ)
        simp only [AffineMap.lineMap_apply_module, r]
        fun_prop
      · show Continuous fun z : I × I => r z.1
        fun_prop
    · show Continuous fun z : I × I => AffineMap.lineMap (r z.1) (1 : ℝ) (z.2 : ℝ)
      simp only [AffineMap.lineMap_apply_module, r]
      fun_prop
  refine Path.HomotopicIn.of_homotopy
    { toFun := fun z => c + lassoFactor (r z.1) z.2 • (triangleLoop u v z.2 - c)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [r, lasso_apply]
      map_one_left := fun t => by simp [r, lasso_apply]
      prop' := fun w t ht => by rcases ht with rfl | rfl <;> simp } fun z => h _ (hr z.1) z.2

/-- The lasso at scale `1` is the triangle. -/
theorem lasso_one (c u v : ℂ) : lasso c u v 1 = triangleLoop u v := by
  refine Path.ext (funext fun t => ?_)
  have h : lassoFactor 1 t = 1 := le_antisymm (lassoFactor_mem le_rfl t).2 (lassoFactor_mem le_rfl t).1
  simp [lasso_apply, h]

/-! ### Turns about `i` -/

/-- The cut-off of the twist as a function of the distance to `i`. -/
def twistCut (r : ℝ) : ℝ := max 0 (min 1 ((1.07 - r) / 0.04))

/-- The twist by `2π u` about `i` inside radius `1.03`, fading out up to radius `1.07`. -/
def twist (u : ℝ) (z : ℂ) : ℂ :=
  Complex.I + (z - Complex.I) * Circle.exp (2 * Real.pi * (u * twistCut ‖z - Complex.I‖))

/-- The twist is jointly continuous. -/
theorem continuous_twist : Continuous fun w : ℝ × ℂ => twist w.1 w.2 := by
  unfold twist twistCut
  fun_prop

/-- A twist is continuous. -/
theorem continuous_twist_right (u : ℝ) : Continuous (twist u) :=
  continuous_twist.comp (Continuous.prodMk_right u)

/-- A twist keeps the distance to `i`. -/
theorem norm_twist_sub (u : ℝ) (z : ℂ) : ‖twist u z - Complex.I‖ = ‖z - Complex.I‖ := by
  rw [twist, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]

/-- A twist is injective. -/
theorem twist_injective (u : ℝ) : Function.Injective (twist u) := fun x y h => by
  have hn := congrArg (fun z => ‖z - Complex.I‖) h
  simp only [norm_twist_sub] at hn
  rw [twist, twist, hn, add_right_inj, mul_eq_mul_right_iff] at h
  rcases h with h | h
  · exact sub_left_inj.1 h
  · exact absurd h (Circle.coe_ne_zero _)

/-- The distance of the base point to `i`. -/
theorem norm_base : ‖(-1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  simp [Complex.norm_def, Complex.normSq_apply]
  norm_num

/-- Outside radius `1.07` a twist is the identity. -/
theorem twist_of_le {u : ℝ} {z : ℂ} (h : 1.07 ≤ ‖z - Complex.I‖) : twist u z = z := by
  have : twistCut ‖z - Complex.I‖ = 0 := max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))
  simp [twist, this]

/-- The full twist is the identity inside radius `1.03`. -/
theorem twist_one_of_le {z : ℂ} (h : ‖z - Complex.I‖ ≤ 1.03) : twist 1 z = z := by
  have : twistCut ‖z - Complex.I‖ = 1 := by
    unfold twistCut
    rw [min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith), max_eq_right zero_le_one]
  simp [twist, this]

/-- The twist by no angle is the identity. -/
theorem twist_zero (z : ℂ) : twist 0 z = z := by simp [twist]

/-- A twist fixes the base point. -/
theorem twist_neg_one (u : ℝ) : twist u (-1) = -1 :=
  twist_of_le (by rw [norm_base]; linarith [sqrt_two_bounds.1])

/-- The point of the big circle at the given fraction of a turn from `-1`. -/
def circlePoint (f : ℝ) : ℂ :=
  Complex.I + (-1 - Complex.I) * Circle.exp (2 * Real.pi * f)

/-- The part of the big circle between two fractions of a turn, at constant speed. -/
def arc (f g : ℝ) : Path (circlePoint f) (circlePoint g) where
  toFun t := circlePoint ((1 - (t : ℝ)) * f + t * g)
  continuous_toFun := by unfold circlePoint; fun_prop
  source' := by simp
  target' := by simp

/-- The big circle stays off the two points. -/
theorem circlePoint_mem (f : ℝ) : circlePoint f ∈ twoPunctured := by
  obtain ⟨h1, h2, h3⟩ := sqrt_two_bounds
  have e : ‖circlePoint f - Complex.I‖ = Real.sqrt 2 := by
    rw [circlePoint, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, norm_base]
  refine ⟨mem_closedBall_iff_norm.2 e.le, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> intro h <;> rw [h] at e <;> simp at e <;> linarith

/-- The circle point at the fraction `f` in terms of sine and cosine. -/
theorem circlePoint_re_im (f : ℝ) :
    (circlePoint f).re = Real.sin (2 * Real.pi * f) - Real.cos (2 * Real.pi * f) ∧
      (circlePoint f).im = 1 - Real.sin (2 * Real.pi * f) - Real.cos (2 * Real.pi * f) := by
  constructor <;>
    simp only [circlePoint, Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> ring

/-- The affine function that is `√2` times the cosine of the angle to the direction at the
fraction `m` of a turn. -/
theorem circlePoint_dir (f m : ℝ) :
    (Real.sin (2 * Real.pi * m) - Real.cos (2 * Real.pi * m)) * (circlePoint f).re +
      (-Real.sin (2 * Real.pi * m) - Real.cos (2 * Real.pi * m)) * ((circlePoint f).im - 1) =
      2 * Real.cos (2 * Real.pi * (f - m)) := by
  obtain ⟨h1, h2⟩ := circlePoint_re_im f
  rw [h1, h2, mul_sub (2 * Real.pi), Real.cos_sub]
  ring

/-- The cosine is at least its value at the half width inside the interval. -/
theorem cos_le_cos_of_abs_le {x h : ℝ} (hx : |x| ≤ h) (hh : h ≤ Real.pi) :
    Real.cos h ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hh hx

/-- A short arc is homotopic to its chord off the two points, if `0` is not in the direction of
the arc. -/
theorem arc_homotopicIn_segment {f g : ℝ} (hfg : f ≤ g) (hlt : g - f < 1 / 2)
    (h0 : Real.sin (2 * Real.pi * ((f + g) / 2)) + Real.cos (2 * Real.pi * ((f + g) / 2)) <
      2 * Real.cos (Real.pi * (g - f))) :
    (arc f g).HomotopicIn twoPunctured (Path.segment (circlePoint f) (circlePoint g)) := by
  set m := (f + g) / 2 with hm
  set α := Real.sin (2 * Real.pi * m) - Real.cos (2 * Real.pi * m) with hα
  set β := -Real.sin (2 * Real.pi * m) - Real.cos (2 * Real.pi * m) with hβ
  have hπ := Real.pi_pos
  have hK : Convex ℝ (Metric.closedBall Complex.I (Real.sqrt 2) ∩
      {z : ℂ | -α * z.re + -β * z.im ≤ -β - 2 * Real.cos (Real.pi * (g - f))}) :=
    (convex_closedBall _ _).inter (convex_halfPlane _ _ _)
  have harc : ∀ x, f ≤ x → x ≤ g → circlePoint x ∈ Metric.closedBall Complex.I (Real.sqrt 2) ∩
      {z : ℂ | -α * z.re + -β * z.im ≤ -β - 2 * Real.cos (Real.pi * (g - f))} := by
    intro x hx hx'
    refine ⟨(circlePoint_mem x).1, ?_⟩
    have h1 := circlePoint_dir x m
    rw [← hα, ← hβ] at h1
    have h2 : Real.cos (Real.pi * (g - f)) ≤ Real.cos (2 * Real.pi * (x - m)) := by
      refine cos_le_cos_of_abs_le ?_ (by nlinarith)
      rw [abs_le, hm]
      constructor <;> nlinarith
    show -α * (circlePoint x).re + -β * (circlePoint x).im ≤ _
    linarith
  refine Path.HomotopicIn.of_convex hK (S := twoPunctured) (fun z hz => ⟨hz.1, ?_⟩) (fun t => ?_) ?_
  · have hz2 : -α * z.re + -β * z.im ≤ -β - 2 * Real.cos (Real.pi * (g - f)) := hz.2
    have hpos : 0 < Real.cos (Real.pi * (g - f)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro h <;> rw [h] at hz2 <;> simp at hz2 <;> linarith
  · refine harc _ ?_ ?_ <;> nlinarith [t.2.1, t.2.2]
  · exact Path.segment_mem_of_convex hK (harc f le_rfl hfg) (harc g hfg le_rfl)

/-- The named points of the big circle. -/
theorem circlePoint_values : circlePoint 0 = -1 ∧ circlePoint (1 / 8) = lowPoint ∧
    circlePoint (3 / 8) = rightPoint ∧ circlePoint (5 / 8) = highPoint ∧ circlePoint 1 = -1 := by
  have k1 : 2 * Real.pi * (1 / 8) = Real.pi / 4 := by ring
  have k3 : 2 * Real.pi * (3 / 8) = Real.pi - Real.pi / 4 := by ring
  have k5 : 2 * Real.pi * (5 / 8) = Real.pi / 4 + Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Complex.ext ?_ ?_ <;>
    first | rw [(circlePoint_re_im _).1] | rw [(circlePoint_re_im _).2]
  all_goals
    simp only [k1, k3, k5, mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.sin_two_pi,
      Real.cos_two_pi, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp [lowPoint, rightPoint, highPoint]
    try ring

/-- The big circle is homotopic to the product of the two lassos of scale `1`. -/
theorem arc_homotopicIn_lassos :
    ((arc 0 1).cast circlePoint_values.1.symm circlePoint_values.2.2.2.2.symm).HomotopicIn
      twoPunctured ((lassoA 1).trans (lassoC 1)) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := circlePoint_values
  have hπ := Real.pi_pos
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  let A : Path (circlePoint 0) (circlePoint 1) :=
    (arc 0 (1 / 8)).trans ((arc (1 / 8) (3 / 8)).trans ((arc (3 / 8) (5 / 8)).trans (arc (5 / 8) 1)))
  -- a monotone change of parameter on the circle
  have hlevel : (arc 0 1).HomotopicIn twoPunctured A := by
    let L : Path (0 : ℝ) 1 := (Path.segment (0 : ℝ) (1 / 8)).trans
      ((Path.segment (1 / 8 : ℝ) (3 / 8)).trans
        ((Path.segment (3 / 8 : ℝ) (5 / 8)).trans (Path.segment (5 / 8 : ℝ) 1)))
    have hc : Continuous circlePoint := by unfold circlePoint; fun_prop
    have h := ((Path.HomotopicIn.of_segment (S := (univ : Set ℝ)) (p := Path.segment (0 : ℝ) 1)
      (q := L) fun _ => subset_univ _).map hc (T := twoPunctured) fun x _ => circlePoint_mem x)
    have ea : ∀ f g : ℝ, ∀ t : I, circlePoint (Path.segment f g t) = arc f g t := fun f g t => by
      simp [arc, AffineMap.lineMap_apply_module]
    convert h using 1
    · exact Path.ext (funext fun t => (ea 0 1 t).symm)
    · refine Path.ext (funext fun t => ?_)
      simp only [A, L, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> exact (ea _ _ _).symm
  have hchord : A.HomotopicIn twoPunctured
      ((Path.segment _ (circlePoint (1 / 8))).trans ((Path.segment _ (circlePoint (3 / 8))).trans
        ((Path.segment _ (circlePoint (5 / 8))).trans (Path.segment _ _)))) := by
    refine (arc_homotopicIn_segment (by norm_num) (by norm_num) ?_).hcomp
      ((arc_homotopicIn_segment (by norm_num) (by norm_num) ?_).hcomp
        ((arc_homotopicIn_segment (by norm_num) (by norm_num) ?_).hcomp
          (arc_homotopicIn_segment (by norm_num) (by norm_num) ?_)))
    · rw [show 2 * Real.pi * ((0 + 1 / 8) / 2) = Real.pi / 8 by ring,
        show Real.pi * (1 / 8 - 0) = Real.pi / 8 by ring]
      nlinarith [Real.sin_lt (show 0 < Real.pi / 8 by positivity),
        Real.one_sub_sq_div_two_le_cos (x := Real.pi / 8), Real.pi_le_four, Real.two_le_pi]
    · rw [show 2 * Real.pi * ((1 / 8 + 3 / 8) / 2) = Real.pi / 2 by ring,
        show Real.pi * (3 / 8 - 1 / 8) = Real.pi / 4 by ring, Real.sin_pi_div_two,
        Real.cos_pi_div_two, Real.cos_pi_div_four]
      linarith
    · rw [show 2 * Real.pi * ((3 / 8 + 5 / 8) / 2) = Real.pi by ring,
        show Real.pi * (5 / 8 - 3 / 8) = Real.pi / 4 by ring, Real.sin_pi, Real.cos_pi,
        Real.cos_pi_div_four]
      linarith
    · rw [show 2 * Real.pi * ((5 / 8 + 1) / 2) = Real.pi / 8 + 3 * Real.pi / 2 by ring]
      rw [Real.sin_add, Real.cos_add, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
        show Real.pi * (1 - 5 / 8) = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 8 by positivity) (by linarith),
        Real.cos_pos_of_mem_Ioo (x := Real.pi / 8) ⟨by linarith, by linarith⟩]
  have hquad : ((arc 0 1).cast v0.symm v4.symm).HomotopicIn twoPunctured
      (poly (-1) [lowPoint, rightPoint, highPoint] (-1)) := by
    have h := (hlevel.trans hchord).cast v0.symm v4.symm
    convert h using 1
    refine Path.ext (funext fun t => ?_)
    simp only [poly, Path.cast_coe, Path.trans_apply]
    split_ifs <;> simp only [Path.segment_apply, v0, v1, v2, v3, v4]
  refine hquad.trans ?_
  rw [lassoA, lassoC, lasso_one, lasso_one]
  have mA := lassoA_mem one_pos le_rfl
  have mC := lassoC_mem one_pos le_rfl
  rw [lassoA, lasso_one] at mA
  rw [lassoC, lasso_one] at mC
  have hrA : ∀ t, Path.refl (-1 : ℂ) t ∈ twoPunctured := fun _ => by simpa using mA 0
  have hsub : ∀ {u v : ℂ}, (∀ t, triangleLoop u v t ∈ twoPunctured) →
      ∀ t, poly (-1) [u, v] (-1) t ∈ twoPunctured := fun {u v} h t => by
    have hr : range (poly (-1) [u, v] (-1)) ⊆ range (triangleLoop u v) := by
      simp only [triangleLoop, Path.trans_range]
      exact subset_union_left.trans' subset_union_right
    obtain ⟨t', ht'⟩ := hr (mem_range_self t)
    exact ht' ▸ h t'
  have e : ∀ {u v : ℂ}, (∀ t, triangleLoop u v t ∈ twoPunctured) →
      (triangleLoop u v).HomotopicIn twoPunctured (poly (-1) [u, v] (-1)) := fun h =>
    (Path.HomotopicIn.trans_refl (Path.trans_mem hrA (hsub h))).trans
      (Path.HomotopicIn.refl_trans (hsub h))
  refine Path.HomotopicIn.trans ?_ ((e mA).hcomp (e mC)).symm
  simp only [poly]
  have hes : ∀ {x y : ℂ} {l l' : Path (-1 : ℂ) (-1)}, segment ℝ x y ⊆ range l → l = l' →
      (∀ t, l' t ∈ twoPunctured) → ∀ t, Path.segment x y t ∈ twoPunctured := by
    rintro x y l l' h rfl hl t
    obtain ⟨t', e⟩ := h (by rw [← Path.range_segment]; exact mem_range_self t)
    exact e ▸ hl t'
  obtain ⟨eA1, eA2, eA3⟩ := edges_subset_range (-1 : ℂ) [lowPoint, rightPoint] (-1)
  obtain ⟨eC1, eC2, eC3⟩ := edges_subset_range (-1 : ℂ) [rightPoint, highPoint] (-1)
  have a1 := hes eA1 rfl (hsub mA)
  have a2 := hes eA2 rfl (hsub mA)
  have a3 := hes eA3 rfl (hsub mA)
  have c1 := hes eC1 rfl (hsub mC)
  have c2 := hes eC2 rfl (hsub mC)
  have c3 := hes eC3 rfl (hsub mC)
  refine Path.HomotopicIn.symm ?_
  refine (Path.HomotopicIn.assoc a1 (Path.trans_mem a2 a3)
    (Path.trans_mem c1 (Path.trans_mem c2 c3))).trans ((Path.HomotopicIn.refl a1).hcomp ?_)
  refine (Path.HomotopicIn.assoc a2 a3 (Path.trans_mem c1 (Path.trans_mem c2 c3))).trans
    ((Path.HomotopicIn.refl a2).hcomp ?_)
  refine ((Path.HomotopicIn.assoc a3 c1 (Path.trans_mem c2 c3)).symm).trans ?_
  refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.refl_trans (Path.trans_mem c2 c3))
  refine Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl (Path.trans_mem c2 c3))
  have : Path.segment (-1 : ℂ) rightPoint = (Path.segment rightPoint (-1)).symm :=
    (Path.segment_symm _ _).symm
  rw [this]
  exact Path.HomotopicIn.trans_symm a3

/-! ### The twist of the small lasso -/

/-- **The planar identity.** -/
theorem twist_lassoC :
    (((lassoC (1 / 10)).map (continuous_twist_right 1)).cast (twist_neg_one 1).symm
        (twist_neg_one 1).symm).HomotopicIn twoPunctured
      ((((lassoA (1 / 10)).trans (lassoC (1 / 10))).trans (lassoC (1 / 10))).trans
        ((lassoA (1 / 10)).trans (lassoC (1 / 10))).symm) := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  set e : ℂ := -1 - Complex.I with he
  have hne : ‖e‖ = Real.sqrt 2 := norm_base
  have hfix : twist 1 (-1) = -1 := twist_neg_one 1
  -- the tether and the small triangle
  set m : ℂ := Complex.I + (1 / 10 : ℝ) • e with hm
  let τ : Path (-1 : ℂ) m := Path.segment (-1) m
  let o : Path m m :=
    { toFun := fun t => Complex.I + (1 / 10 : ℝ) • (poly (-1) [rightPoint, highPoint] (-1) t -
        Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [hm, he]
      target' := by simp [hm, he] }
  have hlasso : ∀ t, lassoC (1 / 10) t = ((τ.trans o).trans τ.symm) t := by
    intro t
    simp only [lassoC, lasso_apply, lassoFactor, triangleLoop, Path.trans_apply, Path.symm_apply,
      Function.comp_apply, τ, o, Path.refl_apply]
    split_ifs <;>
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, hm, he, Path.coe_mk_mk,
        unitInterval.coe_symm_eq, Complex.real_smul, smul_eq_mul] <;>
      (push_cast; ring)
  have hCmem := lassoC_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hLC : lassoC (1 / 10) = (τ.trans o).trans τ.symm := Path.ext (funext hlasso)
  have hr : range τ ∪ range o ⊆ range (lassoC (1 / 10)) := by
    rw [hLC, Path.trans_range, Path.trans_range]
    exact subset_union_left
  have hτ : ∀ t, τ t ∈ twoPunctured := fun t => by
    obtain ⟨t', e'⟩ := hr (Or.inl (mem_range_self t))
    exact e' ▸ hCmem t'
  have ho : ∀ t, o t ∈ twoPunctured := fun t => by
    obtain ⟨t', e'⟩ := hr (Or.inr (mem_range_self t))
    exact e' ▸ hCmem t'
  have hoin : ∀ t, ‖o t - Complex.I‖ ≤ 1.03 := fun t => by
    have hb : poly (-1) [rightPoint, highPoint] (-1) t ∈
        Metric.closedBall Complex.I (Real.sqrt 2) :=
      poly_mem_of_convex (convex_closedBall _ _) (vertices_mem _ (by simp))
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> exact vertices_mem _ (by simp))
        (vertices_mem _ (by simp)) t
    rw [mem_closedBall_iff_norm] at hb
    simp only [o, Path.coe_mk_mk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  have hmfix : twist 1 m = m := twist_one_of_le (by
    rw [hm, add_sub_cancel_left, norm_smul, hne, Real.norm_eq_abs]
    norm_num
    linarith)
  let τ' : Path (-1 : ℂ) m := (τ.map (continuous_twist_right 1)).cast hfix.symm hmfix.symm
  -- the radial coordinate along the tether
  let sc : I → ℝ := fun t => 1 - (t : ℝ) * (9 / 10)
  have hτv : ∀ t, τ t = Complex.I + sc t • e := fun t => by
    simp only [τ, Path.segment_apply, AffineMap.lineMap_apply_module, hm, sc, he,
      Complex.real_smul]
    push_cast
    ring
  have hsc : ∀ t, sc t ∈ Icc (1 / 10 : ℝ) 1 := fun t =>
    ⟨by simp only [sc]; linarith [t.2.2], by simp only [sc]; linarith [t.2.1]⟩
  have hτ'v : ∀ t, τ' t =
      Complex.I + sc t • e * Circle.exp (2 * Real.pi * twistCut (sc t * Real.sqrt 2)) := fun t => by
    show twist 1 (τ t) = _
    rw [hτv, twist, add_sub_cancel_left, norm_smul, hne, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (hsc t).1), one_mul]
  have hspiral : ∀ r f : ℝ, 0 < r → r ≤ 1 → (r * Real.sqrt 2 ≠ 1 ∨ ∃ z : ℤ, f = z) →
      Complex.I + r • e * Circle.exp (2 * Real.pi * f) ∈ twoPunctured := by
    intro r f h0 h1 hor
    have hn : ‖r • e * (Circle.exp (2 * Real.pi * f) : ℂ)‖ = r * Real.sqrt 2 := by
      rw [norm_mul, norm_smul, hne, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos h0]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, hn]
      nlinarith
    simp only [mem_insert_iff, mem_singleton_iff, not_or, add_eq_left]
    refine ⟨fun h => ?_, fun h => by rw [h, norm_zero] at hn; nlinarith⟩
    rcases hor with hor | ⟨z, rfl⟩
    · rw [eq_neg_of_add_eq_zero_right h] at hn
      simp at hn
      exact hor hn.symm
    · rw [show 2 * Real.pi * (z : ℝ) = z * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi,
        Circle.coe_one, mul_one] at h
      have := congrArg Complex.re h
      simp [e] at this
      linarith
  have hτ' : ∀ t, τ' t ∈ twoPunctured := fun t => by
    rw [hτ'v]
    refine hspiral _ _ (lt_of_lt_of_le (by norm_num) (hsc t).1) (hsc t).2 ?_
    rcases eq_or_ne (sc t * Real.sqrt 2) 1 with h | h
    · refine Or.inr ⟨1, ?_⟩
      rw [h, twistCut]
      norm_num
    · exact Or.inl h
  -- the spiral out and the radius back make the big circle
  have hC0 : (τ'.trans τ.symm).HomotopicIn twoPunctured
      ((lassoA (1 / 10)).trans (lassoC (1 / 10))) := by
    refine Path.HomotopicIn.trans ?_ (arc_homotopicIn_lassos.trans ?_)
    swap
    · refine (lasso_homotopicIn fun r hr => ?_).hcomp (lasso_homotopicIn fun r hr => ?_)
      all_goals
        rw [segment_symm, segment_eq_Icc (by norm_num)] at hr
      · exact lassoA_mem (lt_of_lt_of_le (by norm_num) hr.1) hr.2
      · exact lassoC_mem (lt_of_lt_of_le (by norm_num) hr.1) hr.2
    let ρ : Path (1 : ℝ) 1 :=
      (Path.segment (1 : ℝ) (1 / 10)).trans (Path.segment (1 / 10 : ℝ) 1)
    let F : Path (0 : ℝ) 1 :=
      { toFun := fun t => if (t : ℝ) ≤ 1 / 2 then twistCut ((1 - 2 * (t : ℝ) * (9 / 10)) *
          Real.sqrt 2) else 1
        continuous_toFun := by
          refine Continuous.if_le (by unfold twistCut; fun_prop) continuous_const (by fun_prop)
            continuous_const fun t ht => ?_
          rw [ht, twistCut, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; nlinarith),
            max_eq_right zero_le_one]
        source' := by
          simp only [Icc.coe_zero]
          rw [if_pos (by norm_num), twistCut]
          refine max_eq_left ((min_le_right _ _).trans ?_)
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
        target' := by norm_num }
    have hval : ∀ t, (τ'.trans τ.symm) t =
        Complex.I + ρ t • e * Circle.exp (2 * Real.pi * F t) := by
      intro t
      simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, ρ, F, Path.coe_mk_mk]
      split_ifs with h
      · rw [hτ'v]
        simp only [sc, Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
        congr 4 <;> ring
      · rw [hτv]
        simp only [sc, Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul,
          unitInterval.coe_symm_eq, mul_one, Circle.exp_two_pi, Circle.coe_one]
        congr 2
        ring
    have hρ : ∀ t, ρ t ∈ Icc (1 / 10 : ℝ) 1 := Path.trans_mem
      (Path.segment_mem_of_convex (convex_Icc _ _) ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩)
      (Path.segment_mem_of_convex (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)
    have hρF : ∀ t, ρ t * Real.sqrt 2 ≤ 1 → ∃ z : ℤ, F t = z := by
      intro t ht
      refine ⟨1, ?_⟩
      simp only [F, Path.coe_mk_mk, Int.cast_one]
      split_ifs with h
      · have hv : ρ t = 1 - 2 * (t : ℝ) * (9 / 10) := by
          simp only [ρ, Path.trans_apply, dif_pos h, Path.segment_apply,
            AffineMap.lineMap_apply_module, smul_eq_mul]
          ring
        rw [← hv, twistCut, min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith),
          max_eq_right zero_le_one]
      · rfl
    let α : I → ℝ := fun w => min 1 (2 * (w : ℝ))
    let β : I → ℝ := fun w => max 0 (2 * (w : ℝ) - 1)
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun w =>
          Complex.I + ((1 - α w.1) * ρ w.2 + α w.1) • e *
            Circle.exp (2 * Real.pi * ((1 - β w.1) * F w.2 + β w.1 * w.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by
          show _ = (τ'.trans τ.symm) t
          rw [hval]
          simp [α, β]
        map_one_left := fun t => by
          show _ = circlePoint ((1 - (t : ℝ)) * 0 + (t : ℝ) * 1)
          simp [circlePoint, he, α, β]
          norm_num
        prop' := fun w t ht => by
          rcases ht with rfl | rfl
          · show _ = (τ'.trans τ.symm) 0
            simp [he]
          · show _ = (τ'.trans τ.symm) 1
            simp [he] } ?_
    rintro ⟨w, t⟩
    have hα : α w ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [w.2.1]), min_le_left _ _⟩
    obtain ⟨hρ0, hρ1⟩ := hρ t
    refine hspiral _ _ ?_ ?_ ?_
    · nlinarith [hα.1, hα.2]
    · nlinarith [hα.1, hα.2]
    by_cases hr : ((1 - α w) * ρ t + α w) * Real.sqrt 2 = 1
    · have hρr : ρ t ≤ (1 - α w) * ρ t + α w := by nlinarith [hα.1]
      obtain ⟨z, hz⟩ := hρF t (by nlinarith)
      have hβ : β w = 0 := by
        refine max_eq_left ?_
        by_contra hlt
        have h1 : α w = 1 := min_eq_left (by linarith [not_le.1 hlt])
        rw [h1] at hr
        nlinarith
      refine Or.inr ⟨z, ?_⟩
      show (1 - β w) * F t + β w * t = z
      rw [hβ, hz]
      ring
    · exact Or.inl hr
  have hA := lassoA_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hmap : ((lassoC (1 / 10)).map (continuous_twist_right 1)).cast hfix.symm hfix.symm =
      (τ'.trans o).trans τ'.symm := by
    refine Path.ext (funext fun t => ?_)
    show twist 1 (lassoC (1 / 10) t) = _
    rw [hlasso]
    simp only [τ', Path.trans_apply, Path.symm_apply, Function.comp_apply, Path.cast_coe,
      Path.map_coe]
    split_ifs
    · rfl
    · exact twist_one_of_le (hoin _)
    · rfl
  show (((lassoC (1 / 10)).map (continuous_twist_right 1)).cast hfix.symm hfix.symm).HomotopicIn
    twoPunctured _
  rw [hmap]
  refine (Path.HomotopicIn.conj_change hτ' hτ ho).trans ?_
  rw [← hLC]
  exact (hC0.hcomp (Path.HomotopicIn.refl hCmem)).hcomp hC0.symm₂

end LinkHomotopy.Relation

end
