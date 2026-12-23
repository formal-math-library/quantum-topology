/-
The collar of the boundary of the one-holed torus, level by level.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.TwistedBundle
import Canon.Lemmas.Manifold3.HoledTorusManifold
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.DiscCone

/-!
# The collar of the boundary of the one-holed torus

The one-holed torus is the torus without an open square.  The larger of the two real parts of a
point vanishes on the boundary, and its level sets are squares around the hole.  So the points where
it is at most `√3 / 2` form a collar.

## Main results

* `FurtherTheory.exists_square_collar`.
-/

open Set Metric Topology Manifold3
open scoped unitInterval

namespace FurtherTheory

/-- The point of the torus with given angles from the centre `(-1, -1)` of the square. -/
noncomputable def squarePoint (w : ℂ) : Circle × Circle := (-Circle.exp w.re, -Circle.exp w.im)

theorem continuous_squarePoint : Continuous squarePoint := by
  unfold squarePoint
  fun_prop

theorem re_neg_exp (a : ℝ) : ((-Circle.exp a : Circle) : ℂ).re = -Real.cos a := by
  show (-(Circle.exp a : ℂ)).re = _
  rw [Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem eq_of_exp_eq {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi)
    (h : Circle.exp a = Circle.exp b) : a = b := by
  rw [← Circle.arg_exp (abs_lt.1 ha).1 (abs_lt.1 ha).2.le, h,
    Circle.arg_exp (abs_lt.1 hb).1 (abs_lt.1 hb).2.le]

/-- A loop around the square in the one-holed torus that bounds a disc is trivial.  The disc has a
lift to the plane, which misses the centre of the square, so the angle around it extends the loop.
-/
theorem exists_extension_around_square {e : ℂ ≃ₜ ℂ} (hneg : ∀ w, e (-w) = -e w) {R : ℝ} (hR : 0 < R)
    {d : closedBall (0 : ℂ) 1 → HoledTorus.Surface} {ζ : Circle → Circle} (hd : Continuous d)
    (hζ : Continuous ζ) (hb : ∀ z, (d (Circle.toClosedBall z)).1 = squarePoint (R * e.symm (ζ z))) :
    ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z := by
  have := Circle.contractibleSpace_closedBall
  -- lift the disc to the plane
  have hlift : ∀ (u : C(closedBall (0 : ℂ) 1, Circle)) (g : Circle → ℝ), Continuous g →
      (∀ z, u (Circle.toClosedBall z) = Circle.exp (g z)) →
      ∃ F : closedBall (0 : ℂ) 1 → ℝ, Continuous F ∧ (∀ x, u x = Circle.exp (F x)) ∧
        ∀ z, F (Circle.toClosedBall z) = g z := fun u g hg hug => by
    obtain ⟨F, hF⟩ := Bruschlinsky.isNull_of_contractibleSpace u
    have h1 : ∀ z, Circle.exp (F (Circle.toClosedBall z)) = Circle.exp (g z) := fun z => by
      rw [← hug z, ← hF]
    let k : ℝ := F (Circle.toClosedBall 1) - g 1
    have hk : Circle.exp k = 1 := by rw [Circle.exp_sub, h1, div_self']
    have h2 := Circle.isCoveringMap_exp.eq_of_comp_eq
      (F.continuous.comp Circle.toClosedBall.continuous) (hg.add continuous_const)
      (funext fun z => by
        show Circle.exp (F _) = Circle.exp (g z + k)
        rw [Circle.exp_add, hk, mul_one, h1]) 1 (by simp)
    refine ⟨fun x => F x - k, by fun_prop, fun x => ?_, fun z => ?_⟩
    · rw [Circle.exp_sub, hk, div_one, hF]
    · rw [sub_eq_iff_eq_add]
      exact congrFun h2 z
  have hσ : Continuous fun z => (R : ℂ) * e.symm (ζ z) := by fun_prop
  obtain ⟨F, hF, hF1, hF2⟩ := hlift ⟨fun x => -(d x).1.1, by fun_prop⟩
    (fun z => ((R : ℂ) * e.symm (ζ z)).re) (by fun_prop) fun z => by
      show -(d _).1.1 = _
      rw [hb]
      exact neg_neg _
  obtain ⟨G, hG, hG1, hG2⟩ := hlift ⟨fun x => -(d x).1.2, by fun_prop⟩
    (fun z => ((R : ℂ) * e.symm (ζ z)).im) (by fun_prop) fun z => by
      show -(d _).1.2 = _
      rw [hb]
      exact neg_neg _
  -- the lift misses the centre of the square
  let w : closedBall (0 : ℂ) 1 → ℂ := fun x => (F x + G x * Complex.I) / R
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have he0 : e 0 = 0 := by
    have := hneg 0
    rwa [neg_zero, self_eq_neg] at this
  have hw : ∀ x, e (w x) ≠ 0 := fun x h => by
    have h1 : w x = 0 := e.injective (h.trans he0.symm)
    have h2 : (F x : ℂ) + G x * Complex.I = 0 := (div_eq_zero_iff.1 h1).resolve_right hR'
    have h3 : F x = 0 := by simpa using congrArg Complex.re h2
    have h4 : G x = 0 := by simpa using congrArg Complex.im h2
    have h5 : (d x).1.1 = -Circle.exp (F x) := by rw [← hF1 x]; exact (neg_neg _).symm
    have h6 : (d x).1.2 = -Circle.exp (G x) := by rw [← hG1 x]; exact (neg_neg _).symm
    rcases (d x).2 with h7 | h7
    · rw [h5, re_neg_exp, h3] at h7
      norm_num at h7
    · rw [h6, re_neg_exp, h4] at h7
      norm_num at h7
  have hn : ∀ x, ‖e (w x) / ‖e (w x)‖‖ = 1 := fun x => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw x))]
  refine ⟨fun x => Circle.ofNormOne _ (hn x), Continuous.subtype_mk (Continuous.div₀ (by fun_prop)
    (by fun_prop) fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw x))) _, fun z => ?_⟩
  have h1 : w (Circle.toClosedBall z) = e.symm (ζ z) := by
    have h2 : ((F (Circle.toClosedBall z) : ℝ) : ℂ) +
        (G (Circle.toClosedBall z) : ℝ) * Complex.I = R * e.symm (ζ z) := by
      rw [hF2, hG2, Complex.re_add_im]
    rw [div_eq_iff hR', h2, mul_comm]
  refine Circle.ext ?_
  show e (w _) / ‖e (w _)‖ = (ζ z : ℂ)
  rw [h1, e.apply_symm_apply, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem sin_third_lt_iff (r s : I) :
    Real.sin (r * (Real.pi / 3)) < Real.sin (s * (Real.pi / 3)) ↔ r < s := by
  have hπ := Real.pi_pos
  have hmem : ∀ r : I, (r : ℝ) * (Real.pi / 3) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun r => by
    have h1 := mul_nonneg r.2.1 hπ.le
    have h2 := mul_le_mul_of_nonneg_right r.2.2 hπ.le
    constructor <;> linarith
  rw [Real.strictMonoOn_sin.lt_iff_lt (hmem r) (hmem s)]
  exact mul_lt_mul_iff_of_pos_right (by positivity)

theorem sin_third_half : Real.sin ((⟨1 / 2, by norm_num⟩ : I) * (Real.pi / 3)) = 1 / 2 := by
  show Real.sin (1 / 2 * (Real.pi / 3)) = 1 / 2
  rw [show 1 / 2 * (Real.pi / 3) = Real.pi / 6 by ring, Real.sin_pi_div_six]

/-- **The collar of the boundary**, with the height of its points above the boundary. -/
theorem exists_square_collar : ∃ κ : Circle × I → HoledTorus.Surface, Continuous κ ∧
    Function.Injective κ ∧
    (∀ q, max ((κ q).1.1 : ℂ).re ((κ q).1.2 : ℂ).re = Real.sin (q.2 * (Real.pi / 3))) ∧
    (∀ x : HoledTorus.Surface, max (x.1.1 : ℂ).re (x.1.2 : ℂ).re ≤ √3 / 2 → x ∈ range κ) ∧
    ∀ (r : I) (d : closedBall (0 : ℂ) 1 → HoledTorus.Surface) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, r)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z := by
  have hπ := Real.pi_pos
  obtain ⟨e, hneg, hle, hlt, -⟩ := exists_square_homeomorph_disc
  have hσ : ∀ z : Circle, max |(e.symm z).re| |(e.symm z).im| = 1 := fun z => by
    have h1 : ‖e (e.symm z)‖ = 1 := by rw [e.apply_symm_apply, Circle.norm_coe]
    refine (max_le_iff.2 ((hle _).1 h1.le)).antisymm (not_lt.1 fun h => ?_)
    exact ((hlt _).2 (max_lt_iff.1 h)).ne h1
  -- the size of the square
  let S : I → ℝ := fun r => Real.pi / 2 + r * (Real.pi / 3)
  have hS : ∀ r, Real.pi / 2 ≤ S r ∧ S r < Real.pi := fun r => by
    have h1 := mul_nonneg r.2.1 hπ.le
    have h2 := mul_le_mul_of_nonneg_right r.2.2 hπ.le
    constructor <;> simp only [S] <;> linarith
  have hS0 : ∀ r, 0 < S r := fun r => by linarith [(hS r).1]
  let W : Circle × I → ℂ := fun q => S q.2 * e.symm q.1
  have hW : ∀ q, max |(W q).re| |(W q).im| = S q.2 := fun q => by
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos (hS0 _),
      ← mul_max_of_nonneg _ _ (hS0 _).le, hσ, mul_one]
  -- the larger real part on a square
  have hmax : ∀ w : ℂ, max |w.re| |w.im| ≤ Real.pi →
      max ((squarePoint w).1 : ℂ).re ((squarePoint w).2 : ℂ).re = -Real.cos (max |w.re| |w.im|) :=
    fun w hw => by
      have h1 := max_le_iff.1 hw
      rw [squarePoint, re_neg_exp, re_neg_exp, ← Real.cos_abs w.re, ← Real.cos_abs w.im]
      rcases le_total |w.re| |w.im| with h | h
      · rw [max_eq_right h, max_eq_right (neg_le_neg
          (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h1.2 h))]
      · rw [max_eq_left h, max_eq_left (neg_le_neg
          (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h1.1 h))]
  have hsin : ∀ q, max ((squarePoint (W q)).1 : ℂ).re ((squarePoint (W q)).2 : ℂ).re =
      Real.sin (q.2 * (Real.pi / 3)) := fun q => by
    rw [hmax _ ((hW q).trans_le (hS _).2.le), hW]
    show -Real.cos (Real.pi / 2 + _) = _
    rw [add_comm, Real.cos_add_pi_div_two, neg_neg]
  have hmem : ∀ q, 0 ≤ ((squarePoint (W q)).1 : ℂ).re ∨ 0 ≤ ((squarePoint (W q)).2 : ℂ).re :=
    fun q => by
      rw [← le_max_iff, hmax _ ((hW q).trans_le (hS _).2.le), hW, neg_nonneg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (hS _).1 (by linarith [(hS q.2).2])
  refine ⟨fun q => ⟨squarePoint (W q), hmem q⟩,
    (continuous_squarePoint.comp (by fun_prop)).subtype_mk _, fun p q h => ?_, hsin, fun x hx => ?_,
    fun r d ζ hd hζ hb => exists_extension_around_square hneg (hS0 r) hd hζ fun z =>
      congrArg Subtype.val (hb z)⟩
  · have h0 : squarePoint (W p) = squarePoint (W q) := congrArg Subtype.val h
    have habs : ∀ q, |(W q).re| < Real.pi ∧ |(W q).im| < Real.pi := fun q =>
      max_lt_iff.1 ((hW q).trans_lt (hS _).2)
    have h1 : W p = W q := Complex.ext
      (eq_of_exp_eq (habs p).1 (habs q).1 (neg_injective (congrArg Prod.fst h0)))
      (eq_of_exp_eq (habs p).2 (habs q).2 (neg_injective (congrArg Prod.snd h0)))
    have h2 : S p.2 = S q.2 := by rw [← hW, ← hW, h1]
    have h3 : (p.2 : ℝ) = q.2 := by
      simp only [S] at h2
      exact mul_right_cancel₀ (div_pos hπ three_pos).ne' (add_left_cancel h2)
    have h4 : e.symm p.1 = e.symm q.1 := by
      simp only [W, h2] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hS0 _).ne') h1
    exact Prod.ext (Circle.ext (e.symm.injective h4)) (Subtype.ext h3)
  · let w : ℂ := ⟨Complex.arg ((-x.1.1 : Circle) : ℂ), Complex.arg ((-x.1.2 : Circle) : ℂ)⟩
    have hwx : squarePoint w = x.1 := by
      refine Prod.ext ?_ ?_ <;> exact neg_eq_iff_eq_neg.2 (Circle.exp_arg _)
    have hwπ : max |w.re| |w.im| ≤ Real.pi :=
      max_le (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)
    have h1 := hmax w hwπ
    rw [hwx] at h1
    set R := max |w.re| |w.im|
    have hR0 : 0 ≤ R := (abs_nonneg w.re).trans (le_max_left _ _)
    have h2 : Real.pi / 2 ≤ R := by
      by_contra! h
      have h3 := le_max_iff.2 x.2
      rw [h1] at h3
      linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩]
    have h3 : R ≤ Real.pi / 2 + Real.pi / 3 := by
      by_contra! h
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hwπ h
      rw [add_comm, Real.cos_add_pi_div_two, Real.sin_pi_div_three] at h4
      linarith
    have hRp : 0 < R := by linarith
    have hR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hRp.ne'
    have hwR : max |(w / R).re| |(w / R).im| = 1 := by
      rw [Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_div, abs_of_pos hRp,
        max_div_div_right hRp.le]
      exact div_self hRp.ne'
    have hn : ‖e (w / R)‖ = 1 := ((hle _).2 (max_le_iff.1 hwR.le)).antisymm (not_lt.1 fun h =>
      (max_lt_iff.2 ((hlt _).1 h)).ne hwR)
    refine ⟨(Circle.ofNormOne _ hn, ⟨(R - Real.pi / 2) / (Real.pi / 3),
      div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩),
      Subtype.ext ?_⟩
    have h5 : (Real.pi / 2 + (R - Real.pi / 2) / (Real.pi / 3) * (Real.pi / 3) : ℝ) = R := by
      rw [div_mul_cancel₀ _ (by positivity)]
      ring
    show squarePoint (((Real.pi / 2 + (R - Real.pi / 2) / (Real.pi / 3) * (Real.pi / 3) : ℝ) : ℂ) *
      e.symm (e (w / R))) = x.1
    rw [h5, e.symm_apply_apply, mul_div_cancel₀ _ hR, hwx]

end FurtherTheory
