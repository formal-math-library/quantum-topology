/-
Triangles between the circles of the finger moves are immersed.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger
import Canon.Lemmas.FloerAnalysis.HS.ImmersedTriangle
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle

/-!
# Immersed triangles of the finger moves

On the torus of two angles a triangle between the meridian, the longitude and the finger of the
longitude that is given in the plane, with its sides over these circles, is immersed.  So is its
exchange, between the finger of the meridian, the meridian and the longitude.

## Main definitions and results

* `FloerTheory.FingerTriangle.HasDirectionAt`: the direction of a circle on the torus.
* `FloerTheory.FingerTriangle.immersedTriangleOfPlane`: immersed triangles given in the plane.
* `FloerTheory.FingerTriangle.nonempty_immersedTriangle_finger`: the finger of the longitude.
* `FloerTheory.FingerTriangle.nonempty_immersedTriangle_finger'`: the finger of the meridian.
* `FloerTheory.FingerTriangle.conjTriangle_mem_complexStructure`: conjugate triangles.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps
open HeegaardFloer.ClassMaslov (turn)
open HeegaardFloer.ModelDisk (exp_pi_div_two_mul_I' exp_three_pi_div_two_mul_I)

noncomputable section

namespace FloerTheory.FingerTriangle

/-! ### Directions of circles -/

/-- The circle `δ` on the torus is at the parameter `s` over the point `w` of the plane, with a
direction of argument `L`. -/
def HasDirectionAt (δ : Circle → AngleTorus) (s : Circle) (w : ℂ) (L : ℝ) : Prop :=
  δ s = AngleTorus.proj w ∧ ∀ p, AngleTorus.proj w ∈ (AngleTorus.chart p).source →
    turn (chartVelocity (AngleTorus.chart p) δ s) = exp ((2 * L : ℝ) * I)

/-- The direction of a circle given in the plane. -/
theorem hasDirectionAt_of_hasDerivAt {δ : Circle → AngleTorus} {s : Circle} {f : ℝ → ℂ} {w f' : ℂ}
    {r L : ℝ} (hf : ∀ θ : ℝ, δ (s * Circle.exp θ) = AngleTorus.proj (f θ)) (h0 : f 0 = w)
    (hd : HasDerivAt f f' 0) (hr : 0 < r) (h : f' = r * exp (L * I)) : HasDirectionAt δ s w L := by
  refine ⟨by simpa [h0] using hf 0, fun p hp => ?_⟩
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chart_proj p (f 0) (h0 ▸ hp)
  have hv : chartVelocity (AngleTorus.chart p) δ s = r * exp (L * I) := by
    rw [← h]
    refine ((hd.add_const k).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hd.continuousAt.eventually hk] with θ hθ
    rw [hf, hθ]
  rw [hv, ClassMaslov.turn, norm_mul, norm_real, norm_exp_ofReal_mul_I, Real.norm_eq_abs,
    abs_of_pos hr, mul_one, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'), sq, ← exp_add]
  push_cast
  ring_nf

/-- The direction of the meridian. -/
theorem hasDirectionAt_lowerCircle {w : ℂ} (h : w.im = π) :
    HasDirectionAt (lowerCircle 0) (Circle.exp w.re) w 0 := by
  refine hasDirectionAt_of_hasDerivAt (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ) + (π : ℝ) * I)
    (f' := 1) (fun θ => ?_) ?_ ?_ one_pos (by simp)
  · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
    rfl
  · simp [← h]
  · simpa using (((hasDerivAt_id (0 : ℝ)).const_add w.re).ofReal_comp).add_const ((π : ℂ) * I)

/-- The direction of the longitude. -/
theorem hasDirectionAt_upperCircle {w : ℂ} (h : w.re = π) :
    HasDirectionAt (upperCircle 0) (Circle.exp w.im) w (π / 2) := by
  refine hasDirectionAt_of_hasDerivAt (f := fun θ : ℝ => ((π : ℝ) : ℂ) + ((w.im + θ : ℝ) : ℂ) * I)
    (f' := I) (fun θ => ?_) ?_ ?_ one_pos (by simp [exp_pi_div_two_mul_I])
  · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
    rfl
  · simp [← h]
  · simpa using ((((hasDerivAt_id (0 : ℝ)).const_add w.im).ofReal_comp).mul_const I).const_add
      (π : ℂ)

/-- The direction of the finger of the longitude. -/
theorem hasDirectionAt_finger {w : ℂ} (h : w.re = π + Real.cos w.im) :
    HasDirectionAt (finger 0) (Circle.exp w.im) w (π / 2 + Real.arctan (Real.sin w.im)) := by
  have h0 : (0 : ℝ) < √(1 + Real.sin w.im ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine hasDirectionAt_of_hasDerivAt (f := fun θ : ℝ => ((π + Real.cos (w.im + θ) : ℝ) : ℂ) +
      ((w.im + θ : ℝ) : ℂ) * I) (f' := ((-Real.sin w.im : ℝ) : ℂ) + I) (fun θ => ?_) ?_ ?_ h0 ?_
  · rw [AngleTorus.proj_ofReal_add, ← Circle.exp_add]
    show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
    rw [fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
  · simp only [add_zero, ← h, re_add_im]
  · have h1 : HasDerivAt (fun θ : ℝ => w.im + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    simpa [Pi.add_def] using (h1.cos.const_add π).ofReal_comp.add (h1.ofReal_comp.mul_const I)
  · apply Complex.ext
    · rw [add_re, ofReal_re, I_re, add_zero, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan]
      field_simp
      ring
    · rw [add_im, ofReal_im, I_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_arctan]
      field_simp
      ring

/-- The direction of the finger of the meridian. -/
theorem hasDirectionAt_finger' {w : ℂ} (h : w.im = π + Real.cos w.re) :
    HasDirectionAt (finger' 0) (Circle.exp w.re) w (-Real.arctan (Real.sin w.re)) := by
  have h0 : (0 : ℝ) < √(1 + Real.sin w.re ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine hasDirectionAt_of_hasDerivAt (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ) +
      ((π + Real.cos (w.re + θ) : ℝ) : ℂ) * I) (f' := 1 + ((-Real.sin w.re : ℝ) : ℂ) * I)
    (fun θ => ?_) ?_ ?_ h0 ?_
  · rw [AngleTorus.proj_ofReal_add, ← Circle.exp_add]
    show swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
    rfl
  · simp only [add_zero, ← h, re_add_im]
  · have h1 : HasDerivAt (fun θ : ℝ => w.re + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    simpa [Pi.add_def] using h1.ofReal_comp.add ((h1.cos.const_add π).ofReal_comp.mul_const I)
  · apply Complex.ext
    · rw [add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero, re_ofReal_mul,
        exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arctan]
      field_simp
    · rw [add_im, one_im, im_ofReal_mul, I_im, mul_one, zero_add, im_ofReal_mul,
        exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arctan]
      field_simp

/-! ### Triangles given in the plane -/

/-- The inverse chart about a point of the plane is the projection moved by it. -/
theorem chart_symm_proj {c : ℂ} (h1 : c.re ∈ Ioc (-π) π) (h2 : c.im ∈ Ioc (-π) π) (w : ℂ) :
    (AngleTorus.chart (AngleTorus.proj c)).symm w = AngleTorus.proj (w + c) := by
  rw [AngleTorus.chart_symm_eq_proj]
  congr 1
  simp only [AngleTorus.proj, AngleTorus.mk, Circle.arg_exp h1.1 h1.2, Circle.arg_exp h2.1 h2.2]
  exact congrArg (w + ·) (re_add_im c)

/-- A triangle given by a map to the plane with image in the square about a point `c` is immersed
when the directions of its sides turn as for straight sides. -/
def immersedTriangleOfPlane {c : ℂ} (h1 : c.re ∈ Ioc (-π) π) (h2 : c.im ∈ Ioc (-π) π) {W : ℂ → ℂ}
    (hW : ContinuousOn W (closedBall 0 1))
    (hWc : ∀ z ∈ closedBall (0 : ℂ) 1, W z - c ∈ Ioo (-π) π ×ℂ Ioo (-π) π)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.proj (W z))
    {α β γ : Fin 1 → Circle → AngleTorus}
    {a b g : ℂ → Circle} {La Lb Lg : ℂ → ℝ} (hLa : Continuous La) (hLb : Continuous Lb)
    (hLg : Continuous Lg)
    (ha : ∀ z, ‖z‖ = 1 → 0 ≤ z.re → HasDirectionAt (α 0) (a (W z)) (W z) (La (W z)))
    (hb : ∀ z, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → HasDirectionAt (β 0) (b (W z)) (W z) (Lb (W z)))
    (hg : ∀ z, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → HasDirectionAt (γ 0) (g (W z)) (W z) (Lg (W z)))
    (hab : Lb (W (-I)) - La (W (-I)) ∈ Ioo 0 π) (hbg : Lg (W (-1)) - Lb (W (-1)) ∈ Ioo 0 π)
    (hag : Lg (W I) - La (W I) ∈ Ioo 0 π) : ImmersedTriangle α β γ u :=
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hWt : Continuous fun t : ℝ => W (exp (t * I)) := hW.comp_continuous (by fun_prop) hcirc
  have hsrc : ∀ t : ℝ, AngleTorus.proj (W (exp (t * I))) ∈
      (AngleTorus.chart (AngleTorus.proj c)).source := fun t => by
    rw [← sub_add_cancel (W (exp (t * I))) c, ← chart_symm_proj h1 h2]
    exact (AngleTorus.chart _).map_target (hWc _ (hcirc t))
  have ha' : ∀ t ∈ Icc (-(π / 2)) (π / 2), HasDirectionAt (α 0) (a (W (exp (t * I))))
      (W (exp (t * I))) (La (W (exp (t * I)))) := fun t ht => ha _ (norm_exp_ofReal_mul_I t) (by
    rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hg' : ∀ t ∈ Icc (π / 2) π, HasDirectionAt (γ 0) (g (W (exp (t * I)))) (W (exp (t * I)))
      (Lg (W (exp (t * I)))) := fun t ht => hg _ (norm_exp_ofReal_mul_I t) (by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
    rw [exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
  have hb' : ∀ t ∈ Icc π (3 * π / 2), HasDirectionAt (β 0) (b (W (exp (t * I)))) (W (exp (t * I)))
      (Lb (W (exp (t * I)))) := fun t ht => hb _ (norm_exp_ofReal_mul_I t) (by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2])) (by
    rw [exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))
  { factor := fun _ w => AngleTorus.proj (w + c)
    domain := fun _ => (AngleTorus.chart (AngleTorus.proj c)).target
    chart := fun _ _ => AngleTorus.chart (AngleTorus.proj c)
    isImmersedChart := fun _ => ⟨OpenPartialHomeomorph.open_target _,
      fun _ _ => IsManifold.subset_maximalAtlas (mem_range_self _), fun _ hz => hz,
      fun _ _ w _ => chart_symm_proj h1 h2 w⟩
    lift := fun _ z => W z - c
    continuousOn_lift := fun _ => hW.sub continuousOn_const
    mapsTo_lift := fun _ => hWc
    pairwise_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
    apply_eq := fun z => by simp only [sub_add_cancel]; exact hu z
    sideA := fun t _ => a (W (exp (t * I)))
    sideB := fun t _ => b (W (exp (t * I)))
    sideC := fun t _ => g (W (exp (t * I)))
    sideA_eq := fun t ht k => by
      simp only [sub_add_cancel]; exact Subsingleton.elim 0 k ▸ (ha' t ht).1
    sideB_eq := fun t ht k => by
      simp only [sub_add_cancel]; exact Subsingleton.elim 0 k ▸ (hb' t ht).1
    sideC_eq := fun t ht k => by
      simp only [sub_add_cancel]; exact Subsingleton.elim 0 k ▸ (hg' t ht).1
    argA := fun t _ => La (W (exp (t * I)))
    argB := fun t _ => Lb (W (exp (t * I)))
    argC := fun t _ => Lg (W (exp (t * I)))
    continuousOn_argA := fun _ => (hLa.comp hWt).continuousOn
    continuousOn_argB := fun _ => (hLb.comp hWt).continuousOn
    continuousOn_argC := fun _ => (hLg.comp hWt).continuousOn
    turn_sideA := fun t ht k => Subsingleton.elim 0 k ▸ (ha' t ht).2 _ (hsrc t)
    turn_sideB := fun t ht k => Subsingleton.elim 0 k ▸ (hb' t ht).2 _ (hsrc t)
    turn_sideC := fun t ht k => Subsingleton.elim 0 k ▸ (hg' t ht).2 _ (hsrc t)
    turnsAB := fun _ => 0
    turnsBC := fun _ => 0
    angleAB := fun _ => by
      rw [exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I, Int.cast_zero, zero_mul,
        add_zero]
      exact hab
    angleBC := fun _ => by
      rw [exp_pi_mul_I, Int.cast_zero, zero_mul, add_zero]
      exact hbg
    angleAC := fun _ => by
      rw [exp_pi_div_two_mul_I', add_zero, Int.cast_zero, zero_mul, add_zero]
      exact hag }

/-! ### Triangles of the finger moves -/

section Finger

variable {Ψ : ℂ → ℂ} (hΨ : ContinuousOn Ψ (closedBall 0 1))
  (hbox : ∀ z ∈ closedBall (0 : ℂ) 1, (Ψ z).re ∈ Icc (π - 1) π ∧ (Ψ z).im ∈ Icc (π / 2) π)
  (vI : Ψ I = ⟨π - 1, π⟩) (vneg : Ψ (-1) = ⟨π, π / 2⟩)
  (sr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Ψ z).im = π)
  (su : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (Ψ z).re = π + Real.cos (Ψ z).im)
  (sl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (Ψ z).re = π)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
  (hu : ∀ z, u z = SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.proj (Ψ z))

include hΨ hbox vI vneg sr su sl hu

/-- **A triangle of the finger of the longitude is immersed.** -/
theorem nonempty_immersedTriangle_finger :
    Nonempty (ImmersedTriangle lowerCircle upperCircle finger u) := by
  refine ⟨immersedTriangleOfPlane (c := ⟨3, 2⟩) (a := fun w => Circle.exp w.re)
    (b := fun w => Circle.exp w.im) (g := fun w => Circle.exp w.im) (La := fun _ => 0)
    (Lb := fun _ => π / 2) (Lg := fun w => π / 2 + Real.arctan (Real.sin w.im))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hΨ (fun z hz => ?_) hu
    continuous_const continuous_const (by fun_prop)
    (fun z h h1 => hasDirectionAt_lowerCircle (sr z h h1))
    (fun z h h1 h2 => hasDirectionAt_upperCircle (sl z h h1 h2))
    (fun z h h1 h2 => hasDirectionAt_finger (su z h h1 h2)) ?_ ?_ ?_⟩
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hbox z hz
    simp only [mem_reProdIm, sub_re, sub_im, mem_Ioo]
    constructor <;> constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  · simp only [sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [vneg, Real.sin_pi_div_two, Real.arctan_one, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [vI, Real.sin_pi, Real.arctan_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]

/-- **Its exchange, a triangle of the finger of the meridian, is immersed.** -/
theorem nonempty_immersedTriangle_finger' :
    Nonempty (ImmersedTriangle finger' lowerCircle upperCircle
      (conjTriangle (symMap swap.toHomeomorph 1) u)) := by
  have hflip : MapsTo triangleFlip (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (by simpa using hz))
  have hn : ∀ z : ℂ, ‖z‖ = 1 → ‖triangleFlip z‖ = 1 := fun z hz =>
    (vertexShiftFun_circle (by simpa using hz)).1
  have harc := fun (z : ℂ) (hz : ‖z‖ = 1) =>
    vertexShiftFun_arcs (z := (starRingEnd ℂ) z) (by simpa using hz)
  obtain ⟨f0, -, f2⟩ := vertexShiftFun_vertices
  refine ⟨immersedTriangleOfPlane (c := ⟨2, 3⟩)
    (W := fun z => I * (starRingEnd ℂ) (Ψ (triangleFlip z))) (a := fun w => Circle.exp w.re)
    (b := fun w => Circle.exp w.re) (g := fun w => Circle.exp w.im)
    (La := fun w => -Real.arctan (Real.sin w.re)) (Lb := fun _ => 0) (Lg := fun _ => π / 2)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    (continuousOn_const.mul (continuous_conj.comp_continuousOn (hΨ.comp
      (continuousOn_vertexShiftFun.comp continuous_conj.continuousOn fun z hz => by
        simpa using hz) hflip))) (fun z hz => ?_) (fun z => ?_) (by fun_prop) continuous_const
    continuous_const (fun z h h1 => hasDirectionAt_finger' ?_)
    (fun z h h1 h2 => hasDirectionAt_lowerCircle ?_)
    (fun z h h1 h2 => hasDirectionAt_upperCircle ?_) ?_ ?_ ?_⟩
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hbox _ (hflip hz)
    simp only [mem_reProdIm, sub_re, sub_im, I_mul_re, I_mul_im, conj_re, conj_im, neg_neg, mem_Ioo]
    constructor <;> constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  · rw [conjTriangle_apply _ u z ⟨_, hflip z.2⟩ rfl]
    refine (congrArg _ (hu _)).trans ((symHomeomorph_mk _ _).trans
      (congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext ?_ ?_)))
    · show Circle.exp _ = Circle.exp _
      simp
    · show Circle.exp _ = Circle.exp _
      simp
  · have h' := (harc z h).1 (by simpa using h1)
    simpa using su _ (hn z h) h'.1 h'.2
  · have h' := (harc z h).2.2 (by simpa using h1) (by simpa using h2)
    simpa using sl _ (hn z h) h'.1 h'.2
  · have h' := (harc z h).2.1 (by simpa using h1) (by simpa using h2)
    simpa using sr _ (hn z h) h'
  · simp only [triangleFlip, map_neg, conj_I, neg_neg, f0, vneg, I_mul_re, conj_im,
      Real.sin_pi_div_two, Real.arctan_one, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [triangleFlip, conj_I, f2, vI, I_mul_re, conj_im, neg_neg, Real.sin_pi,
      Real.arctan_zero, neg_zero, sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]

end Finger

/-- The conjugate of a triangle of the complex structure is one. -/
theorem conjTriangle_mem_complexStructure {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {h : S ≃ₜ S'} {d : ℕ} {a b c : Fin d → Set S} {a' b' c' : Fin d → Set S'}
    (H : IsConjugateTriangleCurves h a b c a' b' c') {x y v : SymmetricProductSpace S d}
    {x' y' v' : SymmetricProductSpace S' d} (hx : symHomeomorph h d y = x')
    (hy : symHomeomorph h d x = y') (hv : symHomeomorph h d v = v')
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => complexStructure (SymmetricProductSpace S d))
      ψ) :
    conjTriangle (symMap h d) u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace S' d))
      (triangleClassEquiv (symHomeomorph h d) H.image_torus_eq.1 H.image_torus_eq.2.1
        H.image_torus_eq.2.2 hx hy hv ψ) := by
  have h := conjTriangle_mem_triangleModuli H.anti H.image_torus_eq.1 H.image_torus_eq.2.1
    H.image_torus_eq.2.2 hx hy hv (K := fun _ => complexStructure (SymmetricProductSpace S d))
    (fun _ _ q e => ComplexStructurePath.isAlmostComplexPath_smul_I.1 0 ⟨le_rfl, zero_le_one⟩ q e)
    hu
  rwa [show conjTriangleFamily H.anti (fun _ => complexStructure (SymmetricProductSpace S d)) =
    fun _ => complexStructure (SymmetricProductSpace S' d) from
      funext fun _ => conjField_complexStructure H.anti] at h

end FloerTheory.FingerTriangle

end
