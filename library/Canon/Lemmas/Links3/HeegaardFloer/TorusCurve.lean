/-
Closed curves on the torus of two angles that are given by a lift to the plane.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Closed curves on the torus of two angles

A closed curve on the torus of two angles is given by a curve `φ` in the plane: the point at the
angle `θ` is the projection of `φ θ`.

## Main results

* `Published3.TorusCurve.isSmoothEmbedding_of_lift`: an injective closed curve whose lift is smooth
  with velocity different from zero is smoothly embedded.
* `Published3.TorusCurve.velocity_exp`: its velocity is that of the lift.
* `Published3.TorusCurve.isPreconnected_compl_image`: the torus stays connected without the image
  of a standard circle under a homeomorphism.
* `Published3.TorusCurve.straightHomeomorph`: the homeomorphism of the torus that carries the
  standard circle to a straight circle.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

namespace Published3.TorusCurve

variable {c : Circle → AngleTorus} {φ : ℝ → ℂ}

/-- The velocity of a closed curve is the velocity of its lift. -/
theorem velocity_exp (hc : ∀ θ : ℝ, c (Circle.exp θ) = AngleTorus.proj (φ θ))
    (hφ : ContDiff ℝ ∞ φ) (a : ℝ) : velocity c (Circle.exp a) = deriv φ a := by
  refine AngleTorus.deriv_chartAt_of_eq_proj (φ := fun θ => φ (a + θ))
    (fun θ => by rw [← hc, Circle.exp_add]) ?_
  have h := ((hφ.differentiable (by simp)) a).hasDerivAt
  simpa using HasDerivAt.comp_const_add (f := φ) a (0 : ℝ) (by simpa using h)

/-- An injective closed curve is smoothly embedded when its lift is smooth and its velocity is
nowhere zero. -/
theorem isSmoothEmbedding_of_lift (hc : ∀ θ : ℝ, c (Circle.exp θ) = AngleTorus.proj (φ θ))
    (hφ : ContDiff ℝ ∞ φ) (hi : Function.Injective c) (hd : ∀ θ, deriv φ θ ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) hi
    (AngleTorus.contMDiff_of_eq_proj hc hφ) fun s => by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective s
      exact (velocity_exp hc hφ a).trans_ne (hd a)

/-- The torus without the image of the circle `y = 0` under a homeomorphism is connected. -/
theorem isPreconnected_compl_image (h : AngleTorus ≃ₜ AngleTorus) :
    IsPreconnected (h '' {x | x.2 = 1})ᶜ := by
  have hc : IsPreconnected ({x | x.2 = 1}ᶜ : Set AngleTorus) := by
    have := (isPreconnected_univ (α := Circle)).prod
      (FloerAnalysis.TorusCircles.isPreconnected_circle_compl 1)
    rwa [univ_prod] at this
  rw [← h.image_compl]
  exact hc.image h h.continuous.continuousOn

/-- Two points off the image of the circle `y = 0` under a homeomorphism lie in one component. -/
theorem mem_connectedComponentIn {C : Set AngleTorus} {h : AngleTorus ≃ₜ AngleTorus}
    (hC : C = h '' {x | x.2 = 1}) {w x : AngleTorus} (hw : w ∉ C) (hx : x ∉ C) :
    w ∈ connectedComponentIn Cᶜ x := by
  subst hC
  exact (isPreconnected_compl_image h).subset_connectedComponentIn hx subset_rfl hw

/-- Powers of products of powers in the circle. -/
theorem zpow_mul_zpow (u v : Circle) (a b c d k l : ℤ) :
    (u ^ a * v ^ b) ^ k * (u ^ c * v ^ d) ^ l = u ^ (a * k + c * l) * v ^ (b * k + d * l) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add]

/-- The automorphism `(u, v) ↦ (u ^ (-q) v ^ a, u ^ p v ^ b)` of the torus, for `a p + b q = 1`. -/
noncomputable def straightHomeomorph {p q a b : ℤ} (h : a * p + b * q = 1) :
    AngleTorus ≃ₜ AngleTorus where
  toFun x := AngleTorus.mk (x.1 ^ (-q) * x.2 ^ a) (x.1 ^ p * x.2 ^ b)
  invFun x := AngleTorus.mk (x.1 ^ (-b) * x.2 ^ a) (x.1 ^ p * x.2 ^ q)
  left_inv := fun ⟨u, v⟩ => by
    refine Prod.ext ((zpow_mul_zpow u v _ _ _ _ _ _).trans ?_)
      ((zpow_mul_zpow u v _ _ _ _ _ _).trans ?_)
    · rw [show -q * -b + p * a = 1 by linarith, show a * -b + b * a = 0 by ring]
      simp
    · rw [show -q * p + p * q = 0 by ring, show a * p + b * q = 1 from h]
      simp
  right_inv := fun ⟨u, v⟩ => by
    refine Prod.ext ((zpow_mul_zpow u v _ _ _ _ _ _).trans ?_)
      ((zpow_mul_zpow u v _ _ _ _ _ _).trans ?_)
    · rw [show -b * -q + p * a = 1 by linarith, show a * -q + q * a = 0 by ring]
      simp
    · rw [show -b * p + p * b = 0 by ring, show a * p + q * b = 1 by linarith]
      simp
  continuous_toFun := AngleTorus.continuous_mk
    ((AngleTorus.continuous_fst.zpow _).mul (AngleTorus.continuous_snd.zpow _))
    ((AngleTorus.continuous_fst.zpow _).mul (AngleTorus.continuous_snd.zpow _))
  continuous_invFun := AngleTorus.continuous_mk
    ((AngleTorus.continuous_fst.zpow _).mul (AngleTorus.continuous_snd.zpow _))
    ((AngleTorus.continuous_fst.zpow _).mul (AngleTorus.continuous_snd.zpow _))

/-! ### Straight circles -/

/-- The lift of the straight circle `u ↦ (u ^ a, u ^ b)`. -/
theorem straight_exp (a b : ℤ) (θ : ℝ) :
    AngleTorus.mk (Circle.exp θ ^ a) (Circle.exp θ ^ b) =
      AngleTorus.proj (((0 + a * θ : ℝ) : ℂ) + ((0 + b * θ : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, zero_add, zero_add, ← zsmul_eq_mul, ← zsmul_eq_mul,
    Circle.exp_zsmul, Circle.exp_zsmul]

/-- The velocity of the straight circle `u ↦ (u ^ a, u ^ b)` is `a + b i`. -/
theorem velocity_straight (a b : ℤ) (s : Circle) :
    velocity (fun u : Circle => AngleTorus.mk (u ^ a) (u ^ b)) s = a + b * Complex.I := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  rw [velocity_exp (straight_exp a b) (AngleTorus.contDiff_affine _ _ _ _),
    (AngleTorus.hasDerivAt_affine 0 0 a b θ).deriv]
  simp

/-- The straight circle `u ↦ (u ^ a, u ^ b)` is simple when `a` and `b` are coprime. -/
theorem injective_straight {a b : ℤ} (h : IsCoprime a b) :
    Function.Injective fun u : Circle => AngleTorus.mk (u ^ a) (u ^ b) := by
  intro u v huv
  obtain ⟨k, l, hkl⟩ := h
  have h1 : u ^ a = v ^ a := congrArg Prod.fst huv
  have h2 : u ^ b = v ^ b := congrArg Prod.snd huv
  rw [← zpow_one u, ← zpow_one v, ← hkl, zpow_add, zpow_add, mul_comm k, mul_comm l, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, h1, h2]

/-- The straight circle `u ↦ (u ^ a, u ^ b)` is smoothly embedded when `a` and `b` are coprime. -/
theorem isSmoothEmbedding_straight {a b : ℤ} (h : IsCoprime a b) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      fun u : Circle => AngleTorus.mk (u ^ a) (u ^ b) := by
  refine isSmoothEmbedding_of_lift (straight_exp a b) (AngleTorus.contDiff_affine _ _ _ _)
    (injective_straight h) fun θ h0 => ?_
  rw [(AngleTorus.hasDerivAt_affine 0 0 a b θ).deriv] at h0
  have ha : a = 0 := by simpa using congrArg Complex.re h0
  have hb : b = 0 := by simpa using congrArg Complex.im h0
  subst ha hb
  exact not_isCoprime_zero_zero h

/-- The straight circle `u ↦ (u ^ (-q), u ^ p)` is the image of a standard circle. -/
theorem range_straight {p q a b : ℤ} (h : a * p + b * q = 1) :
    range (fun u : Circle => AngleTorus.mk (u ^ (-q)) (u ^ p)) =
      straightHomeomorph h '' {x | x.2 = 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨AngleTorus.mk u 1, rfl, Prod.ext
      (show u ^ (-q) * 1 ^ a = u ^ (-q) by simp) (show u ^ p * 1 ^ b = u ^ p by simp)⟩
  · rintro ⟨⟨u, v⟩, rfl, rfl⟩
    exact ⟨u, Prod.ext (show u ^ (-q) = u ^ (-q) * 1 ^ a by simp)
      (show u ^ p = u ^ p * 1 ^ b by simp)⟩

/-- The straight circle `u ↦ (u ^ (-q), u ^ p)` consists of the points with `x ^ p y ^ q = 1`. -/
theorem mem_range_straight_iff {p q : ℤ} (h : IsCoprime p q) {x : AngleTorus} :
    x ∈ range (fun u : Circle => AngleTorus.mk (u ^ (-q)) (u ^ p)) ↔ x.1 ^ p * x.2 ^ q = 1 := by
  obtain ⟨a, b, hab⟩ := h
  rw [range_straight hab]
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; exact (congrArg Prod.snd
    ((straightHomeomorph hab).symm_apply_apply y)).trans hy, fun hx =>
    ⟨(straightHomeomorph hab).symm x, hx, (straightHomeomorph hab).apply_symm_apply x⟩⟩

/-! ### Sine waves -/

/-- The lift `θ ↦ θ + i a sin θ` of a sine wave has velocity `1 + i a cos θ`. -/
theorem hasDerivAt_wave (a θ : ℝ) : HasDerivAt
    (fun θ : ℝ => (θ : ℂ) + ((a * Real.sin θ : ℝ) : ℂ) * Complex.I)
    (1 + ((a * Real.cos θ : ℝ) : ℂ) * Complex.I) θ :=
  (HasDerivAt.ofReal_comp (hasDerivAt_id θ)).add
    ((HasDerivAt.ofReal_comp ((Real.hasDerivAt_sin θ).const_mul a)).mul_const _)

/-- The lift of a sine wave is smooth. -/
theorem contDiff_wave (a : ℝ) :
    ContDiff ℝ ∞ fun θ : ℝ => (θ : ℂ) + ((a * Real.sin θ : ℝ) : ℂ) * Complex.I :=
  Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const)

/-- The lift of the sine wave over the first angle. -/
theorem wave_exp (a θ : ℝ) :
    AngleTorus.mk (Circle.exp θ) (Circle.exp (a * ((Circle.exp θ : Circle) : ℂ).im)) =
      AngleTorus.proj ((θ : ℂ) + ((a * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the sine wave over the first angle. -/
theorem velocity_wave (a θ : ℝ) :
    velocity (fun u : Circle => AngleTorus.mk u (Circle.exp (a * (u : ℂ).im))) (Circle.exp θ) =
      1 + ((a * Real.cos θ : ℝ) : ℂ) * Complex.I :=
  (velocity_exp (wave_exp a) (contDiff_wave a) θ).trans (hasDerivAt_wave a θ).deriv

/-- The sine wave over the first angle is smoothly embedded. -/
theorem isSmoothEmbedding_wave (a : ℝ) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
    fun u : Circle => AngleTorus.mk u (Circle.exp (a * (u : ℂ).im)) :=
  isSmoothEmbedding_of_lift (wave_exp a) (contDiff_wave a) (fun _ _ h => congrArg Prod.fst h)
    fun θ h => by
      rw [(hasDerivAt_wave a θ).deriv] at h
      simpa using congrArg Complex.re h

/-- The lift `θ ↦ a sin θ + i θ` of a sine wave has velocity `a cos θ + i`. -/
theorem hasDerivAt_wave_snd (a θ : ℝ) : HasDerivAt
    (fun θ : ℝ => ((a * Real.sin θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I)
    (((a * Real.cos θ : ℝ) : ℂ) + Complex.I) θ := by
  have h := (HasDerivAt.ofReal_comp ((Real.hasDerivAt_sin θ).const_mul a)).add
    ((HasDerivAt.ofReal_comp (hasDerivAt_id θ)).mul_const Complex.I)
  rw [Complex.ofReal_one, one_mul] at h
  exact h

/-- The lift of a sine wave over the second angle is smooth. -/
theorem contDiff_wave_snd (a : ℝ) :
    ContDiff ℝ ∞ fun θ : ℝ => ((a * Real.sin θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)).add
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The lift of the sine wave over the second angle. -/
theorem wave_snd_exp (a θ : ℝ) :
    AngleTorus.mk (Circle.exp (a * ((Circle.exp θ : Circle) : ℂ).im)) (Circle.exp θ) =
      AngleTorus.proj (((a * Real.sin θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the sine wave over the second angle. -/
theorem velocity_wave_snd (a θ : ℝ) :
    velocity (fun u : Circle => AngleTorus.mk (Circle.exp (a * (u : ℂ).im)) u) (Circle.exp θ) =
      ((a * Real.cos θ : ℝ) : ℂ) + Complex.I :=
  (velocity_exp (wave_snd_exp a) (contDiff_wave_snd a) θ).trans (hasDerivAt_wave_snd a θ).deriv

/-- The sine wave over the second angle is smoothly embedded. -/
theorem isSmoothEmbedding_wave_snd (a : ℝ) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
    fun u : Circle => AngleTorus.mk (Circle.exp (a * (u : ℂ).im)) u :=
  isSmoothEmbedding_of_lift (wave_snd_exp a) (contDiff_wave_snd a)
    (fun _ _ h => congrArg Prod.snd h) fun θ h => by
      rw [(hasDerivAt_wave_snd a θ).deriv] at h
      simpa using congrArg Complex.im h

/-- The shear of the torus that turns the second angle by `a sin` of the first one. -/
noncomputable def shear (a : ℝ) : AngleTorus ≃ₜ AngleTorus where
  toFun x := AngleTorus.mk x.1 (x.2 * Circle.exp (a * (x.1 : ℂ).im))
  invFun x := AngleTorus.mk x.1 (x.2 * (Circle.exp (a * (x.1 : ℂ).im))⁻¹)
  left_inv x := Prod.ext rfl (mul_inv_cancel_right x.2 _)
  right_inv x := Prod.ext rfl (inv_mul_cancel_right x.2 _)
  continuous_toFun := AngleTorus.continuous_mk AngleTorus.continuous_fst
    (AngleTorus.continuous_snd.mul (Circle.exp.continuous.comp (continuous_const.mul
      (Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_fst)))))
  continuous_invFun := AngleTorus.continuous_mk AngleTorus.continuous_fst
    (AngleTorus.continuous_snd.mul (Circle.exp.continuous.comp (continuous_const.mul
      (Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_fst)))).inv)

/-- The exchange of the two angles. -/
def swap : AngleTorus ≃ₜ AngleTorus where
  toFun x := AngleTorus.mk x.2 x.1
  invFun x := AngleTorus.mk x.2 x.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := AngleTorus.continuous_mk AngleTorus.continuous_snd AngleTorus.continuous_fst
  continuous_invFun := AngleTorus.continuous_mk AngleTorus.continuous_snd AngleTorus.continuous_fst

/-- The sine wave over the first angle is the image of a standard circle. -/
theorem range_wave (a : ℝ) :
    range (fun u : Circle => AngleTorus.mk u (Circle.exp (a * (u : ℂ).im))) =
      shear a '' {x | x.2 = 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨AngleTorus.mk u 1, rfl, Prod.ext rfl (one_mul _)⟩
  · rintro ⟨⟨u, v⟩, rfl, rfl⟩
    exact ⟨u, Prod.ext rfl (one_mul _).symm⟩

/-- The sine wave over the second angle is the image of a standard circle. -/
theorem range_wave_snd (a : ℝ) :
    range (fun u : Circle => AngleTorus.mk (Circle.exp (a * (u : ℂ).im)) u) =
      (shear a).trans swap '' {x | x.2 = 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨AngleTorus.mk u 1, rfl, Prod.ext (one_mul _) rfl⟩
  · rintro ⟨⟨u, v⟩, rfl, rfl⟩
    exact ⟨u, Prod.ext (one_mul _).symm rfl⟩

/-- The numbers `x = (π / 2) sin y`, `y = (π / 2) sin x` are both `0`, both `π / 2` or both
`-π / 2`. -/
theorem eq_of_wave_eq {x y : ℝ} (hx : x = π / 2 * Real.sin y) (hy : y = π / 2 * Real.sin x) :
    x = y ∧ (x = 0 ∨ x = π / 2 ∨ x = -(π / 2)) := by
  have key : ∀ {x y : ℝ}, x = π / 2 * Real.sin y → y = π / 2 * Real.sin x → 0 < x →
      x = π / 2 ∧ y = π / 2 := by
    intro x y hx hy h0
    have hπ := Real.pi_pos
    have hx1 : x ≤ π / 2 := by nlinarith [Real.sin_le_one y]
    have hy1 : y ≤ π / 2 := by nlinarith [Real.sin_le_one x]
    have hy0 : 0 < y := by
      rw [hy]
      exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
    have h1 : y < π / 2 → y < x := fun h => by
      have := Real.mul_lt_sin hy0 h
      rw [hx]
      calc y = π / 2 * (2 / π * y) := by field_simp
        _ < _ := by gcongr
    have h2 : x < π / 2 → x < y := fun h => by
      have := Real.mul_lt_sin h0 h
      rw [hy]
      calc x = π / 2 * (2 / π * x) := by field_simp
        _ < _ := by gcongr
    rcases hx1.lt_or_eq with h | h
    · rcases hy1.lt_or_eq with h' | h'
      · exact absurd (h1 h') (h2 h).not_gt
      · rw [h', Real.sin_pi_div_two, mul_one] at hx
        exact absurd hx h.ne
    · rw [h, Real.sin_pi_div_two, mul_one] at hy
      exact ⟨h, hy⟩
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (x := -x) (y := -y) (by rw [Real.sin_neg]; linarith) (by rw [Real.sin_neg]; linarith)
      (by linarith)
    exact ⟨by linarith, Or.inr (Or.inr (by linarith))⟩
  · subst h
    exact ⟨by simp [hy], Or.inl rfl⟩
  · have := key hx hy h
    exact ⟨by linarith, Or.inr (Or.inl this.1)⟩

end Published3.TorusCurve
