/-
The angle of a normal field along a rectilinear curve.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Profile
import Canon.Lemmas.Knot.RectSurface.Rail
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# The angle of a normal field

The velocity `v` of a rectilinear curve has a vanishing first or second coordinate, so it is never
along `m = (1, 1, 0)`.  The coordinates of a normal vector along `(v × m) × v` and along `v × m`
make a complex number, `normalCoord`, which is nonzero exactly if the vector is independent of
`v`; on the multiples of `m` it is real.  Its angle is the angle of the normal field.  A change of
the normal field inside an interval away from the windows gives an isotopic knot
(`exists_reframed`), in particular one that changes the angle relative to the ends
(`exists_turned`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel.Framing

/-- The point of space with the given coordinates. -/
def vec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

@[simp] theorem vec_apply_zero (x y z : ℝ) : vec x y z 0 = x := rfl

@[simp] theorem vec_apply_one (x y z : ℝ) : vec x y z 1 = y := rfl

@[simp] theorem vec_apply_two (x y z : ℝ) : vec x y z 2 = z := rfl

theorem ext_coord {x y : EuclideanSpace ℝ (Fin 3)} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem contDiff_coord {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ fun t => f t i :=
  contDiff_euclidean.1 hf i

theorem contDiff_vec {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {x y z : T → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun t => vec (x t) (y t) (z t) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hx, hy, hz]

theorem inner_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The squared length of `v × (1, 1, 0)`. -/
def frameSq (v : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 * v 2 ^ 2 + (v 0 - v 1) ^ 2

/-- The vector `v × (1, 1, 0)`. -/
def normalVec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (-v 2) (v 2) (v 0 - v 1)

/-- The vector `(v × (1, 1, 0)) × v`. -/
def binormalVec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (v 2 ^ 2 - (v 0 - v 1) * v 1) ((v 0 - v 1) * v 0 + v 2 ^ 2) (-(v 2 * (v 0 + v 1)))

/-- The velocity is nonzero and crosses one of the first two axes. -/
def IsAcross (v : EuclideanSpace ℝ (Fin 3)) : Prop := v ≠ 0 ∧ (v 0 = 0 ∨ v 1 = 0)

/-- The coordinate of a vector in the plane normal to `v`. -/
def normalCoord (v x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (⟪binormalVec v, x⟫ / ‖v‖ : ℝ) + (⟪normalVec v, x⟫ : ℝ) * I

/-- The normal vector with the angle `ψ`. -/
def normalFrame (v : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos ψ / ‖v‖) • binormalVec v + Real.sin ψ • normalVec v

variable {v x y : EuclideanSpace ℝ (Fin 3)}

theorem IsAcross.ne_zero (h : IsAcross v) : v ≠ 0 := h.1

theorem IsAcross.frameSq_pos (h : IsAcross v) : 0 < frameSq v := by
  by_contra hn
  rw [frameSq, not_lt] at hn
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0 - v 1)]
  have h01 : v 0 = v 1 := by nlinarith [sq_nonneg (v 2)]
  rcases h.2 with h0 | h1
  · exact h.1 (ext_coord (by simpa using h0) (by simpa using h01 ▸ h0) (by simpa using h2))
  · exact h.1 (ext_coord (by simpa [h01] using h1) (by simpa using h1) (by simpa using h2))

theorem normalCoord_add (v x y : EuclideanSpace ℝ (Fin 3)) :
    normalCoord v (x + y) = normalCoord v x + normalCoord v y := by
  simp only [normalCoord, inner_add_right, add_div]
  push_cast
  ring

theorem normalCoord_smul (c : ℝ) (v x : EuclideanSpace ℝ (Fin 3)) :
    normalCoord v (c • x) = c * normalCoord v x := by
  simp only [normalCoord, real_inner_smul_right, mul_div_assoc]
  push_cast
  ring

theorem normalCoord_self (v : EuclideanSpace ℝ (Fin 3)) : normalCoord v v = 0 := by
  have h1 : ⟪binormalVec v, v⟫ = 0 := by simp [inner_eq, binormalVec]; ring
  have h2 : ⟪normalVec v, v⟫ = 0 := by simp [inner_eq, normalVec]; ring
  simp [normalCoord, h1, h2]

theorem normalCoord_normalFrame (hv : v ≠ 0) (ψ : ℝ) :
    normalCoord v (normalFrame v ψ) = frameSq v * exp (ψ * I) := by
  have hn : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
  have h0 := norm_ne_zero_iff.2 hv
  have e1 : ⟪binormalVec v, binormalVec v⟫ = frameSq v * ‖v‖ ^ 2 := by
    rw [inner_eq, hn]; simp [binormalVec, frameSq]; ring
  have e2 : ⟪binormalVec v, normalVec v⟫ = 0 := by
    simp [inner_eq, binormalVec, normalVec]; ring
  have e3 : ⟪normalVec v, normalVec v⟫ = frameSq v := by
    rw [inner_eq]; simp [normalVec, frameSq]; ring
  have e4 : ⟪normalVec v, binormalVec v⟫ = 0 := (real_inner_comm _ _).trans e2
  rw [normalCoord, normalFrame, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, e1, e2, e3, e4,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    show (Real.cos ψ / ‖v‖ * (frameSq v * ‖v‖ ^ 2) + Real.sin ψ * 0) / ‖v‖ =
      frameSq v * Real.cos ψ by field_simp; ring]
  push_cast
  ring

/-- A vector with coordinate zero is a multiple of `v`. -/
theorem exists_eq_smul (hv : IsAcross v) (h : normalCoord v x = 0) : ∃ c : ℝ, x = c • v := by
  have hb : ⟪binormalVec v, x⟫ = 0 := by
    have := congrArg Complex.re h
    simpa [normalCoord, norm_ne_zero_iff.2 hv.ne_zero] using this
  have hn : ⟪normalVec v, x⟫ = 0 := by simpa [normalCoord] using congrArg Complex.im h
  rw [inner_eq] at hb hn
  simp [binormalVec, normalVec] at hb hn
  have hq := hv.frameSq_pos
  set Q := v 0 * v 0 + v 1 * v 1 + v 2 * v 2 with hQ
  have hQ0 : Q ≠ 0 := fun h0 => hv.1 (by
    rw [← norm_eq_zero, ← pow_eq_zero_iff (two_ne_zero), ← real_inner_self_eq_norm_sq, inner_eq]
    exact h0)
  refine ⟨⟪v, x⟫ / Q, ext_coord ?_ ?_ ?_⟩ <;>
    rw [PiLp.smul_apply, smul_eq_mul, inner_eq, div_mul_eq_mul_div, eq_div_iff hQ0] <;>
    refine mul_left_cancel₀ hq.ne' ?_ <;> rw [frameSq, hQ]
  · linear_combination (v 2 ^ 2 - (v 0 - v 1) * v 1) * hb + (-v 2) * Q * hn
  · linear_combination ((v 0 - v 1) * v 0 + v 2 ^ 2) * hb + v 2 * Q * hn
  · linear_combination (-(v 2 * (v 0 + v 1))) * hb + (v 0 - v 1) * Q * hn

theorem injective_tangentMap (hv : v ≠ 0) (h : normalCoord v x ≠ 0) :
    Injective (tangentMap v x) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [tangentMap_apply] at hz
  have h1 := congrArg (normalCoord v) hz
  rw [normalCoord_add, normalCoord_smul, normalCoord_smul, normalCoord_self, mul_zero, zero_add,
    show normalCoord v 0 = 0 by simp [normalCoord]] at h1
  have him : z.im = 0 := by simpa [h] using h1
  rw [him, zero_smul, add_zero, smul_eq_zero] at hz
  exact Complex.ext (hz.resolve_right hv) him

theorem normalCoord_ne_zero (hv : IsAcross v) (hi : Injective (tangentMap v x)) :
    normalCoord v x ≠ 0 := fun h => by
  obtain ⟨c, rfl⟩ := exists_eq_smul hv h
  have h2 : tangentMap v (c • v) (-c + I) = tangentMap v (c • v) 0 := by
    simp [tangentMap_apply]
  simpa using congrArg Complex.im (hi h2)

/-- On the multiples of `(1, 1, 0)` the coordinate is real. -/
theorem normalCoord_diag (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    normalCoord v (vec c c 0) = (c * (frameSq v / ‖v‖) : ℝ) := by
  have e1 : ⟪binormalVec v, vec c c 0⟫ = c * frameSq v := by
    simp [inner_eq, binormalVec, frameSq]; ring
  have e2 : ⟪normalVec v, vec c c 0⟫ = 0 := by simp [inner_eq, normalVec]
  rw [normalCoord, e1, e2, mul_div_assoc]
  simp

/-- On a level vertical velocity the angle is that in the plane of the first and third
coordinates. -/
theorem normalCoord_level (h0 : v 0 = 0) (h2 : v 2 = 0) {s : ℝ} (hs : s * v 1 = |v 1|)
    (ψ η : ℝ) : normalCoord v (vec (Real.cos ψ) η (-(s * Real.sin ψ))) =
      |v 1| * exp (ψ * I) := by
  have hn : ‖v‖ = |v 1| := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq, inner_eq, h0, h2]
    simp [Real.sqrt_mul_self_eq_abs]
  have e1 : ⟪binormalVec v, vec (Real.cos ψ) η (-(s * Real.sin ψ))⟫ =
      Real.cos ψ * |v 1| * |v 1| := by
    rw [mul_assoc, abs_mul_abs_self]
    simp [inner_eq, binormalVec, h0, h2]; ring
  have e2 : ⟪normalVec v, vec (Real.cos ψ) η (-(s * Real.sin ψ))⟫ =
      |v 1| * Real.sin ψ := by
    rw [← hs]
    simp [inner_eq, normalVec, h0, h2]; ring
  rw [normalCoord, e1, e2, hn, mul_assoc, mul_div_assoc, mul_self_div_self]
  push_cast
  rw [exp_mul_I]
  ring

theorem contDiff_normalCoord {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {V X : T → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ ∞ V) (hX : ContDiff ℝ ∞ X)
    (hne : ∀ t, V t ≠ 0) : ContDiff ℝ ∞ fun t => normalCoord (V t) (X t) := by
  have hb : ContDiff ℝ ∞ fun t => binormalVec (V t) :=
    contDiff_vec (((contDiff_coord hV 2).pow 2).sub
      (((contDiff_coord hV 0).sub (contDiff_coord hV 1)).mul (contDiff_coord hV 1)))
      ((((contDiff_coord hV 0).sub (contDiff_coord hV 1)).mul (contDiff_coord hV 0)).add
        ((contDiff_coord hV 2).pow 2))
      (((contDiff_coord hV 2).mul ((contDiff_coord hV 0).add (contDiff_coord hV 1))).neg)
  have hn : ContDiff ℝ ∞ fun t => normalVec (V t) :=
    contDiff_vec (contDiff_coord hV 2).neg (contDiff_coord hV 2)
      ((contDiff_coord hV 0).sub (contDiff_coord hV 1))
  exact (ofRealCLM.contDiff.comp ((hb.inner ℝ hX).div (hV.norm ℝ hne)
    fun t => norm_ne_zero_iff.2 (hne t))).add
      ((ofRealCLM.contDiff.comp (hn.inner ℝ hX)).mul contDiff_const)

theorem contDiff_normalFrame {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {V : T → EuclideanSpace ℝ (Fin 3)} {Ψ : T → ℝ} (hV : ContDiff ℝ ∞ V) (hΨ : ContDiff ℝ ∞ Ψ)
    (hne : ∀ t, V t ≠ 0) : ContDiff ℝ ∞ fun t => normalFrame (V t) (Ψ t) :=
  (((Real.contDiff_cos.comp hΨ).div (hV.norm ℝ hne) fun t => norm_ne_zero_iff.2 (hne t)).smul
    (contDiff_vec (((contDiff_coord hV 2).pow 2).sub
      (((contDiff_coord hV 0).sub (contDiff_coord hV 1)).mul (contDiff_coord hV 1)))
      ((((contDiff_coord hV 0).sub (contDiff_coord hV 1)).mul (contDiff_coord hV 0)).add
        ((contDiff_coord hV 2).pow 2))
      (((contDiff_coord hV 2).mul ((contDiff_coord hV 0).add (contDiff_coord hV 1))).neg))).add
    ((Real.contDiff_sin.comp hΨ).smul (contDiff_vec (contDiff_coord hV 2).neg (contDiff_coord hV 2)
      ((contDiff_coord hV 0).sub (contDiff_coord hV 1))))

/-- A smooth nonvanishing complex function of a real variable has a smooth angle. -/
theorem exists_contDiff_angle {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t, f t ≠ 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ t, f t = ‖f t‖ * exp (φ t * I) := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace univ_nonempty
  have hsc : IsSimplyConnected (univ : Set ℝ) :=
    show SimplyConnectedSpace (univ : Set ℝ) from inferInstance
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp (X := ℝ) hsc
    isOpen_univ hf.continuous.continuousOn fun ⟨t, _, ht⟩ => h0 t ht
  rw [continuousOn_univ] at hL
  have he' : ∀ t, exp (L t) = f t := fun t => he (mem_univ t)
  refine ⟨fun t => (L t).im, contDiff_iff_contDiffAt.2 fun t₀ => ?_, fun t => ?_⟩
  · have hs : f t₀ / f t₀ ∈ slitPlane := by rw [div_self (h0 t₀)]; exact one_mem_slitPlane
    have h1 : ContDiffAt ℝ ∞ (fun t => log (f t / f t₀) + L t₀) t₀ :=
      (((contDiffAt_log hs).restrict_scalars ℝ).of_le le_top).comp t₀
        (f := fun t => f t / f t₀) (hf.contDiffAt.div_const _) |>.add contDiffAt_const
    refine (imCLM.contDiff.contDiffAt.comp t₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_im.comp hL).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show (L t₀).im - π < (L t₀).im by linarith [Real.pi_pos])
        (show (L t₀).im < (L t₀).im + π by linarith [Real.pi_pos]))] with t ht
    show (L t).im = (log (f t / f t₀) + L t₀).im
    rw [← he' t, ← he' t₀, ← exp_sub, log_exp
      (by simp only [sub_im]; linarith [show (L t₀).im - π < (L t).im from ht.1])
        (by simp only [sub_im]; linarith [show (L t).im < (L t₀).im + π from ht.2]),
      sub_add_cancel]
  · rw [← he' t, norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-! ### Changing the normal field -/

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

/-- The parameter `θ` of the circle `k` is in a window. -/
def InWindow (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  (k + 1 < 2 * g ∧ |(loopX a k θ).re - a (k + 1)| ≤ δ) ∨
    ∃ j, j + 1 = k ∧ k < 2 * g ∧ |(loopX a k θ).re - a k| ≤ δ

theorem inWindow_add_int (θ : ℝ) (n : ℤ) :
    InWindow g a δ k (θ + n * (2 * π)) ↔ InWindow g a δ k θ := by
  simp only [InWindow, loopX_ofReal, Complex.ofReal_re, Real.cos_add_int_mul_two_pi]

/-- The data with the normal field `ν` on the circle `k`. -/
def withNormal (d : SpineData) (k : ℕ) (ν : ℝ → EuclideanSpace ℝ (Fin 3)) : SpineData :=
  { d with ν := Function.update d.ν k ν }

@[simp] theorem withNormal_c (d : SpineData) (k : ℕ) (ν : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (withNormal d k ν).c = d.c := rfl

theorem withNormal_ν_self (d : SpineData) (k : ℕ) (ν : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (withNormal d k ν).ν k = ν := Function.update_self ..

theorem withNormal_ν_ne (d : SpineData) {k j : ℕ} (h : j ≠ k)
    (ν : ℝ → EuclideanSpace ℝ (Fin 3)) : (withNormal d k ν).ν j = d.ν j :=
  Function.update_of_ne h ..

theorem isData_withNormal (hd : IsData g a δ d) {ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : ContDiff ℝ ∞ ν) (hp : Periodic ν (2 * π))
    (hw : ∀ θ, InWindow g a δ k θ → ν θ = d.ν k θ) : IsData g a δ (withNormal d k ν) where
  smooth_c := hd.smooth_c
  smooth_ν j := by
    rcases eq_or_ne j k with rfl | h
    · rwa [withNormal_ν_self]
    · rw [withNormal_ν_ne d h]
      exact hd.smooth_ν j
  periodic_c := hd.periodic_c
  periodic_ν j := by
    rcases eq_or_ne j k with rfl | h
    · rwa [withNormal_ν_self]
    · rw [withNormal_ν_ne d h]
      exact hd.periodic_ν j
  compat_fst j hj θ hθ := by
    refine ⟨(hd.compat_fst j hj θ hθ).1, (hd.compat_fst j hj θ hθ).2.trans ?_⟩
    rcases eq_or_ne j k with rfl | h
    · rw [withNormal_ν_self, hw θ (Or.inl ⟨hj, hθ⟩)]
      rfl
    · rw [withNormal_ν_ne d h]
      rfl
  compat_snd j hj θ hθ := by
    refine ⟨(hd.compat_snd j hj θ hθ).1, (hd.compat_snd j hj θ hθ).2.trans ?_⟩
    rcases eq_or_ne (j + 1) k with rfl | h
    · rw [withNormal_ν_self, hw θ (Or.inr ⟨j, rfl, hj, hθ⟩)]
      rfl
    · rw [withNormal_ν_ne d h]
      rfl

theorem isRectilinear_of_eq {d' : SpineData} (h : IsRectilinear g a δ d r)
    (hd : IsData g a δ d') (hc : d'.c = d.c) (hA : d'.A = d.A) (hB : d'.B = d.B)
    (hD : d'.D = d.D) : IsRectilinear g a δ d' r :=
  { h with
    data := hd
    rail := hc ▸ h.rail
    axis_A := hA ▸ h.axis_A
    axis_B := hB ▸ h.axis_B
    axis_D := hD ▸ h.axis_D
    crossing := hc ▸ h.crossing }

theorem isLevelled_withNormal (h : IsLevelled g a d r) (ν : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLevelled g a (withNormal d k ν) r :=
  ⟨h.joint, h.vertical, h.horizontal, h.axis⟩

theorem deriv_vertI (h : IsRectilinear g a δ d r) (hk : k < 2 * g) {q : ℤ} {θ : ℝ}
    (hθ : θ ∈ (r k).vertI q) : deriv (d.c k) θ 0 = 0 :=
  (uniqueDiffOn_Icc ((h.rail k hk).strictMono (lt_add_one (2 * q))) θ hθ).eq_deriv _
    (Rail.hasDerivAt_coord (((h.data.smooth_c k).differentiable (by simp)) θ) 0).hasDerivWithinAt
    ((hasDerivWithinAt_const θ _ ((r k).X q)).congr
      (fun s hs => (h.rail k hk).vertical q s hs) ((h.rail k hk).vertical q θ hθ))

theorem deriv_horI (h : IsRectilinear g a δ d r) (hk : k < 2 * g) {q : ℤ} {θ : ℝ}
    (hθ : θ ∈ (r k).horI q) : deriv (d.c k) θ 1 = 0 :=
  (uniqueDiffOn_Icc ((h.rail k hk).strictMono
      (show 2 * q + 1 < 2 * q + 2 by omega)) θ hθ).eq_deriv _
    (Rail.hasDerivAt_coord (((h.data.smooth_c k).differentiable (by simp)) θ) 1).hasDerivWithinAt
    ((hasDerivWithinAt_const θ _ ((r k).Y q)).congr
      (fun s hs => (h.rail k hk).horizontal q s hs) ((h.rail k hk).horizontal q θ hθ))

/-- A rectilinear velocity crosses an axis. -/
theorem isAcross_deriv (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (θ : ℝ) :
    IsAcross (deriv (d.c k) θ) := by
  refine ⟨(h.rail k hk).deriv_ne_zero θ, ?_⟩
  obtain ⟨q, hq | hq⟩ := (h.rail k hk).exists_mem θ
  exacts [Or.inl (deriv_vertI h hk hq), Or.inr (deriv_horI h hk hq)]

/-- **A change of the normal field inside an interval away from the windows gives an isotopic
knot.** -/
theorem exists_reframed (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {s p p' : ℝ}
    (hsp : s < p) (hp' : p' < s + 2 * π) {D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hD : ContDiff ℝ ∞ (uncurry D)) (hsupp : ∀ t θ, θ ∉ Ioo p p' → D t θ = 0)
    (hzero : ∀ θ, D 0 θ = 0) (hw : ∀ θ ∈ Ioo p p', ¬ InWindow g a δ k θ)
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo p p',
      Injective (tangentMap (deriv (d.c k) θ) (d.ν k θ + D t θ))) :
    ∃ d' : SpineData, IsRectilinear g a δ d' r ∧ IsLevelled g a d' r ∧ IsEmbedded g a d' ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ d') ∧ d'.c = d.c ∧
      (∀ j, j ≠ k → d'.ν j = d.ν j) ∧
      (∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo p p') → d'.ν k θ = d.ν k θ) ∧
      ∀ θ ∈ Ioo p p', d'.ν k θ = d.ν k θ + D 1 θ := by
  set N := fun t θ => d.ν k θ + periodicPatch s (D t) θ with hN
  have hNs : ContDiff ℝ ∞ (uncurry N) :=
    ((h.data.smooth_ν k).comp contDiff_snd).add (contDiff_periodicPatch hsp hp' hD hsupp)
  have hNp : ∀ t, Periodic (N t) (2 * π) := fun t θ => by
    simp only [hN, h.data.periodic_ν k θ, periodic_periodicPatch s (D t) θ]
  have hout : ∀ t θ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo p p') → N t θ = d.ν k θ := fun t θ ho => by
    simp only [hN, periodicPatch]
    rw [hsupp t _ fun hm => ho (-toIcoDiv Real.two_pi_pos s θ) ?_, add_zero]
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos s θ, zsmul_eq_mul] at hm
    push_cast
    rwa [neg_mul, ← sub_eq_add_neg]
  have hwin : ∀ t θ, InWindow g a δ k θ → N t θ = d.ν k θ := fun t θ hθ =>
    hout t θ fun n hn => hw _ hn ((inWindow_add_int θ n).2 hθ)
  have hinI : ∀ t, ∀ θ ∈ Ioo p p', N t θ = d.ν k θ + D t θ := fun t θ hθ => by
    simp only [hN, periodicPatch_eq (show θ ∈ Ico s (s + 2 * π) from
      ⟨(hsp.trans hθ.1).le, hθ.2.trans hp'⟩)]
  have hdata : ∀ t, IsData g a δ (withNormal d k (N t)) := fun t =>
    isData_withNormal h.data (hNs.comp (contDiff_const.prodMk contDiff_id)) (hNp t) (hwin t)
  have hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedded g a (withNormal d k (N t)) := fun t ht =>
    ⟨he.inj, fun j hj θ => by
      rcases eq_or_ne j k with rfl | hjk
      swap
      · rw [withNormal_ν_ne d hjk]
        exact he.independent j hj θ
      rw [withNormal_ν_self, withNormal_c]
      by_cases hθ : ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo p p'
      · obtain ⟨n, hn⟩ := hθ
        have e1 : N t θ = N t (θ + n * (2 * π)) := by simpa using ((hNp t).int_mul n θ).symm
        have e2 : deriv (d.c j) θ = deriv (d.c j) (θ + n * (2 * π)) := by
          simpa using ((periodic_deriv (h.data.periodic_c j)).int_mul n θ).symm
        rw [e1, e2, hinI t _ hn]
        exact hind t ht _ hn
      · rw [hout t θ (not_exists.1 hθ)]
        exact he.independent j hj θ⟩
  have h0 : withNormal d k (N 0) = d := by
    have e : N 0 = d.ν k := funext fun θ => by simp [hN, periodicPatch, hzero]
    rw [e, withNormal, Function.update_eq_self]
  have hfam : IsSmoothData fun t => withNormal d k (N t) :=
    { smooth_c := fun j => (h.data.smooth_c j).comp contDiff_snd
      smooth_ν := fun j => by
        rcases eq_or_ne j k with rfl | hjk
        · simp only [withNormal_ν_self]
          exact hNs
        · simp only [withNormal_ν_ne d hjk]
          exact (h.data.smooth_ν j).comp contDiff_snd
      periodic_c := fun j _ => h.data.periodic_c j
      periodic_ν := fun j t => (hdata t).periodic_ν j
      smooth_p := fun _ => contDiff_const
      smooth_A := fun _ => contDiff_const
      smooth_B := fun _ => contDiff_const
      smooth_D := fun _ => contDiff_const }
  have hiso := spineIsotopic_realise_of_family hr hδ hfam fun t ht => ⟨hdata t, hemb t ht⟩
  rw [h0] at hiso
  exact ⟨withNormal d k (N 1), isRectilinear_of_eq h (hdata 1) rfl rfl rfl rfl,
    isLevelled_withNormal hl _, hemb 1 (right_mem_Icc.2 zero_le_one), hiso, rfl,
    fun j hj => withNormal_ν_ne d hj _,
    fun θ hθ => by rw [withNormal_ν_self, hout 1 θ hθ],
    fun θ hθ => by rw [withNormal_ν_self, hinI 1 θ hθ]⟩

/-- **Turning the normal field relative to the ends of an interval**: inside the interval the
field may be replaced by one whose angle agrees with the old one near the ends. -/
theorem exists_turned (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {s p p' : ℝ}
    (hsp : s < p) (hp' : p' < s + 2 * π) (hw : ∀ θ ∈ Ioo p p', ¬ InWindow g a δ k θ)
    {φ ψ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ) (hψs : ContDiff ℝ ∞ ψ)
    {T : ℝ → EuclideanSpace ℝ (Fin 3)} (hTs : ContDiff ℝ ∞ T)
    (hφ : ∀ θ, normalCoord (deriv (d.c k) θ) (d.ν k θ) =
      ‖normalCoord (deriv (d.c k) θ) (d.ν k θ)‖ * exp (φ θ * I))
    (hψ : ∀ θ ∈ Ioo p p', ∃ A > 0,
      normalCoord (deriv (d.c k) θ) (T θ) = (A : ℝ) * exp (ψ θ * I))
    {p₁ p₂ : ℝ} (hp₁ : p < p₁) (hp₂ : p₂ < p')
    (hends : ∀ θ ∈ Ioo p p', θ ≤ p₁ ∨ p₂ ≤ θ → T θ = d.ν k θ ∧ ψ θ = φ θ) :
    ∃ d' : SpineData, IsRectilinear g a δ d' r ∧ IsLevelled g a d' r ∧ IsEmbedded g a d' ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ d') ∧ d'.c = d.c ∧
      (∀ j, j ≠ k → d'.ν j = d.ν j) ∧
      (∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo p p') → d'.ν k θ = d.ν k θ) ∧
      ∀ θ ∈ Ioo p p', d'.ν k θ = T θ := by
  set v := deriv (d.c k) with hv
  have hva : ∀ θ, IsAcross (v θ) := fun θ => isAcross_deriv h hk θ
  have hvs : ContDiff ℝ ∞ v := (contDiff_infty_iff_deriv.1 (h.data.smooth_c k)).2
  have hνs := h.data.smooth_ν k
  set μ := plateau p p₁ p₂ p' with hμ
  set γ₀ := fun θ => normalCoord (v θ) (d.ν k θ)
  have hγ0 : ∀ θ, γ₀ θ ≠ 0 := fun θ => normalCoord_ne_zero (hva θ) (he.independent k hk θ)
  -- the amplitude of the target, extended smoothly
  set γ₁ := fun θ => normalCoord (v θ) (T θ)
  set A₁ := fun θ => (γ₁ θ).re * Real.cos (ψ θ) + (γ₁ θ).im * Real.sin (ψ θ)
  have hA₁ : ∀ θ ∈ Ioo p p', 0 < A₁ θ ∧ γ₁ θ = A₁ θ * exp (ψ θ * I) := by
    intro θ hθ
    obtain ⟨A, hA, e⟩ := hψ θ hθ
    have e' : A₁ θ = A := by
      simp only [A₁, γ₁, e, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      linear_combination A * Real.sin_sq_add_cos_sq (ψ θ)
    exact ⟨e' ▸ hA, e' ▸ e⟩
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t θ =>
    (((1 - t) * ‖γ₀ θ‖ + t * A₁ θ) / frameSq (v θ)) •
        normalFrame (v θ) ((1 - t) * φ θ + t * ψ θ) +
      (1 - t) • (d.ν k θ - (‖γ₀ θ‖ / frameSq (v θ)) • normalFrame (v θ) (φ θ)) +
      t • (T θ - (A₁ θ / frameSq (v θ)) • normalFrame (v θ) (ψ θ))
  let D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t θ => μ θ • (F t θ - d.ν k θ)
  have hcd : ContDiff ℝ ∞ fun θ => ‖γ₀ θ‖ :=
    (contDiff_normalCoord hvs hνs fun θ => (hva θ).ne_zero).norm ℝ hγ0
  have hA₁s : ContDiff ℝ ∞ A₁ := by
    have h1 := contDiff_normalCoord hvs hTs fun θ => (hva θ).ne_zero
    exact ((reCLM.contDiff.comp h1).mul (Real.contDiff_cos.comp hψs)).add
      ((imCLM.contDiff.comp h1).mul (Real.contDiff_sin.comp hψs))
  have hfs : ContDiff ℝ ∞ fun θ => frameSq (v θ) :=
    (contDiff_const.mul ((contDiff_coord hvs 2).pow 2)).add
      (((contDiff_coord hvs 0).sub (contDiff_coord hvs 1)).pow 2)
  have hFs : ContDiff ℝ ∞ (uncurry F) := by
    have hq : ∀ θ, frameSq (v θ) ≠ 0 := fun θ => (hva θ).frameSq_pos.ne'
    refine ((((((contDiff_const.sub contDiff_fst).mul (hcd.comp contDiff_snd)).add
      (contDiff_fst.mul (hA₁s.comp contDiff_snd))).div (hfs.comp contDiff_snd)
        fun p => hq p.2).smul (contDiff_normalFrame (hvs.comp contDiff_snd)
          (((contDiff_const.sub contDiff_fst).mul (hφs.comp contDiff_snd)).add
            (contDiff_fst.mul (hψs.comp contDiff_snd))) fun p => (hva p.2).ne_zero)).add ?_).add ?_
    · exact (contDiff_const.sub contDiff_fst).smul ((hνs.sub ((hcd.div hfs hq).smul
        (contDiff_normalFrame hvs hφs fun θ => (hva θ).ne_zero))).comp contDiff_snd)
    · exact contDiff_fst.smul ((hTs.sub ((hA₁s.div hfs hq).smul
        (contDiff_normalFrame hvs hψs fun θ => (hva θ).ne_zero))).comp contDiff_snd)
  have hDs : ContDiff ℝ ∞ (uncurry D) :=
    ((contDiff_plateau _ _ _ _).comp contDiff_snd).smul (hFs.sub (hνs.comp contDiff_snd))
  have hp12 : ∀ θ ∈ Ioo p p', θ ≤ p₁ ∨ p₂ ≤ θ → ∀ t, F t θ = d.ν k θ := by
    intro θ hθ hθ' t
    obtain ⟨eT, eψ⟩ := hends θ hθ hθ'
    have eA : A₁ θ = ‖γ₀ θ‖ := by
      have e1 : γ₁ θ = γ₀ θ := by simp only [γ₁, γ₀, eT]
      have e2 := (hA₁ θ hθ).2
      rw [e1, eψ] at e2
      have e3 := congrArg norm e2
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hA₁ θ hθ).1] at e3
      exact e3.symm
    simp only [F, eT, eψ, eA, ← add_mul, sub_add_cancel, one_mul]
    module
  have hDF : ∀ θ ∈ Ioo p p', ∀ t, d.ν k θ + D t θ = F t θ := by
    intro θ hθ t
    by_cases hθ' : θ ≤ p₁ ∨ p₂ ≤ θ
    · simp [D, hp12 θ hθ hθ' t]
    · obtain ⟨h1, h2⟩ := not_or.1 hθ'
      rw [not_le] at h1 h2
      simp [D, hμ, plateau_eq_one hp₁ hp₂ h1.le h2.le]
  have hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo p p',
      Injective (tangentMap (v θ) (d.ν k θ + D t θ)) := by
    intro t ht θ hθ
    rw [hDF θ hθ t]
    refine injective_tangentMap (hva θ).ne_zero ?_
    have hq : (frameSq (v θ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hva θ).frameSq_pos.ne'
    have e : normalCoord (v θ) (F t θ) = ((1 - t) * ‖γ₀ θ‖ + t * A₁ θ : ℝ) *
        exp (((1 - t) * φ θ + t * ψ θ : ℝ) * I) := by
      simp only [F, sub_eq_add_neg (d.ν k θ), sub_eq_add_neg (T θ), ← neg_smul, normalCoord_add,
        normalCoord_smul, normalCoord_normalFrame (hva θ).ne_zero]
      rw [show normalCoord (v θ) (d.ν k θ) = ‖γ₀ θ‖ * exp (φ θ * I) from hφ θ,
        show normalCoord (v θ) (T θ) = A₁ θ * exp (ψ θ * I) from (hA₁ θ hθ).2]
      push_cast
      field_simp
      ring
    rw [e]
    refine mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ?_)) (exp_ne_zero _)
    have h0 : 0 < ‖γ₀ θ‖ := norm_pos_iff.2 (hγ0 θ)
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · simpa using h0
    · nlinarith [mul_pos h1 (hA₁ θ hθ).1, mul_nonneg (sub_nonneg.2 ht.2) h0.le]
  have hpp : ∀ t θ, θ ∉ Ioo p p' → D t θ = 0 := by
    intro t θ hθ
    have : θ ≤ p ∨ p' ≤ θ := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
      exact hθ
    simp [D, hμ, plateau_eq_zero hp₁ hp₂ this]
  obtain ⟨d', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_reframed hr hδ h hl he hk hsp hp' hDs hpp
    (fun θ => by simp [D, F]) hw hind
  refine ⟨d', h1, h2, h3, h4, h5, h6, h7, fun θ hθ => ?_⟩
  rw [h8 θ hθ, hDF θ hθ 1]
  simp only [F, sub_self, zero_smul, zero_mul, zero_add, one_smul, one_mul, add_zero,
    add_sub_cancel]

end Knot.SpineModel.Framing

end
