import Canon.Lemmas.Manifold.UnitsTranslation
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivatives of translations in a Lie group, and in the units of a normed algebra

Facts on the derivatives of the maps `h ↦ a * h * b` of a Lie group, used for the gauge
transformation `A^g = g⁻¹ A g + g⁻¹ dg` of a connection.

* `LieGroup.mfderiv_mul_apply`: the product rule, `d(g h) = (dR_h) dg + (dL_g) dh`.
* `LieGroup.mulMulDeriv`: the derivative of `h ↦ a * h * b`, read in the model space, with its
  chain rule `LieGroup.mulMulDeriv_comp`.
* `Units.mfderiv_mul_mul_apply`: in the units of a complete normed algebra the derivative of
  `h ↦ a * h * b` is `v ↦ a * v * b`.
* `Units.mfderiv_val_comp_apply`: the derivative of a map to the units is its derivative as a map
  to the algebra.
* `LieGroup.expUnits`: the exponential as a smooth map from the line to `ℝˣ`, with its derivative.
* `LieGroup.quaternionPlane`: the smooth map `(s, t) ↦ 1 + i + s j + t k` from the plane to the
  non-zero quaternions, with its value and inverse at the origin and its derivative; quaternions
  are written in coordinates with `Quaternion.ofFour`.
-/

open scoped Manifold ContDiff Quaternion

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The map `h ↦ a * h * b` of a Lie group is differentiable. -/
theorem mdifferentiableAt_mul_mul (a b k : G) :
    MDifferentiableAt I I (fun h : G => a * h * b) k :=
  ((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
    ContMDiff I I ∞ fun h : G => a * h * b).mdifferentiableAt (by simp)

/-- The left translation of a Lie group is differentiable. -/
theorem mdifferentiableAt_const_mul (a k : G) : MDifferentiableAt I I (fun h : G => a * h) k :=
  (contMDiff_const.mul contMDiff_id : ContMDiff I I ∞ fun h : G => a * h).mdifferentiableAt
    (by simp)

/-- The right translation of a Lie group is differentiable. -/
theorem mdifferentiableAt_mul_const (b k : G) : MDifferentiableAt I I (fun h : G => h * b) k :=
  (contMDiff_id.mul contMDiff_const : ContMDiff I I ∞ fun h : G => h * b).mdifferentiableAt
    (by simp)

/-- The product rule in a Lie group: the derivative of `y ↦ g y * h y` is the sum of the
derivative of `g` pushed by the right translation by `h x` and the derivative of `h` pushed by
the left translation by `g x`. -/
theorem mfderiv_mul_apply {g h : M → G} {x : M} (hg : MDifferentiableAt J I g x)
    (hh : MDifferentiableAt J I h x) (v : TangentSpace J x) :
    (mfderiv J I (fun y => g y * h y) x v : E) =
      (mfderiv I I (fun a : G => a * h x) (g x) (mfderiv J I g x v) : E) +
        (mfderiv I I (fun b : G => g x * b) (h x) (mfderiv J I h x v) : E) := by
  have hμ : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (g x, h x) :=
    (contMDiff_fst.mul contMDiff_snd :
      ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2).mdifferentiableAt (by simp)
  have hcomp : (fun y => g y * h y) = (fun p : G × G => p.1 * p.2) ∘ (fun y => (g y, h y)) := rfl
  rw [hcomp, mfderiv_comp_apply (f := fun y => (g y, h y)) (g := fun p : G × G => p.1 * p.2) x hμ
    (hg.prodMk hh), mfderiv_prodMk hg hh, mfderiv_prod_eq_add_apply hμ]
  rfl

variable (I) in
/-- The derivative at `k` of the map `h ↦ a * h * b` of a Lie group to itself, read in the model
space of the group. -/
noncomputable def mulMulDeriv (a b k : G) : E →L[ℝ] E :=
  mfderiv I I (fun h : G => a * h * b) k

omit [LieGroup I ∞ G] in
/-- The derivative of the left translation `h ↦ a * h`. -/
theorem mfderiv_const_mul (a k : G) :
    mfderiv I I (fun h : G => a * h) k = mulMulDeriv I a 1 k := by
  have : (fun h : G => a * h) = fun h : G => a * h * 1 := by funext h; rw [mul_one]
  rw [this]
  rfl

omit [LieGroup I ∞ G] in
/-- The derivative of the right translation `h ↦ h * b`. -/
theorem mfderiv_mul_const (b k : G) :
    mfderiv I I (fun h : G => h * b) k = mulMulDeriv I 1 b k := by
  have : (fun h : G => h * b) = fun h : G => 1 * h * b := by funext h; rw [one_mul]
  rw [this]
  rfl

omit [LieGroup I ∞ G] in
/-- The derivative of the identity `h ↦ 1 * h * 1`. -/
theorem mulMulDeriv_one_one (k : G) : mulMulDeriv I 1 1 k = ContinuousLinearMap.id ℝ E := by
  have : (fun h : G => (1 : G) * h * 1) = id := by funext h; simp
  rw [mulMulDeriv, this, mfderiv_id]
  rfl

/-- The chain rule for the maps `h ↦ a * h * b`. -/
theorem mulMulDeriv_comp (a b c d k l : G) (hl : c * k * d = l) :
    (mulMulDeriv I a b l).comp (mulMulDeriv I c d k) = mulMulDeriv I (a * c) (d * b) k := by
  have h := mfderiv_comp_of_eq (f := fun h : G => c * h * d) (g := fun h : G => a * h * b)
    (x := k) (y := l) (mdifferentiableAt_mul_mul (I := I) a b l)
    (mdifferentiableAt_mul_mul (I := I) c d k) hl
  have hfun : ((fun h : G => a * h * b) ∘ fun h : G => c * h * d) =
      fun h : G => a * c * h * (d * b) := by
    funext h
    simp [mul_assoc]
  rw [hfun] at h
  subst hl
  exact h.symm

/-- The product rule in a Lie group, in the model space. -/
theorem mfderiv_mul_apply' {g h : M → G} {x : M} (hg : MDifferentiableAt J I g x)
    (hh : MDifferentiableAt J I h x) (v : TangentSpace J x) :
    (mfderiv J I (fun y => g y * h y) x v : E) =
      mulMulDeriv I 1 (h x) (g x) (mfderiv J I g x v) +
        mulMulDeriv I (g x) 1 (h x) (mfderiv J I h x v) := by
  rw [mfderiv_mul_apply hg hh v, mfderiv_const_mul, mfderiv_mul_const]
  rfl

end LieGroup

namespace Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAlgebra 𝕜 R]

/-- The derivative of `k ↦ a * k * b` in the units is `v ↦ a * (v * b)`. -/
theorem hasMFDerivAt_mul_mul (a b h : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (fun k : Rˣ => a * k * b) h
      ((ContinuousLinearMap.mul 𝕜 R (a : R)).comp
        ((ContinuousLinearMap.mul 𝕜 R).flip (b : R))) := by
  refine hasMFDerivAt_of_hasFDerivAt
    ((continuous_const_mul a).mul continuous_const).continuousAt ?_
  have key : HasFDerivAt (fun r : R => (a : R) * (r * (b : R)))
      ((ContinuousLinearMap.mul 𝕜 R (a : R)).comp ((ContinuousLinearMap.mul 𝕜 R).flip (b : R)))
      (h : R) :=
    ((ContinuousLinearMap.mul 𝕜 R (a : R)).comp
      ((ContinuousLinearMap.mul 𝕜 R).flip (b : R))).hasFDerivAt
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨h, rfl⟩] with r hr
  obtain ⟨u, rfl⟩ := hr
  simp [chart_symm_val, mul_assoc]

/-- The derivative of `k ↦ a * k * b` in the units sends `v` to `a * v * b`. -/
theorem mfderiv_mul_mul_apply (a b h : Rˣ) (v : R) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun k : Rˣ => a * k * b) h v : R) = (a : R) * v * (b : R) := by
  rw [(hasMFDerivAt_mul_mul (𝕜 := 𝕜) a b h).mfderiv]
  exact (mul_assoc (a : R) v (b : R)).symm

/-- The inclusion of the units in the algebra has the identity as its derivative. -/
theorem hasMFDerivAt_val (h : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (Units.val : Rˣ → R) h (ContinuousLinearMap.id 𝕜 R) := by
  refine ⟨Units.continuous_val.continuousAt, ?_⟩
  have key : HasFDerivAt (fun r : R => r) (ContinuousLinearMap.id 𝕜 R) (h : R) := hasFDerivAt_id _
  refine (key.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨h, rfl⟩] with r hr
  obtain ⟨u, rfl⟩ := hr
  simp [writtenInExtChartAt, extChartAt, chart_symm_val, chartAt_self_eq]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The derivative of a differentiable map to the units is its derivative as a map to the
algebra. -/
theorem mfderiv_val_comp_apply {f : M → Rˣ} {x : M} (hf : MDifferentiableAt J 𝓘(𝕜, R) f x)
    (v : TangentSpace J x) :
    (mfderiv J 𝓘(𝕜, R) f x v : R) = mfderiv J 𝓘(𝕜, R) (fun y => (f y : R)) x v := by
  have h := (hasMFDerivAt_val (𝕜 := 𝕜) (f x)).comp x hf.hasMFDerivAt
  have h2 : mfderiv J 𝓘(𝕜, R) (fun y => (f y : R)) x =
      (ContinuousLinearMap.id 𝕜 R).comp (mfderiv J 𝓘(𝕜, R) f x) := h.mfderiv
  rw [h2]
  rfl

end Units

namespace Quaternion

/-- The quaternion `a + b i + c j + d k`. -/
noncomputable def ofFour (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

@[simp] theorem ofFour_re (a b c d : ℝ) : (ofFour a b c d).re = a := rfl

@[simp] theorem ofFour_imI (a b c d : ℝ) : (ofFour a b c d).imI = b := rfl

@[simp] theorem ofFour_imJ (a b c d : ℝ) : (ofFour a b c d).imJ = c := rfl

@[simp] theorem ofFour_imK (a b c d : ℝ) : (ofFour a b c d).imK = d := rfl

/-- The product of two quaternions in coordinates. -/
theorem ofFour_mul (a b c d a' b' c' d' : ℝ) :
    ofFour a b c d * ofFour a' b' c' d' =
      ofFour (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') := by
  ext <;> simp

/-- The sum of two quaternions in coordinates. -/
theorem ofFour_add (a b c d a' b' c' d' : ℝ) :
    ofFour a b c d + ofFour a' b' c' d' = ofFour (a + a') (b + b') (c + c') (d + d') := by
  ext <;> simp

end Quaternion

namespace LieGroup

open Quaternion

/-- The exponential, as an element of the gauge group of the real line with the group `ℝˣ`. -/
noncomputable def expUnits : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝˣ⟯ :=
  ⟨fun x => Units.mk0 (Real.exp x) (Real.exp_ne_zero x), by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    rw [contMDiff_iff_contDiff]
    exact Real.contDiff_exp⟩

/-- The value of `expUnits`, in `ℝ`. -/
theorem expUnits_val (x : ℝ) : ((expUnits x : ℝˣ) : ℝ) = Real.exp x := rfl

/-- The inverse of the value of `expUnits`, in `ℝ`. -/
theorem expUnits_inv_val (x : ℝ) : (((expUnits x)⁻¹ : ℝˣ) : ℝ) = (Real.exp x)⁻¹ := rfl

/-- The derivative of `expUnits` at `x` sends `v` to `exp x * v`. -/
theorem mfderiv_expUnits (x v : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) expUnits x v : ℝ) = Real.exp x * v := by
  refine (Units.mfderiv_val_comp_apply
    (expUnits.contMDiff.mdifferentiableAt (by simp)) v).trans ?_
  have h : (fun y => ((expUnits y : ℝˣ) : ℝ)) = Real.exp := rfl
  rw [h, mfderiv_eq_fderiv]
  show fderiv ℝ Real.exp x v = Real.exp x * v
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
  simp [mul_comm]

/-- The quaternion `1 + i + s j + t k` is not zero. -/
theorem ofFour_one_one_ne_zero (p : ℝ × ℝ) : ofFour 1 1 p.1 p.2 ≠ 0 := fun h => by
  have := congrArg (fun q : ℍ[ℝ] => q.re) h
  simp at this

/-- The map `(s, t) ↦ 1 + i + s j + t k` of the plane to the non-zero quaternions, an element of
the gauge group of the plane with the group `ℍˣ`. -/
noncomputable def quaternionPlane : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℍ[ℝ]), (ℍ[ℝ])ˣ⟯ :=
  ⟨fun p => Units.mk0 (ofFour 1 1 p.1 p.2) (ofFour_one_one_ne_zero p), by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    rw [contMDiff_iff_contDiff]
    have : (Units.val ∘ fun p : ℝ × ℝ =>
        Units.mk0 (ofFour 1 1 p.1 p.2) (ofFour_one_one_ne_zero p)) = fun p : ℝ × ℝ =>
          ofFour 1 1 0 0 + (p.1 • ofFour 0 0 1 0 + p.2 • ofFour 0 0 0 1) := by
      funext p
      ext <;> simp
    rw [this]
    fun_prop⟩

/-- The value of `quaternionPlane` at `(s, t)` is `1 + i + s j + t k`. -/
theorem quaternionPlane_val (p : ℝ × ℝ) :
    ((quaternionPlane p : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ofFour 1 1 p.1 p.2 := rfl

/-- The inverse of `1 + i` is `(1 - i) / 2`. -/
theorem quaternionPlane_zero_inv_val :
    (((quaternionPlane 0)⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ofFour (1 / 2) (-1 / 2) 0 0 := by
  have h : ((quaternionPlane 0 : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * ofFour (1 / 2) (-1 / 2) 0 0 = 1 := by
    rw [quaternionPlane_val]
    ext <;> simp <;> norm_num
  exact (Units.inv_eq_of_mul_eq_one_right h)

/-- The derivative of `quaternionPlane` sends `(a, b)` to `a j + b k`. -/
theorem mfderiv_quaternionPlane (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlane p v : ℍ[ℝ]) = ofFour 0 0 v.1 v.2 := by
  refine (Units.mfderiv_val_comp_apply
    (quaternionPlane.contMDiff.mdifferentiableAt (by simp)) v).trans ?_
  have h : (fun y => ((quaternionPlane y : (ℍ[ℝ])ˣ) : ℍ[ℝ])) = fun p : ℝ × ℝ =>
      ofFour 1 1 0 0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ofFour 0 0 1 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ofFour 0 0 0 1)) p := by
    funext p
    rw [quaternionPlane_val]
    ext <;> simp
  rw [h, mfderiv_eq_fderiv]
  have hd := (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ofFour 0 0 1 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ofFour 0 0 0 1)).hasFDerivAt (x := p)).const_add
      (ofFour 1 1 0 0)
  show fderiv ℝ (fun p : ℝ × ℝ =>
      ofFour 1 1 0 0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ofFour 0 0 1 0) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ofFour 0 0 0 1)) p) p v = ofFour 0 0 v.1 v.2
  rw [hd.fderiv]
  ext <;> simp

/-- The one-form `j ds` on the plane, with values in the quaternions. -/
noncomputable def quaternionForm (_ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ofFour 0 0 1 0)

/-- The value of the one-form `j ds` on the vector `(a, b)` is `a j`. -/
theorem quaternionForm_apply (p v : ℝ × ℝ) : quaternionForm p v = ofFour 0 0 v.1 0 := by
  ext <;> simp [quaternionForm]

/-- At the origin, where `quaternionPlane` has the value `1 + i`, the derivative at the identity
of the conjugation `h ↦ (1 + i)⁻¹ h (1 + i)` sends `w` to `(1 - i) / 2 * w * (1 + i)`. -/
theorem mfderiv_conj_quaternionPlane_inv (w : ℍ[ℝ]) :
    (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ])
      (fun h : (ℍ[ℝ])ˣ => (quaternionPlane 0)⁻¹ * h * quaternionPlane 0) 1 w : ℍ[ℝ]) =
      ofFour (1 / 2) (-1 / 2) 0 0 * w * ofFour 1 1 0 0 := by
  refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) _ _ 1 w).trans ?_
  rw [quaternionPlane_zero_inv_val, quaternionPlane_val]
  rfl

/-- The derivative at the identity of the conjugation `h ↦ (1 + i) h (1 + i)⁻¹` sends `w` to
`(1 + i) * w * (1 - i) / 2`. -/
theorem mfderiv_conj_quaternionPlane (w : ℍ[ℝ]) :
    (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ])
      (fun h : (ℍ[ℝ])ˣ => quaternionPlane 0 * h * (quaternionPlane 0)⁻¹) 1 w : ℍ[ℝ]) =
      ofFour 1 1 0 0 * w * ofFour (1 / 2) (-1 / 2) 0 0 := by
  refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) _ _ 1 w).trans ?_
  rw [quaternionPlane_zero_inv_val, quaternionPlane_val]
  rfl

/-- The left translate to the identity of the derivative of `quaternionPlane` at the origin:
`(1 + i)⁻¹ (a j + b k)`. -/
theorem mfderiv_inv_mul_quaternionPlane (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : (ℍ[ℝ])ˣ => (quaternionPlane 0)⁻¹ * h)
      (quaternionPlane 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlane 0 v) : ℍ[ℝ]) =
      ofFour (1 / 2) (-1 / 2) 0 0 * ofFour 0 0 v.1 v.2 := by
  refine (Units.mfderiv_mul_left_apply (𝕜 := ℝ) _ _ _).trans ?_
  rw [quaternionPlane_zero_inv_val]
  exact congrArg (fun q : ℍ[ℝ] => ofFour (1 / 2) (-1 / 2) 0 0 * q) (mfderiv_quaternionPlane 0 v)

/-- The right translate to the identity of the derivative of `quaternionPlane` at the origin:
`(a j + b k) (1 + i)⁻¹`. -/
theorem mfderiv_mul_inv_quaternionPlane (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : (ℍ[ℝ])ˣ => h * (quaternionPlane 0)⁻¹)
      (quaternionPlane 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlane 0 v) : ℍ[ℝ]) =
      ofFour 0 0 v.1 v.2 * ofFour (1 / 2) (-1 / 2) 0 0 := by
  refine (Units.mfderiv_mul_right_apply (𝕜 := ℝ) _ _ _).trans ?_
  rw [quaternionPlane_zero_inv_val]
  exact congrArg (fun q : ℍ[ℝ] => q * ofFour (1 / 2) (-1 / 2) 0 0) (mfderiv_quaternionPlane 0 v)

end LieGroup
