/-
The disc with boundary on a toric brane of ℂ³, for a family of almost complex structures.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# The disc on the toric brane

The points `(z √(1 + |w|²), w, conj (z w))` with `|z| = 1` form a Lagrangian threefold in `ℂ³`, a
solid torus, and the unit disc of the first coordinate has its boundary on it.  For each real number
`c` the space `ℂ³` has an almost complex structure which is the usual one along this disc, and for
which the normal equation of the disc is `∂̄ w₁ = c w₂`, `∂̄ w₂ = 0`.

## Main definitions

* `SkeinCount.ToricDisc.brane`: the threefold, as a map of an open subset of three-space.
* `SkeinCount.ToricDisc.disc`: the disc.
* `SkeinCount.ToricDisc.acs`: the almost complex structures.
* `SkeinCount.ToricDisc.rotation`: the rotation `(w₁, w₂) ↦ (i w₁, -i w₂)` of the normal planes.
-/

open scoped Manifold ContDiff ComplexConjugate InnerProductSpace
open Canon.Models.CayleyDisc

noncomputable section

namespace SkeinCount.ToricDisc

/-- Multiplication by a complex number, as a real linear map. -/
abbrev mulL (a : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a

/-- The map `(a, b₁, b₂) ↦ (i a, i b₁ - 2 c i b ā, i b₂)`. -/
def structureMap (c : ℝ) (b : ℂ) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  ((mulL Complex.I).comp (.fst ℝ ℂ (ℂ × ℂ))).prod
    (((mulL Complex.I).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) -
        (mulL (2 * c * Complex.I * b)).comp
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.fst ℝ ℂ (ℂ × ℂ)))).prod
      ((mulL Complex.I).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)))))

/-- The almost complex structure of `ℂ³` with the parameter `c`. -/
def acs (c : ℝ) (x : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x :=
  structureMap c x.2.2

/-- The unit disc of the first coordinate. -/
def disc (p : Surface) : ℂ × ℂ × ℂ := (val p, 0, 0)

/-- The rotation `(w₁, w₂) ↦ (i w₁, -i w₂)` of the normal planes of the disc. -/
def rotation (_ : Surface) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  (0 : ℂ × ℂ × ℂ →L[ℝ] ℂ).prod
    (((mulL Complex.I).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)))).prod
      ((mulL (-Complex.I)).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)))))

/-- The horizontal part of a point of space, as a complex number. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight Complex.I

/-- The complex number `x₂ + i log r` of the point `x` at the distance `r` from the axis. -/
def level (x : EuclideanSpace ℝ (Fin 3)) : ℂ := x 2 + Real.log ‖horizontal x‖ * Complex.I

/-- The formula of the brane: the point `x` in the direction `z` from the axis goes to
`(z √(1 + |w|²), w, conj (z w))`, where `w` is its level. -/
def braneFormula (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ × ℂ :=
  (horizontal x / ‖horizontal x‖ * √(1 + ‖level x‖ ^ 2), level x,
    conj (horizontal x / ‖horizontal x‖ * level x))

/-- The open subset `U` of three-space misses the vertical axis and contains the unit circle of the
horizontal plane. -/
structure IsTube (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) : Prop where
  horizontal_ne_zero : ∀ x ∈ U, horizontal x ≠ 0
  mem : ∀ x, x 2 = 0 → ‖horizontal x‖ = 1 → x ∈ U

/-- The brane, as a map of an open subset of three-space. -/
def brane (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (x : U) : ℂ × ℂ × ℂ :=
  braneFormula x.1

/-- The structure in coordinates. -/
theorem structureMap_apply (c : ℝ) (b : ℂ) (v : ℂ × ℂ × ℂ) :
    structureMap c b v = (Complex.I * v.1,
      Complex.I * v.2.1 - 2 * c * Complex.I * b * (starRingEnd ℂ) v.1, Complex.I * v.2.2) := rfl

/-- The rotation of the normal planes in coordinates. -/
theorem rotation_apply (p : Surface) (v : ℂ × ℂ × ℂ) :
    rotation p v = (0, Complex.I * v.2.1, -Complex.I * v.2.2) := rfl

/-- It is an almost complex structure. -/
theorem structureMap_structureMap (c : ℝ) (b : ℂ) (v : ℂ × ℂ × ℂ) :
    structureMap c b (structureMap c b v) = -v := by
  simp only [structureMap_apply, map_mul, Complex.conj_I]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [← mul_assoc]
  · simp only [Prod.snd_neg, Prod.fst_neg]
    linear_combination (v.2.1 - 2 * c * b * (starRingEnd ℂ) v.1 + 2 * c * b * (starRingEnd ℂ) v.1) *
      Complex.I_mul_I
  · simp [← mul_assoc]

/-- The horizontal part of a point in coordinates. -/
theorem horizontal_apply (x : EuclideanSpace ℝ (Fin 3)) : horizontal x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [horizontal]

/-- The formula of the brane is smooth away from the axis. -/
theorem contDiffAt_braneFormula {x : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) :
    ContDiffAt ℝ ∞ braneFormula x := by
  have h2 : ContDiffAt ℝ ∞ (fun y => ‖horizontal y‖) x := horizontal.contDiff.contDiffAt.norm ℝ hx
  have h4 : ContDiffAt ℝ ∞ (fun y => horizontal y / (‖horizontal y‖ : ℂ)) x := by
    simp only [div_eq_mul_inv]
    exact horizontal.contDiff.contDiffAt.mul
      ((contDiffAt_inv ℝ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))).comp x
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x h2))
  have h5 : ContDiffAt ℝ ∞ level x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (h2.log (norm_ne_zero_iff.2 hx))).mul contDiffAt_const)
  have h6 : ContDiffAt ℝ ∞ (fun y => √(1 + ‖level y‖ ^ 2)) x :=
    (contDiffAt_const.add (h5.norm_sq ℝ)).sqrt (by positivity)
  exact (h4.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h6)).prodMk
    (h5.prodMk (Complex.conjCLE.contDiff.contDiffAt.comp x (h4.mul h5)))

/-- The derivative of the formula.  Here `q` is the change of `log r + i θ`, where `r` is the
distance from the axis and `θ` the angle. -/
theorem fderiv_braneFormula {x v : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) {q : ℂ}
    (hq : horizontal v = q * horizontal x) :
    let z := horizontal x / ‖horizontal x‖
    let w' := v 2 + q.re * Complex.I
    fderiv ℝ braneFormula x v =
      (z * (q.im * Complex.I * √(1 + ‖level x‖ ^ 2) +
          (conj (level x) * w').re / √(1 + ‖level x‖ ^ 2)), w',
        conj (z * (q.im * Complex.I * level x + w'))) := by
  intro z w'
  set y := horizontal x with hy
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have e2 : HasDerivAt (fun t : ℝ => braneFormula (x + t • v)) (fderiv ℝ braneFormula x v) 0 :=
    ((contDiffAt_braneFormula hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
  refine e2.unique ?_
  -- the horizontal part, its length, its direction and the level
  have k1 : HasDerivAt (fun t : ℝ => horizontal (x + t • v)) (q * y) 0 :=
    hq ▸ (horizontal.hasFDerivAt (x := x)).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e0 : horizontal (x + (0 : ℝ) • v) = y := by simp [hy]
  have e3 : level (x + (0 : ℝ) • v) = level x := by rw [zero_smul, add_zero]
  have k2 : HasDerivAt (fun t : ℝ => ‖horizontal (x + t • v)‖) (‖y‖ * q.re) 0 := by
    have h3 := k1.norm_sq.sqrt (by rw [e0]; exact pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), e0] at h3
    refine h3.congr_deriv ?_
    have h4 : ⟪y, q * y⟫_ℝ = ‖y‖ ^ 2 * q.re := by
      rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
        Complex.re_ofReal_mul]
    rw [h4]
    field_simp
  have k3 : HasDerivAt (fun t : ℝ => horizontal (x + t • v) / (‖horizontal (x + t • v)‖ : ℂ))
      (z * (q.im * Complex.I)) 0 := by
    refine (k1.div k2.ofReal_comp (by rwa [e0])).congr_deriv ?_
    rw [e0, show z = y / ‖y‖ from rfl]
    push_cast
    field_simp
    linear_combination -Complex.re_add_im q
  have k4 : HasDerivAt (fun t : ℝ => level (x + t • v)) w' 0 := by
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      (x := x)).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    refine (h3.ofReal_comp.add
      ((k2.log (by rwa [e0])).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    rw [e0, mul_div_cancel_left₀ _ hn]
    rfl
  have k6 : HasDerivAt (fun t : ℝ => √(1 + ‖level (x + t • v)‖ ^ 2))
      ((conj (level x) * w').re / √(1 + ‖level x‖ ^ 2)) 0 := by
    refine ((k4.norm_sq.const_add 1).sqrt (by positivity)).congr_deriv ?_
    rw [e3, Complex.inner, mul_comm w', mul_div_mul_left _ _ two_ne_zero]
  have k5 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (k3.mul k4)
  refine ((k3.mul k6.ofReal_comp).congr_deriv ?_).prodMk (k4.prodMk (k5.congr_deriv ?_))
  · rw [e0, e3]
    push_cast
    ring
  · rw [e0, e3]
    exact congrArg conj (by ring)

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- The derivative of the brane. -/
def braneDeriv (x : U) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ × ℂ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ × ℂ) (brane U) x

/-- The derivative of the brane is that of its formula. -/
theorem braneDeriv_eq {x : U} (hx : horizontal x.1 ≠ 0) :
    braneDeriv x = fderiv ℝ braneFormula x.1 := by
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℂ × ℂ × ℂ)) x
    (g := braneFormula) (f := (Subtype.val : U → EuclideanSpace ℝ (Fin 3)))
    ((contDiffAt_braneFormula hx).differentiableAt (by simp)).mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h
  exact h

/-- The derivative of the brane along the unit circle of the horizontal plane. -/
theorem braneDeriv_apply {x : U} (h2 : x.1 2 = 0) (h1 : ‖horizontal x.1‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    braneDeriv x v =
      (horizontal v - (conj (horizontal x.1) * horizontal v).re * horizontal x.1,
        v 2 + (conj (horizontal x.1) * horizontal v).re * Complex.I,
        conj (horizontal x.1 * (v 2 + (conj (horizontal x.1) * horizontal v).re * Complex.I))) := by
  have h0 : horizontal x.1 ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)
  have h3 : level x.1 = 0 := by simp [level, h1, h2]
  have h4 : horizontal v = conj (horizontal x.1) * horizontal v * horizontal x.1 := by
    rw [mul_right_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [braneDeriv_eq h0, fderiv_braneFormula h0 h4, h3, h1]
  generalize conj (horizontal x.1) * horizontal v = q at h4 ⊢
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp [h4]
    linear_combination horizontal x.1 * Complex.re_add_im q
  · simp

/-- The points of the brane on the disc lie over its boundary, on the unit circle of the horizontal
plane. -/
theorem brane_eq_disc_iff (hU : IsTube U) {x : U} {p : Surface} :
    brane U x = disc p ↔ x.1 2 = 0 ∧ horizontal x.1 = val p ∧ ‖val p‖ = 1 := by
  have h0 : 0 < ‖horizontal x.1‖ := norm_pos_iff.2 (hU.horizontal_ne_zero x x.2)
  constructor
  · intro h
    have h2 : level x.1 = 0 := congrArg (fun v => v.2.1) h
    have h1 : horizontal x.1 / ‖horizontal x.1‖ = val p := by
      have h1 : horizontal x.1 / ‖horizontal x.1‖ * √(1 + ‖level x.1‖ ^ 2) = val p :=
        congrArg Prod.fst h
      simpa [h2] using h1
    have h3 : x.1 2 = 0 := by simpa [level] using congrArg Complex.re h2
    have h4 : Real.log ‖horizontal x.1‖ = 0 := by simpa [level] using congrArg Complex.im h2
    have h5 : ‖horizontal x.1‖ = 1 := by
      rw [← Real.exp_log h0, h4, Real.exp_zero]
    rw [h5, Complex.ofReal_one, div_one] at h1
    exact ⟨h3, h1, h1 ▸ h5⟩
  · rintro ⟨h1, h2, h3⟩
    rw [brane, braneFormula, level, h1, h2, h3]
    simp [disc]

/-- The point of three-space over a point of the horizontal plane. -/
def lift (z : ℂ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z.re, z.im, 0]

/-- The horizontal part of the point over `z` is `z`. -/
theorem horizontal_lift (z : ℂ) : horizontal (lift z) = z := by
  rw [horizontal_apply]
  rfl

/-- A tube contains the unit circle of the horizontal plane. -/
theorem lift_mem (hU : IsTube U) {z : ℂ} (hz : ‖z‖ = 1) : lift z ∈ U :=
  hU.mem _ rfl (by rwa [horizontal_lift])

/-- The vectors tangent to the brane at the boundary of the disc. -/
theorem snd_braneDeriv (hU : IsTube U) {x : U} {p : Surface} (hx : brane U x = disc p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (braneDeriv x v).2.2 = conj (val p * (braneDeriv x v).2.1) := by
  obtain ⟨h1, h2, h3⟩ := (brane_eq_disc_iff hU).1 hx
  rw [braneDeriv_apply h1 (h2 ▸ h3), h2]

/-- All of them that are normal to the disc. -/
theorem exists_braneDeriv (hU : IsTube U) {p : Surface} (hp : ‖val p‖ = 1) (a : ℂ) :
    ∃ x : U, brane U x = disc p ∧ ∃ v, braneDeriv x v = (0, a, conj (val p * a)) := by
  set z := val p with hz
  have h2 := horizontal_lift z
  refine ⟨⟨lift z, lift_mem hU hp⟩, (brane_eq_disc_iff hU).2 ⟨rfl, h2, hp⟩,
    WithLp.toLp 2 ![a.im * z.re, a.im * z.im, a.re], ?_⟩
  have h3 : horizontal (WithLp.toLp 2 ![a.im * z.re, a.im * z.im, a.re]) = a.im * z := by
    rw [horizontal_apply]
    apply Complex.ext <;> simp
  have h4 : (conj z * (a.im * z)).re = a.im := by
    have h5 : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
      norm_num
    rw [mul_left_comm, h5, mul_one, Complex.ofReal_re]
  have h5 : (a.re : ℂ) + a.im * Complex.I = a := Complex.re_add_im a
  rw [braneDeriv_apply rfl (h2.symm ▸ hp), h2, h3, h4]
  exact Prod.ext (sub_self _) (Prod.ext h5 (congrArg (fun b => conj (z * b)) h5))

end SkeinCount.ToricDisc
