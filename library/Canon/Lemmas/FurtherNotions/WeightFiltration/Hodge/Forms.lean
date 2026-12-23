/-
The operators of Hodge theory on the complex forms of the levels of a semi-simplicial variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Rotation
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.TypeOperator

/-!
# The operators of Hodge theory on complex forms

On real forms with the second differential `c = d^c` the operator `∂` on complex forms is
`(d + i d^c) / 2`.  With `d` it satisfies the lemma of `d` and `∂` if `d` and `d^c` do so.  Together
with the rotation of the forms these are the operators of Hodge theory on the double complex of the
levels of a truncated semi-simplicial smooth projective variety.

## Main definitions

* `FurtherNotions.WeightFiltration.del d c`: the operator `∂`.
* `FurtherNotions.WeightFiltration.formOperators X`: the operators on the double complex of the complex
  forms of the levels of `X`.

## Main results

* `FurtherNotions.WeightFiltration.IsDdc.del`: the lemma of `d` and `∂`.
-/

open Polynomial
open FilteredCohomology (coboundaries)

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v

section

variable {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module ℝ (X q)]
  {d c : ∀ q, X q →ₗ[ℝ] X (q + 1)}

variable (d c) in
/-- The operator `∂ = (d + i c) / 2` on complex forms. -/
def del (q : ℕ) : Complexification (X q) →ₗ[ℂ] Complexification (X (q + 1)) where
  toFun x := ((2⁻¹ : ℝ) • (d q x.1 - c q x.2), (2⁻¹ : ℝ) • (d q x.2 + c q x.1))
  map_add' x y := Prod.ext
    (by
      change (2⁻¹ : ℝ) • (d q (x.1 + y.1) - c q (x.2 + y.2)) =
        (2⁻¹ : ℝ) • (d q x.1 - c q x.2) + (2⁻¹ : ℝ) • (d q y.1 - c q y.2)
      rw [map_add, map_add]
      module)
    (by
      change (2⁻¹ : ℝ) • (d q (x.2 + y.2) + c q (x.1 + y.1)) =
        (2⁻¹ : ℝ) • (d q x.2 + c q x.1) + (2⁻¹ : ℝ) • (d q y.2 + c q y.1)
      rw [map_add, map_add]
      module)
  map_smul' z x := Prod.ext
    (by
      change (2⁻¹ : ℝ) • (d q (z.re • x.1 - z.im • x.2) - c q (z.re • x.2 + z.im • x.1)) =
        z.re • (2⁻¹ : ℝ) • (d q x.1 - c q x.2) - z.im • (2⁻¹ : ℝ) • (d q x.2 + c q x.1)
      simp only [map_add, map_sub, map_smul]
      module)
    (by
      change (2⁻¹ : ℝ) • (d q (z.re • x.2 + z.im • x.1) + c q (z.re • x.1 - z.im • x.2)) =
        z.re • (2⁻¹ : ℝ) • (d q x.2 + c q x.1) + z.im • (2⁻¹ : ℝ) • (d q x.1 - c q x.2)
      simp only [map_add, map_sub, map_smul]
      module)

/-- The differential of a complex coboundary for `c` is that of a coboundary for `∂`. -/
theorem exists_mem_coboundaries_del (hd : ∀ q x, d (q + 1) (d q x) = 0) {q : ℕ} {u v : X q}
    (hu : u ∈ coboundaries c q) (hv : v ∈ coboundaries c q) :
    ∃ w ∈ coboundaries (del d c) q, Complexification.map (d q) w = (d q u, d q v) := by
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 hu, mem_coboundaries_zero.1 hv]
    exact ⟨0, zero_mem _, rfl⟩
  · obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    refine ⟨_, ⟨((2 : ℝ) • v, -(2 : ℝ) • u), rfl⟩, Prod.ext ?_ ?_⟩
    · change d (q + 1) ((2⁻¹ : ℝ) • (d q ((2 : ℝ) • v) - c q (-(2 : ℝ) • u))) = d (q + 1) (c q u)
      simp [hd]
    · change d (q + 1) ((2⁻¹ : ℝ) • (d q (-(2 : ℝ) • u) + c q ((2 : ℝ) • v))) = d (q + 1) (c q v)
      simp [hd]

/-- If `d (∂ x) = 0`, then `d (c u) = 0` for the real and for the imaginary part `u` of `x`. -/
theorem d_c_eq_zero (hd : ∀ q x, d (q + 1) (d q x) = 0) {q : ℕ} {x : Complexification (X q)}
    (hx : Complexification.map (d (q + 1)) (del d c q x) = 0) :
    d (q + 1) (c q x.1) = 0 ∧ d (q + 1) (c q x.2) = 0 := by
  have h1 : d (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2)) = 0 := congrArg Prod.fst hx
  have h2 : d (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1)) = 0 := congrArg Prod.snd hx
  simp only [map_smul, map_sub, map_add, hd, zero_sub, zero_add, smul_eq_zero, neg_eq_zero,
    show (2⁻¹ : ℝ) ≠ 0 by norm_num, false_or] at h1 h2
  exact ⟨h2, h1⟩

/-- **The lemma of `d` and `∂`** on complex forms. -/
theorem IsDdc.del (h : IsDdc d c) (hd : ∀ q x, d (q + 1) (d q x) = 0) :
    IsDdc (fun q => Complexification.map (d q)) (del d c) where
  c_c q x := Prod.ext
    (by
      change (2⁻¹ : ℝ) • (d (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2)) -
        c (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1))) = 0
      simp [hd, h.d_c, h.c_c])
    (by
      change (2⁻¹ : ℝ) • (d (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1)) +
        c (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2))) = 0
      simp [hd, h.d_c, h.c_c])
  d_c q x := Prod.ext
    (by
      change d (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2)) =
        -((2⁻¹ : ℝ) • (d (q + 1) (d q x.1) - c (q + 1) (d q x.2)))
      simp [hd, h.d_c])
    (by
      change d (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1)) =
        -((2⁻¹ : ℝ) • (d (q + 1) (d q x.2) + c (q + 1) (d q x.1)))
      simp [hd, h.d_c])
  exists_eq_c q x hx := by
    obtain ⟨h1, h2⟩ := d_c_eq_zero hd hx
    obtain ⟨u, hu, hu'⟩ := h.exists_eq_d q x.1 h1
    obtain ⟨v, hv, hv'⟩ := h.exists_eq_c q x.2 h2
    obtain ⟨u₁, hu₁, hu₁'⟩ := h.exists_eq_d q x.2 h2
    obtain ⟨v₁, hv₁, hv₁'⟩ := h.exists_eq_c q x.1 h1
    obtain ⟨w, hw, hw'⟩ := exists_mem_coboundaries_del hd (Submodule.smul_mem _ (2⁻¹ : ℝ)
      (sub_mem hu hv)) (Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem hu₁ hv₁))
    refine ⟨w, hw, hw'.trans ?_⟩
    rw [map_smul, map_smul, map_sub, map_add, hu', hv', hu₁', hv₁']
    rfl
  exists_eq_d q x hx := by
    obtain ⟨h1, h2⟩ := d_c_eq_zero hd hx
    obtain ⟨u, hu, hu'⟩ := h.exists_eq_d q x.1 h1
    obtain ⟨v, hv, hv'⟩ := h.exists_eq_d q x.2 h2
    obtain ⟨w, hw, hw'⟩ := exists_mem_coboundaries_del hd hu hv
    exact ⟨w, hw, hw'.trans (by rw [hu', hv']; rfl)⟩

/-- The operator `∂` is natural. -/
theorem del_map {Y : ℕ → Type v} [∀ q, AddCommGroup (Y q)] [∀ q, Module ℝ (Y q)]
    {d' c' : ∀ q, Y q →ₗ[ℝ] Y (q + 1)} {f : ∀ q, X q →ₗ[ℝ] Y q}
    (hd : ∀ q x, d' q (f q x) = f (q + 1) (d q x)) (hc : ∀ q x, c' q (f q x) = f (q + 1) (c q x))
    {q : ℕ} (x : Complexification (X q)) : del d' c' q (Complexification.map (f q) x) =
      Complexification.map (f (q + 1)) (del d c q x) := Prod.ext
  (by
    change (2⁻¹ : ℝ) • (d' q (f q x.1) - c' q (f q x.2)) =
      f (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2))
    rw [hd, hc, ← map_sub, map_smul])
  (by
    change (2⁻¹ : ℝ) • (d' q (f q x.2) + c' q (f q x.1)) =
      f (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1))
    rw [hd, hc, ← map_add, map_smul])

/-- The conjugate of `∂` is `d - ∂`. -/
theorem conj_del {q : ℕ} (x : Complexification (X q)) : Complexification.conj _ (del d c q x) =
    Complexification.map (d q) (Complexification.conj _ x) -
      del d c q (Complexification.conj _ x) := Prod.ext
  (by
    change (2⁻¹ : ℝ) • (d q x.1 - c q x.2) = d q x.1 - (2⁻¹ : ℝ) • (d q x.1 - c q (-x.2))
    rw [map_neg]
    module)
  (by
    change -((2⁻¹ : ℝ) • (d q x.2 + c q x.1)) = d q (-x.2) - (2⁻¹ : ℝ) • (d q (-x.2) + c q x.1)
    rw [map_neg]
    module)

/-- A rotation of the real forms by the angle `1` changes the operator `∂` by the number `e^i`. -/
theorem rotate_del {R : ∀ q, X q →ₗ[ℝ] X q}
    (hd : ∀ q x, d q (R q x) = R (q + 1) (Real.cos 1 • d q x + Real.sin 1 • c q x))
    (hc : ∀ q x, c q (R q x) = R (q + 1) (Real.cos 1 • c q x - Real.sin 1 • d q x))
    {q : ℕ} (x : Complexification (X q)) : Complexification.map (R (q + 1)) (del d c q x) =
      rotationNumber • del d c q (Complexification.map (R q) x) := by
  have h1 : rotationNumber.re = Real.cos 1 := by simp [rotationNumber, Complex.exp_re]
  have h2 : rotationNumber.im = Real.sin 1 := by simp [rotationNumber, Complex.exp_im]
  have h3 {M : Type v} [AddCommGroup M] [Module ℝ M] (y : M) :
      y = (Real.sin 1 ^ 2 + Real.cos 1 ^ 2) • y := by
    rw [Real.sin_sq_add_cos_sq, one_smul]
  refine Prod.ext ?_ ?_
  · change R (q + 1) ((2⁻¹ : ℝ) • (d q x.1 - c q x.2)) =
      rotationNumber.re • (2⁻¹ : ℝ) • (d q (R q x.1) - c q (R q x.2)) -
        rotationNumber.im • (2⁻¹ : ℝ) • (d q (R q x.2) + c q (R q x.1))
    rw [h1, h2, hd, hc, hd, hc, h3 (_ • (d q x.1 - c q x.2))]
    simp only [map_add, map_sub, map_smul]
    module
  · change R (q + 1) ((2⁻¹ : ℝ) • (d q x.2 + c q x.1)) =
      rotationNumber.re • (2⁻¹ : ℝ) • (d q (R q x.2) + c q (R q x.1)) +
        rotationNumber.im • (2⁻¹ : ℝ) • (d q (R q x.1) - c q (R q x.2))
    rw [h1, h2, hd, hc, hd, hc, h3 (_ • (d q x.2 + c q x.1))]
    simp only [map_add, map_sub, map_smul]
    module

end

open Module Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ}

/-- The double complex of the complex forms of the levels of a truncated semi-simplicial variety. -/
abbrev complexForms (X : SmoothTruncation Z m) : DoubleComplex ℂ :=
  (componentForms.product.complexify.levels X).doubleComplex

/-- **The operators of Hodge theory** on the complex forms of the levels of a truncated
semi-simplicial variety. -/
def formOperators (X : SmoothTruncation Z m) : HodgeOperators (complexForms X) where
  del := (componentForms.product.complexify.levels X).ddc
    (fun p => del (componentForms.product.d (X.obj p)) (varietyConjDeriv (X.obj p)))
    (fun p => (isDdc_varietyConjDeriv (X.obj p)).del (componentForms.product.d_d (X.obj p)))
    fun p hp i _ x => del_map
      (fun q x => (componentForms.product.map_d (X.isRegular_face p hp i) q x).symm)
      (varietyConjDeriv_map (X.isRegular_face p hp i)) x
  conj p q :=
    { toFun x h := Complexification.conj _ (x h)
      map_add' x y := funext fun h => map_add _ _ _
      map_smul' z x := funext fun h => (Complexification.conj _).map_smulₛₗ z (x h) }
  rot p q := LinearMap.piMap fun h => Complexification.map (varietyRotation (X.obj ⟨p, h.down⟩) q)
  conj_conj p q x := funext fun h => Complexification.conj_conj (x h)
  conj_d p q x := funext fun h => Complexification.conj_map _ (x h)
  conj_δ p q x := funext fun h => by
    change Complexification.conj _ ((componentForms.product.complexify.levels X).faceSum p h.down q
      _) = (componentForms.product.complexify.levels X).faceSum p h.down q _
    rw [CochainLevels.faceSum_apply, CochainLevels.faceSum_apply]
    refine (map_sum (Complexification.conj (componentForms.product.X (X.obj ⟨p + 1, h.down⟩) q))
      _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (DoubleComplex.map_neg_one_pow_smul (k' := ℂ) (Complexification.conj
      (componentForms.product.X (X.obj ⟨p + 1, h.down⟩) q)).toAddMonoidHom _ _).trans ?_
    exact congrArg _ (Complexification.conj_map _ _)
  conj_del p q x := funext fun h => conj_del (x h)
  rot_conj p q x := funext fun h => (Complexification.conj_map _ (x h)).symm
  rot_δ p q x := funext fun h => by
    change Complexification.map (varietyRotation (X.obj ⟨p + 1, h.down⟩) q)
      ((componentForms.product.complexify.levels X).faceSum p h.down q _) =
        (componentForms.product.complexify.levels X).faceSum p h.down q _
    rw [CochainLevels.faceSum_apply, CochainLevels.faceSum_apply]
    refine (map_sum (Complexification.map (varietyRotation (X.obj ⟨p + 1, h.down⟩) q)) _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (Prod.ext ?_ ?_)))
    · exact varietyRotation_map (X.isRegular_face p h.down i) _
    · exact varietyRotation_map (X.isRegular_face p h.down i) _
  rot_del p q x := funext fun h => rotate_del (R := varietyRotation (X.obj ⟨p, h.down⟩))
    (fun _ => d_varietyRotation) (fun _ => varietyConjDeriv_varietyRotation) (x h)
  aeval_rot p q := LinearMap.ext fun x => funext fun h =>
    (map_aeval_apply (f := LinearMap.proj h)
      (h := Complexification.map (varietyRotation (X.obj ⟨p, h.down⟩) q)) (fun _ => rfl) _ x).trans
        (LinearMap.congr_fun aeval_varietyRotation (x h))

end FurtherNotions.WeightFiltration
