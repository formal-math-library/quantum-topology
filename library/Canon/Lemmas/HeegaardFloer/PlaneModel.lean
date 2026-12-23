/-
The complex plane as its own first symmetric product: angles between lines, tangent vectors of
lines and of the unit circle, and the Maslov index and the multiplicities of disks in the plane.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.DiskWinding
import Canon.Lemmas.HeegaardFloer.PlaneCurves
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Disks in the plane, as disks in its first symmetric product

The first symmetric product of the complex plane is the plane itself; here it is the space `ℂ^1`
of functions on a set with one element, and the quotient map is the identity.  In this model the
invariants of a disk that enter the Heegaard Floer complex are computed:

* `HeegaardFloer.PlaneModel.isCornerAngle_iff`, `isTrivialization_iff`, `isTransverseCrossing_iff`,
  `hasMultiplicity_iff`: what the definitions say in the model.
* `HeegaardFloer.PlaneModel.two_pi_mul_eq_of_hasMaslovIndex`, `hasMaslovIndex_of`: the Maslov
  index of a disk is read off from the turning of the tangent lines of the two curves along the
  two boundary arcs and from the corner angles; it does not depend on the trivialisation,
  because a function without zeros on the disc has no winding along the unit circle.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_axes_iff`: every disk between the real and the
  imaginary axis has Maslov index `0`.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_rightBigon_iff`, `hasMaslovIndex_leftBigon_iff`: the
  two bigons between the unit circle and the imaginary axis have Maslov index `1` and `-1`.
* `HeegaardFloer.PlaneModel.hasMultiplicity_rightBigon_iff` and its companions: the
  multiplicities of the two bigons are `1`, resp. `-1`, at the points that they cover and `0`
  at the other points off the two curves.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_circle_imag_iff`: for a disk between the unit circle
  and the imaginary axis, `π` times the Maslov index is the increase of the argument along the
  boundary arc on the circle.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_iff_of_isWhitneyDisk_circle_imag`,
  `HeegaardFloer.PlaneModel.hasMaslovIndex_iff_of_isWhitneyDisk_real_circle`: every Whitney disk
  whose arc on the circle stays on one side, as for a bigon, has Maslov index `1`.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_iff_one_of_isWhitneyDisk`,
  `HeegaardFloer.PlaneModel.hasMaslovIndex_iff_neg_one_of_isWhitneyDisk`: between the real axis
  and the unit circle without the point `-i`, every Whitney disk from `-1` to `1` has Maslov
  index `1` and every Whitney disk from `1` to `-1` has Maslov index `-1`.
* `HeegaardFloer.PlaneModel.isHolomorphicDisk_planeDisk_iff`: for multiplication by `i`, a disk
  in the model is holomorphic when the disk of the plane is complex differentiable inside.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_congr_of_homotopicWith`,
  `HeegaardFloer.PlaneModel.hasMaslovIndex_unique`: there the Maslov index is unchanged by
  homotopies through Whitney disks, and a Whitney disk has at most one Maslov index.
-/

namespace HeegaardFloer

namespace PlaneModel

open scoped Manifold ContDiff Real Topology

open Complex Metric ModelDisk

/-! ### Angles between lines -/

/-- From the real axis to the imaginary axis the angle is a right angle. -/
theorem lineAngle_one_I : lineAngle 1 I = π / 2 := by
  simp [lineAngle]

/-- From the imaginary axis to the real axis the angle is a right angle as well. -/
theorem lineAngle_I_one : lineAngle I 1 = π / 2 := by
  simp [lineAngle]

/-- The line spanned by `exp (i θ) a` is reached from the line spanned by `a` by the
angle `θ`, for `0 < θ < π`. -/
theorem lineAngle_exp_mul {a : ℂ} (ha : a ≠ 0) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    lineAngle a (Complex.exp (θ * I) * a) = θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [lineAngle, mul_div_assoc, div_self ha, mul_one, Complex.exp_ofReal_mul_I_im, if_pos hsin,
    Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith, hπ.le⟩]

/-- For two complex numbers that are linearly independent over the reals the angle
lies strictly between `0` and `π`. -/
theorem lineAngle_mem_Ioo {a b : ℂ} (h : (b / a).im ≠ 0) : lineAngle a b ∈ Set.Ioo 0 π := by
  rw [lineAngle]
  split_ifs with hpos
  · refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hpos.le) fun h0 => ?_,
      lt_of_le_of_ne (arg_le_pi _) fun hpi => ?_⟩
    · exact h (arg_eq_zero_iff.1 h0.symm).2
    · exact h (arg_eq_pi_iff.1 hpi).2
  · have hneg : 0 < (-(b / a)).im := by
      rw [neg_im]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) h)
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hneg.le) fun h0 => ?_,
      lt_of_le_of_ne (arg_le_pi _) fun hpi => ?_⟩
    · exact hneg.ne' (arg_eq_zero_iff.1 h0.symm).2
    · exact hneg.ne' (arg_eq_pi_iff.1 hpi).2

/-- The angle depends on the two lines only: it is unchanged when the two complex
numbers are multiplied by real numbers other than zero. -/
theorem lineAngle_real_mul {a b : ℂ} (h : (b / a).im ≠ 0) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    lineAngle (r * a) (s * b) = lineAngle a b := by
  have hdiv : (s : ℂ) * b / (r * a) = ((s / r : ℝ) : ℂ) * (b / a) := by
    push_cast
    field_simp
  have hsr : s / r ≠ 0 := div_ne_zero hs hr
  rw [lineAngle, lineAngle, hdiv, im_ofReal_mul]
  rcases lt_or_gt_of_ne hsr with hneg | hpos
  · have e : ((s / r : ℝ) : ℂ) * (b / a) = ((-(s / r) : ℝ) : ℂ) * (-(b / a)) := by
      push_cast
      ring
    have e' : -(((s / r : ℝ) : ℂ) * (b / a)) = ((-(s / r) : ℝ) : ℂ) * (b / a) := by
      push_cast
      ring
    rcases lt_or_gt_of_ne h with him | him
    · rw [if_pos (mul_pos_of_neg_of_neg hneg him), if_neg (not_lt.2 him.le), e,
        arg_real_mul _ (neg_pos.2 hneg)]
    · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hneg him).le), if_pos him, e',
        arg_real_mul _ (neg_pos.2 hneg)]
  · have e' : -(((s / r : ℝ) : ℂ) * (b / a)) = ((s / r : ℝ) : ℂ) * (-(b / a)) := by ring
    rcases lt_or_gt_of_ne h with him | him
    · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg hpos him).le), if_neg (not_lt.2 him.le), e',
        arg_real_mul _ hpos]
    · rw [if_pos (mul_pos hpos him), if_pos him, arg_real_mul _ hpos]

/-- The angle from the first line to the second and the angle from the second to the
first add up to `π`. -/
theorem lineAngle_add_lineAngle {a b : ℂ} (h : (b / a).im ≠ 0) :
    lineAngle a b + lineAngle b a = π := by
  have hz : b / a ≠ 0 := fun h0 => h (by rw [h0, zero_im])
  have hinv : a / b = (b / a)⁻¹ := (inv_div b a).symm
  have him : (a / b).im = -(b / a).im / normSq (b / a) := by
    rw [hinv, inv_im]
  have hpos : 0 < normSq (b / a) := normSq_pos.2 hz
  rw [lineAngle, lineAngle]
  rcases lt_or_gt_of_ne h with hneg | hp
  · have h1 : 0 < (a / b).im := by
      rw [him]
      exact div_pos (neg_pos.2 hneg) hpos
    rw [if_neg (not_lt.2 hneg.le), if_pos h1, arg_neg_eq_arg_add_pi_of_im_neg hneg, hinv, arg_inv,
      if_neg fun hpi => hneg.ne (arg_eq_pi_iff.1 hpi).2]
    ring
  · have h1 : (a / b).im < 0 := by
      rw [him]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) hpos
    rw [if_pos hp, if_neg (not_lt.2 h1.le), arg_neg_eq_arg_add_pi_of_im_neg h1, hinv, arg_inv,
      if_neg fun hpi => hp.ne' (arg_eq_pi_iff.1 hpi).2]
    ring

/-! ### Tangent vectors -/

/-- In the complex plane the chart at a point is the identity, so a tangent vector of a subset
is the velocity of a path in the subset. -/
theorem isTangentVector_plane_iff {A : Set ℂ} {p τ : ℂ} :
    IsTangentVector A p τ ↔
      ∃ γ : ℝ → ℂ, γ 0 = p ∧ (∀ t, γ t ∈ A) ∧ ContinuousAt γ 0 ∧ HasDerivAt γ τ 0 :=
  Iff.rfl

/-- The tangent vectors of the real axis at one of its points are the real
numbers. -/
theorem isTangentVector_real_iff {p τ : ℂ} (hp : p.im = 0) :
    IsTangentVector {w : ℂ | w.im = 0} p τ ↔ τ.im = 0 := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    exact im_eq_zero_of_hasDerivAt hd hγ
  · intro hτ
    refine ⟨fun t => p + t * τ, by simp, fun t => ?_, by fun_prop, ?_⟩
    · simp [hp, hτ]
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const τ).const_add p

/-- The tangent vectors of the imaginary axis at one of its points are the
imaginary numbers. -/
theorem isTangentVector_imag_iff {p τ : ℂ} (hp : p.re = 0) :
    IsTangentVector {w : ℂ | w.re = 0} p τ ↔ τ.re = 0 := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    exact re_eq_zero_of_hasDerivAt hd hγ
  · intro hτ
    refine ⟨fun t => p + t * τ, by simp, fun t => ?_, by fun_prop, ?_⟩
    · simp [hp, hτ]
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const τ).const_add p

/-- The tangent vectors of the unit circle at a point `p` are the real
multiples of `i p`. -/
theorem isTangentVector_sphere_iff {p τ : ℂ} (hp : ‖p‖ = 1) :
    IsTangentVector (sphere (0 : ℂ) 1) p τ ↔ ∃ r : ℝ, τ = r * (I * p) := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, h0, hγ, -, hd⟩
    have := exists_eq_mul_of_hasDerivAt_of_norm_eq_one hd fun t => mem_sphere_zero_iff_norm.1 (hγ t)
    rwa [h0] at this
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p * Complex.exp (r * t * I), by simp, fun t => ?_, by fun_prop, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, hp, one_mul, ← ofReal_mul,
        Complex.norm_exp_ofReal_mul_I]
    · have h1 : HasDerivAt (fun t : ℝ => (r : ℂ) * t * I) (r * I) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (r : ℂ)).mul_const I)
      have h2 := (h1.cexp.const_mul p)
      simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h2
      rw [show p * ((r : ℂ) * I) = r * (I * p) by ring] at h2
      exact h2

/-- The only tangent vector of a point, as a subset of the plane, is zero. -/
theorem isTangentVector_singleton_iff {p τ : ℂ} : IsTangentVector {p} p τ ↔ τ = 0 := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    have : γ = fun _ => p := funext fun t => hγ t
    rw [this] at hd
    exact hd.unique (hasDerivAt_const 0 p)
  · rintro rfl
    exact ⟨fun _ => p, rfl, fun _ => rfl, continuousAt_const, hasDerivAt_const 0 p⟩

/-! ### The model -/

/-- A disk of the complex plane, as a disk in the model `ℂ^1` of the first symmetric product
of the plane. -/
noncomputable def planeDisk (u : C(closedBall (0 : ℂ) 1, ℂ)) : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ) :=
  ⟨fun z _ => u z, by fun_prop⟩

theorem planeDisk_apply (u : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1) (k : Fin 1) :
    planeDisk u z k = u z :=
  rfl

/-- The extension of a disk in the model is the extension of the disk of the plane. -/
theorem diskExtension_planeDisk (u : C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) :
    diskExtension (planeDisk u) z = fun _ => diskExtension u z := by
  unfold diskExtension
  split_ifs <;> rfl

/-- On the unit circle the extension of a disk is the disk. -/
theorem diskExtension_exp (u : C(closedBall (0 : ℂ) 1, ℂ)) (t : ℝ) :
    diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
  have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
  unfold diskExtension
  rw [dif_pos h]
  rfl

/-- In the model the corner angle is the angle between the tangent lines of the two curves. -/
theorem isCornerAngle_iff {A B : Set ℂ} {x : Fin 1 → ℂ} {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x Θ ↔
      x 0 ∈ A ∧ ∃ ta tb : ℂ, IsTangentVector A (x 0) ta ∧ ta ≠ 0 ∧ IsTangentVector B (x 0) tb ∧
        tb ≠ 0 ∧ Θ = lineAngle ta tb := by
  unfold IsCornerAngle
  simp only [Set.iUnion_const, Fin.forall_fin_one, Fin.sum_univ_one]
  constructor
  · rintro ⟨p, ta, tb, rfl, ⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨h1, ta 0, tb 0, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, ta, tb, h2, h3, h4, h5, h6⟩
    exact ⟨x, fun _ => ta, fun _ => tb, rfl, ⟨h1, h2, h3, h4, h5⟩, h6⟩

/-- In the model a trivialisation along a disk is a continuous family of invertible linear
maps. -/
theorem isTrivialization_iff {d : ℕ} (u : C(closedBall (0 : ℂ) 1, Fin d → ℂ))
    (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    IsTrivialization u Ψ ↔ ∀ z₀ ∈ closedBall (0 : ℂ) 1,
      (∃ Φ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), Φ.comp (Ψ z₀) = ContinuousLinearMap.id ℂ _) ∧
        ContinuousWithinAt Ψ (closedBall 0 1) z₀ := by
  unfold IsTrivialization
  have h : ∀ y z : Fin d → ℂ, mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (chartAt (Fin d → ℂ) y).symm z = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    intro y z
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
    exact mfderiv_id
  simp only [h, ContinuousLinearMap.comp_id]

/-- The complex number by which a linear map of `ℂ^1` multiplies. -/
noncomputable def scalar (Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) (z : ℂ) : ℂ :=
  Ψ z (fun _ => 1) 0

theorem apply_single (L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) (c : ℂ) :
    L (Pi.single 0 c) 0 = c * L (fun _ => 1) 0 := by
  have : (Pi.single 0 c : Fin 1 → ℂ) = c • fun _ => (1 : ℂ) := by
    ext k
    rw [Subsingleton.elim k 0]
    simp
  rw [this, map_smul]
  rfl

/-- Along a disk in the model, the complex number by which a trivialisation multiplies is
continuous and has no zero. -/
theorem continuousOn_scalar {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} (h : IsTrivialization u Ψ) :
    ContinuousOn (scalar Ψ) (closedBall 0 1) := by
  intro z hz
  have hc := ((isTrivialization_iff u Ψ).1 h z hz).2
  have h1 : ContinuousWithinAt (fun z => Ψ z (fun _ => 1)) (closedBall 0 1) z :=
    hc.clm_apply continuousWithinAt_const
  exact (continuous_apply 0).continuousAt.comp_continuousWithinAt h1

theorem scalar_ne_zero {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} (h : IsTrivialization u Ψ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : scalar Ψ z ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := ((isTrivialization_iff u Ψ).1 h z hz).1
  intro h0
  have h1 : Ψ z (fun _ => 1) = 0 := by
    ext k
    rw [Subsingleton.elim k 0]
    exact h0
  have h2 := congrArg (fun L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) => L (fun _ => 1) 0) hΦ
  simp only [ContinuousLinearMap.comp_apply, h1, map_zero, Pi.zero_apply,
    ContinuousLinearMap.id_apply] at h2
  exact zero_ne_one h2

/-- The determinant in the definition of the boundary angle, in the model of dimension one. -/
theorem det_eq (Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) (z : ℂ) (P τ : Fin 1 → ℂ) :
    (Matrix.of fun i k : Fin 1 => Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
        (fun p : Fin 1 → ℂ => p) P (Pi.single k (τ k))) i).det = τ 0 * scalar Ψ z := by
  rw [Matrix.det_fin_one, Matrix.of_apply, mfderiv_pi_id]
  exact apply_single (Ψ z) (τ 0)

/-- Along an arc of the boundary of a disk in the model on which the tangent lines of the
curve are spanned by unit vectors `v t` with `v t ^ 2 = exp (i g t)`, the boundary angle minus
`g` is twice an argument of the number by which the trivialisation multiplies. -/
theorem exp_eq_of_isBoundaryAngle {A : Set ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (planeDisk u) Ψ t₀ t₁ ϑ)
    {v : ℝ → ℂ} {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁)
    (hv : ∀ τ, IsTangentVector A (u (circlePt t)) τ → ∃ r : ℝ, τ = r * v t)
    (hg : v t ^ 2 = Complex.exp (g t * I)) :
    Complex.exp ((ϑ t - g t : ℝ) * I) =
      (scalar Ψ (Complex.exp (t * I)) / ‖scalar Ψ (Complex.exp (t * I))‖) ^ 2 := by
  obtain ⟨-, P, τ, D, hD⟩ := h
  obtain ⟨hP, hτ, hdet, hD0, hsq⟩ := hD t ht
  have hP' : P t = fun _ => u (circlePt t) :=
    hP.trans (by rw [diskExtension_planeDisk, diskExtension_exp])
  obtain ⟨r, hr⟩ := hv (τ t 0) (by simpa [hP'] using (hτ 0).2)
  rw [det_eq, hr] at hdet
  set ψ := scalar Ψ (Complex.exp (t * I)) with hψ
  have hv1 : ‖v t‖ = 1 := by
    have : ‖v t‖ ^ 2 = 1 := by
      rw [← norm_pow, hg, Complex.norm_exp_ofReal_mul_I]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hr0 : (r : ℂ) ≠ 0 := by
    rintro h0
    apply hD0
    rw [hdet, h0]
    simp
  have hψ0 : ψ ≠ 0 := by
    rintro h0
    apply hD0
    rw [hdet, h0]
    simp
  have hnψ : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hψ0
  have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 * (‖ψ‖ : ℂ) ^ 2 := by
    rw [hdet, norm_mul, norm_mul, hv1, mul_one, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [hnorm, hdet] at hsq
  have hkey : v t ^ 2 * ψ ^ 2 = (‖ψ‖ : ℂ) ^ 2 * Complex.exp (ϑ t * I) := by
    have h1 : (r : ℂ) ^ 2 * (v t ^ 2 * ψ ^ 2) =
        (r : ℂ) ^ 2 * ((‖ψ‖ : ℂ) ^ 2 * Complex.exp (ϑ t * I)) := by
      linear_combination hsq
    exact mul_left_cancel₀ (pow_ne_zero 2 hr0) h1
  rw [hg] at hkey
  have hexp : Complex.exp ((ϑ t - g t : ℝ) * I) =
      Complex.exp (ϑ t * I) / Complex.exp (g t * I) := by
    rw [← Complex.exp_sub]
    push_cast
    ring_nf
  rw [hexp, div_pow, div_eq_div_iff (Complex.exp_ne_zero _) (pow_ne_zero 2 hnψ)]
  linear_combination (-1 : ℂ) * hkey

/-- Along an arc of the boundary of a disk in the model that lies on a curve, a continuous
function `g` with `v t ^ 2 = exp (i g t)` for tangent vectors `v t` of the curve is a boundary
angle for the identity trivialisation. -/
theorem isBoundaryAngle_of {A : Set ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {t₀ t₁ : ℝ}
    {v : ℝ → ℂ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ t₁))
    (hv : ∀ t ∈ Set.Icc t₀ t₁, u (circlePt t) ∈ A ∧ IsTangentVector A (u (circlePt t)) (v t) ∧
      v t ^ 2 = Complex.exp (g t * I)) :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (planeDisk u)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ g := by
  refine ⟨hg, fun t _ => u (circlePt t), fun t _ => v t, v, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hv t ht
  have hv1 : ‖v t‖ = 1 := by
    have : ‖v t‖ ^ 2 = 1 := by
      rw [← norm_pow, h3, Complex.norm_exp_ofReal_mul_I]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨?_, fun _ => ⟨h1, h2⟩, ?_, ?_, ?_⟩
  · rw [diskExtension_planeDisk, diskExtension_exp]
  · exact ((det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (Complex.exp (t * I))
      (fun _ => u (circlePt t)) (fun _ => v t)).trans (by simp [scalar])).symm
  · intro h0
    rw [h0, norm_zero] at hv1
    exact zero_ne_one hv1
  · rw [hv1, h3]
    simp

/-- The Maslov index of a disk in the model: if along the two boundary arcs the tangent lines
of the curves are spanned by unit vectors `v t` with `v t ^ 2 = exp (i g t)`, for continuous
functions `g`, and the corner angles can only be `Θx` and `Θy`, then `2π` times the Maslov index
is the sum of the increases of the two functions `g` plus `2 (Θy - Θx)`, whatever the
trivialisation. -/
theorem two_pi_mul_eq_of_hasMaslovIndex {A B : Set ℂ} {x y : Fin 1 → ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ}
    (h : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x y (planeDisk u) μ)
    {vα vβ : ℝ → ℂ} {gα gβ : ℝ → ℝ} {Θx Θy : ℝ}
    (hgα : ContinuousOn gα (Set.Icc (-(π / 2)) (π / 2)))
    (hgβ : ContinuousOn gβ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2),
      (∀ τ, IsTangentVector A (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vα t) ∧
        vα t ^ 2 = Complex.exp (gα t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      (∀ τ, IsTangentVector B (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vβ t) ∧
        vβ t ^ 2 = Complex.exp (gβ t * I))
    (hx : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x Θ → Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) y Θ → Θ = Θy) :
    2 * π * μ = (gα (π / 2) - gα (-(π / 2))) + (gβ (3 * π / 2) - gβ (π / 2)) + 2 * (Θy - Θx) := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx', Θy', hΨ, hϑα, hϑβ, hcx, hcy, hμ⟩ := h
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq (continuousOn_scalar hΨ)
    (fun z hz => scalar_ne_zero hΨ hz) 2 (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ϑ₁ := fun t => ϑα t - gα t) (ϑ₂ := fun t => ϑβ t - gβ t) (hϑα.1.sub hgα)
    (by rw [e]; exact hϑβ.1.sub hgβ)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑα ht (hα t ht).1 (hα t ht).2)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑβ (by rwa [e] at ht) (hβ t (by rwa [e] at ht)).1
      (hβ t (by rwa [e] at ht)).2)
  rw [e] at key
  rw [hx _ hcx, hy _ hcy] at hμ
  linarith

/-- A disk in the model has Maslov index `μ` when along its two boundary arcs it lies on the
curves, with tangent vectors `v t` such that `v t ^ 2 = exp (i g t)` for continuous functions
`g`, when `Θx` and `Θy` are corner angles at its ends, and `2π μ` is the sum of the increases of
the two functions `g` plus `2 (Θy - Θx)`. -/
theorem hasMaslovIndex_of {A B : Set ℂ} {x y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    {μ : ℤ} {vα vβ : ℝ → ℂ} {gα gβ : ℝ → ℝ} {Θx Θy : ℝ}
    (hgα : ContinuousOn gα (Set.Icc (-(π / 2)) (π / 2)))
    (hgβ : ContinuousOn gβ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), u (circlePt t) ∈ A ∧
      IsTangentVector A (u (circlePt t)) (vα t) ∧ vα t ^ 2 = Complex.exp (gα t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), u (circlePt t) ∈ B ∧
      IsTangentVector B (u (circlePt t)) (vβ t) ∧ vβ t ^ 2 = Complex.exp (gβ t * I))
    (hx : IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x Θx)
    (hy : IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) y Θy)
    (hμ : 2 * π * μ =
      (gα (π / 2) - gα (-(π / 2))) + (gβ (3 * π / 2) - gβ (π / 2)) + 2 * (Θy - Θx)) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x y (planeDisk u) μ :=
  ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), gα, gβ, Θx, Θy,
    (isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    isBoundaryAngle_of hgα hα, isBoundaryAngle_of hgβ hβ, hx, hy, hμ⟩

/-! ### Corner angles -/

/-- The tangent vectors of the real axis are the real multiples of `1`. -/
theorem isTangentVector_real_iff_exists {p τ : ℂ} (hp : p.im = 0) :
    IsTangentVector {w : ℂ | w.im = 0} p τ ↔ ∃ r : ℝ, τ = r * 1 := by
  rw [isTangentVector_real_iff hp]
  constructor
  · intro h
    exact ⟨τ.re, by simp [Complex.ext_iff, h]⟩
  · rintro ⟨r, rfl⟩
    simp

/-- The tangent vectors of the imaginary axis are the real multiples of `i`. -/
theorem isTangentVector_imag_iff_exists {p τ : ℂ} (hp : p.re = 0) :
    IsTangentVector {w : ℂ | w.re = 0} p τ ↔ ∃ r : ℝ, τ = r * I := by
  rw [isTangentVector_imag_iff hp]
  constructor
  · intro h
    exact ⟨τ.im, by simp [Complex.ext_iff, h]⟩
  · rintro ⟨r, rfl⟩
    simp

/-- In the model, when the tangent lines of the two curves at a common point are spanned by
`va` and `vb`, the only corner angle there is the angle from the line of `va` to the line of
`vb`. -/
theorem isCornerAngle_iff_of {A B : Set ℂ} {x : Fin 1 → ℂ} {va vb : ℂ} (hx : x 0 ∈ A)
    (hA : ∀ τ, IsTangentVector A (x 0) τ ↔ ∃ r : ℝ, τ = r * va)
    (hB : ∀ τ, IsTangentVector B (x 0) τ ↔ ∃ r : ℝ, τ = r * vb) (h : (vb / va).im ≠ 0) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x Θ ↔
      Θ = lineAngle va vb := by
  have hva : va ≠ 0 := by
    rintro rfl
    simp at h
  have hvb : vb ≠ 0 := by
    rintro rfl
    simp at h
  rw [isCornerAngle_iff]
  constructor
  · rintro ⟨-, ta, tb, h1, h2, h3, h4, rfl⟩
    obtain ⟨r, rfl⟩ := (hA ta).1 h1
    obtain ⟨s, rfl⟩ := (hB tb).1 h3
    have hr : r ≠ 0 := by
      rintro rfl
      simp at h2
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h4
    exact lineAngle_real_mul h hr hs
  · rintro rfl
    exact ⟨hx, va, vb, (hA va).2 ⟨1, by simp⟩, hva, (hB vb).2 ⟨1, by simp⟩, hvb, rfl⟩

/-- At the origin the corner angle of the real and the imaginary axis is a right angle. -/
theorem isCornerAngle_axes_iff {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | w.re = 0}) 0 Θ ↔ Θ = π / 2 := by
  rw [isCornerAngle_iff_of (va := 1) (vb := I) (by simp)
    (fun τ => isTangentVector_real_iff_exists (by simp))
    (fun τ => isTangentVector_imag_iff_exists (by simp)) (by simp), lineAngle_one_I]

/-- At the points `i` and `-i` the corner angle of the unit circle and the imaginary axis is a
right angle. -/
theorem isCornerAngle_sphere_imag_iff {x : Fin 1 → ℂ} (hx : x 0 = I ∨ x 0 = -I) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x Θ ↔ Θ = π / 2 := by
  have hn : ‖x 0‖ = 1 := by
    rcases hx with h | h <;> simp [h]
  have hre : (x 0).re = 0 := by
    rcases hx with h | h <;> simp [h]
  have him : (x 0).im ≠ 0 := by
    rcases hx with h | h <;> simp [h]
  have hx0 : x 0 ≠ 0 := fun h0 => him (by rw [h0, zero_im])
  rw [isCornerAngle_iff_of (va := I * x 0) (vb := I) (mem_sphere_zero_iff_norm.2 hn)
    (fun τ => isTangentVector_sphere_iff hn) (fun τ => isTangentVector_imag_iff_exists hre)]
  · have e1 : I * x 0 = ((-(x 0).im : ℝ) : ℂ) * 1 := by
      apply Complex.ext <;> simp [hre]
    have e2 := lineAngle_real_mul (a := 1) (b := I) (by simp) (neg_ne_zero.2 him) one_ne_zero
    rw [ofReal_one, one_mul] at e2
    rw [e1, e2, lineAngle_one_I]
  · have e : I / (I * x 0) = (x 0)⁻¹ := by
      field_simp
    rw [e, inv_im]
    exact div_ne_zero (neg_ne_zero.2 him) (normSq_pos.2 hx0).ne'


/-! ### The Maslov index of disks between the two axes, and of the two bigons -/

/-- Every disk whose boundary arcs lie in the real axis and in the imaginary axis has Maslov
index `0`, and no other Maslov index. -/
theorem hasMaslovIndex_axes_iff {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t)).re = 0) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | w.re = 0}) 0 0 (planeDisk u) μ ↔ μ = 0 := by
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have h2 : I ^ 2 = Complex.exp ((π : ℂ) * I) := by simp
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun _ => 1) (vβ := fun _ => I)
      (gα := fun _ => 0) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) continuousOn_const
      continuousOn_const
      (fun t ht => ⟨fun τ hτ => (isTangentVector_real_iff_exists (hα t ht)).1 hτ, h1⟩)
      (fun t ht => ⟨fun τ hτ => (isTangentVector_imag_iff_exists (hβ t ht)).1 hτ, h2⟩)
      (fun Θ hΘ => isCornerAngle_axes_iff.1 hΘ) (fun Θ hΘ => isCornerAngle_axes_iff.1 hΘ)
    have hpi : (2 * π) ≠ 0 := by positivity
    have : (2 * π) * (μ : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hpi
  · rintro rfl
    exact hasMaslovIndex_of (vα := fun _ => 1) (vβ := fun _ => I) (gα := fun _ => 0)
      (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) continuousOn_const continuousOn_const
      (fun t ht => ⟨hα t ht, (isTangentVector_real_iff_exists (hα t ht)).2 ⟨1, by simp⟩, h1⟩)
      (fun t ht => ⟨hβ t ht, (isTangentVector_imag_iff_exists (hβ t ht)).2 ⟨1, by simp⟩, h2⟩)
      (isCornerAngle_axes_iff.2 rfl) (isCornerAngle_axes_iff.2 rfl) (by simp)

theorem cos_nonneg_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-(π / 2)) (π / 2)) : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_mem_Icc ht

theorem cos_nonpos_of_mem {t : ℝ} (ht : t ∈ Set.Icc (π / 2) (3 * π / 2)) : Real.cos t ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])

/-- Along the right half of the unit circle the right bigon is the inclusion. -/
theorem rightBigon_circlePt {t : ℝ} (ht : t ∈ Set.Icc (-(π / 2)) (π / 2)) :
    rightBigon (circlePt t) = Complex.exp (t * I) :=
  rightBigon_of_re_nonneg (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)

/-- Along the left half of the unit circle the right bigon lies in the imaginary axis. -/
theorem re_rightBigon_circlePt {t : ℝ} (ht : t ∈ Set.Icc (π / 2) (3 * π / 2)) :
    (rightBigon (circlePt t)).re = 0 :=
  re_rightBigon_of_re_nonpos (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)

/-- Along the right half of the unit circle the left bigon runs through the left half of the
circle. -/
theorem leftBigon_circlePt {t : ℝ} (ht : t ∈ Set.Icc (-(π / 2)) (π / 2)) :
    leftBigon (circlePt t) = -Complex.exp (-(t * I)) := by
  rw [leftBigon_apply, rightBigon_circlePt ht, ← Complex.exp_conj]
  simp

/-- Along the left half of the unit circle the left bigon lies in the imaginary axis. -/
theorem re_leftBigon_circlePt {t : ℝ} (ht : t ∈ Set.Icc (π / 2) (3 * π / 2)) :
    (leftBigon (circlePt t)).re = 0 := by
  rw [leftBigon_apply, neg_re, conj_re, re_rightBigon_circlePt ht, neg_zero]

/-- The bigon between the unit circle and the imaginary axis on the side of `1`, from `-i` to
`i`, has Maslov index `1`, and no other Maslov index. -/
theorem hasMaslovIndex_rightBigon_iff {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) (fun _ => -I) (fun _ => I) (planeDisk rightBigon) μ ↔
        μ = 1 := by
  have h1 : ∀ t : ℝ, (I * Complex.exp (t * I)) ^ 2 = Complex.exp (((2 * t + π : ℝ) : ℂ) * I) := by
    intro t
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_pow, I_sq, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have h2 : I ^ 2 = Complex.exp ((π : ℂ) * I) := by simp
  have hn : ∀ t : ℝ, ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hg : ContinuousOn (fun t : ℝ => 2 * t + π) (Set.Icc (-(π / 2)) (π / 2)) := by fun_prop
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun t => I * Complex.exp (t * I))
      (vβ := fun _ => I) (gα := fun t => 2 * t + π) (gβ := fun _ => π) (Θx := π / 2)
      (Θy := π / 2) hg continuousOn_const
      (fun t ht => ⟨fun τ hτ => by
        rw [rightBigon_circlePt ht] at hτ
        exact (isTangentVector_sphere_iff (hn t)).1 hτ, h1 t⟩)
      (fun t ht => ⟨fun τ hτ =>
        (isTangentVector_imag_iff_exists (re_rightBigon_circlePt ht)).1 hτ, h2⟩)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff (Or.inr rfl)).1 hΘ)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff (Or.inl rfl)).1 hΘ)
    have hpi : (2 * π) ≠ 0 := by positivity
    have : (2 * π) * ((μ : ℝ) - 1) = 0 := by linarith
    have h0 := (mul_eq_zero.1 this).resolve_left hpi
    exact_mod_cast sub_eq_zero.1 h0
  · rintro rfl
    exact hasMaslovIndex_of (vα := fun t => I * Complex.exp (t * I)) (vβ := fun _ => I)
      (gα := fun t => 2 * t + π) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) hg
      continuousOn_const
      (fun t ht => by
        rw [rightBigon_circlePt ht]
        exact ⟨mem_sphere_zero_iff_norm.2 (hn t),
          (isTangentVector_sphere_iff (hn t)).2 ⟨1, by simp⟩, h1 t⟩)
      (fun t ht => ⟨re_rightBigon_circlePt ht,
        (isTangentVector_imag_iff_exists (re_rightBigon_circlePt ht)).2 ⟨1, by simp⟩, h2⟩)
      ((isCornerAngle_sphere_imag_iff (Or.inr rfl)).2 rfl)
      ((isCornerAngle_sphere_imag_iff (Or.inl rfl)).2 rfl) (by push_cast; ring)

/-- The bigon between the unit circle and the imaginary axis on the side of `-1`, from `-i` to
`i`, has Maslov index `-1`, and no other Maslov index. -/
theorem hasMaslovIndex_leftBigon_iff {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) (fun _ => -I) (fun _ => I) (planeDisk leftBigon) μ ↔
        μ = -1 := by
  have h1 : ∀ t : ℝ, (I * -Complex.exp (-(t * I))) ^ 2 =
      Complex.exp (((π - 2 * t : ℝ) : ℂ) * I) := by
    intro t
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, mul_pow, I_sq, neg_pow, ← Complex.exp_nat_mul,
      div_eq_mul_inv, ← Complex.exp_neg]
    push_cast
    ring_nf
  have h2 : I ^ 2 = Complex.exp ((π : ℂ) * I) := by simp
  have hn : ∀ t : ℝ, ‖-Complex.exp (-(t * I))‖ = 1 := by
    intro t
    rw [norm_neg, ← neg_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hg : ContinuousOn (fun t : ℝ => π - 2 * t) (Set.Icc (-(π / 2)) (π / 2)) := by fun_prop
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun t => I * -Complex.exp (-(t * I)))
      (vβ := fun _ => I) (gα := fun t => π - 2 * t) (gβ := fun _ => π) (Θx := π / 2)
      (Θy := π / 2) hg continuousOn_const
      (fun t ht => ⟨fun τ hτ => by
        rw [leftBigon_circlePt ht] at hτ
        exact (isTangentVector_sphere_iff (hn t)).1 hτ, h1 t⟩)
      (fun t ht => ⟨fun τ hτ =>
        (isTangentVector_imag_iff_exists (re_leftBigon_circlePt ht)).1 hτ, h2⟩)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff (Or.inr rfl)).1 hΘ)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff (Or.inl rfl)).1 hΘ)
    have hpi : (2 * π) ≠ 0 := by positivity
    have : (2 * π) * ((μ : ℝ) + 1) = 0 := by linarith
    have h0 := (mul_eq_zero.1 this).resolve_left hpi
    have : (μ : ℝ) = -1 := by linarith
    exact_mod_cast this
  · rintro rfl
    exact hasMaslovIndex_of (vα := fun t => I * -Complex.exp (-(t * I))) (vβ := fun _ => I)
      (gα := fun t => π - 2 * t) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) hg
      continuousOn_const
      (fun t ht => by
        rw [leftBigon_circlePt ht]
        exact ⟨mem_sphere_zero_iff_norm.2 (hn t),
          (isTangentVector_sphere_iff (hn t)).2 ⟨1, by simp⟩, h1 t⟩)
      (fun t ht => ⟨re_leftBigon_circlePt ht,
        (isTangentVector_imag_iff_exists (re_leftBigon_circlePt ht)).2 ⟨1, by simp⟩, h2⟩)
      ((isCornerAngle_sphere_imag_iff (Or.inr rfl)).2 rfl)
      ((isCornerAngle_sphere_imag_iff (Or.inl rfl)).2 rfl) (by push_cast; ring)

/-! ### Disks in the model -/

/-- In the model the torus of a curve is the curve. -/
theorem torus_eq (A : Set ℂ) :
    torus.model (fun p : Fin 1 → ℂ => p) (fun _ => A) = {p | p 0 ∈ A} := by
  ext p
  simp [torus.model, Fin.forall_fin_one]

/-- Every disk in the model comes from a disk of the plane. -/
theorem planeDisk_eval (U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)) :
    planeDisk ⟨fun z => U z 0, by fun_prop⟩ = U := by
  ext z k
  rw [Subsingleton.elim k 0]
  rfl

/-- A disk in the model is a Whitney disk for the tori of two curves when the disk of the plane
is a Whitney disk for the curves. -/
theorem isWhitneyDisk_planeDisk_iff {A B : Set ℂ} {x y : Fin 1 → ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => A))
        (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => B)) x y (planeDisk u) ↔
      IsWhitneyDisk A B (x 0) (y 0) u := by
  have hx : ∀ (p : Fin 1 → ℂ) (c : ℂ), (fun _ => c) = p ↔ c = p 0 := by
    intro p c
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      ext k
      rw [Subsingleton.elim k 0]
  simp only [IsWhitneyDisk, torus_eq, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun z _ => hx x (u z)) (and_congr
    (forall₂_congr fun z _ => hx y (u z)) Iff.rfl)

/-! ### Multiplicities -/

/-- In the model a disk crosses the divisor of `w` transversally at `z₀`, with sign `ε`, when
it sends `z₀` to `w` and is differentiable there with a derivative whose determinant has the
sign `ε`. -/
theorem isTransverseCrossing_iff {w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {z₀ : ℂ} {ε : ℤ} :
    IsTransverseCrossing (fun p : Fin 1 → ℂ => p) w (planeDisk u) z₀ ε ↔
      diskExtension u z₀ = w ∧ ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (diskExtension u) L z₀ ∧
        (ε = 1 ∨ ε = -1) ∧ 0 < ε * L.det := by
  unfold IsTransverseCrossing
  simp only [diskExtension_planeDisk]
  constructor
  · rintro ⟨h1, r, L, hr, -, hev, hd, hε, hpos⟩
    obtain ⟨k, hk, -⟩ := h1 _ rfl
    have hev' : diskExtension u =ᶠ[𝓝 z₀] r := by
      filter_upwards [hev] with z hz
      obtain ⟨p, rfl, k, hk⟩ := hz
      exact hk
    exact ⟨hk, L, HasFDerivAt.congr_of_eventuallyEq hd hev', hε, hpos⟩
  · rintro ⟨h0, L, hd, hε, hpos⟩
    refine ⟨fun p hp => ⟨0, by rw [hp]; exact h0, fun k _ => Subsingleton.elim k 0⟩,
      diskExtension u, L, h0, hd.continuousAt, Filter.Eventually.of_forall fun z =>
        ⟨_, rfl, 0, rfl⟩, hd, hε, hpos⟩

/-- In the model a disk has multiplicity `n` at `w` when it takes the value `w` at finitely
many points, all of them in the open disk, is differentiable at each of them with a derivative
of determinant other than zero, and `n` is the number of these points at which the determinant
is positive minus the number of those at which it is negative. -/
theorem hasMultiplicity_iff {w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk u) n ↔
      ∃ (Z : Finset ℂ) (ε : ℂ → ℤ),
        (∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = w ↔ z ∈ Z) ∧
        (∀ z₀ ∈ Z, ‖z₀‖ < 1 ∧ ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (diskExtension u) L z₀ ∧
          (ε z₀ = 1 ∨ ε z₀ = -1) ∧ 0 < ε z₀ * L.det) ∧ n = ∑ z₀ ∈ Z, ε z₀ := by
  unfold HasMultiplicity
  have h1 : ∀ z : ℂ, (∃ p : Fin 1 → ℂ, p = diskExtension (planeDisk u) z ∧ ∃ k, p k = w) ↔
      diskExtension u z = w := by
    intro z
    rw [diskExtension_planeDisk]
    constructor
    · rintro ⟨p, rfl, k, hk⟩
      exact hk
    · intro h
      exact ⟨_, rfl, 0, h⟩
  simp only [h1, isTransverseCrossing_iff]
  refine exists₂_congr fun Z ε => and_congr_right fun hZ => and_congr
    (forall₂_congr fun z₀ hz₀ => and_congr_right fun hn => ?_) Iff.rfl
  exact and_iff_right ((hZ z₀ (by rw [mem_closedBall_zero_iff]; exact hn.le)).2 hz₀)

/-- A disk of the plane that does not take the value `w` has multiplicity `0` at `w`, and no
other multiplicity. -/
theorem hasMultiplicity_iff_of_forall_ne {w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : ∀ z, u z ≠ w) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk u) n ↔ n = 0 := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z ≠ w := by
    intro z hz
    unfold diskExtension
    rw [dif_pos hz]
    exact h _
  rw [hasMultiplicity_iff]
  constructor
  · rintro ⟨Z, ε, hZ, hcr, rfl⟩
    have : Z = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      have hz1 : z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        exact (hcr z hz).1.le
      exact hne z hz1 ((hZ z hz1).2 hz)
    rw [this, Finset.sum_empty]
  · rintro rfl
    exact ⟨∅, fun _ => 1, fun z hz => ⟨fun h0 => (hne z hz h0).elim, fun h0 => by simp at h0⟩,
      fun z hz => by simp at hz, by simp⟩

/-- A disk of the plane that takes the value `w` at one point `z₀` only, in the open disk, and
is differentiable there with a derivative whose determinant has the sign `ε`, has multiplicity
`ε` at `w`, and no other multiplicity. -/
theorem hasMultiplicity_iff_of_crossing {w : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < 1) (hpre : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = w ↔ z = z₀)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (diskExtension u) L z₀) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hdet : 0 < ε * L.det) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk u) n ↔ n = ε := by
  have hz₀' : z₀ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    exact hz₀.le
  rw [hasMultiplicity_iff]
  constructor
  · rintro ⟨Z, ε', hZ, hcr, rfl⟩
    have hZ' : Z = {z₀} := by
      ext z
      rw [Finset.mem_singleton]
      constructor
      · intro hz
        have hz1 : z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff]
          exact (hcr z hz).1.le
        exact (hpre z hz1).1 ((hZ z hz1).2 hz)
      · rintro rfl
        exact (hZ z hz₀').1 ((hpre z hz₀').2 rfl)
    rw [hZ', Finset.sum_singleton]
    obtain ⟨-, L', hL', hε', hdet'⟩ := hcr z₀ (by rw [hZ']; simp)
    rw [hL'.unique hL] at hdet'
    rcases hε with rfl | rfl <;> rcases hε' with h | h <;> rw [h] at hdet' ⊢ <;>
      simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hdet hdet' <;> linarith
  · rintro rfl
    exact ⟨{z₀}, fun _ => n, fun z hz => by rw [Finset.mem_singleton]; exact hpre z hz,
      fun z hz => by
        rw [Finset.mem_singleton] at hz
        subst hz
        exact ⟨hz₀, L, hL, hε, hdet⟩, by simp⟩

/-- The right bigon is a Whitney disk from `-i` to `i` between the unit circle and the imaginary
axis, and so is the left bigon. -/
theorem isWhitneyDisk_rightBigon :
    IsWhitneyDisk (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I rightBigon := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
  · rw [rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
  · rw [rightBigon_of_re_nonneg hr]
    exact mem_sphere_zero_iff_norm.2 hz
  · exact re_rightBigon_of_re_nonpos hr

theorem isWhitneyDisk_leftBigon :
    IsWhitneyDisk (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-I) I leftBigon := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [leftBigon_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
    simp
  · rw [leftBigon_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz]
    simp
  · rw [leftBigon_apply, rightBigon_of_re_nonneg hr, mem_sphere_zero_iff_norm, norm_neg,
      RCLike.norm_conj]
    exact hz
  · change (leftBigon z).re = 0
    rw [leftBigon_apply, neg_re, conj_re, re_rightBigon_of_re_nonpos hr, neg_zero]

/-- Every Whitney disk between the real and the imaginary axis has Maslov index `0`, and no
other Maslov index. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk_axes {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} x y u) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | w.re = 0}) 0 0 (planeDisk u) μ ↔ μ = 0 :=
  hasMaslovIndex_axes_iff
    (fun t ht => hu.2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun t ht => hu.2.2.2 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))

/-! ### The multiplicities of the two bigons -/

theorem diskExtension_rightBigon {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension rightBigon z = ((max z.re 0 : ℝ) : ℂ) + z.im * I := by
  unfold diskExtension
  rw [dif_pos hz]
  rfl

theorem diskExtension_leftBigon {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension leftBigon z = -((max z.re 0 : ℝ) : ℂ) + z.im * I := by
  unfold diskExtension
  rw [dif_pos hz, leftBigon_apply, rightBigon_apply]
  apply Complex.ext <;> simp

/-- The right bigon takes its values in the closed unit disk. -/
theorem norm_rightBigon_le (z : closedBall (0 : ℂ) 1) : ‖rightBigon z‖ ≤ 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h1 : ‖rightBigon z‖ ^ 2 ≤ ‖(z : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, rightBigon_apply, normSq_apply,
      normSq_apply]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rcases le_total (z : ℂ).re 0 with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
  nlinarith [norm_nonneg (rightBigon z), norm_nonneg (z : ℂ)]

/-- The right bigon takes its values in the closed right half plane. -/
theorem re_rightBigon_nonneg (z : closedBall (0 : ℂ) 1) : 0 ≤ (rightBigon z).re := by
  rw [rightBigon_apply]
  simp

/-- In the open right half of the unit disk the right bigon takes every value once, at the
point itself. -/
theorem diskExtension_rightBigon_eq_iff {w : ℂ} (hw : 0 < w.re) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : diskExtension rightBigon z = w ↔ z = w := by
  rw [diskExtension_rightBigon hz]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1 h2
    refine Complex.ext ?_ h2
    rcases le_total z.re 0 with h0 | h0
    · rw [max_eq_right h0] at h1
      linarith
    · rwa [max_eq_left h0] at h1
  · rintro rfl
    rw [max_eq_left hw.le]
    exact Complex.re_add_im z

/-- In the open left half of the unit disk the left bigon takes every value `w` once, at the
mirror image `-conj w` of the point. -/
theorem diskExtension_leftBigon_eq_iff {w : ℂ} (hw : w.re < 0) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension leftBigon z = w ↔ z = -(starRingEnd ℂ) w := by
  rw [diskExtension_leftBigon hz]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [add_re, neg_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, add_im, neg_im, neg_zero, mul_im, zero_add] at h1 h2
    refine Complex.ext ?_ (by simpa using h2)
    rw [neg_re, conj_re]
    rcases le_total z.re 0 with h0 | h0
    · rw [max_eq_right h0] at h1
      linarith
    · rw [max_eq_left h0] at h1
      linarith
  · rintro rfl
    have : max (-(starRingEnd ℂ) w).re 0 = -w.re := by
      rw [neg_re, conj_re]
      exact max_eq_left (by linarith)
    rw [this]
    apply Complex.ext <;> simp

/-- The right bigon has multiplicity `1`, and no other multiplicity, at every point of the open
right half of the unit disk: it covers this half once, keeping the orientation. -/
theorem hasMultiplicity_rightBigon_iff {w : ℂ} (hw : 0 < w.re) (hn : ‖w‖ < 1) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk rightBigon) n ↔ n = 1 := by
  refine hasMultiplicity_iff_of_crossing hn (fun z hz => diskExtension_rightBigon_eq_iff hw hz)
    (L := ContinuousLinearMap.id ℝ ℂ) ?_ (Or.inl rfl) ?_
  · have hev : diskExtension rightBigon =ᶠ[𝓝 w] id := by
      have h1 : ∀ᶠ z in 𝓝 w, z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds (by simpa using hn)
      have h2 : ∀ᶠ z in 𝓝 w, 0 < z.re :=
        (isOpen_lt continuous_const continuous_re).mem_nhds hw
      filter_upwards [h1, h2] with z hz1 hz2
      rw [diskExtension_rightBigon (ball_subset_closedBall hz1), max_eq_left hz2.le]
      exact Complex.re_add_im z
    exact (hasFDerivAt_id w).congr_of_eventuallyEq hev
  · rw [ContinuousLinearMap.det]
    simp

/-- The right bigon has multiplicity `0`, and no other multiplicity, at every point of the open
left half plane and at every point outside the closed unit disk: it does not meet them. -/
theorem hasMultiplicity_rightBigon_iff_of_notMem {w : ℂ} (hw : w.re < 0 ∨ 1 < ‖w‖) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk rightBigon) n ↔ n = 0 := by
  refine hasMultiplicity_iff_of_forall_ne fun z hz => ?_
  rcases hw with h | h
  · have := re_rightBigon_nonneg z
    rw [hz] at this
    linarith
  · have := norm_rightBigon_le z
    rw [hz] at this
    linarith

/-- The real linear map `z ↦ -conj z`, the reflection in the imaginary axis, has determinant
`-1`. -/
theorem det_neg_conjCLE : (-(conjCLE : ℂ →L[ℝ] ℂ)).det = -1 := by
  have h : ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      (-1 : ℝ) • (conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) := by
    ext
    simp
  rw [ContinuousLinearMap.det, h, LinearMap.det_smul, Complex.finrank_real_complex, det_conjAe]
  norm_num

/-- The left bigon has multiplicity `-1`, and no other multiplicity, at every point of the open
left half of the unit disk: it covers this half once, reversing the orientation. -/
theorem hasMultiplicity_leftBigon_iff {w : ℂ} (hw : w.re < 0) (hn : ‖w‖ < 1) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk leftBigon) n ↔ n = -1 := by
  have hn' : ‖-(starRingEnd ℂ) w‖ < 1 := by rwa [norm_neg, RCLike.norm_conj]
  refine hasMultiplicity_iff_of_crossing hn' (fun z hz => diskExtension_leftBigon_eq_iff hw hz)
    (L := -(conjCLE : ℂ →L[ℝ] ℂ)) ?_ (Or.inr rfl) ?_
  · have hev : diskExtension leftBigon =ᶠ[𝓝 (-(starRingEnd ℂ) w)] fun z => -conjCLE z := by
      have h1 : ∀ᶠ z in 𝓝 (-(starRingEnd ℂ) w), z ∈ ball (0 : ℂ) 1 :=
        isOpen_ball.mem_nhds (by simpa using hn')
      have h2 : ∀ᶠ z in 𝓝 (-(starRingEnd ℂ) w), 0 < z.re :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hw)
      filter_upwards [h1, h2] with z hz1 hz2
      rw [diskExtension_leftBigon (ball_subset_closedBall hz1), max_eq_left hz2.le]
      apply Complex.ext <;> simp
    exact ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.neg).congr_of_eventuallyEq hev
  · rw [det_neg_conjCLE]
    norm_num

/-- The left bigon has multiplicity `0`, and no other multiplicity, at every point of the open
right half plane and at every point outside the closed unit disk: it does not meet them. -/
theorem hasMultiplicity_leftBigon_iff_of_notMem {w : ℂ} (hw : 0 < w.re ∨ 1 < ‖w‖) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk leftBigon) n ↔ n = 0 := by
  refine hasMultiplicity_iff_of_forall_ne fun z hz => ?_
  rw [leftBigon_apply] at hz
  rcases hw with h | h
  · have := re_rightBigon_nonneg z
    have h1 := congrArg Complex.re hz
    rw [neg_re, conj_re] at h1
    linarith
  · have := norm_rightBigon_le z
    have h1 := congrArg norm hz
    rw [norm_neg, RCLike.norm_conj] at h1
    linarith

/-! ### Disks between the unit circle and the imaginary axis -/

/-- The square of the tangent vector `i exp (i s)` of the unit circle at `exp (i s)`. -/
theorem I_mul_exp_sq (s : ℝ) :
    (I * Complex.exp (s * I)) ^ 2 = Complex.exp (((2 * s + π : ℝ) : ℂ) * I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_pow, I_sq, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The Maslov index of a disk between the unit circle and the imaginary axis, with ends at `i`
or `-i`: if `θ` is a continuous argument of the disk along the boundary arc on the circle, then
the disk has Maslov index `μ` exactly when `π μ` is the increase of `θ` along the arc.  The
tangent line of the circle turns by the increase of `θ`, the line does not turn, and the right
angles at the two corners cancel. -/
theorem hasMaslovIndex_circle_imag_iff {x y : Fin 1 → ℂ} (hx : x 0 = I ∨ x 0 = -I)
    (hy : y 0 = I ∨ y 0 = -I) {u : C(closedBall (0 : ℂ) 1, ℂ)} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc (-(π / 2)) (π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), u (circlePt t) = Complex.exp (θ t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t)).re = 0) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x y (planeDisk u) μ ↔ π * μ = θ (π / 2) - θ (-(π / 2)) := by
  have h2 : I ^ 2 = Complex.exp ((π : ℂ) * I) := by simp
  have hn : ∀ t : ℝ, ‖Complex.exp (θ t * I)‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hg : ContinuousOn (fun t : ℝ => 2 * θ t + π) (Set.Icc (-(π / 2)) (π / 2)) :=
    (continuousOn_const.mul hθ).add continuousOn_const
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun t => I * Complex.exp (θ t * I))
      (vβ := fun _ => I) (gα := fun t => 2 * θ t + π) (gβ := fun _ => π) (Θx := π / 2)
      (Θy := π / 2) hg continuousOn_const
      (fun t ht => ⟨fun τ hτ => by
        rw [hα t ht] at hτ
        exact (isTangentVector_sphere_iff (hn t)).1 hτ, I_mul_exp_sq (θ t)⟩)
      (fun t ht => ⟨fun τ hτ => (isTangentVector_imag_iff_exists (hβ t ht)).1 hτ, h2⟩)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff hx).1 hΘ)
      (fun Θ hΘ => (isCornerAngle_sphere_imag_iff hy).1 hΘ)
    linarith
  · intro h
    exact hasMaslovIndex_of (vα := fun t => I * Complex.exp (θ t * I)) (vβ := fun _ => I)
      (gα := fun t => 2 * θ t + π) (gβ := fun _ => π) (Θx := π / 2) (Θy := π / 2) hg
      continuousOn_const
      (fun t ht => by
        rw [hα t ht]
        exact ⟨mem_sphere_zero_iff_norm.2 (hn t),
          (isTangentVector_sphere_iff (hn t)).2 ⟨1, by simp⟩, I_mul_exp_sq (θ t)⟩)
      (fun t ht => ⟨hβ t ht, (isTangentVector_imag_iff_exists (hβ t ht)).2 ⟨1, by simp⟩, h2⟩)
      ((isCornerAngle_sphere_imag_iff hx).2 rfl) ((isCornerAngle_sphere_imag_iff hy).2 rfl)
      (by linarith)

/-- A Whitney disk between the unit circle and the imaginary axis has its ends at `i` or
`-i`. -/
theorem eq_I_or_eq_neg_I_of_isWhitneyDisk {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk (sphere (0 : ℂ) 1) {w : ℂ | w.re = 0} x y u) :
    (x = I ∨ x = -I) ∧ (y = I ∨ y = -I) := by
  have key : ∀ p : ℂ, ‖p‖ = 1 → p.re = 0 → p = I ∨ p = -I := by
    intro p h1 h2
    have h3 : (p.im - 1) * (p.im + 1) = 0 := by
      have := Complex.sq_norm p
      rw [h1, normSq_apply, h2] at this
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (Complex.ext (by simp [h2]) (by simp; linarith))
    · exact Or.inr (Complex.ext (by simp [h2]) (by simp; linarith))
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  constructor
  · rw [← h1 ⟨-I, hmI⟩ rfl]
    exact key _ (mem_sphere_zero_iff_norm.1 (h3 ⟨-I, hmI⟩ (by simp) (by simp)))
      (h4 ⟨-I, hmI⟩ (by simp) (by simp))
  · rw [← h2 ⟨I, hI⟩ rfl]
    exact key _ (mem_sphere_zero_iff_norm.1 (h3 ⟨I, hI⟩ (by simp) (by simp)))
      (h4 ⟨I, hI⟩ (by simp) (by simp))

/-- Two disks that are homotopic through Whitney disks between the unit circle and another set
have arguments along the boundary arc on the circle with the same increase. -/
theorem sub_eq_sub_of_homotopicWith {B : Set ℂ} {x y : ℂ} {u v : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : ContinuousMap.HomotopicWith u v (IsWhitneyDisk (sphere (0 : ℂ) 1) B x y))
    {θu θv : ℝ → ℝ} (hθu : ContinuousOn θu (Set.Icc (-(π / 2)) (π / 2)))
    (hθv : ContinuousOn θv (Set.Icc (-(π / 2)) (π / 2)))
    (hu : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), u (circlePt t) = Complex.exp (θu t * I))
    (hv : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), v (circlePt t) = Complex.exp (θv t * I)) :
    θu (π / 2) - θu (-(π / 2)) = θv (π / 2) - θv (-(π / 2)) := by
  obtain ⟨H⟩ := h
  have hmem : ∀ s : unitInterval, π * ((s : ℝ) - 1 / 2) ∈ Set.Icc (-(π / 2)) (π / 2) := by
    intro s
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> nlinarith [Real.pi_pos]
  have hm0 : -(π / 2) ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  -- the stages of the homotopy keep the arc on the circle and fix its ends
  have hstage : ∀ t : unitInterval, IsWhitneyDisk (sphere (0 : ℂ) 1) B x y
      ⟨fun z => H (t, z), H.continuous.comp (by fun_prop)⟩ := fun t => H.prop' t
  let F : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => ⟨H (p.1, rightArc p.2), (hstage p.1).2.2.1 (rightArc p.2) (norm_rightArc p.2)
      (re_rightArc_nonneg p.2)⟩,
      Continuous.subtype_mk (H.continuous.comp (by
        exact continuous_fst.prodMk (continuous_rightArc.comp continuous_snd))) _⟩
  have hxu : Complex.exp (θu (-(π / 2)) * I) = x := by
    rw [← hu _ hm0]
    exact (H.apply_zero _).symm.trans ((hstage 0).1 _ coe_circlePt_neg_pi_div_two)
  have hxv : Complex.exp (θv (-(π / 2)) * I) = x := by
    rw [← hv _ hm0]
    exact (H.apply_one _).symm.trans ((hstage 1).1 _ coe_circlePt_neg_pi_div_two)
  have key := apply_one_eq_of_homotopy_exp
    ⟨fun s : unitInterval => θu (π * ((s : ℝ) - 1 / 2)),
      hθu.comp_continuous (by fun_prop) hmem⟩
    ⟨fun s : unitInterval => θv (π * ((s : ℝ) - 1 / 2)) - θv (-(π / 2)) + θu (-(π / 2)),
      ((hθv.comp_continuous (by fun_prop) hmem).sub continuous_const).add continuous_const⟩
    (by
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero]
      rw [show π * ((0 : ℝ) - 1 / 2) = -(π / 2) by ring]
      ring)
    F
    (fun t t' => Circle.ext (((hstage t).1 _ coe_rightArc_zero).trans
      ((hstage t').1 _ coe_rightArc_zero).symm))
    (fun t t' => Circle.ext (((hstage t).2.1 _ coe_rightArc_one).trans
      ((hstage t').2.1 _ coe_rightArc_one).symm))
    (fun s => Circle.ext (by
      change H (0, rightArc s) = _
      rw [H.apply_zero, Circle.coe_exp]
      exact hu _ (hmem s)))
    (fun s => Circle.ext (by
      change H (1, rightArc s) = _
      rw [H.apply_one, Circle.coe_exp]
      simp only [ContinuousMap.coe_mk]
      push_cast
      rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, hxu, hxv]
      have hx0 : x ≠ 0 := by
        rw [← hxu]
        exact Complex.exp_ne_zero _
      rw [div_mul_cancel₀ _ hx0]
      exact hv _ (hmem s)))
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one] at key
  rw [show π * ((1 : ℝ) - 1 / 2) = π / 2 by ring] at key
  linarith

/-- A Whitney disk whose first boundary arc lies on the unit circle has a continuous argument
along this arc. -/
theorem exists_arg_of_isWhitneyDisk {B : Set ℂ} {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk (sphere (0 : ℂ) 1) B x y u) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc (-(π / 2)) (π / 2)) ∧
      ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), u (circlePt t) = Complex.exp (θ t * I) :=
  exists_continuousOn_exp_eq (f := fun t => u (circlePt t))
    (u.continuous.comp continuous_circlePt).continuousOn fun t ht =>
      mem_sphere_zero_iff_norm.1 (hu.2.2.1 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))

/-- The two ends of a homotopy through maps with a property have the property. -/
theorem of_homotopicWith {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    {P : C(X, Y) → Prop} (h : ContinuousMap.HomotopicWith f g P) : P f ∧ P g := by
  obtain ⟨H⟩ := h
  constructor
  · have := H.prop' 0
    convert this using 1
    ext z
    exact (H.apply_zero z).symm
  · have := H.prop' 1
    convert this using 1
    ext z
    exact (H.apply_one z).symm

/-- Between the unit circle and the imaginary axis, two disks of the plane that are homotopic
through Whitney disks have the same Maslov indices. -/
theorem hasMaslovIndex_planeDisk_congr {x y : Fin 1 → ℂ} {u v : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : ContinuousMap.HomotopicWith u v
      (IsWhitneyDisk (sphere (0 : ℂ) 1) {w : ℂ | w.re = 0} (x 0) (y 0))) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) x y (planeDisk u) μ ↔
      HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) x y (planeDisk v) μ := by
  obtain ⟨hu, hv⟩ := of_homotopicWith h
  obtain ⟨hx, hy⟩ := eq_I_or_eq_neg_I_of_isWhitneyDisk hu
  obtain ⟨θu, hθu, hu'⟩ := exists_arg_of_isWhitneyDisk hu
  obtain ⟨θv, hθv, hv'⟩ := exists_arg_of_isWhitneyDisk hv
  rw [hasMaslovIndex_circle_imag_iff hx hy hθu hu' fun t ht =>
      hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht),
    hasMaslovIndex_circle_imag_iff hx hy hθv hv' fun t ht =>
      hv.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht),
    sub_eq_sub_of_homotopicWith h hθu hθv hu' hv']

/-- A Whitney disk between the unit circle and the imaginary axis has at most one Maslov
index. -/
theorem hasMaslovIndex_planeDisk_unique {x y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk (sphere (0 : ℂ) 1) {w : ℂ | w.re = 0} (x 0) (y 0) u) {μ μ' : ℤ}
    (h : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x y (planeDisk u) μ)
    (h' : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x y (planeDisk u) μ') : μ = μ' := by
  obtain ⟨hx, hy⟩ := eq_I_or_eq_neg_I_of_isWhitneyDisk hu
  obtain ⟨θ, hθ, hu'⟩ := exists_arg_of_isWhitneyDisk hu
  have hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t)).re = 0 := fun t ht =>
    hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  have h1 := (hasMaslovIndex_circle_imag_iff hx hy hθ hu' hβ).1 h
  have h2 := (hasMaslovIndex_circle_imag_iff hx hy hθ hu' hβ).1 h'
  have h3 : π * ((μ : ℝ) - μ') = 0 := by linarith
  have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
  exact_mod_cast sub_eq_zero.1 h4

/-- A homotopy through Whitney disks in the model gives a homotopy through Whitney disks of the
plane. -/
theorem homotopicWith_eval {A B : Set ℂ} {x y : Fin 1 → ℂ}
    {U V : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : ContinuousMap.HomotopicWith U V
      (IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => A))
        (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => B)) x y)) :
    ContinuousMap.HomotopicWith (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ))
      ⟨fun z => V z 0, by fun_prop⟩ (IsWhitneyDisk A B (x 0) (y 0)) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p => H p 0
            continuous_toFun := by fun_prop
            map_zero_left := fun z => by
              change H (0, z) 0 = U z 0
              rw [H.apply_zero]
            map_one_left := fun z => by
              change H (1, z) 0 = V z 0
              rw [H.apply_one]
            prop' := fun t => ?_ }⟩
  have h1 : planeDisk (⟨fun z => H (t, z) 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) =
      ⟨fun z => H.toFun (t, z), H.continuous_toFun.comp (by fun_prop)⟩ := by
    ext z k
    rw [Subsingleton.elim k 0]
    rfl
  exact isWhitneyDisk_planeDisk_iff.1 (by rw [h1]; exact H.prop' t)

/-- In the model of the unit circle and the imaginary axis, two disks that are homotopic through
Whitney disks have the same Maslov indices: the Maslov index is an invariant of the class. -/
theorem hasMaslovIndex_congr_of_homotopicWith {x y : Fin 1 → ℂ}
    {U V : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : ContinuousMap.HomotopicWith U V
      (IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1))
        (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.re = 0})) x y)) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) x y U μ ↔
      HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) x y V μ := by
  have key := hasMaslovIndex_planeDisk_congr (μ := μ) (homotopicWith_eval h)
  rwa [planeDisk_eval, planeDisk_eval] at key

/-- In the model of the unit circle and the imaginary axis, a Whitney disk has at most one
Maslov index. -/
theorem hasMaslovIndex_unique {x y : Fin 1 → ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.re = 0})) x y U) {μ μ' : ℤ}
    (h : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x y U μ)
    (h' : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {w : ℂ | w.re = 0}) x y U μ') : μ = μ' := by
  rw [← planeDisk_eval U] at hU h h'
  exact hasMaslovIndex_planeDisk_unique (isWhitneyDisk_planeDisk_iff.1 hU) h h'

/-! ### Arcs of the unit circle -/

/-- A tangent vector of a subset is a tangent vector of every larger subset. -/
theorem isTangentVector_mono {A A' : Set ℂ} (h : A ⊆ A') {p τ : ℂ} (hτ : IsTangentVector A p τ) :
    IsTangentVector A' p τ := by
  obtain ⟨γ, h0, hγ, hc, hd⟩ := hτ
  exact ⟨γ, h0, fun t => h (hγ t), hc, hd⟩

/-- At a point `p` of a subset of the unit circle that contains all points of the circle near
`p`, the tangent vectors of the subset are the real multiples of `i p`. -/
theorem isTangentVector_arc_iff {B : Set ℂ} (hB : B ⊆ sphere (0 : ℂ) 1) {p : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ w : ℂ, ‖w‖ = 1 → ‖w - p‖ < δ → w ∈ B) (hp1 : ‖p‖ = 1) {τ : ℂ} :
    IsTangentVector B p τ ↔ ∃ r : ℝ, τ = r * (I * p) := by
  constructor
  · intro h
    exact (isTangentVector_sphere_iff hp1).1 (isTangentVector_mono hB h)
  · rintro ⟨r, rfl⟩
    rw [isTangentVector_plane_iff]
    have hs : ∀ t : ℝ, |δ / 2 * Real.sin (2 * r / δ * t)| ≤ δ / 2 := by
      intro t
      rw [abs_mul, abs_of_pos (half_pos hδ)]
      exact mul_le_of_le_one_right (half_pos hδ).le (Real.abs_sin_le_one _)
    refine ⟨fun t => p * Complex.exp (((δ / 2 * Real.sin (2 * r / δ * t) : ℝ) : ℂ) * I), by simp,
      fun t => hp _ ?_ ?_, by fun_prop, ?_⟩
    · rw [norm_mul, hp1, one_mul, Complex.norm_exp_ofReal_mul_I]
    · have h1 : p * Complex.exp (((δ / 2 * Real.sin (2 * r / δ * t) : ℝ) : ℂ) * I) - p =
          p * (Complex.exp (I * ((δ / 2 * Real.sin (2 * r / δ * t) : ℝ) : ℂ)) - 1) := by
        rw [mul_comm I]
        ring
      rw [h1, norm_mul, hp1, one_mul]
      calc ‖Complex.exp (I * ((δ / 2 * Real.sin (2 * r / δ * t) : ℝ) : ℂ)) - 1‖
          ≤ ‖(δ / 2 * Real.sin (2 * r / δ * t) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ ≤ δ / 2 := hs t
        _ < δ := half_lt_self hδ
    · have h0 : HasDerivAt (fun t : ℝ => 2 * r / δ * t) (2 * r / δ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * r / δ)
      have h1 : HasDerivAt (fun t : ℝ => δ / 2 * Real.sin (2 * r / δ * t)) r 0 := by
        have := h0.sin.const_mul (δ / 2)
        simp only [mul_zero, Real.cos_zero, one_mul] at this
        have e : δ / 2 * (2 * r / δ) = r := by field_simp
        rwa [e] at this
      have h2 := (h1.ofReal_comp.mul_const I).cexp.const_mul p
      simp only [mul_zero, Real.sin_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
      have e2 : p * ((r : ℂ) * I) = r * (I * p) := by ring
      rwa [e2] at h2

/-- At the points `1` and `-1` the corner angle of the real axis and a curve whose tangent
vectors there are those of the unit circle is a right angle. -/
theorem isCornerAngle_real_arc_iff {B : Set ℂ} {x : Fin 1 → ℂ} (hx : x 0 = 1 ∨ x 0 = -1)
    (hB : ∀ τ, IsTangentVector B (x 0) τ ↔ ∃ r : ℝ, τ = r * (I * x 0)) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}) (fun _ => B) x Θ ↔
      Θ = π / 2 := by
  have him : (x 0).im = 0 := by
    rcases hx with h | h <;> simp [h]
  have hre : (x 0).re ≠ 0 := by
    rcases hx with h | h <;> simp [h]
  rw [isCornerAngle_iff_of (va := 1) (vb := I * x 0) him
    (fun τ => isTangentVector_real_iff_exists him) hB]
  · have e1 : I * x 0 = (((x 0).re : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [him]
    have e2 := lineAngle_real_mul (a := 1) (b := I) (by simp) one_ne_zero hre
    rw [ofReal_one, one_mul] at e2
    rw [e1, e2, lineAngle_one_I]
  · have e : I * x 0 / 1 = (((x 0).re : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [him]
    rw [e]
    simpa using hre

/-- The Maslov index of a disk between the real axis and a curve `B` on the unit circle, with
ends at `1` or `-1`: if `θ` is a continuous argument of the disk along the boundary arc on `B`,
then the disk has Maslov index `μ` exactly when `π μ` is the increase of `θ` along the arc.
The curve is assumed to have, at each of its points `p`, the tangent vectors of the circle. -/
theorem hasMaslovIndex_real_arc_iff {B : Set ℂ}
    (hB : ∀ p ∈ B, ∀ τ, IsTangentVector B p τ ↔ ∃ r : ℝ, τ = r * (I * p))
    {x y : Fin 1 → ℂ} (hx : x 0 = 1 ∨ x 0 = -1) (hy : y 0 = 1 ∨ y 0 = -1) (hxB : x 0 ∈ B)
    (hyB : y 0 ∈ B) {u : C(closedBall (0 : ℂ) 1, ℂ)} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      u (circlePt t) ∈ B ∧ u (circlePt t) = Complex.exp (θ t * I)) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}) (fun _ => B) x y
        (planeDisk u) μ ↔
      π * μ = θ (3 * π / 2) - θ (π / 2) := by
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have hg : ContinuousOn (fun t : ℝ => 2 * θ t + π) (Set.Icc (π / 2) (3 * π / 2)) :=
    (continuousOn_const.mul hθ).add continuousOn_const
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun _ => 1)
      (vβ := fun t => I * Complex.exp (θ t * I)) (gα := fun _ => 0) (gβ := fun t => 2 * θ t + π)
      (Θx := π / 2) (Θy := π / 2) continuousOn_const hg
      (fun t ht => ⟨fun τ hτ => (isTangentVector_real_iff_exists (hα t ht)).1 hτ, h1⟩)
      (fun t ht => ⟨fun τ hτ => by
        rw [← (hβ t ht).2]
        exact (hB _ (hβ t ht).1 τ).1 hτ, I_mul_exp_sq (θ t)⟩)
      (fun Θ hΘ => (isCornerAngle_real_arc_iff hx (hB _ hxB)).1 hΘ)
      (fun Θ hΘ => (isCornerAngle_real_arc_iff hy (hB _ hyB)).1 hΘ)
    linarith
  · intro h
    exact hasMaslovIndex_of (vα := fun _ => 1) (vβ := fun t => I * Complex.exp (θ t * I))
      (gα := fun _ => 0) (gβ := fun t => 2 * θ t + π) (Θx := π / 2) (Θy := π / 2)
      continuousOn_const hg
      (fun t ht => ⟨hα t ht, (isTangentVector_real_iff_exists (hα t ht)).2 ⟨1, by simp⟩, h1⟩)
      (fun t ht => ⟨(hβ t ht).1, by
        rw [← (hβ t ht).2]
        exact (hB _ (hβ t ht).1 _).2 ⟨1, by simp⟩, I_mul_exp_sq (θ t)⟩)
      ((isCornerAngle_real_arc_iff hx (hB _ hxB)).2 rfl)
      ((isCornerAngle_real_arc_iff hy (hB _ hyB)).2 rfl) (by linarith)

/-! ### Disks between the real axis and the unit circle -/

/-- At the points `1` and `-1` the corner angle of the real axis and the unit circle is a right
angle. -/
theorem isCornerAngle_real_sphere_iff {x : Fin 1 → ℂ} (hx : x 0 = 1 ∨ x 0 = -1) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => sphere (0 : ℂ) 1) x Θ ↔ Θ = π / 2 :=
  isCornerAngle_real_arc_iff hx fun _ =>
    isTangentVector_sphere_iff (by rcases hx with h | h <;> simp [h])

/-- The Maslov index of a disk between the real axis and the unit circle, with ends at `1` or
`-1`: if `θ` is a continuous argument of the disk along the boundary arc on the circle, then the
disk has Maslov index `μ` exactly when `π μ` is the increase of `θ` along the arc. -/
theorem hasMaslovIndex_real_circle_iff {x y : Fin 1 → ℂ} (hx : x 0 = 1 ∨ x 0 = -1)
    (hy : y 0 = 1 ∨ y 0 = -1) {u : C(closedBall (0 : ℂ) 1, ℂ)} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), u (circlePt t) = Complex.exp (θ t * I)) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => sphere (0 : ℂ) 1) x y (planeDisk u) μ ↔
      π * μ = θ (3 * π / 2) - θ (π / 2) :=
  hasMaslovIndex_real_arc_iff
    (fun _ hp _ => isTangentVector_sphere_iff (mem_sphere_zero_iff_norm.1 hp)) hx hy
    (mem_sphere_zero_iff_norm.2 (by rcases hx with h | h <;> simp [h]))
    (mem_sphere_zero_iff_norm.2 (by rcases hy with h | h <;> simp [h])) hθ hα fun t ht =>
      ⟨mem_sphere_zero_iff_norm.2 (by rw [hβ t ht]; exact Complex.norm_exp_ofReal_mul_I _),
        hβ t ht⟩

/-- The argument is continuous on the closed upper half plane without the origin. -/
theorem continuousOn_arg_of_im_nonneg : ContinuousOn arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hz, hz0⟩
  by_cases hs : z ∈ slitPlane
  · exact (continuousAt_arg hs).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := lt_of_le_of_ne hs.1 fun h => hz0 (Complex.ext h hs.2)
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono fun w hw => hw.1

/-- The point of the unit circle with angle `3π/2` is `-i`. -/
theorem coe_circlePt_three_pi_div_two : (circlePt (3 * π / 2) : ℂ) = -I := by
  apply Complex.ext
  · rw [re_circlePt, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi]
    simp
  · rw [im_circlePt, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi]
    simp

/-- A disk from `-1` to `1` whose first boundary arc lies in the real axis and whose second
boundary arc lies in the upper half of the unit circle has Maslov index one, and no other Maslov
index.  Such are the bigons that cover the upper half of the unit disk. -/
theorem hasMaslovIndex_real_circle_iff_of_im_nonneg {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hx : u (circlePt (3 * π / 2)) = -1) (hy : u (circlePt (π / 2)) = 1)
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      ‖u (circlePt t)‖ = 1 ∧ 0 ≤ (u (circlePt t)).im) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => sphere (0 : ℂ) 1) (fun _ => -1) (fun _ => 1) (planeDisk u) μ ↔ μ = 1 := by
  have hθ : ContinuousOn (fun t => arg (u (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) :=
    continuousOn_arg_of_im_nonneg.comp (u.continuous.comp continuous_circlePt).continuousOn
      fun t ht => ⟨(hβ t ht).2, fun h0 => by
        have := (hβ t ht).1
        rw [h0, norm_zero] at this
        exact zero_ne_one this⟩
  rw [hasMaslovIndex_real_circle_iff (Or.inr rfl) (Or.inl rfl) hθ hα fun t ht => by
    have h := Complex.norm_mul_exp_arg_mul_I (u (circlePt t))
    rw [(hβ t ht).1, ofReal_one, one_mul] at h
    exact h.symm]
  simp only [hx, hy, arg_neg_one, arg_one, sub_zero]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) - 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.1 h4
  · rintro rfl
    simp

/-- A disk from `-i` to `i` whose first boundary arc lies in the right half of the unit circle
and whose second boundary arc lies in the imaginary axis has Maslov index one, and no other
Maslov index.  Such are the bigons that cover the right half of the unit disk. -/
theorem hasMaslovIndex_circle_imag_iff_of_re_nonneg {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hx : u (circlePt (-(π / 2))) = -I) (hy : u (circlePt (π / 2)) = I)
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2),
      ‖u (circlePt t)‖ = 1 ∧ 0 ≤ (u (circlePt t)).re)
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t)).re = 0) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) (fun _ => -I) (fun _ => I) (planeDisk u) μ ↔ μ = 1 := by
  have hθ : ContinuousOn (fun t => arg (u (circlePt t))) (Set.Icc (-(π / 2)) (π / 2)) := by
    intro t ht
    have hs : u (circlePt t) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases lt_or_eq_of_le (hα t ht).2 with h | h
      · exact Or.inl h
      · right
        intro him
        have := (hα t ht).1
        rw [show u (circlePt t) = 0 from Complex.ext h.symm him, norm_zero] at this
        exact zero_ne_one this
    exact (ContinuousAt.comp (f := fun t => u (circlePt t)) (continuousAt_arg hs)
      (u.continuous.comp continuous_circlePt).continuousAt).continuousWithinAt
  rw [hasMaslovIndex_circle_imag_iff (Or.inr rfl) (Or.inl rfl) hθ (fun t ht => by
    have h := Complex.norm_mul_exp_arg_mul_I (u (circlePt t))
    rw [(hα t ht).1, ofReal_one, one_mul] at h
    exact h.symm) hβ]
  simp only [hx, hy, arg_neg_I, arg_I]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) - 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.1 h4
  · rintro rfl
    simp

/-- A Whitney disk from `-1` to `1` between the real axis and the unit circle whose second
boundary arc stays in the closed upper half plane has Maslov index one, and no other Maslov
index. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk_real_circle {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} (sphere (0 : ℂ) 1) (-1) 1 u)
    (him : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (u z).im) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => sphere (0 : ℂ) 1) (fun _ => -1) (fun _ => 1) (planeDisk u) μ ↔ μ = 1 :=
  hasMaslovIndex_real_circle_iff_of_im_nonneg (hu.1 _ coe_circlePt_three_pi_div_two)
    (hu.2.1 _ coe_circlePt_pi_div_two)
    (fun t ht => hu.2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun t ht => ⟨mem_sphere_zero_iff_norm.1 (hu.2.2.2 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)),
      him (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)⟩)

/-- A Whitney disk from `-i` to `i` between the unit circle and the imaginary axis whose first
boundary arc stays in the closed right half plane has Maslov index one, and no other Maslov
index. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk_circle_imag {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk (sphere (0 : ℂ) 1) {w : ℂ | w.re = 0} (-I) I u)
    (hre : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → 0 ≤ (u z).re) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0}) (fun _ => -I) (fun _ => I) (planeDisk u) μ ↔ μ = 1 :=
  hasMaslovIndex_circle_imag_iff_of_re_nonneg (hu.1 _ coe_circlePt_neg_pi_div_two)
    (hu.2.1 _ coe_circlePt_pi_div_two)
    (fun t ht => ⟨mem_sphere_zero_iff_norm.1 (hu.2.2.1 (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)),
      hre (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)⟩)
    (fun t ht => hu.2.2.2 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))

/-! ### The unit circle without the point `-i` -/

/-- At each of its points `p`, the unit circle without the point `-i` has the tangent vectors
of the circle: the real multiples of `i p`. -/
theorem isTangentVector_puncturedCircle_iff {p : ℂ} (hp : p ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
    (τ : ℂ) :
    IsTangentVector {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} p τ ↔ ∃ r : ℝ, τ = r * (I * p) := by
  have hpos : 0 < ‖p + I‖ := norm_pos_iff.2 fun h => hp.2 (eq_neg_of_add_eq_zero_left h)
  refine isTangentVector_arc_iff (fun w hw => mem_sphere_zero_iff_norm.2 hw.1) hpos
    (fun w hw hlt => And.intro hw fun h => ?_) hp.1
  rw [h, ← norm_neg, neg_sub, sub_neg_eq_add] at hlt
  exact lt_irrefl _ hlt

/-- A Whitney disk between the real axis and the unit circle without the point `-i` has its
ends at `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_isWhitneyDisk {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} x y u) :
    (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  have key : ∀ p : ℂ, ‖p‖ = 1 → p.im = 0 → p = 1 ∨ p = -1 := by
    intro p h1 h2
    have h3 : (p.re - 1) * (p.re + 1) = 0 := by
      have := Complex.sq_norm p
      rw [h1, normSq_apply, h2] at this
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp [h2]))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp [h2]))
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  constructor
  · rw [← h1 ⟨-I, hmI⟩ rfl]
    exact key _ (h4 ⟨-I, hmI⟩ (by simp) (by simp)).1 (h3 ⟨-I, hmI⟩ (by simp) (by simp))
  · rw [← h2 ⟨I, hI⟩ rfl]
    exact key _ (h4 ⟨I, hI⟩ (by simp) (by simp)).1 (h3 ⟨I, hI⟩ (by simp) (by simp))

/-- The Maslov index of every Whitney disk from `x` to `y` between the real axis and the unit
circle without the point `-i`: the disk has Maslov index `μ` exactly when `π μ` is the
difference of the arguments of `-i x` and `-i y`.  On this curve the argument of `-i w` is
continuous, so the second boundary arc cannot wind around the circle. -/
theorem hasMaslovIndex_real_puncturedCircle_iff {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} x y u) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) (fun _ => y) (planeDisk u) μ ↔
      π * μ = arg (-I * x) - arg (-I * y) := by
  obtain ⟨hx, hy⟩ := eq_one_or_eq_neg_one_of_isWhitneyDisk hu
  have hxB : x ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rcases hx with rfl | rfl
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
  have hyB : y ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rcases hy with rfl | rfl
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
  have hmem : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      u (circlePt t) ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := fun t ht =>
    hu.2.2.2 (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  -- the argument of `-i w` is continuous on the curve
  have hslit : ∀ w ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}, -I * w ∈ slitPlane := by
    rintro w ⟨hw1, hw2⟩
    rw [mem_slitPlane_iff]
    simp only [mul_re, neg_re, I_re, zero_mul, neg_im, I_im, zero_sub, neg_neg, one_mul, mul_im,
      neg_mul, zero_add]
    by_cases hre : w.re = 0
    · left
      have h3 : (w.im - 1) * (w.im + 1) = 0 := by
        have := Complex.sq_norm w
        rw [hw1, normSq_apply, hre] at this
        linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd (Complex.ext (by simp [hre]) (by simp; linarith)) hw2
    · right
      simpa using hre
  have hθ : ContinuousOn (fun t => arg (-I * u (circlePt t)) + π / 2)
      (Set.Icc (π / 2) (3 * π / 2)) := by
    refine ContinuousOn.add (fun t ht => ?_) continuousOn_const
    exact (ContinuousAt.comp (f := fun t => -I * u (circlePt t))
      (continuousAt_arg (hslit _ (hmem t ht)))
      (continuous_const.mul (u.continuous.comp continuous_circlePt)).continuousAt).continuousWithinAt
  rw [hasMaslovIndex_real_arc_iff (fun p hp τ => isTangentVector_puncturedCircle_iff hp τ) hx hy
    hxB hyB hθ
    (fun t ht => hu.2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
    (fun t ht => ⟨hmem t ht, by
      have h := Complex.norm_mul_exp_arg_mul_I (-I * u (circlePt t))
      rw [norm_mul, norm_neg, norm_I, one_mul, (hmem t ht).1, ofReal_one, one_mul] at h
      push_cast
      rw [add_mul, Complex.exp_add, h, show (π : ℂ) / 2 * I = π / 2 * I by rfl,
        Complex.exp_pi_div_two_mul_I]
      ring_nf
      simp⟩)]
  rw [hu.1 _ coe_circlePt_three_pi_div_two, hu.2.1 _ coe_circlePt_pi_div_two]
  constructor <;> intro h <;> linarith

/-- Every Whitney disk from `-1` to `1` between the real axis and the unit circle without the
point `-i` has Maslov index one, and no other Maslov index. -/
theorem hasMaslovIndex_real_puncturedCircle_iff_one {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 u) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => -1) (fun _ => 1) (planeDisk u) μ ↔
      μ = 1 := by
  rw [hasMaslovIndex_real_puncturedCircle_iff hu]
  simp only [mul_neg, mul_one, neg_neg, arg_I, arg_neg_I]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) - 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.1 h4
  · rintro rfl
    simp

/-- Every Whitney disk from `1` to `-1` between the real axis and the unit circle without the
point `-i` has Maslov index minus one, and no other Maslov index. -/
theorem hasMaslovIndex_real_puncturedCircle_iff_neg_one {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} 1 (-1) u) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => 1) (fun _ => -1) (planeDisk u) μ ↔
      μ = -1 := by
  rw [hasMaslovIndex_real_puncturedCircle_iff hu]
  simp only [mul_neg, mul_one, neg_neg, arg_I, arg_neg_I]
  constructor
  · intro h
    have h3 : π * ((μ : ℝ) + 1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
    have h5 : (μ : ℝ) = -1 := by linarith
    exact_mod_cast h5
  · rintro rfl
    push_cast
    ring

/-- In the model, every Whitney disk from `-1` to `1` between the real axis and the unit circle
without the point `-i` has Maslov index one, and no other Maslov index. -/
theorem hasMaslovIndex_iff_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
      (fun _ => -1) (fun _ => 1) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => -1) (fun _ => 1) U μ ↔ μ = 1 := by
  rw [← planeDisk_eval U] at hU ⊢
  exact hasMaslovIndex_real_puncturedCircle_iff_one (isWhitneyDisk_planeDisk_iff.1 hU)

/-- In the model, every Whitney disk from `1` to `-1` between the real axis and the unit circle
without the point `-i` has Maslov index minus one, and no other Maslov index. -/
theorem hasMaslovIndex_iff_neg_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}))
      (torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}))
      (fun _ => 1) (fun _ => -1) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => 1) (fun _ => -1) U μ ↔ μ = -1 := by
  rw [← planeDisk_eval U] at hU ⊢
  exact hasMaslovIndex_real_puncturedCircle_iff_neg_one (isWhitneyDisk_planeDisk_iff.1 hU)

/-! ### Holomorphic disks and translates in the model -/

/-- Two disks of the plane that give the same disk in the model are equal. -/
theorem planeDisk_injective : Function.Injective planeDisk := fun _ _ h =>
  ContinuousMap.ext fun z => congrFun (DFunLike.congr_fun h z) 0

/-- In the model, a disk is a translate of another exactly when the disks of the plane are
translates of one another. -/
theorem isTranslate_planeDisk_iff {u v : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsTranslate (planeDisk u) (planeDisk v) ↔ IsTranslate u v := by
  unfold IsTranslate
  refine exists_congr fun c => and_congr_right fun _ => forall₂_congr fun z z' =>
    imp_congr_right fun _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

/-- For the standard complex structure of the model `ℂ^1`, multiplication by `i`, a disk is
holomorphic exactly when the disk of the plane is complex differentiable in the open unit
disk. -/
theorem isHolomorphicDisk_planeDisk_iff (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (planeDisk u) ↔
      DifferentiableOn ℂ (diskExtension u) (ball 0 1) := by
  unfold IsHolomorphicDisk
  have hext : diskExtension (planeDisk u) = fun z _ => diskExtension u z :=
    funext (diskExtension_planeDisk u)
  have hc : ContDiffOn ℝ ∞ (fun z (_ : Fin 1) => diskExtension u z) (ball 0 1) ↔
      ContDiffOn ℝ ∞ (diskExtension u) (ball 0 1) := by
    rw [contDiffOn_pi]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have hd : ∀ z ∈ ball (0 : ℂ) 1, ContDiffOn ℝ ∞ (diskExtension u) (ball 0 1) → ∀ v : ℂ,
      fderiv ℝ (fun z (_ : Fin 1) => diskExtension u z) z v =
        fun _ => fderiv ℝ (diskExtension u) z v := by
    intro z hz h v
    have hdiff : DifferentiableAt ℝ (diskExtension u) z :=
      (h.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_pi fun _ => hdiff]
    rfl
  rw [hext, contMDiffOn_iff_contDiffOn, hc, ← contDiffOn_and_fderiv_I_iff]
  refine and_congr_right fun h => forall₂_congr fun z hz => ?_
  rw [mfderiv_eq_fderiv]
  have e1 := hd z hz h I
  have e2 := hd z hz h 1
  constructor
  · intro h2
    have h3 : fderiv ℝ (fun z (_ : Fin 1) => diskExtension u z) z I =
        I • fderiv ℝ (fun z (_ : Fin 1) => diskExtension u z) z 1 := h2
    rw [e1, e2] at h3
    exact congrFun h3 0
  · intro h2
    change fderiv ℝ (fun z (_ : Fin 1) => diskExtension u z) z I =
      I • fderiv ℝ (fun z (_ : Fin 1) => diskExtension u z) z 1
    rw [e1, e2]
    funext k
    exact h2

end PlaneModel

end HeegaardFloer
