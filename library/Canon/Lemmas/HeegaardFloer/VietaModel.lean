/-
The Maslov index of disks in the symmetric square of the plane, given by the sum and the
product of a pair of complex numbers.
-/
import Canon.Lemmas.HeegaardFloer.BigonDisk
import Canon.Lemmas.HeegaardFloer.CapModel

/-!
# The symmetric square of the plane

The symmetric square of the complex plane is `ℂ²`: the unordered pair `{p₀, p₁}` is given by
`(p₀ + p₁, p₀ p₁)`.  This file computes, for this model of a symmetric product of dimension two,
the ingredients of the Maslov index of a Whitney disk: the derivative of the quotient map, the
determinant that measures the rotation of the tangent planes of a torus, and the corner angles.

For a pair `P` of points on two curves, with tangent vectors `τ₀`, `τ₁`, the determinant of the
images of the two tangent vectors under the derivative of the quotient map and a trivialisation
`Ψ` is `det Ψ · τ₀ τ₁ (P₀ - P₁)` (`HeegaardFloer.VietaModel.det_eq`); the factor `P₀ - P₁`,
which vanishes on the diagonal, is what distinguishes the symmetric square from a product.

The example treated is the pair of tori of the lines `Im w = 0`, `Im w = 2` and of the line
`Re w = 2` and the unit circle without the point `-i`.  They meet in the unordered pairs
`{1, 2 + 2i}` and `{-1, 2 + 2i}`, each of which pairs the first curve of one family with the
second curve of the other.  The conformal map of the disk onto the upper half disk, together
with the fixed point `2 + 2i`, is a holomorphic disk between them.

## Main results

* `HeegaardFloer.VietaModel.two_pi_mul_eq_of_hasMaslovIndex`,
  `HeegaardFloer.VietaModel.hasMaslovIndex_of`: the Maslov index of a disk in the symmetric
  square from continuous arguments of the squares of `τ₀ τ₁ (P₀ - P₁)` along the two boundary
  arcs, whatever the trivialisation.
* `HeegaardFloer.VietaModel.torus_alphaLines_inter_torus_betaCurves`: the two generators.
* `HeegaardFloer.VietaModel.hasMaslovIndex_iff_of_isWhitneyDisk`: every Whitney disk from the
  generator `{ex, 2 + 2i}` to the generator `{ey, 2 + 2i}` has Maslov index `(ey - ex) / 2` and
  no other.
* `HeegaardFloer.VietaModel.isWhitneyDisk_pairDisk_bigonDisk`,
  `HeegaardFloer.VietaModel.isHolomorphicDisk_pairDisk_bigonDisk`: the holomorphic disk.
-/

noncomputable section

namespace HeegaardFloer
namespace VietaModel

open scoped Manifold ContDiff Real Topology
open Complex Metric ModelDisk PlaneModel

/-- The quotient map of the symmetric square of the plane onto `ℂ²`: a pair of complex numbers
goes to its sum and its product, the coefficients of the quadratic polynomial with these
roots. -/
def vieta (p : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![p 0 + p 1, p 0 * p 1]

/-- The first coordinate is the sum of the pair. -/
theorem vieta_zero (p : Fin 2 → ℂ) : vieta p 0 = p 0 + p 1 :=
  rfl

/-- The second coordinate is the product of the pair. -/
theorem vieta_one (p : Fin 2 → ℂ) : vieta p 1 = p 0 * p 1 :=
  rfl

/-- The sum and the product of a pair do not depend on the order of the pair. -/
theorem vieta_swap (c e : ℂ) : vieta ![c, e] = vieta ![e, c] := by
  funext k
  fin_cases k
  · exact add_comm c e
  · exact mul_comm c e

/-- The derivative of the quotient map at the pair `p` sends `(w₀, w₁)` to
`(w₀ + w₁, p₁ w₀ + p₀ w₁)`. -/
theorem mfderiv_vieta (p w : Fin 2 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) vieta p w =
      ![w 0 + w 1, p 1 * w 0 + p 0 * w 1] := by
  have h0 : HasFDerivAt (fun x : Fin 2 → ℂ => x 0 + x 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) p :=
    (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) p).add (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 2) p)
  have h1 : HasFDerivAt (fun x : Fin 2 → ℂ => x 0 * x 1)
      (p 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 +
        p 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) p :=
    (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) p).mul (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 2) p)
  have hd : HasFDerivAt vieta (ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1,
        p 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 +
          p 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0]) p := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) vieta p
      (ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1,
        p 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 +
          p 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0]) :=
    ⟨hd.continuousAt, hd.hasFDerivWithinAt⟩
  rw [h.mfderiv]
  funext i
  fin_cases i
  · rfl
  · change p 0 * w 1 + p 1 * w 0 = p 1 * w 0 + p 0 * w 1
    ring

/-- The determinant of the images of two vectors under a linear map of `ℂ²` is the determinant
of the map times the determinant of the two vectors. -/
theorem det_of_apply (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (V : Fin 2 → Fin 2 → ℂ) :
    (Matrix.of fun i k : Fin 2 => L (V k) i).det = L.det * (V 0 0 * V 1 1 - V 1 0 * V 0 1) := by
  have hM : (Matrix.of fun i k : Fin 2 => L (V k) i) =
      LinearMap.toMatrix' (L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) * Matrix.of fun j k => V k j := by
    ext i k
    have h := congrFun (LinearMap.toMatrix'_mulVec (L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (V k)) i
    rw [Matrix.of_apply, Matrix.mul_apply]
    exact h.symm
  rw [hM, Matrix.det_mul, LinearMap.det_toMatrix', Matrix.det_fin_two]
  rfl

/-- The determinant in the definition of the boundary angle, for the symmetric square. -/
theorem det_eq (Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (z : ℂ) (P τ : Fin 2 → ℂ) :
    (Matrix.of fun i k : Fin 2 => Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) vieta P
        (Pi.single k (τ k))) i).det = (Ψ z).det * (τ 0 * τ 1 * (P 0 - P 1)) := by
  rw [det_of_apply (Ψ z) fun k => mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ))
    𝓘(ℂ, Fin 2 → ℂ) vieta P (Pi.single k (τ k))]
  simp only [mfderiv_vieta]
  congr 1
  simp
  ring

/-! ### Trivialisations and boundary angles -/

/-- On the unit circle the extension of a disk is the disk. -/
theorem diskExtension_exp_eq {X : Type*} [TopologicalSpace X] (U : C(closedBall (0 : ℂ) 1, X))
    (t : ℝ) : diskExtension U (Complex.exp (t * I)) = U (circlePt t) := by
  have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
  unfold diskExtension
  rw [dif_pos h]
  rfl

/-- Along a disk in `ℂ²`, the determinant of a trivialisation is continuous. -/
theorem continuousOn_det {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    {Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} (h : IsTrivialization U Ψ) :
    ContinuousOn (fun z => (Ψ z).det) (closedBall 0 1) := fun z hz =>
  ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
    ((isTrivialization_iff U Ψ).1 h z hz).2

/-- Along a disk in `ℂ²`, the determinant of a trivialisation has no zero. -/
theorem det_ne_zero {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    {Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} (h : IsTrivialization U Ψ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : (Ψ z).det ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := ((isTrivialization_iff U Ψ).1 h z hz).1
  intro h0
  have h1 : (Φ.comp (Ψ z)).det = 1 := by
    rw [hΦ]
    exact LinearMap.det_id
  have h2 : (Φ.comp (Ψ z)).det = Φ.det * (Ψ z).det := LinearMap.det_comp _ _
  rw [h2, h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Along an arc of the boundary of a disk in the symmetric square of the plane: if for all
pairs `P` of points on the two curves over the boundary point, with tangent vectors `τ`, the
square of `τ₀ τ₁ (P₀ - P₁)` is a non-negative multiple of `exp (i g)`, then the boundary angle
minus `g` is twice an argument of the determinant of the trivialisation. -/
theorem exp_eq_of_isBoundaryAngle {c : Fin 2 → Set ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    {Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle vieta c U Ψ t₀ t₁ ϑ) {g : ℝ} {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁)
    (hv : ∀ P τ : Fin 2 → ℂ, vieta P = U (circlePt t) →
      (∀ k, P k ∈ c k ∧ IsTangentVector (c k) (P k) (τ k)) →
      ∃ r : ℝ, 0 ≤ r ∧ (τ 0 * τ 1 * (P 0 - P 1)) ^ 2 = r * Complex.exp (g * I)) :
    Complex.exp ((ϑ t - g : ℝ) * I) =
      ((Ψ (Complex.exp (t * I))).det / ‖(Ψ (Complex.exp (t * I))).det‖) ^ 2 := by
  obtain ⟨-, P, τ, D, hD⟩ := h
  obtain ⟨hP, hτ, hdet, hD0, hsq⟩ := hD t ht
  rw [diskExtension_exp_eq] at hP
  obtain ⟨r, hr, hm⟩ := hv (P t) (τ t) hP hτ
  rw [det_eq] at hdet
  set δ := (Ψ (Complex.exp (t * I))).det with hδ
  set m := τ t 0 * τ t 1 * (P t 0 - P t 1) with hm'
  have hδ0 : δ ≠ 0 := by
    rintro h0
    apply hD0
    rw [hdet, h0, zero_mul]
  have hm0 : m ≠ 0 := by
    rintro h0
    apply hD0
    rw [hdet, h0, mul_zero]
  have hr0 : (r : ℂ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hm
    exact hm0 (pow_eq_zero_iff two_ne_zero |>.1 hm)
  have hnδ : (‖δ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hδ0
  have hnm : ‖m‖ ^ 2 = r := by
    rw [← norm_pow, hm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = (‖δ‖ : ℂ) ^ 2 * r := by
    rw [hdet, norm_mul, mul_pow, hnm]
    push_cast
    ring
  rw [hnorm, hdet, mul_pow, hm] at hsq
  have hkey : δ ^ 2 * Complex.exp (g * I) = (‖δ‖ : ℂ) ^ 2 * Complex.exp (ϑ t * I) := by
    have h1 : (r : ℂ) * (δ ^ 2 * Complex.exp (g * I)) =
        (r : ℂ) * ((‖δ‖ : ℂ) ^ 2 * Complex.exp (ϑ t * I)) := by
      linear_combination hsq
    exact mul_left_cancel₀ hr0 h1
  have hexp : Complex.exp ((ϑ t - g : ℝ) * I) =
      Complex.exp (ϑ t * I) / Complex.exp (g * I) := by
    rw [← Complex.exp_sub]
    push_cast
    ring_nf
  rw [hexp, div_pow, div_eq_div_iff (Complex.exp_ne_zero _) (pow_ne_zero 2 hnδ)]
  linear_combination (-1 : ℂ) * hkey

/-- Along an arc of the boundary of a disk in the symmetric square of the plane that lies on
the torus of two curves, with pairs `P t` of points of the curves over the boundary points and
tangent vectors `τ t` there: a continuous function `g` such that the square of
`τ₀ τ₁ (P₀ - P₁)` is a positive multiple of `exp (i g)` is a boundary angle for the identity
trivialisation. -/
theorem isBoundaryAngle_of {c : Fin 2 → Set ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    {t₀ t₁ : ℝ} {P τ : ℝ → Fin 2 → ℂ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ t₁))
    (hv : ∀ t ∈ Set.Icc t₀ t₁, vieta (P t) = U (circlePt t) ∧
      (∀ k, P t k ∈ c k ∧ IsTangentVector (c k) (P t k) (τ t k)) ∧
      ∃ r : ℝ, 0 < r ∧ (τ t 0 * τ t 1 * (P t 0 - P t 1)) ^ 2 = r * Complex.exp (g t * I)) :
    IsBoundaryAngle vieta c U (fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) t₀ t₁ g := by
  refine ⟨hg, P, τ, fun t => τ t 0 * τ t 1 * (P t 0 - P t 1), fun t ht => ?_⟩
  obtain ⟨h1, h2, r, hr, h3⟩ := hv t ht
  have hdet : (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).det = 1 := LinearMap.det_id
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [diskExtension_exp_eq, h1]
  · exact ((det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) (Complex.exp (t * I)) (P t)
      (τ t)).trans (by rw [hdet, one_mul])).symm
  · intro h0
    have h0' : τ t 0 * τ t 1 * (P t 0 - P t 1) = 0 := h0
    rw [h0'] at h3
    have : (r : ℂ) * Complex.exp (g t * I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
    exact this (by rw [← h3]; ring)
  · have hn : ‖τ t 0 * τ t 1 * (P t 0 - P t 1)‖ ^ 2 = r := by
      rw [← norm_pow, h3, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    change (τ t 0 * τ t 1 * (P t 0 - P t 1)) ^ 2 =
      ((‖τ t 0 * τ t 1 * (P t 0 - P t 1)‖ ^ 2 : ℝ) : ℂ) * Complex.exp (g t * I)
    rw [hn, h3]

/-- The Maslov index of a disk in the symmetric square of the plane: if along the two boundary
arcs, for all pairs `P` of points on the curves over a boundary point and all tangent vectors
`τ` there, the square of `τ₀ τ₁ (P₀ - P₁)` is a non-negative multiple of `exp (i g t)`, for
continuous functions `g`, and the corner angles can only be `Θx` and `Θy`, then `2π` times the
Maslov index is the sum of the increases of the two functions `g` plus `2 (Θy - Θx)`, whatever
the trivialisation. -/
theorem two_pi_mul_eq_of_hasMaslovIndex {a b : Fin 2 → Set ℂ} {x y : Fin 2 → ℂ}
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)} {μ : ℤ} (h : HasMaslovIndex vieta a b x y U μ)
    {gα gβ : ℝ → ℝ} {Θx Θy : ℝ}
    (hgα : ContinuousOn gα (Set.Icc (-(π / 2)) (π / 2)))
    (hgβ : ContinuousOn gβ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), ∀ P τ : Fin 2 → ℂ, vieta P = U (circlePt t) →
      (∀ k, P k ∈ a k ∧ IsTangentVector (a k) (P k) (τ k)) →
      ∃ r : ℝ, 0 ≤ r ∧ (τ 0 * τ 1 * (P 0 - P 1)) ^ 2 = r * Complex.exp (gα t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), ∀ P τ : Fin 2 → ℂ, vieta P = U (circlePt t) →
      (∀ k, P k ∈ b k ∧ IsTangentVector (b k) (P k) (τ k)) →
      ∃ r : ℝ, 0 ≤ r ∧ (τ 0 * τ 1 * (P 0 - P 1)) ^ 2 = r * Complex.exp (gβ t * I))
    (hx : ∀ Θ, IsCornerAngle vieta a b x Θ → Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle vieta a b y Θ → Θ = Θy) :
    2 * π * μ = (gα (π / 2) - gα (-(π / 2))) + (gβ (3 * π / 2) - gβ (π / 2)) + 2 * (Θy - Θx) := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx', Θy', hΨ, hϑα, hϑβ, hcx, hcy, hμ⟩ := h
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq (continuousOn_det hΨ)
    (fun z hz => det_ne_zero hΨ hz) 2 (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ϑ₁ := fun t => ϑα t - gα t) (ϑ₂ := fun t => ϑβ t - gβ t) (hϑα.1.sub hgα)
    (by rw [e]; exact hϑβ.1.sub hgβ)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑα ht (hα t ht))
    (fun t ht => exp_eq_of_isBoundaryAngle hϑβ (by rwa [e] at ht) (hβ t (by rwa [e] at ht)))
  rw [e] at key
  rw [hx _ hcx, hy _ hcy] at hμ
  linarith

/-- A disk in the symmetric square of the plane has Maslov index `μ` when along its two boundary
arcs it lies on the tori, with pairs `P t` of points of the curves and tangent vectors `τ t`
such that the square of `τ₀ τ₁ (P₀ - P₁)` is a positive multiple of `exp (i g t)` for continuous
functions `g`, when `Θx` and `Θy` are corner angles at its ends, and `2π μ` is the sum of the
increases of the two functions `g` plus `2 (Θy - Θx)`. -/
theorem hasMaslovIndex_of {a b : Fin 2 → Set ℂ} {x y : Fin 2 → ℂ}
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)} {μ : ℤ} {Pα τα Pβ τβ : ℝ → Fin 2 → ℂ}
    {gα gβ : ℝ → ℝ} {Θx Θy : ℝ}
    (hgα : ContinuousOn gα (Set.Icc (-(π / 2)) (π / 2)))
    (hgβ : ContinuousOn gβ (Set.Icc (π / 2) (3 * π / 2)))
    (hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), vieta (Pα t) = U (circlePt t) ∧
      (∀ k, Pα t k ∈ a k ∧ IsTangentVector (a k) (Pα t k) (τα t k)) ∧
      ∃ r : ℝ, 0 < r ∧
        (τα t 0 * τα t 1 * (Pα t 0 - Pα t 1)) ^ 2 = r * Complex.exp (gα t * I))
    (hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), vieta (Pβ t) = U (circlePt t) ∧
      (∀ k, Pβ t k ∈ b k ∧ IsTangentVector (b k) (Pβ t k) (τβ t k)) ∧
      ∃ r : ℝ, 0 < r ∧
        (τβ t 0 * τβ t 1 * (Pβ t 0 - Pβ t 1)) ^ 2 = r * Complex.exp (gβ t * I))
    (hx : IsCornerAngle vieta a b x Θx) (hy : IsCornerAngle vieta a b y Θy)
    (hμ : 2 * π * μ =
      (gα (π / 2) - gα (-(π / 2))) + (gβ (3 * π / 2) - gβ (π / 2)) + 2 * (Θy - Θx)) :
    HasMaslovIndex vieta a b x y U μ :=
  ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ), gα, gβ, Θx, Θy,
    (isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    isBoundaryAngle_of hgα hα, isBoundaryAngle_of hgβ hβ, hx, hy, hμ⟩

/-! ### Tangent vectors -/

/-- The tangent vectors of a vertical line are the real multiples of `i`. -/
theorem isTangentVector_vertical_iff_exists {c : ℝ} {p τ : ℂ} (hp : p.re = c) :
    IsTangentVector {w : ℂ | w.re = c} p τ ↔ ∃ r : ℝ, τ = r * I := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    have h1 : HasDerivAt (fun t => (γ t).re) τ.re 0 := reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have h2 : HasDerivAt (fun t => (γ t).re) 0 0 := by
      have e : (fun t => (γ t).re) = fun _ => c := funext hγ
      rw [e]
      exact hasDerivAt_const 0 c
    have hre : τ.re = 0 := h1.unique h2
    exact ⟨τ.im, by apply Complex.ext <;> simp [hre]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + t * (r * I), by simp, fun t => ?_, by fun_prop, ?_⟩
    · simp [hp]
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((r : ℂ) * I)).const_add p

/-- At a point of `A` away from the closure of `B`, the tangent vectors of `A ∪ B` are tangent
vectors of `A`. -/
theorem isTangentVector_of_union {A B : Set ℂ} {p τ : ℂ} (h : IsTangentVector (A ∪ B) p τ)
    (hp : p ∈ A) (hB : p ∉ closure B) : IsTangentVector A p τ := by
  classical
  obtain ⟨γ, h0, hγ, hc, hd⟩ := h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∉ B := by
    have hopen : (closure B)ᶜ ∈ 𝓝 (γ 0) := by
      rw [h0]
      exact isClosed_closure.isOpen_compl.mem_nhds hB
    filter_upwards [hc hopen] with t ht hB'
    exact ht (subset_closure hB')
  have heq : (fun t => if γ t ∈ B then p else γ t) =ᶠ[𝓝 0] γ := by
    filter_upwards [hev] with t ht
    rw [if_neg ht]
  refine ⟨fun t => if γ t ∈ B then p else γ t, ?_, fun t => ?_, ?_, ?_⟩
  · change (if γ 0 ∈ B then p else γ 0) = p
    split_ifs
    · rfl
    · exact h0
  · change (if γ t ∈ B then p else γ t) ∈ A
    split_ifs with hB'
    · exact hp
    · exact (hγ t).resolve_right hB'
  · exact hc.congr heq.symm
  · exact hd.congr_of_eventuallyEq heq

/-! ### The discriminant and the roots -/

/-- The discriminant `s² - 4 p` of the point `(s, p)` of the symmetric square: the square of the
difference of the two points of the pair. -/
def disc (x : Fin 2 → ℂ) : ℂ :=
  x 0 ^ 2 - 4 * x 1

/-- The discriminant of a pair is the square of the difference of its two points. -/
theorem disc_vieta (P : Fin 2 → ℂ) : disc (vieta P) = (P 0 - P 1) ^ 2 := by
  rw [disc, vieta_zero, vieta_one]
  ring

/-- The root `(s - √(s² - 4 p)) / 2` of the polynomial `X² - s X + p`, for the principal square
root. -/
def root (x : Fin 2 → ℂ) : ℂ :=
  (x 0 - disc x ^ (2⁻¹ : ℂ)) / 2

/-- For a pair `P` whose first point lies to the right of the second one, the root is the
second point. -/
theorem root_vieta {P : Fin 2 → ℂ} (h : 0 < (P 0 - P 1).re) : root (vieta P) = P 1 := by
  rw [root, disc_vieta, Complex.sq_cpow_two_inv h, vieta_zero]
  ring

/-- The discriminant is continuous. -/
theorem continuous_disc : Continuous disc := by
  unfold disc
  fun_prop

/-- The square of a number of the open right half plane is off the negative real axis. -/
theorem sq_mem_slitPlane {w : ℂ} (h : 0 < w.re) : w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, sq, mul_re, mul_im]
  by_cases hi : w.im = 0
  · left
    rw [hi]
    nlinarith
  · right
    intro h0
    have h2 : 2 * (w.re * w.im) = 0 := by linarith
    rcases mul_eq_zero.1 (mul_eq_zero.1 h2 |>.resolve_left two_ne_zero) with h3 | h3
    · exact h.ne' h3
    · exact hi h3

/-- Minus the square of a number of the open lower half plane is off the negative real axis. -/
theorem neg_sq_mem_slitPlane {w : ℂ} (h : w.im < 0) : -(w ^ 2) ∈ slitPlane := by
  have h1 : (I * w) ^ 2 ∈ slitPlane := sq_mem_slitPlane (by simpa using h)
  have h2 : (I * w) ^ 2 = -(w ^ 2) := by
    rw [mul_pow, I_sq]
    ring
  rwa [h2] at h1

/-- The root depends continuously on the point of the symmetric square where the discriminant
is off the negative real axis. -/
theorem continuousAt_root {x : Fin 2 → ℂ} (h : disc x ∈ slitPlane) : ContinuousAt root x := by
  unfold root
  refine ContinuousAt.div_const (ContinuousAt.sub (continuous_apply 0).continuousAt ?_) 2
  exact ContinuousAt.comp (f := disc) (g := fun z : ℂ => z ^ (2⁻¹ : ℂ))
    (continuousAt_cpow_const h) continuous_disc.continuousAt

/-- Every complex number `z` is `|z| exp (i (arg (-z) + π))`. -/
theorem eq_norm_mul_exp_arg_neg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((arg (-z) + π : ℝ) * I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at h
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← mul_assoc, h]
  ring

/-! ### Two horizontal lines, a vertical line and the unit circle

The curves `a₀ = {Im = 0}`, `a₁ = {Im = 2}` and `b₀ = {Re = 2}`, `b₁ =` the unit circle without
the point `-i`.  The two tori meet in the unordered pairs `{1, 2 + 2i}` and `{-1, 2 + 2i}`; both
pair the curve `a₀` with `b₁` and `a₁` with `b₀`. -/

/-- The two horizontal lines `Im w = 0` and `Im w = 2`. -/
abbrev alphaLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 2}]

/-- The vertical line `Re w = 2` and the unit circle without the point `-i`. -/
abbrev betaCurves : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 2}, {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}]

/-- The argument of the square of `τ₀ τ₁ (P₀ - P₁)` along the torus of the two horizontal
lines, as a function of the point of the symmetric square. -/
def angleα (x : Fin 2 → ℂ) : ℝ :=
  arg (-disc x) + π

/-- The argument of the square of `τ₀ τ₁ (P₀ - P₁)` along the torus of the vertical line and
the circle, as a function of the point of the symmetric square. -/
def angleβ (x : Fin 2 → ℂ) : ℝ :=
  2 * arg (-I * root x) + π + arg (disc x)

/-- A pair of points on the two horizontal lines. -/
theorem forall_mem_alpha_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ alphaLines k) ↔ (P 0).im = 0 ∧ (P 1).im = 2 := by
  simp [Fin.forall_fin_two]

/-- A pair of points on the vertical line and on the circle. -/
theorem forall_mem_beta_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ betaCurves k) ↔ (P 0).re = 2 ∧ P 1 ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  simp [Fin.forall_fin_two]

/-- On the torus of the two horizontal lines, minus the discriminant is off the negative real
axis: the two points of the pair differ by a number of imaginary part `-2`. -/
theorem neg_disc_mem_slitPlane {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ alphaLines k) :
    -disc (vieta P) ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := forall_mem_alpha_iff.1 hP
  rw [disc_vieta]
  exact neg_sq_mem_slitPlane (by rw [sub_im, h0, h1]; norm_num)

/-- The point on the vertical line lies to the right of the point on the circle. -/
theorem re_sub_pos {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ betaCurves k) : 0 < (P 0 - P 1).re := by
  obtain ⟨h0, h1, -⟩ := forall_mem_beta_iff.1 hP
  have h2 : (P 1).re ≤ 1 := (Complex.re_le_norm _).trans h1.le
  rw [sub_re, h0]
  linarith

/-- On the torus of the vertical line and the circle, the discriminant is off the negative real
axis. -/
theorem disc_mem_slitPlane {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ betaCurves k) :
    disc (vieta P) ∈ slitPlane := by
  rw [disc_vieta]
  exact sq_mem_slitPlane (re_sub_pos hP)

/-- The first angle function is continuous at the points of the torus of the two horizontal
lines. -/
theorem continuousAt_angleα {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ alphaLines k) :
    ContinuousAt angleα (vieta P) := by
  unfold angleα
  refine ContinuousAt.add ?_ continuousAt_const
  exact ContinuousAt.comp (f := fun x => -disc x) (g := arg)
    (continuousAt_arg (neg_disc_mem_slitPlane hP)) continuous_disc.neg.continuousAt

/-- The second angle function is continuous at the points of the torus of the vertical line
and the circle. -/
theorem continuousAt_angleβ {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ betaCurves k) :
    ContinuousAt angleβ (vieta P) := by
  unfold angleβ
  have hr : ContinuousAt root (vieta P) := continuousAt_root (disc_mem_slitPlane hP)
  have h1 : ContinuousAt (fun x => arg (-I * root x)) (vieta P) := by
    refine ContinuousAt.comp (f := fun x => -I * root x) (g := arg) (continuousAt_arg ?_)
      (continuousAt_const.mul hr)
    rw [root_vieta (re_sub_pos hP)]
    exact neg_I_mul_mem_slitPlane (forall_mem_beta_iff.1 hP).2
  have h2 : ContinuousAt (fun x => arg (disc x)) (vieta P) :=
    ContinuousAt.comp (f := disc) (g := arg) (continuousAt_arg (disc_mem_slitPlane hP))
      continuous_disc.continuousAt
  exact ((continuousAt_const.mul h1).add continuousAt_const).add h2

/-- Along the torus of the two horizontal lines, the square of `τ₀ τ₁ (P₀ - P₁)` is a
non-negative multiple of `exp (i angleα)`; the multiple is positive when the tangent vectors are
not zero. -/
theorem sq_eq_alpha {P : Fin 2 → ℂ} (r₀ r₁ : ℝ) :
    ((r₀ : ℂ) * r₁ * (P 0 - P 1)) ^ 2 =
      (((r₀ * r₁) ^ 2 * ‖disc (vieta P)‖ : ℝ) : ℂ) *
        Complex.exp ((angleα (vieta P) : ℝ) * I) := by
  have h := eq_norm_mul_exp_arg_neg (disc (vieta P))
  rw [angleα]
  push_cast at h ⊢
  rw [mul_assoc _ (‖disc (vieta P)‖ : ℂ), ← h, disc_vieta]
  ring

/-- Along the torus of the vertical line and the circle, the square of `τ₀ τ₁ (P₀ - P₁)` is a
non-negative multiple of `exp (i angleβ)`. -/
theorem sq_eq_beta {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ betaCurves k) (r₀ r₁ : ℝ) :
    ((r₀ : ℂ) * I * (r₁ * (I * P 1)) * (P 0 - P 1)) ^ 2 =
      (((r₀ * r₁) ^ 2 * ‖disc (vieta P)‖ : ℝ) : ℂ) *
        Complex.exp ((angleβ (vieta P) : ℝ) * I) := by
  have h1 := eq_exp_arg_neg_I_mul (forall_mem_beta_iff.1 hP).2.1
  have h2 := Complex.norm_mul_exp_arg_mul_I (disc (vieta P))
  have h3 : Complex.exp ((angleβ (vieta P) : ℝ) * I) =
      Complex.exp ((arg (-I * P 1) + π / 2 : ℝ) * I) ^ 2 *
        Complex.exp (arg (disc (vieta P)) * I) := by
    rw [angleβ, root_vieta (re_sub_pos hP), sq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3, ← h1]
  push_cast
  have h4 : ((r₀ : ℂ) * r₁) ^ 2 * (‖disc (vieta P)‖ : ℂ) *
      (P 1 ^ 2 * Complex.exp (arg (disc (vieta P)) * I)) = ((r₀ : ℂ) * r₁) ^ 2 * P 1 ^ 2 *
        ((‖disc (vieta P)‖ : ℂ) * Complex.exp (arg (disc (vieta P)) * I)) := by
    ring
  rw [h4, h2, disc_vieta]
  linear_combination (((r₀ : ℂ) * r₁) ^ 2 * P 1 ^ 2 * (P 0 - P 1) ^ 2 * (I ^ 2 - 1)) * I_sq

/-! #### The two generators and their corner angles -/

/-- A pair of points on the two horizontal lines that is the unordered pair `{e, 2 + 2i}` has
`e` on the first line and `2 + 2i` on the second. -/
theorem eq_of_vieta_eq {e : ℂ} {p : Fin 2 → ℂ}
    (hp : ∀ k, p k ∈ alphaLines k) (h : vieta p = vieta ![e, 2 + 2 * I]) :
    p 0 = e ∧ p 1 = 2 + 2 * I := by
  obtain ⟨hp0, -⟩ := forall_mem_alpha_iff.1 hp
  have h0 : p 0 + p 1 = e + (2 + 2 * I) := congrFun h 0
  have h1 : p 0 * p 1 = e * (2 + 2 * I) := congrFun h 1
  have h2 : (p 0 - e) * (p 0 - (2 + 2 * I)) = 0 := by linear_combination p 0 * h0 - h1
  have h3 : p 0 = e := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · have h4 : p 0 = 2 + 2 * I := sub_eq_zero.1 h3
      rw [h4] at hp0
      norm_num at hp0
  exact ⟨h3, by rw [h3] at h0; exact add_left_cancel h0⟩

/-- The points `±1` are away from the vertical line. -/
theorem notMem_closure_vertical {e : ℂ} (he : e = 1 ∨ e = -1) :
    e ∉ closure {w : ℂ | w.re = 2} := by
  have hc : IsClosed {w : ℂ | w.re = 2} := isClosed_eq Complex.continuous_re continuous_const
  rw [hc.closure_eq]
  rcases he with rfl | rfl <;> norm_num

/-- The point `2 + 2i` is away from the unit circle. -/
theorem notMem_closure_puncturedCircle :
    (2 + 2 * I : ℂ) ∉ closure {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  have hc : IsClosed {w : ℂ | ‖w‖ = 1} := isClosed_eq continuous_norm continuous_const
  intro h
  have h1 : (2 + 2 * I : ℂ) ∈ {w : ℂ | ‖w‖ = 1} :=
    closure_minimal (fun w hw => hw.1) hc h
  have h2 : ‖(2 + 2 * I : ℂ)‖ ^ 2 = 8 := by
    rw [Complex.sq_norm, normSq_apply]
    norm_num
  have h3 : ‖(2 + 2 * I : ℂ)‖ = 1 := h1
  rw [h3] at h2
  norm_num at h2

/-- At `±1` the real axis and the unit circle meet at a right angle. -/
theorem lineAngle_one_I_mul {e : ℂ} (he : e = 1 ∨ e = -1) : lineAngle 1 (I * e) = π / 2 := by
  rcases he with rfl | rfl
  · rw [mul_one, lineAngle_one_I]
  · simp [lineAngle]

/-- At each of the two generators the corner angle is `π`: two right angles. -/
theorem isCornerAngle_iff {e : ℂ} (he : e = 1 ∨ e = -1) {Θ : ℝ} :
    IsCornerAngle vieta alphaLines betaCurves (vieta ![e, 2 + 2 * I]) Θ ↔ Θ = π := by
  have hem : e ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rcases he with rfl | rfl
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
  have hsub0 : (⋃ j, betaCurves j) ⊆ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} ∪ {w : ℂ | w.re = 2} :=
    Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_right
      · exact Set.subset_union_left
  have hsub1 : (⋃ j, betaCurves j) ⊆ {w : ℂ | w.re = 2} ∪ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} :=
    Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_left
      · exact Set.subset_union_right
  have hre : (I * e / 1).im ≠ 0 := by
    rcases he with rfl | rfl <;> simp
  constructor
  · rintro ⟨p, ta, tb, hq, hk, rfl⟩
    obtain ⟨hp0, hp1⟩ := eq_of_vieta_eq (fun k => (hk k).1) hq
    obtain ⟨-, hta0, hta0', htb0, htb0'⟩ := hk 0
    obtain ⟨-, hta1, hta1', htb1, htb1'⟩ := hk 1
    rw [hp0] at hta0 htb0
    rw [hp1] at hta1 htb1
    obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists (c := 0)
      (by rcases he with rfl | rfl <;> simp)).1 hta0
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists (c := 2) (by simp)).1 hta1
    obtain ⟨s₀, hs₀⟩ := (isTangentVector_puncturedCircle_iff hem _).1
      (isTangentVector_of_union (isTangentVector_mono hsub0 htb0) hem
        (notMem_closure_vertical he))
    obtain ⟨s₁, hs₁⟩ := (isTangentVector_vertical_iff_exists (c := 2) (by simp)).1
      (isTangentVector_of_union (isTangentVector_mono hsub1 htb1) (by simp)
        notMem_closure_puncturedCircle)
    have hr₀' : r₀ ≠ 0 := by
      rintro rfl
      exact hta0' (by rw [hr₀]; simp)
    have hr₁' : r₁ ≠ 0 := by
      rintro rfl
      exact hta1' (by rw [hr₁]; simp)
    have hs₀' : s₀ ≠ 0 := by
      rintro rfl
      exact htb0' (by rw [hs₀]; simp)
    have hs₁' : s₁ ≠ 0 := by
      rintro rfl
      exact htb1' (by rw [hs₁]; simp)
    rw [Fin.sum_univ_two, hr₀, hr₁, hs₀, hs₁, lineAngle_real_mul hre hr₀' hs₀',
      lineAngle_real_mul (by simp) hr₁' hs₁', lineAngle_one_I_mul he, lineAngle_one_I]
    ring
  · rintro rfl
    refine ⟨![e, 2 + 2 * I], ![1, 1], ![I * e, I], rfl, ?_, ?_⟩
    · intro k
      fin_cases k
      · refine ⟨by rcases he with rfl | rfl <;> simp, ?_, one_ne_zero, ?_, ?_⟩
        · exact (isTangentVector_horizontal_iff_exists (c := 0)
            (by rcases he with rfl | rfl <;> simp)).2 ⟨1, by simp⟩
        · exact isTangentVector_mono (Set.subset_iUnion betaCurves 1)
            ((isTangentVector_puncturedCircle_iff hem _).2 ⟨1, by simp⟩)
        · rcases he with rfl | rfl <;> simp
      · refine ⟨by simp, ?_, one_ne_zero, ?_, I_ne_zero⟩
        · exact (isTangentVector_horizontal_iff_exists (c := 2) (by simp)).2 ⟨1, by simp⟩
        · exact isTangentVector_mono (Set.subset_iUnion betaCurves 0)
            ((isTangentVector_vertical_iff_exists (c := 2) (by simp)).2 ⟨1, by simp⟩)
    · rw [Fin.sum_univ_two]
      change π = lineAngle 1 (I * e) + lineAngle 1 I
      rw [lineAngle_one_I_mul he, lineAngle_one_I]
      ring

/-- At a generator `{e, 2 + 2i}` the two angle functions differ by `π (1 - e)`. -/
theorem angleβ_sub_angleα {e : ℂ} (he : e = 1 ∨ e = -1) :
    angleβ (vieta ![e, 2 + 2 * I]) - angleα (vieta ![e, 2 + 2 * I]) = π - π * e.re := by
  have hroot : root (vieta ![e, 2 + 2 * I]) = e := by
    rw [vieta_swap]
    exact root_vieta (P := ![2 + 2 * I, e]) (by rcases he with rfl | rfl <;> norm_num)
  have hdisc : disc (vieta ![e, 2 + 2 * I]) = (e - (2 + 2 * I)) ^ 2 := disc_vieta _
  have him : 0 < (disc (vieta ![e, 2 + 2 * I])).im := by
    rw [hdisc]
    rcases he with rfl | rfl <;> norm_num [sq]
  rw [angleβ, angleα, hroot, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  rcases he with rfl | rfl
  · rw [mul_one, Complex.arg_neg_I]
    simp
    ring
  · rw [show -I * -1 = I by ring, Complex.arg_I]
    simp
    ring

/-- Along the boundary of a Whitney disk between the two tori, from the generator
`{ex, 2 + 2i}` to the generator `{ey, 2 + 2i}`, the disk has Maslov index `μ` exactly when
`2 μ = ey - ex`, whatever the trivialisation. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk {ex ey : ℂ} (hex : ex = 1 ∨ ex = -1)
    (hey : ey = 1 ∨ ey = -1) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta alphaLines) (torus.model vieta betaCurves)
      (vieta ![ex, 2 + 2 * I]) (vieta ![ey, 2 + 2 * I]) U) {μ : ℤ} :
    HasMaslovIndex vieta alphaLines betaCurves (vieta ![ex, 2 + 2 * I])
      (vieta ![ey, 2 + 2 * I]) U μ ↔ 2 * (μ : ℝ) = ey.re - ex.re := by
  obtain ⟨hUx, hUy, hUα, hUβ⟩ := hU
  have hcont : Continuous fun t => U (circlePt t) := U.continuous.comp continuous_circlePt
  -- the pairs of points over the two boundary arcs
  have hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), ∃ P : Fin 2 → ℂ,
      (∀ k, P k ∈ alphaLines k) ∧ vieta P = U (circlePt t) := fun t ht =>
    hUα (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  have hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), ∃ P : Fin 2 → ℂ,
      (∀ k, P k ∈ betaCurves k) ∧ vieta P = U (circlePt t) := fun t ht =>
    hUβ (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  -- the two angle functions are continuous along the arcs
  have hgα : ContinuousOn (fun t => angleα (U (circlePt t))) (Set.Icc (-(π / 2)) (π / 2)) := by
    intro t ht
    obtain ⟨P, hP, hPt⟩ := hα t ht
    have h := continuousAt_angleα hP
    rw [hPt] at h
    exact (ContinuousAt.comp (f := fun t => U (circlePt t)) (g := angleα) h
      hcont.continuousAt).continuousWithinAt
  have hgβ : ContinuousOn (fun t => angleβ (U (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) := by
    intro t ht
    obtain ⟨P, hP, hPt⟩ := hβ t ht
    have h := continuousAt_angleβ hP
    rw [hPt] at h
    exact (ContinuousAt.comp (f := fun t => U (circlePt t)) (g := angleβ) h
      hcont.continuousAt).continuousWithinAt
  -- the ends
  have e1 : U (circlePt (-(π / 2))) = vieta ![ex, 2 + 2 * I] :=
    hUx _ coe_circlePt_neg_pi_div_two
  have e2 : U (circlePt (π / 2)) = vieta ![ey, 2 + 2 * I] := hUy _ coe_circlePt_pi_div_two
  have e3 : U (circlePt (3 * π / 2)) = vieta ![ex, 2 + 2 * I] :=
    hUx _ coe_circlePt_three_pi_div_two
  have hsum : (angleα (U (circlePt (π / 2))) - angleα (U (circlePt (-(π / 2))))) +
      (angleβ (U (circlePt (3 * π / 2))) - angleβ (U (circlePt (π / 2)))) =
        π * (ey.re - ex.re) := by
    rw [e1, e2, e3]
    linarith [angleβ_sub_angleα hex, angleβ_sub_angleα hey]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h hgα hgβ
      (fun t ht P τ hP hτ => by
        obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists (c := 0)
          (forall_mem_alpha_iff.1 fun k => (hτ k).1).1).1 (hτ 0).2
        obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists (c := 2)
          (forall_mem_alpha_iff.1 fun k => (hτ k).1).2).1 (hτ 1).2
        refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
        rw [hr₀, hr₁, mul_one, mul_one, ← hP]
        exact sq_eq_alpha r₀ r₁)
      (fun t ht P τ hP hτ => by
        have hPb : ∀ k, P k ∈ betaCurves k := fun k => (hτ k).1
        obtain ⟨r₀, hr₀⟩ := (isTangentVector_vertical_iff_exists (c := 2)
          (forall_mem_beta_iff.1 hPb).1).1 (hτ 0).2
        obtain ⟨r₁, hr₁⟩ := (isTangentVector_puncturedCircle_iff
          (forall_mem_beta_iff.1 hPb).2 _).1 (hτ 1).2
        refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
        rw [hr₀, hr₁, ← hP]
        exact sq_eq_beta hPb r₀ r₁)
      (fun Θ hΘ => (isCornerAngle_iff hex).1 hΘ) (fun Θ hΘ => (isCornerAngle_iff hey).1 hΘ)
    rw [hsum] at key
    have h2 : π * (2 * (μ : ℝ)) = π * (ey.re - ex.re) := by linarith
    exact mul_left_cancel₀ hpi.ne' h2
  · intro h
    choose! Pα hPα using hα
    choose! Pβ hPβ using hβ
    refine hasMaslovIndex_of (Pα := Pα) (τα := fun _ _ => 1) (Pβ := Pβ)
      (τβ := fun t => ![I, I * Pβ t 1]) hgα hgβ (fun t ht => ?_) (fun t ht => ?_)
      ((isCornerAngle_iff hex).2 rfl) ((isCornerAngle_iff hey).2 rfl) ?_
    · obtain ⟨hP, hPt⟩ := hPα t ht
      refine ⟨hPt, fun k => ⟨hP k, ?_⟩, (1 * 1) ^ 2 * ‖disc (vieta (Pα t))‖, ?_, ?_⟩
      · fin_cases k
        · exact (isTangentVector_horizontal_iff_exists (c := 0)
            (forall_mem_alpha_iff.1 hP).1).2 ⟨1, by simp⟩
        · exact (isTangentVector_horizontal_iff_exists (c := 2)
            (forall_mem_alpha_iff.1 hP).2).2 ⟨1, by simp⟩
      · have := slitPlane_ne_zero (neg_disc_mem_slitPlane hP)
        have h0 : disc (vieta (Pα t)) ≠ 0 := fun h0 => this (by rw [h0, neg_zero])
        have := norm_pos_iff.2 h0
        positivity
      · have := sq_eq_alpha (P := Pα t) 1 1
        rw [← hPt]
        simpa using this
    · obtain ⟨hP, hPt⟩ := hPβ t ht
      refine ⟨hPt, fun k => ⟨hP k, ?_⟩, (1 * 1) ^ 2 * ‖disc (vieta (Pβ t))‖, ?_, ?_⟩
      · fin_cases k
        · exact (isTangentVector_vertical_iff_exists (c := 2)
            (forall_mem_beta_iff.1 hP).1).2 ⟨1, by simp⟩
        · exact (isTangentVector_puncturedCircle_iff (forall_mem_beta_iff.1 hP).2 _).2
            ⟨1, by simp⟩
      · have := norm_pos_iff.2 (slitPlane_ne_zero (disc_mem_slitPlane hP))
        positivity
      · have := sq_eq_beta hP 1 1
        rw [← hPt]
        simpa using this
    · rw [hsum]
      have : (2 * (μ : ℝ)) = ey.re - ex.re := h
      rw [← this]
      ring

/-- Every Whitney disk from `{-1, 2 + 2i}` to `{1, 2 + 2i}` has Maslov index one, and no other
Maslov index. -/
theorem hasMaslovIndex_iff_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta alphaLines) (torus.model vieta betaCurves)
      (vieta ![-1, 2 + 2 * I]) (vieta ![1, 2 + 2 * I]) U) {μ : ℤ} :
    HasMaslovIndex vieta alphaLines betaCurves (vieta ![-1, 2 + 2 * I])
      (vieta ![1, 2 + 2 * I]) U μ ↔ μ = 1 := by
  have hre : (1 : ℂ).re - (-1 : ℂ).re = 2 := by
    rw [neg_re, one_re]
    norm_num
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inr rfl) (Or.inl rfl) hU, hre]
  constructor
  · intro h
    have h2 : (μ : ℝ) = 1 := by linarith
    exact_mod_cast h2
  · rintro rfl
    norm_num

/-- Every Whitney disk from `{1, 2 + 2i}` to `{-1, 2 + 2i}` has Maslov index minus one, and no
other Maslov index. -/
theorem hasMaslovIndex_iff_neg_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta alphaLines) (torus.model vieta betaCurves)
      (vieta ![1, 2 + 2 * I]) (vieta ![-1, 2 + 2 * I]) U) {μ : ℤ} :
    HasMaslovIndex vieta alphaLines betaCurves (vieta ![1, 2 + 2 * I])
      (vieta ![-1, 2 + 2 * I]) U μ ↔ μ = -1 := by
  have hre : (-1 : ℂ).re - (1 : ℂ).re = -2 := by
    rw [neg_re, one_re]
    norm_num
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inr rfl) hU, hre]
  constructor
  · intro h
    have h2 : (μ : ℝ) = -1 := by linarith
    exact_mod_cast h2
  · rintro rfl
    norm_num

/-- Every Whitney disk from one of the two generators to itself has Maslov index zero, and no
other Maslov index. -/
theorem hasMaslovIndex_iff_zero_of_isWhitneyDisk {e : ℂ} (he : e = 1 ∨ e = -1)
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta alphaLines) (torus.model vieta betaCurves)
      (vieta ![e, 2 + 2 * I]) (vieta ![e, 2 + 2 * I]) U) {μ : ℤ} :
    HasMaslovIndex vieta alphaLines betaCurves (vieta ![e, 2 + 2 * I])
      (vieta ![e, 2 + 2 * I]) U μ ↔ μ = 0 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk he he hU, sub_self]
  constructor
  · intro h
    have h2 : (μ : ℝ) = 0 := by linarith
    exact_mod_cast h2
  · rintro rfl
    norm_num

/-! #### The generators -/

/-- Two pairs with the same sum and the same product are equal up to order. -/
theorem eq_or_eq_of_vieta_eq {P Q : Fin 2 → ℂ} (h : vieta P = vieta Q) :
    (P 0 = Q 0 ∧ P 1 = Q 1) ∨ (P 0 = Q 1 ∧ P 1 = Q 0) := by
  have h0 : P 0 + P 1 = Q 0 + Q 1 := congrFun h 0
  have h1 : P 0 * P 1 = Q 0 * Q 1 := congrFun h 1
  have h2 : (P 0 - Q 0) * (P 0 - Q 1) = 0 := by linear_combination P 0 * h0 - h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : P 0 = Q 0 := sub_eq_zero.1 h3
    exact Or.inl ⟨h4, by rw [h4] at h0; exact add_left_cancel h0⟩
  · have h4 : P 0 = Q 1 := sub_eq_zero.1 h3
    exact Or.inr ⟨h4, by rw [h4, add_comm] at h0; exact add_right_cancel h0⟩

/-- The two tori meet in exactly two points: the unordered pairs `{1, 2 + 2i}` and
`{-1, 2 + 2i}`. -/
theorem torus_alphaLines_inter_torus_betaCurves :
    torus.model vieta alphaLines ∩ torus.model vieta betaCurves =
      {vieta ![1, 2 + 2 * I], vieta ![-1, 2 + 2 * I]} := by
  ext x
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, Q, hQ, hPQ⟩
    obtain ⟨hP0, hP1⟩ := forall_mem_alpha_iff.1 hP
    obtain ⟨hQ0, hQ1, -⟩ := forall_mem_beta_iff.1 hQ
    rcases eq_or_eq_of_vieta_eq hPQ with ⟨-, h1⟩ | ⟨h0, h1⟩
    · exfalso
      have h2 : |(Q 1).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hQ1.le
      rw [h1, hP1] at h2
      norm_num at h2
    · have him : (Q 1).im = 0 := by rw [h1, hP0]
      have hre : ((Q 1).re - 1) * ((Q 1).re + 1) = 0 := by
        have h3 := Complex.sq_norm (Q 1)
        rw [hQ1, normSq_apply, him] at h3
        linarith
      have hQ0' : Q 0 = 2 + 2 * I := by
        apply Complex.ext
        · simpa using hQ0
        · rw [h0]
          simpa using hP1
      have hP' : P = ![Q 1, 2 + 2 * I] := by
        funext k
        fin_cases k
        · exact h1.symm
        · exact h0.symm.trans hQ0'
      rw [hP']
      rcases mul_eq_zero.1 hre with h5 | h5
      · left
        congr 2
        exact Complex.ext (by simpa using sub_eq_zero.1 h5) (by simpa using him)
      · right
        rw [Set.mem_singleton_iff]
        congr 2
        exact Complex.ext (by simp; linarith) (by simpa using him)
  · rintro (rfl | rfl)
    · exact ⟨⟨![1, 2 + 2 * I], forall_mem_alpha_iff.2 (by simp), rfl⟩,
        ![2 + 2 * I, 1], forall_mem_beta_iff.2 ⟨by simp, by simp, fun h => by
          simpa using congrArg Complex.re h⟩, vieta_swap _ _⟩
    · exact ⟨⟨![-1, 2 + 2 * I], forall_mem_alpha_iff.2 (by simp), rfl⟩,
        ![2 + 2 * I, -1], forall_mem_beta_iff.2 ⟨by simp, by simp, fun h => by
          simpa using congrArg Complex.re h⟩, vieta_swap _ _⟩

/-! ### Disks made of a disk of the plane and a point -/

/-- The disk of the symmetric square made of a disk `u` of the plane and a fixed point `c`: it
sends `z` to the unordered pair `{u z, c}`. -/
def pairDisk (u : C(closedBall (0 : ℂ) 1, ℂ)) (c : ℂ) : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ) :=
  ⟨fun z => vieta ![u z, c], continuous_pi fun k => by
    fin_cases k
    · exact u.continuous.add continuous_const
    · exact u.continuous.mul continuous_const⟩

/-- The value of the disk at `z` is the unordered pair `{u z, c}`. -/
theorem pairDisk_apply (u : C(closedBall (0 : ℂ) 1, ℂ)) (c : ℂ) (z : closedBall (0 : ℂ) 1) :
    pairDisk u c z = vieta ![u z, c] :=
  rfl

/-- A Whitney disk of the plane between `A` and `B` and a point `c` on two further curves `A'`
and `B'` make a Whitney disk of the symmetric square, between the torus of `A`, `A'` and the
torus of `B'`, `B`. -/
theorem isWhitneyDisk_pairDisk {A B A' B' : Set ℂ} {x y c : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk A B x y u) (hA : c ∈ A') (hB : c ∈ B') :
    IsWhitneyDisk (torus.model vieta ![A, A']) (torus.model vieta ![B', B]) (vieta ![x, c]) (vieta ![y, c])
      (pairDisk u c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · rw [pairDisk_apply, h1 z hz]
  · rw [pairDisk_apply, h2 z hz]
  · exact ⟨![u z, c], fun k => by
      fin_cases k
      · exact h3 z hn hre
      · exact hA, rfl⟩
  · exact ⟨![c, u z], fun k => by
      fin_cases k
      · exact hB
      · exact h4 z hn hre, vieta_swap _ _⟩

/-- A disk in `ℂ^d` whose extension is complex differentiable in the open unit disk is
holomorphic for the standard complex structure, multiplication by `i`. -/
theorem isHolomorphicDisk_of_differentiableOn {d : ℕ} {U : C(closedBall (0 : ℂ) 1, Fin d → ℂ)}
    (h : DifferentiableOn ℂ (diskExtension U) (ball 0 1)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) U := by
  refine ⟨contMDiffOn_iff_contDiffOn.2 ((h.contDiffOn isOpen_ball).restrict_scalars ℝ),
    fun z hz => ?_⟩
  have hd : DifferentiableAt ℂ (diskExtension U) z := h.differentiableAt (isOpen_ball.mem_nhds hz)
  have hf : fderiv ℝ (diskExtension U) z = (fderiv ℂ (diskExtension U) z).restrictScalars ℝ :=
    hd.fderiv_restrictScalars ℝ
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (diskExtension U) z I = I • fderiv ℝ (diskExtension U) z 1
  rw [hf]
  change fderiv ℂ (diskExtension U) z I = I • fderiv ℂ (diskExtension U) z 1
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The disk made of a disk of the plane that is complex differentiable in the open unit disk
and of a point is holomorphic for the standard complex structure of `ℂ²`. -/
theorem isHolomorphicDisk_pairDisk {u : C(closedBall (0 : ℂ) 1, ℂ)} (c : ℂ)
    (hu : DifferentiableOn ℂ (diskExtension u) (ball 0 1)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin 2 → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))) (pairDisk u c) := by
  refine isHolomorphicDisk_of_differentiableOn ?_
  have hext : diskExtension (pairDisk u c) = fun z => vieta ![diskExtension u z, c] := by
    funext z
    unfold diskExtension
    split_ifs <;> rfl
  rw [hext, differentiableOn_pi]
  intro k
  fin_cases k
  · exact hu.add (differentiableOn_const c)
  · exact hu.mul (differentiableOn_const c)

/-- The conformal map of the disk onto the upper half disk and the point `2 + 2i` make a
Whitney disk of the symmetric square from `{-1, 2 + 2i}` to `{1, 2 + 2i}`. -/
theorem isWhitneyDisk_pairDisk_bigonDisk :
    IsWhitneyDisk (torus.model vieta alphaLines) (torus.model vieta betaCurves) (vieta ![-1, 2 + 2 * I])
      (vieta ![1, 2 + 2 * I]) (pairDisk bigonDisk (2 + 2 * I)) :=
  isWhitneyDisk_pairDisk isWhitneyDisk_bigonDisk_punctured (A' := {w : ℂ | w.im = 2})
    (B' := {w : ℂ | w.re = 2}) (by simp) (by simp)

/-- It is holomorphic for the standard complex structure of `ℂ²`. -/
theorem isHolomorphicDisk_pairDisk_bigonDisk :
    IsHolomorphicDisk 𝓘(ℝ, Fin 2 → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))) (pairDisk bigonDisk (2 + 2 * I)) :=
  isHolomorphicDisk_pairDisk _ differentiableOn_diskExtension_bigonDisk

end VietaModel

end HeegaardFloer
