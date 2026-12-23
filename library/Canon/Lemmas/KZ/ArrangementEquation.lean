import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZAssociator.Solutions
import Canon.Lemmas.KZ.WordCoeff
import Canon.Lemmas.RingTheory.FreeAlgebraGraded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Calculus for the Knizhnik–Zamolodchikov equation of an arrangement of hyperplanes

Lemmas on functions of several complex variables with values in a graded completion, which are
differentiated degree by degree and after every linear functional:

* an affine-linear function has its linear part as differential, and a function of one variable
  that is differentiable degree by degree can be composed with a scalar function of several
  variables (`KZ.hasFDerivAt_affineMap`, `KZ.hasFDerivAt_comp_of_dHasDerivAt`);
* the function `exp (log L · a)`, for an affine-linear function `L` and an element `a` of degree
  `1`, has the logarithmic differential `a dL / L` (`KZ.hasFDerivAt_component_exp_log`);
* a differential equation `dI = ∑ⱼ Sⱼ Tⱼ` passes to the products of `I` with a constant series
  (`KZ.hasFDerivAt_component_mul_const`, `KZ.hasFDerivAt_component_const_mul`);
* for the series in two noncommuting variables, the differential after every functional is the
  derivative of every word coefficient (`KZ.hasFDerivAt_iff_hasDerivAt_wordCoeff`).
-/

namespace KZ

open KZAssociator

section General

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A series whose terms of degree other than `1` vanish is its term of degree `1`. -/
theorem eq_ofHomogeneous_one {c : GradedCompletion 𝒜}
    (hc : ∀ d, d ≠ 1 → GradedCompletion.component 𝒜 d c = 0) :
    c = GradedCompletion.ofHomogeneous 𝒜 1
      ⟨GradedCompletion.component 𝒜 1 c, GradedCompletion.component_mem 1 c⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs with h
  · rw [h]
  · exact hc d h

/-- The constant term of `exp (t a)`, for `a` homogeneous of degree `1`, is `1`. -/
theorem component_zero_exp_smul {a : GradedCompletion 𝒜}
    (ha : ∀ d, d ≠ 1 → GradedCompletion.component 𝒜 d a = 0) (t : ℂ) :
    GradedCompletion.component 𝒜 0 (GradedCompletion.exp (t • a)) = 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : 𝒜 1, a = GradedCompletion.ofHomogeneous 𝒜 1 b :=
    ⟨_, eq_ofHomogeneous_one ha⟩
  rw [← expS_eq_exp, component_zero_expS]

/-- The term of degree `1` of `exp (t a)`, for `a` homogeneous of degree `1`, is `t a`. -/
theorem component_one_exp_smul {a : GradedCompletion 𝒜}
    (ha : ∀ d, d ≠ 1 → GradedCompletion.component 𝒜 d a = 0) (t : ℂ) :
    GradedCompletion.component 𝒜 1 (GradedCompletion.exp (t • a)) =
      t • GradedCompletion.component 𝒜 1 a := by
  obtain ⟨b, rfl⟩ : ∃ b : 𝒜 1, a = GradedCompletion.ofHomogeneous 𝒜 1 b :=
    ⟨_, eq_ofHomogeneous_one ha⟩
  rw [← expS_eq_exp, component_one_expS, GradedCompletion.component_ofHomogeneous_self]

/-- An affine-linear function on `ℂⁿ` is differentiable, and its differential at every point is
its linear part. -/
theorem hasFDerivAt_affineMap {n : ℕ} (L : (Fin n → ℂ) →ᵃ[ℂ] ℂ) (z : Fin n → ℂ) :
    HasFDerivAt (fun y => L y) (LinearMap.toContinuousLinearMap L.linear) z := by
  have h : (fun y => L y) = fun y => LinearMap.toContinuousLinearMap L.linear y + L 0 := by
    funext y
    rw [LinearMap.coe_toContinuousLinearMap']
    exact congrFun (AffineMap.decomp L) y
  rw [h]
  exact (LinearMap.toContinuousLinearMap L.linear).hasFDerivAt.add_const _

/-- Chain rule: a function of one complex variable with values in a graded completion,
differentiable degree by degree, composed with a differentiable scalar function of several
variables. -/
theorem hasFDerivAt_comp_of_dHasDerivAt {F : ℂ → GradedCompletion 𝒜} {F' : GradedCompletion 𝒜}
    {h : E → ℂ} {h' : E →L[ℂ] ℂ} {z : E} (hF : DHasDerivAt 𝒜 F F' (h z))
    (hh : HasFDerivAt h h' z) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (F (h y))))
      (φ (GradedCompletion.component 𝒜 d F') • h') z :=
  HasDerivAt.comp_hasFDerivAt z (hF d φ) hh

/-- The function `L ^ a = exp (log L · a)`, for an affine-linear function `L` on `ℂⁿ` and an
element `a` of degree `1`, has the logarithmic differential `a dL / L` where `L` takes its
values off the negative real axis and zero. -/
theorem hasFDerivAt_component_exp_log {n : ℕ} (L : (Fin n → ℂ) →ᵃ[ℂ] ℂ) (a : 𝒜 1)
    {z : Fin n → ℂ} (hz : L z ∈ Complex.slitPlane) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d
        (GradedCompletion.exp (Complex.log (L y) • GradedCompletion.ofHomogeneous 𝒜 1 a))))
      ((φ (GradedCompletion.component 𝒜 d (GradedCompletion.ofHomogeneous 𝒜 1 a *
          GradedCompletion.exp (Complex.log (L z) • GradedCompletion.ofHomogeneous 𝒜 1 a))) /
        L z) • LinearMap.toContinuousLinearMap L.linear) z := by
  have h1 : DHasDerivAt 𝒜 (fun t : ℂ => expS a (Complex.log t))
      ((L z)⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * expS a (Complex.log (L z)))) (L z) :=
    dHasDerivAt_expS a (Complex.hasStrictDerivAt_log hz).hasDerivAt
  have h2 := hasFDerivAt_comp_of_dHasDerivAt h1 (hasFDerivAt_affineMap L z) d φ
  simp only [expS_eq_exp] at h2
  rw [map_smul, map_smul, smul_eq_mul, inv_mul_eq_div] at h2
  exact h2

/-- The function zero satisfies every equation `dI = ∑ⱼ (cⱼ I / bⱼ) Tⱼ`. -/
theorem hasFDerivAt_zero_sum {p : ℕ} (φ : Module.Dual ℂ A) (d : ℕ)
    (c : Fin p → GradedCompletion 𝒜) (b : Fin p → ℂ) (T : Fin p → E →L[ℂ] ℂ) (z : E) :
    HasFDerivAt (fun _ : E => φ (GradedCompletion.component 𝒜 d (0 : GradedCompletion 𝒜)))
      (∑ j, (φ (GradedCompletion.component 𝒜 d (c j * 0)) / b j) • T j) z := by
  simp only [mul_zero, map_zero, zero_div]
  exact (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) z).congr_fderiv
    (Finset.sum_eq_zero fun j _ => zero_smul ℂ (T j)).symm

/-- If the differential of a function `I` with values in a graded completion is
`∑ⱼ Sⱼ Tⱼ`, for series `Sⱼ` and scalar forms `Tⱼ`, then the differential of `I C`, for a constant
series `C`, is `∑ⱼ (Sⱼ C) Tⱼ`. -/
theorem hasFDerivAt_component_mul_const {p : ℕ} {I : E → GradedCompletion 𝒜}
    {S : Fin p → GradedCompletion 𝒜} {T : Fin p → E →L[ℂ] ℂ} {z : E}
    (h : ∀ (d : ℕ) (φ : Module.Dual ℂ A),
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (I y)))
        (∑ j, φ (GradedCompletion.component 𝒜 d (S j)) • T j) z)
    (C : GradedCompletion 𝒜) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (I y * C)))
      (∑ j, φ (GradedCompletion.component 𝒜 d (S j * C)) • T j) z := by
  simp only [GradedCompletion.component_mul, map_sum]
  have h3 : ∀ x ∈ Finset.antidiagonal d,
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 x.1 (I y) *
          GradedCompletion.component 𝒜 x.2 C))
        (∑ j, φ (GradedCompletion.component 𝒜 x.1 (S j) *
          GradedCompletion.component 𝒜 x.2 C) • T j) z := fun x _ =>
    h x.1 (φ.comp (LinearMap.mulRight ℂ (GradedCompletion.component 𝒜 x.2 C)))
  have h4 := HasFDerivAt.fun_sum h3
  rw [Finset.sum_comm] at h4
  simp only [← Finset.sum_smul] at h4
  exact h4

/-- If the differential of a function `I` with values in a graded completion is
`∑ⱼ Sⱼ Tⱼ`, for series `Sⱼ` and scalar forms `Tⱼ`, then the differential of `C I`, for a constant
series `C`, is `∑ⱼ (C Sⱼ) Tⱼ`. -/
theorem hasFDerivAt_component_const_mul {p : ℕ} {I : E → GradedCompletion 𝒜}
    {S : Fin p → GradedCompletion 𝒜} {T : Fin p → E →L[ℂ] ℂ} {z : E}
    (h : ∀ (d : ℕ) (φ : Module.Dual ℂ A),
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (I y)))
        (∑ j, φ (GradedCompletion.component 𝒜 d (S j)) • T j) z)
    (C : GradedCompletion 𝒜) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 d (C * I y)))
      (∑ j, φ (GradedCompletion.component 𝒜 d (C * S j)) • T j) z := by
  simp only [GradedCompletion.component_mul, map_sum]
  have h3 : ∀ x ∈ Finset.antidiagonal d,
      HasFDerivAt (fun y => φ (GradedCompletion.component 𝒜 x.1 C *
          GradedCompletion.component 𝒜 x.2 (I y)))
        (∑ j, φ (GradedCompletion.component 𝒜 x.1 C *
          GradedCompletion.component 𝒜 x.2 (S j)) • T j) z := fun x _ =>
    h x.2 (φ.comp (LinearMap.mulLeft ℂ (GradedCompletion.component 𝒜 x.1 C)))
  have h4 := HasFDerivAt.fun_sum h3
  rw [Finset.sum_comm] at h4
  simp only [← Finset.sum_smul] at h4
  exact h4

end General

section Free

/-- The variable of index `i` is the letter `i`, in degree `1`. -/
theorem gen_eq_ofHomogeneous_letter (i : Fin 2) :
    gen i = GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (letter i) :=
  rfl

/-- The coefficient of a word is a linear functional of the term whose degree is the length of
the word. -/
theorem wordCoeff_eq_coord (w : FreeMonoid (Fin 2))
    (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
    wordCoeff w x = (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord w
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) w.length x) :=
  rfl

/-- The constant term of `exp (t A)` is `1`. -/
theorem wordCoeff_one_exp_smul_gen (i : Fin 2) (t : ℂ) :
    wordCoeff 1 (GradedCompletion.exp (t • gen i)) = 1 := by
  have hone : (1 : FreeAlgebra ℂ (Fin 2)) = FreeAlgebra.basisFreeMonoid ℂ (Fin 2) 1 := by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_one]
  rw [gen_eq_ofHomogeneous_letter, ← expS_eq_exp, wordCoeff, FreeMonoid.length_one,
    component_zero_expS, hone, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The coefficient of the one-letter word `A` in `exp (t A)` is `t`. -/
theorem wordCoeff_of_exp_smul_gen (i : Fin 2) (t : ℂ) :
    wordCoeff (FreeMonoid.of i) (GradedCompletion.exp (t • gen i)) = t := by
  have hi : (FreeAlgebra.ι ℂ i : FreeAlgebra ℂ (Fin 2)) =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of i) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [gen_eq_ofHomogeneous_letter, ← expS_eq_exp, wordCoeff, FreeMonoid.length_of,
    component_one_expS]
  change (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (t • FreeAlgebra.ι ℂ i) (FreeMonoid.of i) = t
  rw [hi, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- The coefficient of the one-letter word `A` in `A exp (t A)` is `1`. -/
theorem wordCoeff_of_gen_mul_exp_smul_gen (i : Fin 2) (t : ℂ) :
    wordCoeff (FreeMonoid.of i) (gen i * GradedCompletion.exp (t • gen i)) = 1 := by
  have h := wordCoeff_of_mul_gen_mul i i 1 (GradedCompletion.exp (t • gen i))
  rwa [mul_one, if_pos rfl, wordCoeff_one_exp_smul_gen] at h

/-- For an affine-linear function `L` on `ℂ¹` and a variable `A`, the coefficient of the
one-letter word `A` in `exp (log L · A)`, which is `log L`, has the differential `dL / L` where
`L` takes its values off the negative real axis and zero. -/
theorem hasFDerivAt_wordCoeff_exp_log (L : (Fin 1 → ℂ) →ᵃ[ℂ] ℂ) (i : Fin 2) {z : Fin 1 → ℂ}
    (hz : L z ∈ Complex.slitPlane) :
    HasFDerivAt
      (fun y => wordCoeff (FreeMonoid.of i) (GradedCompletion.exp (Complex.log (L y) • gen i)))
      ((L z)⁻¹ • LinearMap.toContinuousLinearMap L.linear) z := by
  have h := hasFDerivAt_component_exp_log L (letter i) hz 1
    ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord (FreeMonoid.of i))
  have h1 : (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord (FreeMonoid.of i)
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1
        (GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (letter i) *
          GradedCompletion.exp (Complex.log (L z) •
            GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 (letter i)))) = 1 :=
    wordCoeff_of_gen_mul_exp_smul_gen i (Complex.log (L z))
  rw [h1, one_div] at h
  exact h

/-- For a function `G` of one complex variable with values in the series in two noncommuting
variables, read as a function on `ℂ¹`: every linear functional of every term of `G` has the
differential given by the series `S` and the coordinate form exactly when every word coefficient
of `G` has as derivative the coefficient of the same word in `S`. -/
theorem hasFDerivAt_iff_hasDerivAt_wordCoeff
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    {S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} {T : (Fin 1 → ℂ) →L[ℂ] ℂ}
    (hT : ∀ y, T y = y 0) {z : Fin 1 → ℂ} :
    (∀ (d : ℕ) (φ : Module.Dual ℂ (FreeAlgebra ℂ (Fin 2))),
      HasFDerivAt (fun y : Fin 1 → ℂ => φ (GradedCompletion.component
          (FreeAlgebra.gradedPart ℂ (Fin 2)) d (G (y 0))))
        (φ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d S) • T) z) ↔
      ∀ w : FreeMonoid (Fin 2),
        HasDerivAt (fun t => wordCoeff w (G t)) (wordCoeff w S) (z 0) := by
  constructor
  · intro h w
    have h1 := h w.length ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord w)
    have hc : HasDerivAt (fun t : ℂ => (fun _ : Fin 1 => t)) (fun _ => 1) (z 0) :=
      hasDerivAt_pi.2 fun _ => hasDerivAt_id _
    have hz : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Subsingleton.elim i 0]
    rw [← hz] at h1
    have h2 := HasFDerivAt.comp_hasDerivAt (z 0) h1 hc
    rw [FunLike.coe_smul, Pi.smul_apply, hT, smul_eq_mul, mul_one] at h2
    exact h2
  · intro h d φ
    have h1 : DHasDerivAt (FreeAlgebra.gradedPart ℂ (Fin 2)) G S (z 0) := dHasDerivAt_of_repr h
    have h2 : HasFDerivAt (fun y : Fin 1 → ℂ => y 0) T z := by
      have e : (fun y : Fin 1 → ℂ => y 0) = T := funext fun y => (hT y).symm
      rw [e]
      exact T.hasFDerivAt
    exact hasFDerivAt_comp_of_dHasDerivAt (h := fun y : Fin 1 → ℂ => y 0) h1 h2 d φ

end Free

end KZ
