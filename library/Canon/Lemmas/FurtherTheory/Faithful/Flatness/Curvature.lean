/-
The curvature of Hitchin's connection in a ring with derivations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Frame
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Algebra
import Mathlib.Analysis.Complex.Basic

/-!
# The curvature of Hitchin's connection in a ring with derivations

The functions on a family of Kähler manifolds with one symplectic form form a ring with the
derivations of a frame and the derivations `σ` in the directions of the parameters.  Hitchin's
connection along `σ` is `σ` plus an operator of second order along the fibres.

## Main definitions

* `FurtherTheory.Faithful.HitchinFrame`: the line bundle and the density in holomorphic coordinates.
-/

noncomputable section

namespace FurtherTheory.Faithful

open Finset Matrix

variable {A κ ι : Type*} [CommRing A] [Algebra ℂ A] [Fintype κ] [DecidableEq κ] [Fintype ι]
  [DecidableEq ι]

/-- The operator of second order as a divergence. -/
theorem HolomorphicCoordinates.secondOrder_eq_sum (Z : HolomorphicCoordinates ℂ A ι) (β η : ι → A)
    (G : ι → ι → A) (F : A) : Z.secondOrder (β + η) β G F =
      ∑ a, (Z.del a (∑ b, G a b * (Z.del b F + β b * F)) +
        (β a + η a) * ∑ b, G a b * (Z.del b F + β b * F)) := by
  rw [secondOrder_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

theorem HolomorphicCoordinates.secondOrder_smul (Z : HolomorphicCoordinates ℂ A ι) (α β : ι → A)
    (r : ℂ) (G : ι → ι → A) (F : A) :
    Z.secondOrder α β (fun a b => r • G a b) F = r • Z.secondOrder α β G F := by
  simp only [secondOrder_apply, smul_mul_assoc, mul_smul_comm, Derivation.map_smul, ← smul_add,
    ← Finset.smul_sum]

/-- The symbol of the operator of second order. -/
theorem HolomorphicCoordinates.secondOrder_symbol (Z : HolomorphicCoordinates ℂ A ι) (α β : ι → A)
    {G : ι → ι → A} (hG : ∀ a b, G a b = G b a) (a b : ι) (F : A) :
    Z.secondOrder α β G (Z.z a * (Z.z b * F)) - Z.z a * Z.secondOrder α β G (Z.z b * F) -
        Z.z b * (Z.secondOrder α β G (Z.z a * F) - Z.z a * Z.secondOrder α β G F) =
      (2 : ℂ) • (G a b * F) := by
  have h := fun F => Z.secondOrder_mul α β hG (Z.z a) F
  have h1 := congrArg (fun T : Module.End ℂ A => T F) (Z.lie_halfLie_lmul
    (fun a => (⅟2 : ℂ) • (α a + β a)) ⅟2 (Z.field fun e => ∑ b, G e b * Z.del b (Z.z a)) (Z.z b))
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', Z.field_z, Z.del_z] at h1
  have h2 : ∑ e, G b e * (if e = a then 1 else 0) = G a b := by simp [hG a b]
  rw [h2] at h1
  rw [h, h, add_sub_cancel_left, add_sub_cancel_left, ← h1, smul_sub, mul_smul_comm]
  simp only [Z.del_z]

section Trace

omit [DecidableEq κ] in
/-- A derivation of a product of matrices. -/
theorem map_derivation_mul (δ : Derivation ℂ A A) (M N : Matrix κ κ A) :
    (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The trace of the logarithmic derivative of a matrix is closed. -/
theorem derivation_trace {δ δ' : Derivation ℂ A A} (h : ∀ f, δ (δ' f) = δ' (δ f))
    {M N : Matrix κ κ A} (hMN : M * N = 1) :
    δ (N * M.map δ').trace = δ' (N * M.map δ).trace := by
  have h1 : ∀ δ : Derivation ℂ A A, N.map δ = -(N * M.map δ * N) := fun δ => by
    have h2 := map_derivation_mul δ M N
    have h3 : (1 : Matrix κ κ A).map δ = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.one_apply, apply_ite δ, Derivation.map_one_eq_zero, map_zero,
        ite_self, Matrix.zero_apply]
    rw [hMN, h3] at h2
    have h4 := congrArg (N * ·) h2
    simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, mul_eq_one_comm.1 hMN,
      Matrix.one_mul] at h4
    exact eq_neg_of_add_eq_zero_right h4.symm
  have h2 : ∀ δ δ' : Derivation ℂ A A, δ (N * M.map δ').trace =
      (N * (M.map δ').map δ).trace - (N * M.map δ * N * M.map δ').trace := fun δ δ' => by
    have h3 : δ (N * M.map δ').trace = ((N * M.map δ').map δ).trace := by
      simp [Matrix.trace, map_sum]
    rw [h3, map_derivation_mul, h1, Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg]
    ring
  have h3 : (M.map δ').map δ = (M.map δ).map δ' := Matrix.ext fun i j => h _
  rw [h2, h2, h3, Matrix.mul_assoc, Matrix.trace_mul_comm (N * M.map δ), ← Matrix.mul_assoc]

end Trace

namespace KaehlerFrame

variable (K : KaehlerFrame ℂ A κ ι)

/-- The symplectic form in the coordinates is the differential of the one-form. -/
theorem del_pot_sub (p r : ι ⊕ ι) :
    K.del r ((K.dual *ᵥ K.pot) p) - K.del p ((K.dual *ᵥ K.pot) r) = K.coeff p r := by
  have h := dualDerivation_mulVec_sub K.dual_mul K.mul_dual K.d_comm (W := -K.form)
    (ϑ := K.pot) (fun j k => by rw [Matrix.neg_apply, SymplecticFrame.form_apply, neg_sub]) p r
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, ← coeff] at h
  rw [← neg_sub, h, neg_neg]

/-- The mixed coefficients of the form are closed. -/
theorem del_coeff (a b c : ι) : K.del (Sum.inl c) (K.coeff (Sum.inl a) (Sum.inr b)) =
    K.del (Sum.inl a) (K.coeff (Sum.inl c) (Sum.inr b)) := by
  have hd : ∀ p r f, K.del p (K.del r f) = K.del r (K.del p f) := fun p r f =>
    dualDerivation_comm K.dual_mul K.mul_dual K.d_comm p r f
  have h := congrArg (K.del (Sum.inr b)) ((K.del_pot_sub (Sum.inl a) (Sum.inl c)).trans
    (K.coeff_inl_inl a c))
  rw [map_sub, map_zero, sub_eq_zero] at h
  rw [← del_pot_sub, ← del_pot_sub, map_sub, map_sub, hd (Sum.inl c) (Sum.inr b),
    hd (Sum.inl a) (Sum.inr b), hd (Sum.inl c) (Sum.inl a), h]

/-- The mixed coefficients of the form are inverse to the brackets. -/
theorem coeff_mul_poisson : (Matrix.of fun a b => K.coeff (Sum.inl a) (Sum.inr b)) *
    (Matrix.of fun a b => K.poisson (K.zbar a) (K.z b)) = 1 := by
  refine mul_eq_one_comm.1 (Matrix.ext fun a b => ?_)
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact K.sum_poisson_mul_coeff a b

/-- The derivatives along the frame in terms of those of the coordinates. -/
theorem d_eq_sum (j : κ) (f : A) :
    K.d j f =
      ∑ a, (K.d j (K.z a) * K.del (Sum.inl a) f + K.d j (K.zbar a) * K.del (Sum.inr a) f) := by
  rw [← sum_mul_dualDerivation K.mul_dual j f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

end KaehlerFrame

variable (A κ ι) in
/-- A family of Kähler manifolds with one symplectic form, in a frame and in holomorphic
coordinates, with a line bundle and a density. -/
structure HitchinFrame extends KaehlerFrame ℂ A κ ι where
  /-- The matrix of the complex structures. -/
  J : Matrix κ κ A
  /-- The factor of the connection form. -/
  q : ℂ
  /-- The logarithm of the density. -/
  φ : A
  J_z : ∀ a j, ∑ k, J j k * d k (z a) = Complex.I • d j (z a)
  J_zbar : ∀ a j, ∑ k, J j k * d k (zbar a) = -Complex.I • d j (zbar a)

namespace HitchinFrame

variable (K : HitchinFrame A κ ι)

/-- The covariant derivatives along the frame. -/
def cov (j : κ) : Module.End ℂ A :=
  (K.d j : A →ₗ[ℂ] A) + Algebra.lmul ℂ A (K.q • K.pot j)

theorem cov_apply (j : κ) (F : A) : K.cov j F = K.d j F + K.q • K.pot j * F := rfl

/-- The connection form in the coordinates. -/
def conn (p : ι ⊕ ι) : A :=
  K.q • (K.dual *ᵥ K.pot) p

/-- The covariant derivatives along the coordinates. -/
def coordCov (p : ι ⊕ ι) : Module.End ℂ A :=
  (K.del p : A →ₗ[ℂ] A) + Algebra.lmul ℂ A (K.conn p)

theorem coordCov_apply (p : ι ⊕ ι) (F : A) : K.coordCov p F = K.del p F + K.conn p * F := rfl

theorem cov_eq_sum (j : κ) (F : A) : K.cov j F =
    ∑ a, (K.d j (K.z a) * K.coordCov (Sum.inl a) F +
      K.d j (K.zbar a) * K.coordCov (Sum.inr a) F) := by
  have h : ∑ p, K.d j (Sum.elim K.z K.zbar p) * (K.dual *ᵥ K.pot) p = K.pot j := by
    have h1 := congrFun (congrArg (fun M => M *ᵥ K.pot) K.mul_dual) j
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h1
    exact h1
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h
  rw [cov_apply, K.d_eq_sum, ← h, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coordCov_apply, conn, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def]
  ring

/-- The complex structures act on the differential of a function. -/
theorem sum_J_mul (j : κ) (f : A) : ∑ k, K.J j k * K.d k f =
    Complex.I • ∑ a, (K.d j (K.z a) * K.del (Sum.inl a) f -
      K.d j (K.zbar a) * K.del (Sum.inr a) f) := by
  have h : ∀ k, K.J j k * K.d k f = ∑ a, (K.J j k * K.d k (K.z a) * K.del (Sum.inl a) f +
      K.J j k * K.d k (K.zbar a) * K.del (Sum.inr a) f) := fun k => by
    rw [K.d_eq_sum k f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, K.J_z, K.J_zbar, smul_sub,
    smul_mul_assoc, smul_mul_assoc, neg_smul, sub_eq_add_neg]

section Variation

variable {σ : Derivation ℂ A A} (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f))

/-- The variation of the complex structures acts on the differentials of the holomorphic
coordinates. -/
theorem sum_variation_mul (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f)) (j : κ) (a : ι) :
    ∑ k, σ (K.J j k) * K.d k (K.z a) =
      (2 * Complex.I) • ∑ b, K.d j (K.zbar b) * K.del (Sum.inr b) (σ (K.z a)) := by
  have h := congrArg σ (K.J_z a j)
  rw [map_sum, Derivation.map_smul, hσ, K.d_eq_sum j (σ (K.z a))] at h
  simp only [Derivation.leibniz, smul_eq_mul, hσ, Finset.sum_add_distrib] at h
  rw [K.sum_J_mul] at h
  simp only [Finset.sum_sub_distrib, mul_comm (K.d _ (K.z a))] at h
  linear_combination (norm := module) h

variable (σ) in
/-- The covariant derivative along the part of type `(1, 0)` of the variation of a vector. -/
def variation (j : κ) (F : A) : A :=
  (2⁻¹ : ℂ) • ∑ l, (σ (K.J j l) - Complex.I • ∑ k, σ (K.J j k) * K.J k l) * K.cov l F

variable (σ) in
/-- The second order part of Hitchin's operator. -/
def hitchin (F : A) : A :=
  ∑ j, ∑ k, K.inv j k * (K.cov k (K.variation σ j F) + K.d k K.φ * K.variation σ j F)

theorem variation_eq (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f)) (j : κ) (F : A) :
    K.variation σ j F = ∑ b, K.d j (K.zbar b) *
      ∑ a, (2 * Complex.I) • K.del (Sum.inr b) (σ (K.z a)) * K.coordCov (Sum.inl a) F := by
  have h0 : ∀ a, ∑ l, (σ (K.J j l) - Complex.I • ∑ k, σ (K.J j k) * K.J k l) * K.d l (K.z a) =
      (2 : ℂ) • ∑ k, σ (K.J j k) * K.d k (K.z a) := fun a => by
    have h1 : ∑ l, (∑ k, σ (K.J j k) * K.J k l) * K.d l (K.z a) =
        Complex.I • ∑ k, σ (K.J j k) * K.d k (K.z a) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, K.J_z, mul_smul_comm]
    simp only [sub_mul, Finset.sum_sub_distrib, smul_mul_assoc, ← Finset.smul_sum]
    rw [h1, smul_smul, Complex.I_mul_I]
    module
  have h0' : ∀ a, ∑ l, (σ (K.J j l) - Complex.I • ∑ k, σ (K.J j k) * K.J k l) *
      K.d l (K.zbar a) = 0 := fun a => by
    have h1 : ∑ l, (∑ k, σ (K.J j k) * K.J k l) * K.d l (K.zbar a) =
        -Complex.I • ∑ k, σ (K.J j k) * K.d k (K.zbar a) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, K.J_zbar, mul_smul_comm]
    simp only [sub_mul, Finset.sum_sub_distrib, smul_mul_assoc, ← Finset.smul_sum]
    rw [h1, smul_smul, mul_neg, Complex.I_mul_I]
    module
  have h2 : ∑ l, (σ (K.J j l) - Complex.I • ∑ k, σ (K.J j k) * K.J k l) * K.cov l F =
      ∑ a, (2 : ℂ) • (∑ k, σ (K.J j k) * K.d k (K.z a)) * K.coordCov (Sum.inl a) F := by
    simp only [K.cov_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h0, ← add_zero (_ * K.coordCov (Sum.inl a) F), ← zero_mul (K.coordCov (Sum.inr a) F),
      ← h0' a, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [variation, h2]
  simp only [K.sum_variation_mul hσ, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  ring

/-- The symplectic form does not depend on the parameter. -/
theorem variation_inv (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f)) (hpot : ∀ j, σ (K.pot j) = 0)
    (i j : κ) : σ (K.inv i j) = 0 := by
  rw [K.derivation_inv]
  simp [SymplecticFrame.form_apply, hσ, hpot]

/-- The trace of the connection form of the metric, plus the differential of the density. -/
def ricci (a : ι) : A :=
  ricciForm (fun a => K.del (Sum.inl a)) (fun a b => K.coeff (Sum.inl a) (Sum.inr b))
    (fun a b => K.poisson (K.zbar a) (K.z b)) (fun a => -K.del (Sum.inl a) K.φ) a

/-- The second order part of Hitchin's operator through the Hamiltonian vector fields of any
functions `h a`. -/
theorem hitchin_eq_sum {α : Type*} [Fintype α] {F : A} {h β : α → A}
    (hβ : ∀ i, ∑ a, K.d i (h a) * β a = K.variation σ i F) : K.hitchin σ F =
      ∑ a, ∑ i, ∑ j, K.d i (h a) * K.inv i j * (K.cov j (β a) + K.d j K.φ * β a) := by
  let D : κ → A →+ A := fun k =>
    (K.cov k + Algebra.lmul ℂ A (K.d k K.φ) : Module.End ℂ A).toAddMonoidHom
  have hD : ∀ k X, D k X = K.cov k X + K.d k K.φ * X := fun _ _ => rfl
  have h2 : IsUnit (2 : A) := by
    have h := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ A)
    rwa [map_ofNat] at h
  refine Eq.trans ?_ (sum_hamiltonianCov (δ := K.d) (D := D) (π := K.inv)
    (fun k f s => by
      simp only [hD, cov_apply, Derivation.leibniz, smul_eq_mul]
      ring) K.d_comm K.inv_skew h2 h β).symm
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hD, hβ]

/-- **Hitchin's operator in holomorphic coordinates.** -/
theorem hitchin_eq (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f)) (hpot : ∀ j, σ (K.pot j) = 0) (F : A) :
    K.hitchin σ F = K.toHolomorphicCoordinates.secondOrder
      ((fun a => K.conn (Sum.inl a)) + K.ricci) (fun a => K.conn (Sum.inl a))
      (fun a b => (2 * Complex.I) • K.poisson (σ (K.z a)) (K.z b)) F := by
  let T : ι → A := fun b =>
    ∑ a, (2 * Complex.I) • K.del (Sum.inr b) (σ (K.z a)) * K.coordCov (Sum.inl a) F
  have h3 := K.hitchin_eq_sum (σ := σ) (F := F) (h := K.zbar) (β := T)
    fun i => (K.variation_eq hσ i F).symm
  have h4 : ∀ b, ∑ i, ∑ j, K.d i (K.zbar b) * K.inv i j * (K.cov j (T b) + K.d j K.φ * T b) =
      ∑ c, K.poisson (K.zbar b) (K.z c) *
        (K.coordCov (Sum.inl c) (T b) - -K.del (Sum.inl c) K.φ * T b) := fun b => by
    have e : ∀ i j, K.d i (K.zbar b) * K.inv i j * (K.cov j (T b) + K.d j K.φ * T b) =
        ∑ c, (K.inv i j * K.d i (K.zbar b) * K.d j (K.z c) *
            (K.coordCov (Sum.inl c) (T b) - -K.del (Sum.inl c) K.φ * T b) +
          K.inv i j * K.d i (K.zbar b) * K.d j (K.zbar c) *
            (K.coordCov (Sum.inr c) (T b) - -K.del (Sum.inr c) K.φ * T b)) := fun i j => by
      rw [K.cov_eq_sum, K.d_eq_sum j K.φ, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e' : ∀ c, K.poisson (K.zbar b) (K.z c) *
        (K.coordCov (Sum.inl c) (T b) - -K.del (Sum.inl c) K.φ * T b) =
        K.poisson (K.zbar b) (K.z c) *
            (K.coordCov (Sum.inl c) (T b) - -K.del (Sum.inl c) K.φ * T b) +
          K.poisson (K.zbar b) (K.zbar c) *
            (K.coordCov (Sum.inr c) (T b) - -K.del (Sum.inr c) K.φ * T b) := fun c => by
      rw [K.poisson_zbar, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun c _ => e' c]
    simp only [e, SymplecticFrame.poisson_apply, Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun c _ => ?_)
    simp only [Finset.sum_add_distrib]
  have h5 := sum_cov_eq (δ := fun a => K.del (Sum.inl a))
    (D := fun a => (K.coordCov (Sum.inl a)).toAddMonoidHom)
    (h := Matrix.of fun a b => K.coeff (Sum.inl a) (Sum.inr b))
    (P := Matrix.of fun a b => K.poisson (K.zbar a) (K.z b))
    (G := Matrix.of fun a b => (2 * Complex.I) • K.poisson (σ (K.z a)) (K.z b))
    (j := Matrix.of fun b a => (2 * Complex.I) • K.del (Sum.inr b) (σ (K.z a)))
    (η := fun a => -K.del (Sum.inl a) K.φ)
    (fun a f s => by
      simp only [LinearMap.toAddMonoidHom_coe, coordCov_apply, Derivation.leibniz, smul_eq_mul]
      ring)
    (fun a b c => K.del_coeff a b c) K.coeff_mul_poisson
    (fun a b => by
      simp only [Matrix.of_apply, mul_smul_comm, ← Finset.smul_sum]
      rw [K.sum_coeff_mul_variation hσ (K.variation_inv hσ hpot)]) F
  rw [h3, Finset.sum_congr rfl fun b _ => h4 b]
  refine h5.trans ?_
  rw [HolomorphicCoordinates.secondOrder_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [LinearMap.toAddMonoidHom_coe, coordCov_apply, Matrix.of_apply]
  rw [add_assoc, ← add_mul]
  rfl

end Variation

/-- The connection form is closed in the holomorphic directions. -/
theorem del_conn (a b : ι) :
    K.del (Sum.inl a) (K.conn (Sum.inl b)) = K.del (Sum.inl b) (K.conn (Sum.inl a)) := by
  have h := K.del_pot_sub (Sum.inl b) (Sum.inl a)
  rw [K.coeff_inl_inl, sub_eq_zero] at h
  rw [conn, conn, Derivation.map_smul, Derivation.map_smul, h]

/-- The connection form of the half-densities is closed in the holomorphic directions. -/
theorem del_ricci (a b : ι) :
    K.del (Sum.inl a) (K.ricci b) = K.del (Sum.inl b) (K.ricci a) := by
  have hd : ∀ f, K.del (Sum.inl a) (K.del (Sum.inl b) f) =
      K.del (Sum.inl b) (K.del (Sum.inl a) f) := fun f =>
    dualDerivation_comm K.dual_mul K.mul_dual K.d_comm _ _ f
  have h := derivation_trace hd K.coeff_mul_poisson
  have h1 : ∀ a, K.ricci a = ((Matrix.of fun a b => K.poisson (K.zbar a) (K.z b)) *
      (Matrix.of fun a b => K.coeff (Sum.inl a) (Sum.inr b)).map (K.del (Sum.inl a))).trace +
        K.del (Sum.inl a) K.φ := fun a => sub_neg_eq_add _ _
  rw [h1, h1, map_add, map_add, h, hd]

/-- The function `F` is a holomorphic section: its covariant derivative is complex linear. -/
def IsHolomorphic (F : A) : Prop :=
  ∀ j, ∑ k, K.J j k * K.cov k F = Complex.I • K.cov j F

variable {K}

/-- Holomorphic sections in terms of the coordinates. -/
theorem isHolomorphic_iff {F : A} : K.IsHolomorphic F ↔ ∀ b, K.coordCov (Sum.inr b) F = 0 := by
  have h : ∀ j, ∑ k, K.J j k * K.cov k F - Complex.I • K.cov j F =
      -(2 * Complex.I) • ∑ a, K.d j (K.zbar a) * K.coordCov (Sum.inr a) F := fun j => by
    have h1 : ∑ k, K.J j k * K.cov k F =
        Complex.I • ∑ a, (K.d j (K.z a) * K.coordCov (Sum.inl a) F -
          K.d j (K.zbar a) * K.coordCov (Sum.inr a) F) := by
      have h2 : ∀ k, K.J j k * K.cov k F =
          ∑ a, (K.J j k * K.d k (K.z a) * K.coordCov (Sum.inl a) F +
            K.J j k * K.d k (K.zbar a) * K.coordCov (Sum.inr a) F) := fun k => by
        rw [K.cov_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, K.J_z, K.J_zbar, smul_sub,
        smul_mul_assoc, smul_mul_assoc, neg_smul, sub_eq_add_neg]
    rw [h1, K.cov_eq_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    module
  constructor
  · intro hF b
    have h1 : ∀ j, ∑ a, K.d j (K.zbar a) * K.coordCov (Sum.inr a) F = 0 := fun j => by
      have h2 := h j
      rw [hF j, sub_self] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left (by simp)
    have h2 : ∀ a, K.del (Sum.inr b) (K.zbar a) = if b = a then 1 else 0 := fun a => by
      simpa using dualDerivation_coord K.dual_mul (Sum.inr b) (Sum.inr a)
    calc K.coordCov (Sum.inr b) F =
          ∑ a, K.del (Sum.inr b) (K.zbar a) * K.coordCov (Sum.inr a) F := by simp [h2]
      _ = ∑ j, K.dual (Sum.inr b) j * ∑ a, K.d j (K.zbar a) * K.coordCov (Sum.inr a) F := by
        simp only [dualDerivation_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp only [h1, mul_zero, Finset.sum_const_zero]
  · intro hF j
    have h1 := h j
    simp only [hF, mul_zero, Finset.sum_const_zero, smul_zero] at h1
    exact sub_eq_zero.1 h1

/-- The product of a holomorphic section with a holomorphic function. -/
theorem coordCov_mul (p : ι ⊕ ι) (f F : A) :
    K.coordCov p (f * F) = K.del p f * F + f * K.coordCov p F := by
  simp only [coordCov_apply, Derivation.leibniz, smul_eq_mul]
  ring

theorem IsHolomorphic.mul {F f : A} (hF : K.IsHolomorphic F) (hf : ∀ b, K.del (Sum.inr b) f = 0) :
    K.IsHolomorphic (f * F) :=
  isHolomorphic_iff.2 fun b => by
    rw [coordCov_mul, hf, isHolomorphic_iff.1 hF, zero_mul, mul_zero, add_zero]

theorem IsHolomorphic.sub {F F' : A} (hF : K.IsHolomorphic F) (hF' : K.IsHolomorphic F') :
    K.IsHolomorphic (F - F') :=
  isHolomorphic_iff.2 fun b => by
    rw [map_sub, isHolomorphic_iff.1 hF, isHolomorphic_iff.1 hF', sub_zero]

/-- The equation of Hitchin's connection: if `F` is holomorphic and the part of type `(0, 1)` of the
covariant derivative of `G` is that of the variation of the complex structures applied to `F`, then
`σ F - G` is holomorphic. -/
theorem IsHolomorphic.sub_of_deformation {σ : Derivation ℂ A A}
    (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f)) (hpot : ∀ j, σ (K.pot j) = 0) {F G : A}
    (hF : K.IsHolomorphic F)
    (hG : ∀ j, ∑ k, (σ (K.J j k) * K.cov k F + K.J j k * K.cov k G) = Complex.I • K.cov j G) :
    K.IsHolomorphic (σ F - G) := fun j => by
  have hcov : ∀ k, σ (K.cov k F) = K.cov k (σ F) := fun k => by
    rw [cov_apply, cov_apply, map_add, hσ, Derivation.leibniz, Derivation.map_smul, hpot, smul_zero,
      smul_zero, add_zero, smul_eq_mul]
  have h := congrArg σ (hF j)
  rw [map_sum, Derivation.map_smul, hcov] at h
  simp only [Derivation.leibniz, smul_eq_mul, hcov] at h
  rw [map_sub, smul_sub, ← h, ← hG j, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub]
  ring

variable (K) in
/-- Hitchin's connection along the parameter `σ`: it preserves the holomorphic sections in `B`. -/
structure IsConnection (B : Submonoid A) (c : ℂ) (σ : Derivation ℂ A A) (μ : A)
    (D : Module.End ℂ A) : Prop where
  comm : ∀ j f, σ (K.d j f) = K.d j (σ f)
  pot : ∀ j, σ (K.pot j) = 0
  eq : ∀ F, D F = σ F + μ * F + c • K.hitchin σ F
  holomorphic : ∀ F ∈ B, K.IsHolomorphic F → K.IsHolomorphic (D F)

variable (K) in
/-- The operator `σ + μ` plus a multiple of Hitchin's operator. -/
def connection (c : ℂ) (σ : Derivation ℂ A A) (μ : A) : Module.End ℂ A :=
  (σ : A →ₗ[ℂ] A) + Algebra.lmul ℂ A μ + c • K.toHolomorphicCoordinates.secondOrder
    ((fun a => K.conn (Sum.inl a)) + K.ricci) (fun a => K.conn (Sum.inl a))
      (fun a b => (2 * Complex.I) • K.poisson (σ (K.z a)) (K.z b))

theorem connection_apply {σ : Derivation ℂ A A} (hσ : ∀ j f, σ (K.d j f) = K.d j (σ f))
    (hpot : ∀ j, σ (K.pot j) = 0) (c : ℂ) (μ F : A) :
    K.connection c σ μ F = σ F + μ * F + c • K.hitchin σ F := by
  rw [K.hitchin_eq hσ hpot]
  rfl

namespace IsConnection

variable {B : Submonoid A} {c : ℂ} {σ τ : Derivation ℂ A A} {μ ν : A} {D E : Module.End ℂ A}

theorem eq_secondOrder (hD : K.IsConnection B c σ μ D) (F : A) :
    D F = σ F + μ * F + (c * (2 * Complex.I)) • K.toHolomorphicCoordinates.secondOrder
      ((fun a => K.conn (Sum.inl a)) + K.ricci) (fun a => K.conn (Sum.inl a))
      (fun a b => K.poisson (σ (K.z a)) (K.z b)) F := by
  rw [hD.eq, K.hitchin_eq hD.comm hD.pot, HolomorphicCoordinates.secondOrder_smul, smul_smul]

/-- The variation of the complex structure is holomorphic, if there is a holomorphic section without
zeros. -/
theorem del_poisson (hD : K.IsConnection B c σ μ D) (hc : c ≠ 0) (hB : ∀ a, K.z a ∈ B) {F₀ : A}
    (h₀B : F₀ ∈ B) (h₀ : IsUnit F₀) (hF₀ : K.IsHolomorphic F₀) (a b e : ι) :
    K.del (Sum.inr e) (K.poisson (σ (K.z a)) (K.z b)) = 0 := by
  have hz : ∀ a b, K.del (Sum.inr b) (K.z a) = 0 := fun a b =>
    K.toHolomorphicCoordinates.delbar_z b a
  have h1 : K.IsHolomorphic (D (K.z a * (K.z b * F₀)) - K.z a * D (K.z b * F₀) -
      K.z b * (D (K.z a * F₀) - K.z a * D F₀)) :=
    ((hD.holomorphic _ (B.mul_mem (hB a) (B.mul_mem (hB b) h₀B)) ((hF₀.mul (hz b)).mul (hz a))).sub
      ((hD.holomorphic _ (B.mul_mem (hB b) h₀B) (hF₀.mul (hz b))).mul (hz a))).sub
        (((hD.holomorphic _ (B.mul_mem (hB a) h₀B) (hF₀.mul (hz a))).sub
          ((hD.holomorphic _ h₀B hF₀).mul (hz a))).mul (hz b))
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ A, H = K.toHolomorphicCoordinates.secondOrder
      ((fun a => K.conn (Sum.inl a)) + K.ricci) (fun a => K.conn (Sum.inl a))
      (fun a b => K.poisson (σ (K.z a)) (K.z b)) := ⟨_, rfl⟩
  have h2 : H (K.z a * (K.z b * F₀)) - K.z a * H (K.z b * F₀) -
      K.z b * (H (K.z a * F₀) - K.z a * H F₀) =
        (2 : ℂ) • (K.poisson (σ (K.z a)) (K.z b) * F₀) := by
    rw [hH]
    exact K.toHolomorphicCoordinates.secondOrder_symbol _ _
      (HolomorphicCoordinates.bracket_variation_symm (Z := K.toHolomorphicCoordinates)
        (K.apply_poisson hD.comm (K.variation_inv hD.comm hD.pot))) a b F₀
  have h3 : D (K.z a * (K.z b * F₀)) - K.z a * D (K.z b * F₀) -
      K.z b * (D (K.z a * F₀) - K.z a * D F₀) =
      (c * (2 * Complex.I) * 2) • (K.poisson (σ (K.z a)) (K.z b) * F₀) := by
    rw [mul_smul _ (2 : ℂ), ← h2]
    simp only [hD.eq_secondOrder, ← hH, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
    ring
  have h4 := isHolomorphic_iff.1 h1 e
  rw [h3, map_smul, coordCov_mul, isHolomorphic_iff.1 hF₀, mul_zero, add_zero] at h4
  exact h₀.mul_left_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left (by simp [hc]))

/-- **The curvature of Hitchin's connection has order at most one.** -/
theorem order_le_one (hD : K.IsConnection B c σ μ D) (hE : K.IsConnection B c τ ν E) (hc : c ≠ 0)
    (hστ : ∀ f, σ (τ f) = τ (σ f)) (hB : ∀ a, K.z a ∈ B) {F₀ : A} (h₀B : F₀ ∈ B) (h₀ : IsUnit F₀)
    (hF₀ : K.IsHolomorphic F₀) {φ χ : A} (hφ : ∀ a, K.del (Sum.inr a) φ = 0)
    (hχ : ∀ a, K.del (Sum.inr a) χ = 0) (F : A) :
    ⁅D, E⁆ (φ * (χ * F)) - φ * ⁅D, E⁆ (χ * F) - χ * (⁅D, E⁆ (φ * F) - φ * ⁅D, E⁆ F) = 0 :=
  K.toHolomorphicCoordinates.commutator_order_le_one hστ
    (K.apply_poisson hD.comm (K.variation_inv hD.comm hD.pot))
    (K.apply_poisson hE.comm (K.variation_inv hE.comm hE.pot))
    (fun a b e => hD.del_poisson hc hB h₀B h₀ hF₀ a b e)
    (fun a b e => hE.del_poisson hc hB h₀B h₀ hF₀ a b e)
    (fun a b => by
      have h1 := K.del_conn a b
      have h2 := K.del_ricci a b
      simp only [Pi.add_apply, map_add]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h1)
    hD.eq_secondOrder hE.eq_secondOrder hφ hχ F

end IsConnection

end HitchinFrame

end FurtherTheory.Faithful

end
