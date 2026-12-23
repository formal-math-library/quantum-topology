/-
The divergence of the projections of a Hamiltonian frame, in a ring with derivations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Algebra
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Idempotent
import Mathlib.Tactic.LinearCombination

/-!
# Hamiltonian frames in a ring with derivations

In holomorphic coordinates a Hamiltonian frame of a Kähler manifold is given by elements `H i` of
the ring of functions, and by the coordinates of the dual vectors and of the Hamiltonian fields.
The divergences `a i` of the parts of type `(1, 0)` of the dual vectors give a connection form
`∑ a i dH i` of the canonical bundle.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianRing.sum_deriv_sub`: the curvature of the connection form.
* `FurtherTheory.Faithful.IsHamiltonianRing.sum_variation`: the part of type `(0, 1)` of its
  variation.
-/

open Matrix

noncomputable section

namespace FurtherTheory.Faithful

variable {S R ι κ : Type*} [CommRing S] [CommRing R] [Algebra S R] [Fintype ι] [Fintype κ]

/-- The matrix of the derivatives of the elements `H i`. -/
def gradient (δ : κ → Derivation S R R) (H : ι → R) : Matrix ι κ R := fun i e => δ e (H i)

/-- The derivative of a product of matrices. -/
theorem map_mul_derivation {ι' ι'' : Type*} (D : Derivation S R R) (A : Matrix ι' κ R)
    (B : Matrix κ ι'' R) : (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The derivative along the `j`-th of the fields with the coordinates `ξ` and `ξ'`. -/
def fieldRing (δ δ' : κ → Derivation S R R) (ξ ξ' : Matrix ι κ R) (j : ι) (f : R) : R :=
  ∑ c, (ξ j c * δ c f + ξ' j c * δ' c f)

/-- The divergence, for the density `exp φ` times the volume form, of the vector whose contractions
with the dual vectors are `z j`. -/
def divRing (δ δ' : κ → Derivation S R R) (ξ ξ' : Matrix ι κ R) (φ : R) (z : ι → R) : R :=
  ∑ j, (fieldRing δ δ' ξ ξ' j (z j) + fieldRing δ δ' ξ ξ' j φ * z j)

variable [DecidableEq κ]

/-- The elements `H i`, the vectors with the coordinates `u i` and `ν i` for the derivations `δ` and
`δ'`, and the fields with the coordinates `ξ i` and `ξ' i` are a Hamiltonian frame for the form with
the matrix `h`. -/
structure IsHamiltonianRing (δ δ' : κ → Derivation S R R) (h P : Matrix κ κ R) (H : ι → R)
    (u ν ξ ξ' : Matrix ι κ R) : Prop where
  comm : ∀ a b f, δ a (δ b f) = δ b (δ a f)
  comm_conj : ∀ a b f, δ' a (δ' b f) = δ' b (δ' a f)
  comm_mixed : ∀ a b f, δ a (δ' b f) = δ' b (δ a f)
  isUnit_two : IsUnit (2 : R)
  dual : uᵀ * gradient δ H = 1
  dual_conj : uᵀ * gradient δ' H = 0
  conj_dual : νᵀ * gradient δ H = 0
  conj_conj : νᵀ * gradient δ' H = 1
  field : ξ * h = gradient δ' H
  field_conj : ξ' * hᵀ = -gradient δ H
  mul_inv : h * P = 1
  closed : ∀ a b c, δ c (h a b) = δ a (h c b)

namespace IsHamiltonianRing

variable {δ δ' : κ → Derivation S R R} {h P : Matrix κ κ R} {H : ι → R} {u ν ξ ξ' : Matrix ι κ R}
  (hF : IsHamiltonianRing δ δ' h P H u ν ξ ξ') (φ : R)
include hF

/-- The divergence of a vector of type `(1, 0)`. -/
theorem divRing_eq (U : κ → R) :
    divRing δ δ' ξ ξ' φ (fun j => ∑ a, ν j a * ∑ e, h e a * U e) =
      ∑ e, (δ e (U e) + ricciForm δ h P (fun a => -δ a φ) e * U e) := by
  have hcov : ∀ d : Derivation S R R, IsCovariant d d.toLinearMap.toAddMonoidHom := fun d f s => by
    change d (f * s) = d f * s + f * d s
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm s, add_comm]
  have h1 := sum_cov_family (D := fun a => (δ a).toLinearMap.toAddMonoidHom)
    (D' := fun a => (δ' a).toLinearMap.toAddMonoidHom) (η := fun a => -δ a φ) (H := H) (υ := ν)
    (ξ := ξ) (ξ' := ξ') (h := h) (P := P) (fun a => hcov (δ a)) (fun a => hcov (δ' a)) hF.comm
    hF.comm_conj hF.comm_mixed hF.isUnit_two
    (fun a b => by
      have h2 := congrFun₂ hF.conj_conj a b
      rw [mul_apply, one_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun a b => by
      have h2 := congrFun₂ hF.conj_dual a b
      rw [mul_apply] at h2
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h2)
    (fun i b => (mul_apply (M := ξ) (N := h) (i := i) (k := b)).symm.trans
      (congrFun₂ hF.field i b))
    (fun i b => (mul_apply (M := ξ') (N := hᵀ) (i := i) (k := b)).symm.trans
      (congrFun₂ hF.field_conj i b)) hF.mul_inv (fun a => -δ' a φ) fun a => ∑ e, h e a * U e
  have h2 : divRing δ δ' ξ ξ' φ (fun j => ∑ a, ν j a * ∑ e, h e a * U e) =
      ∑ a, ∑ c, P a c * (δ c (∑ e, h e a * U e) - -δ c φ * ∑ e, h e a * U e) := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    simp only [fieldRing, mul_neg, Finset.sum_neg_distrib, ← neg_add, neg_mul, sub_neg_eq_add]
    rfl
  have h3 : ∀ e c, ∑ a, h e a * P a c = if e = c then 1 else 0 := fun e c => by
    rw [← mul_apply, hF.mul_inv, one_apply]
  have h4 : ∀ a c, P a c * (δ c (∑ e, h e a * U e) - -δ c φ * ∑ e, h e a * U e) =
      ∑ e, (P a c * δ e (h c a) * U e + h e a * P a c * (δ c (U e) + δ c φ * U e)) := fun a c => by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Derivation.leibniz, hF.closed e a c, smul_eq_mul, smul_eq_mul]
    ring
  have hs : ∀ X : κ → κ → κ → R, ∑ a, ∑ c, ∑ e, X a c e = ∑ e, ∑ a, ∑ c, X a c e := fun X =>
    (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h2]
  simp only [h4]
  rw [hs]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a c => h e a * P a c * _)]
  simp only [← Finset.sum_mul, h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ricciForm]
  ring

/-- The products of the coordinates of the dual vectors and of the fields. -/
theorem dual_mul_field : νᵀ * ξ = P ∧ νᵀ * ξ' = 0 ∧ uᵀ * ξ = 0 ∧ uᵀ * ξ' = -Pᵀ := by
  have h1 : ∀ x : Matrix κ ι R, x * ξ = x * gradient δ' H * P := fun x => by
    rw [← hF.field, ← Matrix.mul_assoc, Matrix.mul_assoc _ h, hF.mul_inv, Matrix.mul_one]
  have h2 : hᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_eq_one_comm.1 hF.mul_inv, transpose_one]
  have h3 : ∀ x : Matrix κ ι R, x * ξ' = -(x * gradient δ H * Pᵀ) := fun x => by
    rw [← neg_neg (gradient δ H), ← hF.field_conj, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ hᵀ, h2, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hF.conj_conj, Matrix.one_mul]
  · rw [h3, hF.conj_dual, Matrix.zero_mul, neg_zero]
  · rw [h1, hF.dual_conj, Matrix.zero_mul]
  · rw [h3, hF.dual, Matrix.one_mul]

/-- The connection form of the canonical bundle in a holomorphic frame has no curvature of type
`(2, 0)`. -/
theorem deriv_ricciForm (a c : κ) :
    δ c (ricciForm δ h P (fun a => -δ a φ) a) = δ a (ricciForm δ h P (fun a => -δ a φ) c) := by
  have h1 : ∀ a, ricciForm δ h P (fun a => -δ a φ) a = (P * h.map (δ a)).trace + δ a φ :=
    fun a => by
      rw [ricciForm, sub_neg_eq_add]
      exact congrArg (· + δ a φ) (Finset.sum_congr rfl fun b _ => by
        rw [diag_apply, mul_apply]
        rfl)
  have h2 : ∀ c, P.map (δ c) = -(P * h.map (δ c) * P) := fun c => by
    have h3 : h.map (δ c) * P + h * P.map (δ c) = 0 := by
      rw [← map_mul_derivation, hF.mul_inv]
      ext i j
      rw [map_apply, one_apply, Matrix.zero_apply]
      split_ifs
      · exact (δ c).map_one_eq_zero
      · exact (δ c).map_zero
    rw [← Matrix.one_mul (P.map _), ← mul_eq_one_comm.1 hF.mul_inv, Matrix.mul_assoc,
      eq_neg_of_add_eq_zero_right h3, Matrix.mul_neg, Matrix.mul_assoc]
  have h4 : ∀ a c, δ c ((P * h.map (δ a)).trace) =
      -(P * h.map (δ c) * (P * h.map (δ a))).trace + (P * (h.map (δ a)).map (δ c)).trace :=
    fun a c => by
      have h5 : δ c ((P * h.map (δ a)).trace) = ((P * h.map (δ a)).map (δ c)).trace :=
        map_sum _ _ _
      rw [h5, map_mul_derivation, trace_add, h2, Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
  have h6 : (h.map (δ a)).map (δ c) = (h.map (δ c)).map (δ a) :=
    Matrix.ext fun i j => hF.comm c a (h i j)
  rw [h1, h1, map_add, map_add, h4, h4, h6, trace_mul_comm, hF.comm c a]

/-- **The curvature of the connection form** `∑ a i dH i`. -/
theorem sum_deriv_sub {D D' : Derivation S R R} (hDD : ∀ f, D (D' f) = D' (D f))
    (hD : ∀ a f, D (δ a f) = δ a (D f)) (hD' : ∀ a f, D' (δ a f) = δ a (D' f)) {v w : κ → S}
    (hv : ∀ e, ∑ i, u i e * D (H i) = algebraMap S R (v e))
    (hw : ∀ e, ∑ i, u i e * D' (H i) = algebraMap S R (w e)) (A : κ → R) {a : ι → R}
    (ha : ∀ i, a i = ∑ e, (δ e (u i e) + A e * u i e)) :
    ∑ i, (D (a i) * D' (H i) - D' (a i) * D (H i)) =
      ∑ e, (w e • D (A e) - v e • D' (A e)) - (gradient δ H * uᵀ *
        ((gradient δ H * uᵀ).map D * (gradient δ H * uᵀ).map D' -
          (gradient δ H * uᵀ).map D' * (gradient δ H * uᵀ).map D)).trace := by
  have h1 : ∀ {d : Derivation S R R}, uᵀ.map d * gradient δ H + uᵀ * (gradient δ H).map d = 0 :=
    fun {d} => by
      rw [← map_mul_derivation, hF.dual]
      ext i j
      rw [map_apply, one_apply, Matrix.zero_apply]
      split_ifs
      · exact d.map_one_eq_zero
      · exact d.map_zero
  -- the connection form
  have h2 : ∀ {d : Derivation S R R} {x : κ → S},
      (∀ e, ∑ i, u i e * d (H i) = algebraMap S R (x e)) →
      ∑ i, a i * d (H i) = ∑ e, (x e • A e - ∑ i, u i e * δ e (d (H i))) := fun {d x} hx => by
    have h3 : ∀ e, ∑ i, δ e (u i e) * d (H i) = -∑ i, u i e * δ e (d (H i)) := fun e => by
      have h4 := congrArg (δ e) (hx e)
      rw [Derivation.map_algebraMap, map_sum] at h4
      simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h4
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h4]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [ha, Finset.sum_mul, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_add_distrib, h3, Algebra.smul_def, ← hx, Finset.sum_mul, neg_add_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∀ {d d' : Derivation S R R} {x : κ → S},
      (∀ e, ∑ i, u i e * d' (H i) = algebraMap S R (x e)) → (∀ a f, d (δ a f) = δ a (d f)) →
      (∀ a f, d' (δ a f) = δ a (d' f)) → ∑ i, d (a i) * d' (H i) = ∑ e, x e • d (A e) -
        (uᵀ.map d * (gradient δ H).map d').trace - ∑ e, ∑ i, u i e * δ e (d (d' (H i))) -
          ∑ i, a i * d (d' (H i)) := fun {d d' x} hx hd hd' => by
    have h4 := congrArg d (h2 hx)
    simp only [map_sum, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
    have h5 : (uᵀ.map d * (gradient δ H).map d').trace = ∑ e, ∑ i, δ e (d' (H i)) * d (u i e) :=
      Finset.sum_congr rfl fun e _ => (mul_apply).trans (Finset.sum_congr rfl fun i _ => by
        rw [map_apply, map_apply, transpose_apply, gradient, hd', mul_comm])
    simp only [mul_comm (d' (H _)) (d (a _)), hd] at h4
    rw [h5]
    linear_combination h4
  rw [map_mul_derivation, map_mul_derivation, trace_commutator_factor hF.dual h1 h1,
    Finset.sum_sub_distrib, h3 hw hD hD', h3 hv hD' hD, Finset.sum_sub_distrib]
  simp only [hDD]
  ring

/-- **The part of type `(0, 1)` of the variation of the connection form** `∑ a i dH i`.  The
matrices `μ` and `μ'` are those of a variation of the complex structure, `P'` is the variation of
the matrix of the projections, and `z` that of the contractions of the dual vectors. -/
theorem sum_variation {μ μ' : Matrix κ κ R} {z P' : Matrix ι ι R}
    (hz : z = ν * μ * h * νᵀ - u * μ' * hᵀ * uᵀ)
    (hP' : P' = gradient δ H * (ν * μ)ᵀ + gradient δ' H * (u * μ')ᵀ) (b : κ) :
    ∑ i, divRing δ δ' ξ ξ' φ (z i) * δ' b (H i) +
      ((gradient δ H * uᵀ * P' - P' * (gradient δ H * uᵀ)) *
        (gradient δ H * uᵀ).map (δ' b)).trace =
      ∑ e, (δ e (μ b e) + ricciForm δ h P (fun a => -δ a φ) e * μ b e) := by
  obtain ⟨e1, e2, e3, e4⟩ := hF.dual_mul_field
  have hPh : hᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_eq_one_comm.1 hF.mul_inv, transpose_one]
  -- the trace
  have huP : uᵀ * P' = (ν * μ)ᵀ := by
    rw [hP', Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.dual, hF.dual_conj,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hPG : P' * gradient δ H = gradient δ' H * μ'ᵀ := by
    rw [hP', Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, transpose_mul, transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc μ'ᵀ, hF.dual, hF.conj_dual, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hd : ∀ G' : Matrix ι κ R, ∀ c : Matrix κ κ R, (∀ i j, δ' b (c i j) = 0) → uᵀ * G' = c →
      uᵀ.map (δ' b) * G' + uᵀ * G'.map (δ' b) = 0 := fun G' c hc h => by
    rw [← map_mul_derivation, h]
    exact Matrix.ext hc
  have h1 := hd _ 1 (fun i j => by
    rw [one_apply]
    split_ifs
    · exact (δ' b).map_one_eq_zero
    · exact (δ' b).map_zero) hF.dual
  have h2 := hd _ 0 (fun i j => (δ' b).map_zero) hF.dual_conj
  have ht : ((gradient δ H * uᵀ * P' - P' * (gradient δ H * uᵀ)) *
      (gradient δ H * uᵀ).map (δ' b)).trace =
      ((ν * μ)ᵀ * (gradient δ H).map (δ' b)).trace +
        ((u * μ')ᵀ * (gradient δ' H).map (δ' b)).trace := by
    rw [map_mul_derivation, trace_variation_factor hF.dual h1, huP, Matrix.mul_assoc _ P', hPG,
      ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h2, Matrix.neg_mul, trace_neg, sub_neg_eq_add,
      trace_mul_comm (uᵀ * _), ← Matrix.mul_assoc, transpose_mul u]
    rw [huP, transpose_mul, Matrix.mul_assoc, hF.conj_dual, Matrix.mul_zero]
  -- the fields
  have hξ : z * ξ = ν * μ := by
    rw [hz, Matrix.sub_mul, Matrix.mul_assoc _ νᵀ, e1, Matrix.mul_assoc _ uᵀ, e3, Matrix.mul_zero,
      sub_zero, Matrix.mul_assoc (ν * μ), hF.mul_inv, Matrix.mul_one]
  have hξ' : z * ξ' = u * μ' := by
    rw [hz, Matrix.sub_mul, Matrix.mul_assoc _ νᵀ, e2, Matrix.mul_assoc _ uᵀ, e4, Matrix.mul_zero,
      zero_sub, Matrix.mul_neg, neg_neg, Matrix.mul_assoc (u * μ'), hPh, Matrix.mul_one]
  have hfield : ∀ i f, ∑ j, z i j * fieldRing δ δ' ξ ξ' j f =
      ∑ e, ((ν * μ) i e * δ e f + (u * μ') i e * δ' e f) := fun i f => by
    simp only [fieldRing, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hξ, ← hξ', mul_apply, mul_apply, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hleib : ∀ i f, divRing δ δ' ξ ξ' φ (z i) * f =
      divRing δ δ' ξ ξ' φ (fun j => f * z i j) - ∑ j, z i j * fieldRing δ δ' ξ ξ' j f :=
    fun i f => by
      rw [eq_sub_iff_add_eq, divRing, divRing, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : fieldRing δ δ' ξ ξ' j (f * z i j) =
          f * fieldRing δ δ' ξ ξ' j (z i j) + z i j * fieldRing δ δ' ξ ξ' j f := by
        simp only [fieldRing, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h3]
      ring
  have hadd : ∑ i, divRing δ δ' ξ ξ' φ (fun j => δ' b (H i) * z i j) =
      divRing δ δ' ξ ξ' φ fun j => ∑ i, δ' b (H i) * z i j := by
    simp only [divRing, fieldRing, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_add_distrib
  have hrow : ∀ j, ∑ i, δ' b (H i) * z i j = ∑ a, ν j a * ∑ e, h e a * μ b e := fun j => by
    have h3 : (gradient δ' H)ᵀ * z = μ * h * νᵀ := by
      rw [hz, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_transpose ν,
        ← transpose_mul, hF.conj_conj, ← transpose_transpose u, ← transpose_mul, hF.dual_conj]
      simp
    have h4 := congrFun₂ h3 b j
    rw [mul_apply, mul_apply] at h4
    refine h4.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [mul_apply, transpose_apply, mul_comm]
    exact congrArg (ν j a * ·) (Finset.sum_congr rfl fun e _ => mul_comm _ _)
  have hcancel : ∑ i, ∑ j, z i j * fieldRing δ δ' ξ ξ' j (δ' b (H i)) =
      ((ν * μ)ᵀ * (gradient δ H).map (δ' b)).trace +
        ((u * μ')ᵀ * (gradient δ' H).map (δ' b)).trace := by
    simp only [hfield, Finset.sum_add_distrib, hF.comm_mixed, hF.comm_conj _ b]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by rw [diag_apply, mul_apply]; rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by rw [diag_apply, mul_apply]; rfl
  simp only [hleib, Finset.sum_sub_distrib]
  rw [ht, hcancel, sub_add_cancel, hadd, funext hrow, hF.divRing_eq]

end IsHamiltonianRing

end FurtherTheory.Faithful
