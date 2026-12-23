/-
The action of smooth gauge transformations on singular connections.
-/
import Canon.Lemmas.InstantonFloer.SobolevIndependence

/-!
# Smooth gauge transformations act on the singular connections

A smooth gauge transformation `g` sends the connection `A` to `g A g⁻¹ - (dg) g⁻¹`.  In vectors of
`ℝ³` the bracket of imaginary quaternions is twice the cross product, so the second term has the
factor two.  The adjoint action of `g` carries the covariant derivatives of one connection to those
of the other, so it respects the Sobolev classes.

## Main results

* `InstantonFloer.ConeBundle.exists_gaugeTransform`: the gauge transform of a singular connection of
  class `Ľ²_k` is one.
-/

open Matrix Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal Quaternion

noncomputable section

namespace InstantonFloer

/-! ### The adjoint action of the unit quaternions -/

/-- The imaginary part of a quaternion, as a continuous linear map. -/
def imPart : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := imVector
      map_add' := fun p q => by funext s; fin_cases s <;> simp [imVector]
      map_smul' := fun c q => by funext s; fin_cases s <;> simp [imVector] }

theorem imPart_apply (q : ℍ[ℝ]) : imPart q = imVector q := rfl

/-- The imaginary quaternion with given components, as a continuous linear map. -/
def ofVector : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨0, v 0, v 1, v 2⟩
      map_add' := fun _ _ => Quaternion.ext _ _ (add_zero _).symm rfl rfl rfl
      map_smul' := fun _ _ => Quaternion.ext _ _ (mul_zero _).symm rfl rfl rfl }

theorem ofVector_spec (v : Fin 3 → ℝ) : (ofVector v).re = 0 ∧ imVector (ofVector v) = v :=
  ⟨rfl, by funext s; fin_cases s <;> rfl⟩

/-- The conjugation of quaternions, as a continuous linear map. -/
def starMap : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c q => Quaternion.star_smul c q }

/-- Quaternions with equal real and imaginary parts are equal. -/
theorem eq_of_parts {p q : ℍ[ℝ]} (hr : p.re = q.re) (hi : imVector p = imVector q) : p = q := by
  exact Quaternion.ext _ _ hr (congrFun hi 0) (congrFun hi 1) (congrFun hi 2)

theorem imVector_star (q : ℍ[ℝ]) : imVector (star q) = -imVector q := by
  funext s; fin_cases s <;> simp [imVector]

/-- The adjoint action of a quaternion on the vectors of `ℝ³`, as a matrix. -/
def adjointMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' ((imPart ∘L
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star q) ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] q) ∘L
      ofVector).toLinearMap)

theorem adjointMatrix_mulVec (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    adjointMatrix q *ᵥ v = imVector (q * ofVector v * star q) := by
  rw [adjointMatrix, LinearMap.toMatrix'_mulVec]
  rfl

variable {q : ℍ[ℝ]}

theorem self_mul_star_of_norm (hq : ‖q‖ = 1) : q * star q = 1 ∧ star q * q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]
  simp

theorem star_ofVector (v : Fin 3 → ℝ) : star (ofVector v) = -ofVector v := by
  refine eq_of_parts ?_ ?_
  · rw [Quaternion.re_star, Quaternion.re_neg, (ofVector_spec v).1, neg_zero]
  · rw [imVector_star, (ofVector_spec v).2, ← imPart_apply, map_neg, imPart_apply,
      (ofVector_spec v).2]

/-- A conjugate of an imaginary quaternion is imaginary. -/
theorem conj_ofVector (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    q * ofVector v * star q = ofVector (adjointMatrix q *ᵥ v) := by
  refine eq_of_parts ?_ ?_
  · have h : star (q * ofVector v * star q) = -(q * ofVector v * star q) := by
      rw [star_mul, star_mul, star_star, star_ofVector, neg_mul, mul_neg, mul_assoc]
    have h' := congrArg (fun p : ℍ[ℝ] => p.re) h
    simp only [Quaternion.re_star, Quaternion.re_neg] at h'
    rw [(ofVector_spec _).1]
    linarith
  · rw [(ofVector_spec _).2, adjointMatrix_mulVec]

/-- The commutator with an imaginary quaternion is twice the cross product. -/
theorem commutator_ofVector (p : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    p * ofVector v - ofVector v * p = ofVector ((2 : ℝ) • crossProduct (imVector p) v) := by
  refine eq_of_parts ?_ ?_
  · rw [Quaternion.re_sub, re_mul_imVector, re_mul_imVector, (ofVector_spec v).1,
      (ofVector_spec _).1, dotProduct_comm]
    ring
  · rw [← imPart_apply, map_sub, imPart_apply, imPart_apply, imVector_mul, imVector_mul,
      (ofVector_spec v).1, (ofVector_spec v).2, (ofVector_spec _).2,
      ← cross_anticomm (imVector p) v]
    module

/-- Conjugation with a unit quaternion is multiplicative. -/
theorem conj_mul (hq : ‖q‖ = 1) (a b : ℍ[ℝ]) :
    q * a * star q * (q * b * star q) = q * (a * b) * star q := by
  calc q * a * star q * (q * b * star q) = q * a * (star q * q) * b * star q := by noncomm_ring
    _ = _ := by rw [(self_mul_star_of_norm hq).2]; noncomm_ring

/-- The adjoint action of a unit quaternion respects the cross product. -/
theorem adjointMatrix_cross (hq : ‖q‖ = 1) (u v : Fin 3 → ℝ) :
    crossProduct (adjointMatrix q *ᵥ u) (adjointMatrix q *ᵥ v) =
      adjointMatrix q *ᵥ crossProduct u v := by
  have h : ofVector ((2 : ℝ) • crossProduct (adjointMatrix q *ᵥ u) (adjointMatrix q *ᵥ v)) =
      ofVector (adjointMatrix q *ᵥ ((2 : ℝ) • crossProduct u v)) := by
    rw [← conj_ofVector]
    conv_lhs => rw [← (ofVector_spec (adjointMatrix q *ᵥ u)).2]
    conv_rhs => rw [← (ofVector_spec u).2]
    rw [← commutator_ofVector, ← commutator_ofVector, ← conj_ofVector, ← conj_ofVector,
      conj_mul hq, conj_mul hq]
    noncomm_ring
  have h' := congrArg imVector h
  rw [(ofVector_spec _).2, (ofVector_spec _).2, mulVec_smul] at h'
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h'

/-- The adjoint action in terms of the parts of the quaternion. -/
theorem adjointMatrix_parts (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    adjointMatrix q *ᵥ v = (imVector q ⬝ᵥ v) • imVector q +
      q.re • (q.re • v + crossProduct (imVector q) v) -
        crossProduct (q.re • v + crossProduct (imVector q) v) (imVector q) := by
  rw [adjointMatrix_mulVec, imVector_mul, re_mul_imVector, imVector_mul, imVector_star,
    Quaternion.re_star, (ofVector_spec v).1, (ofVector_spec v).2]
  simp only [mul_zero, zero_sub, zero_smul, add_zero, map_neg, neg_smul, smul_neg, neg_neg]
  abel

/-- The adjoint action of a unit quaternion is orthogonal. -/
theorem adjointMatrix_mem (hq : ‖q‖ = 1) : adjointMatrix q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have h : ∀ u v, (adjointMatrix q *ᵥ u) ⬝ᵥ (adjointMatrix q *ᵥ v) = u ⬝ᵥ v := fun u v => by
    have e : ∀ a b : Fin 3 → ℝ, a ⬝ᵥ b = -(ofVector a * ofVector b).re := fun a b => by
      rw [re_mul_imVector, (ofVector_spec a).1, (ofVector_spec a).2, (ofVector_spec b).2]
      ring
    have hc : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
      rw [re_mul_imVector, re_mul_imVector, dotProduct_comm, mul_comm]
    have hr : ∀ a : ℍ[ℝ], (q * a * star q).re = a.re := fun a => by
      rw [hc, ← mul_assoc, (self_mul_star_of_norm hq).2, one_mul]
    rw [e, e u v, ← conj_ofVector, ← conj_ofVector, conj_mul hq, hr]
  rw [mem_orthogonalGroup_iff']
  ext s t
  have := h (Pi.single s 1) (Pi.single t 1)
  simpa [mul_apply, dotProduct, one_apply, Pi.single_apply, eq_comm] using this

/-- A rotation of the imaginary part of a quaternion conjugates its adjoint action. -/
theorem adjointMatrix_rotation {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {p : ℍ[ℝ]} (hr : p.re = q.re)
    (hi : imVector p = R *ᵥ imVector q) (v : Fin 3 → ℝ) :
    adjointMatrix p *ᵥ (R *ᵥ v) = R *ᵥ (adjointMatrix q *ᵥ v) := by
  simp only [adjointMatrix_parts, hr, hi, (rotation_mulVec hR _ _).1, (rotation_mulVec hR _ _).2,
    mulVec_sub, ← mulVec_smul, ← mulVec_add]

/-! ### Derivatives -/

variable {g : Coord → ℍ[ℝ]} {r : Coord}

/-- The derivative of the adjoint action of a unit quaternion. -/
theorem partialDeriv_adjointMatrix (hg : DifferentiableAt ℝ g r) (h1 : ∀ᶠ x in 𝓝 r, ‖g x‖ = 1)
    (μ : Fin 4) (v : Fin 3 → ℝ) :
    partialDeriv μ (fun x => adjointMatrix (g x) *ᵥ v) r =
      (2 : ℝ) • crossProduct (imVector (partialDeriv μ g r * star (g r)))
        (adjointMatrix (g r) *ᵥ v) := by
  have hS := starMap.hasFDerivAt.comp r hg.hasFDerivAt
  have hs : DifferentiableAt ℝ (fun x => star (g x)) r := hS.differentiableAt
  have hstar : fderiv ℝ (fun x => star (g x)) r (Pi.single μ 1) = star (partialDeriv μ g r) :=
    congrFun (congrArg DFunLike.coe hS.fderiv) _
  have hr := self_mul_star_of_norm h1.self_of_nhds
  have h0 : partialDeriv μ g r * star (g r) + g r * star (partialDeriv μ g r) = 0 := by
    have e : (fun x => g x * star (g x)) =ᶠ[𝓝 r] fun _ => 1 :=
      h1.mono fun x hx => (self_mul_star_of_norm hx).1
    have e' : partialDeriv μ (fun x => g x * star (g x)) r = 0 := by
      rw [partialDeriv, e.fderiv_eq]
      simp
    rw [partialDeriv, fderiv_fun_mul' hg hs] at e'
    simpa [partialDeriv, hstar, add_comm] using e'
  have e : (fun x => adjointMatrix (g x) *ᵥ v) =
      fun x => imPart (g x * ofVector v * star (g x)) := by
    funext x
    rw [adjointMatrix_mulVec, imPart_apply]
  have hm : DifferentiableAt ℝ (fun x => g x * ofVector v) r := hg.mul_const _
  have e1 : partialDeriv μ (fun x => g x * ofVector v * star (g x)) r =
      partialDeriv μ g r * ofVector v * star (g r) +
        g r * ofVector v * star (partialDeriv μ g r) := by
    rw [partialDeriv, fderiv_fun_mul' hm hs, fderiv_mul_const' hg]
    simp [partialDeriv, hstar, add_comm]
  have e2 : partialDeriv μ (fun x => adjointMatrix (g x) *ᵥ v) r =
      imPart (partialDeriv μ (fun x => g x * ofVector v * star (g x)) r) := by
    rw [e, partialDeriv, partialDeriv]
    exact congrFun (congrArg DFunLike.coe
      (imPart.hasFDerivAt.comp r (hm.mul hs).hasFDerivAt).fderiv) _
  have e3 : partialDeriv μ g r * ofVector v * star (g r) +
        g r * ofVector v * star (partialDeriv μ g r) =
      partialDeriv μ g r * star (g r) * (g r * ofVector v * star (g r)) -
        g r * ofVector v * star (g r) * (partialDeriv μ g r * star (g r)) := by
    calc _ = partialDeriv μ g r * (star (g r) * g r) * ofVector v * star (g r) +
          g r * ofVector v * (star (g r) * g r) * star (partialDeriv μ g r) := by
            rw [hr.2, mul_one, mul_one]
      _ = partialDeriv μ g r * star (g r) * (g r * ofVector v * star (g r)) -
          g r * ofVector v * star (g r) * -(g r * star (partialDeriv μ g r)) := by noncomm_ring
      _ = _ := by rw [← eq_neg_of_add_eq_zero_left h0]
  rw [e2, e1, e3, conj_ofVector, commutator_ofVector, imPart_apply, (ofVector_spec _).2]

/-- The connection `A` transformed by the gauge transformation `g`. -/
def gaugeConnection (g : Coord → ℍ[ℝ]) (A : Coord → Fin 4 → Fin 3 → ℝ) (x : Coord) (μ : Fin 4) :
    Fin 3 → ℝ :=
  adjointMatrix (g x) *ᵥ A x μ - (2 : ℝ) • imVector (partialDeriv μ g x * star (g x))

/-- The adjoint action of `g` carries the connection `A` to its transform. -/
theorem gaugeConnection_cross (hg : DifferentiableAt ℝ g r) (h1 : ∀ᶠ x in 𝓝 r, ‖g x‖ = 1)
    (A : Coord → Fin 4 → Fin 3 → ℝ) (μ : Fin 4) (v : Fin 3 → ℝ) :
    crossProduct (gaugeConnection g A r μ) (adjointMatrix (g r) *ᵥ v) =
      adjointMatrix (g r) *ᵥ crossProduct (A r μ) v -
        partialDeriv μ (fun x => adjointMatrix (g x) *ᵥ v) r := by
  rw [gaugeConnection, partialDeriv_adjointMatrix hg h1, map_sub, LinearMap.sub_apply,
    adjointMatrix_cross h1.self_of_nhds, map_smul, LinearMap.smul_apply]

/-- A vector whose cross products vanish is zero. -/
theorem eq_zero_of_cross {u : Fin 3 → ℝ} (h : ∀ v, crossProduct u v = 0) : u = 0 := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  simp only [cross_apply] at h0 h1
  funext s
  fin_cases s
  · simpa using congrFun h1 2
  · simpa using congrFun h0 2
  · simpa using congrFun h0 1

/-- Two maps over one map have the same Jacobian matrix off the branch plane. -/
theorem jacobian_eq_of_branchedCover {φ ψ : Coord → Coord} (hφ : DifferentiableAt ℝ φ r)
    (hψ : DifferentiableAt ℝ ψ r) (h : φ r = ψ r) (hp : ¬(φ r 2 = 0 ∧ φ r 3 = 0))
    (he : ∀ᶠ x in 𝓝 r, branchedCover (φ x) = branchedCover (ψ x)) :
    jacobian φ r = jacobian ψ r := by
  have hφ' := fun s => differentiableAt_pi.1 hφ s
  have hψ' := fun s => differentiableAt_pi.1 hψ s
  have hj : ∀ {χ : Coord → Coord}, DifferentiableAt ℝ χ r → ∀ ν μ,
      jacobian χ r ν μ = partialDeriv μ (fun x => χ x ν) r := fun {χ} hχ ν μ => by
    rw [jacobian, of_apply, partialDeriv, fderiv_pi fun s => differentiableAt_pi.1 hχ s]
    rfl
  have hs : ∀ s μ, partialDeriv μ (fun x => branchedCover (φ x) s) r =
      partialDeriv μ (fun x => branchedCover (ψ x) s) r := fun s μ => by
    have e : (fun x => branchedCover (φ x) s) =ᶠ[𝓝 r] fun x => branchedCover (ψ x) s :=
      he.mono fun x hx => congrFun hx s
    rw [partialDeriv, e.fderiv_eq, partialDeriv]
  have hsq : ∀ {χ : Coord → Coord} (_ : DifferentiableAt ℝ χ r) μ,
      partialDeriv μ (fun x => branchedCover (χ x) 2) r =
          2 * (χ r 2 * jacobian χ r 2 μ - χ r 3 * jacobian χ r 3 μ) ∧
        partialDeriv μ (fun x => branchedCover (χ x) 3) r =
          2 * (χ r 3 * jacobian χ r 2 μ + χ r 2 * jacobian χ r 3 μ) := fun {χ} hχ μ => by
    have hc := fun s => differentiableAt_pi.1 hχ s
    have hm : ∀ s t, DifferentiableAt ℝ (fun x => χ x s * χ x t) r := fun s t => (hc s).mul (hc t)
    have e2 : (fun x => branchedCover (χ x) 2) = fun x => χ x 2 * χ x 2 - χ x 3 * χ x 3 := by
      funext x; simp [branchedCover, pow_two]
    have e3 : (fun x => branchedCover (χ x) 3) = fun x => 2 * (χ x 2 * χ x 3) := by
      funext x; simp [branchedCover, mul_assoc]
    constructor
    · rw [e2, partialDeriv, fderiv_fun_sub (hm 2 2) (hm 3 3)]
      change partialDeriv μ (fun x => χ x 2 * χ x 2) r -
        partialDeriv μ (fun x => χ x 3 * χ x 3) r = _
      rw [partialDeriv_mul (hc 2) (hc 2), partialDeriv_mul (hc 3) (hc 3), hj hχ, hj hχ]
      ring
    · rw [e3, partialDeriv_mul (differentiableAt_const _) (hm 2 3),
        partialDeriv_mul (hc 2) (hc 3), hj hχ, hj hχ]
      simp [partialDeriv]
      ring
  ext ν μ
  have h0 := hs 0 μ
  have h1 := hs 1 μ
  have h2 := hs 2 μ
  have h3 := hs 3 μ
  rw [(hsq hφ μ).1, (hsq hψ μ).1, ← h] at h2
  rw [(hsq hφ μ).2, (hsq hψ μ).2, ← h] at h3
  have hne : φ r 2 ^ 2 + φ r 3 ^ 2 ≠ 0 := fun h' =>
    hp ⟨by nlinarith [sq_nonneg (φ r 2), sq_nonneg (φ r 3)],
      by nlinarith [sq_nonneg (φ r 2), sq_nonneg (φ r 3)]⟩
  fin_cases ν
  · exact (hj hφ 0 μ).trans (h0.trans (hj hψ 0 μ).symm)
  · exact (hj hφ 1 μ).trans (h1.trans (hj hψ 1 μ).symm)
  · refine mul_left_cancel₀ hne ?_
    simp only [Fin.reduceFinMk]
    linear_combination (φ r 2 * h2 + φ r 3 * h3) / 2
  · refine mul_left_cancel₀ hne ?_
    simp only [Fin.reduceFinMk]
    linear_combination (φ r 2 * h3 - φ r 3 * h2) / 2

/-- The adjoint action of the unit quaternions is uniformly Lipschitz. -/
theorem exists_dist_adjointMatrix_le : ∃ C > 0, ∀ q : ℍ[ℝ], ‖q‖ = 1 → ∀ u v : Fin 3 → ℝ,
    dist (adjointMatrix q *ᵥ u) (adjointMatrix q *ᵥ v) ≤ C * dist u v := by
  refine ⟨‖imPart‖ * ‖ofVector‖ + 1, by positivity, fun q hq u v => ?_⟩
  rw [dist_eq_norm, ← mulVec_sub, adjointMatrix_mulVec, ← imPart_apply, dist_eq_norm]
  refine (imPart.le_opNorm _).trans ?_
  rw [norm_mul, norm_mul, norm_star, hq, one_mul, mul_one]
  have h := mul_le_mul_of_nonneg_left (ofVector.le_opNorm (u - v)) (norm_nonneg imPart)
  nlinarith [norm_nonneg (u - v)]

/-- The entries of the adjoint action are smooth in the quaternion. -/
theorem contDiff_adjointMatrix (s t : Fin 3) :
    ContDiff ℝ ∞ fun q : ℍ[ℝ] => adjointMatrix q s t := by
  have e : (fun q : ℍ[ℝ] => adjointMatrix q s t) =
      fun q => imPart (q * ofVector (Pi.single t 1) * starMap q) s := by
    funext q
    have h := congrFun (adjointMatrix_mulVec q (Pi.single t 1)) s
    rw [mulVec_single_one] at h
    exact h
  rw [e]
  exact contDiff_pi.1 (imPart.contDiff.comp ((contDiff_id.mul contDiff_const).mul
    starMap.contDiff)) s

variable {U D : Set Coord} {φ : Coord → Coord} {h : Coord → Matrix (Fin 3) (Fin 3) ℝ}
  {Gi Gj : Coord → Matrix (Fin 4) (Fin 4) ℝ} {Ai Aj : Coord → Fin 4 → Fin 3 → ℝ}

/-- The difference of the gauge transform of a connection and the connection is carried by a change
of chart as a 1-form. -/
theorem IsChartChange.gaugeConnection_sub (hc : IsChartChange U D φ h Gi Gj Ai Aj)
    {f f' : Coord → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) (hf' : ContDiffOn ℝ ∞ f' D)
    (h1 : ∀ x, ‖f x‖ = 1) (h1' : ∀ x, ‖f' x‖ = 1)
    (hh : ∀ x ∈ U, h x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hff' : ∀ x ∈ U, (f' (φ x)).re = (f x).re ∧ imVector (f' (φ x)) = h x *ᵥ imVector (f x))
    (hr : r ∈ U) (μ : Fin 4) :
    ∑ ν, jacobian φ r ν μ • (gaugeConnection f' Aj (φ r) ν - Aj (φ r) ν) =
      h r *ᵥ (gaugeConnection f Ai r μ - Ai r μ) := by
  have hU := hc.isOpen_source.mem_nhds hr
  have hdφ := differentiableAt_of_contDiffOn hc.isOpen_source hc.contDiffOn_map hr
  have hdf := differentiableAt_of_contDiffOn hc.isOpen_source hf hr
  have hdf' := differentiableAt_of_contDiffOn hc.isOpen_target hf' (hc.mapsTo hr)
  have hdh : ∀ s t, DifferentiableAt ℝ (fun x => h x s t) r := fun s t =>
    differentiableAt_of_contDiffOn hc.isOpen_source (hc.contDiffOn_frames s t) hr
  set α : Fin 3 → ℝ := ∑ ν, jacobian φ r ν μ • Aj (φ r) ν with hα
  have hdk : DifferentiableAt ℝ (fun x => f' (φ x)) r := hdf'.comp r hdφ
  have e0 : ∑ ν, jacobian φ r ν μ • gaugeConnection f' Aj (φ r) ν =
      gaugeConnection (fun x => f' (φ x)) (fun _ _ => α) r μ := by
    have e : ∀ ν, gaugeConnection f' Aj (φ r) ν = adjointMatrix (f' (φ r)) *ᵥ Aj (φ r) ν -
      (2 : ℝ) • imVector (partialDeriv ν f' (φ r) * star (f' (φ r))) := fun _ => rfl
    rw [gaugeConnection, partialDeriv_comp hdφ hdf']
    simp only [e, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [hα, mulVec_sum, mulVec_smul]
    · rw [Finset.sum_mul, ← imPart_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [smul_mul_assoc, map_smul, imPart_apply, smul_comm]
  have hda : ∀ {k : Coord → ℍ[ℝ]}, DifferentiableAt ℝ k r → ∀ s t,
      DifferentiableAt ℝ (fun x => adjointMatrix (k x) s t) r := fun {k} hk s t =>
    ((contDiff_adjointMatrix s t).differentiable (by simp) (k r)).comp r hk
  have hdv : ∀ {M : Coord → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ s t, DifferentiableAt ℝ (fun x => M x s t) r) → ∀ v,
        DifferentiableAt ℝ (fun x => M x *ᵥ v) r := fun {M} hM v =>
    differentiableAt_pi.2 fun s => by
      simp only [mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun t _ => (hM s t).mul (differentiableAt_const _)
  have key : ∀ v, crossProduct (gaugeConnection (fun x => f' (φ x)) (fun _ _ => α) r μ - α -
      h r *ᵥ (gaugeConnection f Ai r μ - Ai r μ)) (h r *ᵥ (adjointMatrix (f r) *ᵥ v)) = 0 := by
    intro v
    have e1 : ∀ x ∈ U, adjointMatrix (f' (φ x)) *ᵥ (h x *ᵥ v) =
        h x *ᵥ (adjointMatrix (f x) *ᵥ v) := fun x hx =>
      adjointMatrix_rotation (hh x hx) (hff' x hx).1 (hff' x hx).2 v
    have a1 := gaugeConnection_cross hdk (Filter.Eventually.of_forall fun x => h1' (φ x))
      (fun _ _ => α) μ (h r *ᵥ v)
    have a2 := gaugeConnection_cross hdf (Filter.Eventually.of_forall h1) Ai μ v
    have a3 := hc.pull_connection r hr μ v
    have a4 := hc.pull_connection r hr μ (adjointMatrix (f r) *ᵥ v)
    rw [← hα] at a3 a4
    have p1 := partialDeriv_mulVec (μ := μ) (hda hdk) (hdv hdh v)
    have p2 := partialDeriv_mulVec (μ := μ) hdh (hdv (hda hdf) v)
    have p3 : partialDeriv μ (fun x => adjointMatrix (f' (φ x)) *ᵥ (h x *ᵥ v)) r =
        partialDeriv μ (fun x => h x *ᵥ (adjointMatrix (f x) *ᵥ v)) r := by
      rw [partialDeriv, Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset hU e1), partialDeriv]
    have a5 : adjointMatrix (f' (φ r)) *ᵥ (h r *ᵥ crossProduct (Ai r μ) v) =
        h r *ᵥ (adjointMatrix (f r) *ᵥ crossProduct (Ai r μ) v) :=
      adjointMatrix_rotation (hh r hr) (hff' r hr).1 (hff' r hr).2 _
    rw [e1 r hr, a3, mulVec_sub, a5] at a1
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      (rotation_mulVec (hh r hr) _ _).1, map_sub, LinearMap.sub_apply, mulVec_sub, a1, a4, a2,
      mulVec_sub]
    linear_combination (norm := abel) p1 - p2 - p3
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [e0, ← hα, ← sub_eq_zero]
  refine eq_zero_of_cross fun u => ?_
  have hu := key ((adjointMatrix (f r))ᵀ *ᵥ ((h r)ᵀ *ᵥ u))
  rwa [mulVec_mulVec _ (adjointMatrix (f r)), (mem_orthogonalGroup_iff _ _).1
    (adjointMatrix_mem (h1 r)), one_mulVec, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).1
    (mem_specialOrthogonalGroup_iff.1 (hh r hr)).1, one_mulVec] at hu

/-! ### Gauge transformations of the orbifold bundle -/

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  {B : ConeBundle X S} {p : ℕ}

/-- The gauge transformation in the chart `i` has norm one. -/
theorem norm_gauge (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) (i : B.Index) (x : Coord) :
    ‖(g i x : ℍ[ℝ])‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (g i x).2

/-- The difference of the gauge transform of a connection and the connection is a section of the
adjoint bundle. -/
theorem gaugeConnection_transition (g : B.smoothGaugeGroup) {i j : B.Index} {r y : Coord}
    (hr : r ∈ B.coverDomain i) (hy : y ∈ B.coverDomain j)
    (he : B.coverChart i r = B.coverChart j y) (hS : B.coverChart i r ∉ S) {φ : Coord → Coord}
    {U : Set Coord} (hU : IsOpen U) (hrU : r ∈ U) (hφ : ContDiffOn ℝ ∞ φ U) (hφr : φ r = y)
    (hm : Set.MapsTo φ U (B.coverDomain j))
    (hover : ∀ x ∈ U, B.coverChart j (φ x) = B.coverChart i x) (μ : Fin 4) :
    ∑ ν, jacobian φ r ν μ •
        (gaugeConnection (fun x => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) j x)
          (B.connection j) y ν - B.connection j y ν) =
      B.transition i j r y *ᵥ
        (gaugeConnection (fun x => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i x)
          (B.connection i) r μ - B.connection i r μ) := by
  obtain ⟨V, ψ, h, hc, hVi, hrV, rfl, hV⟩ := B.exists_isChartChange hr hy he hS
  have hj : jacobian φ r = jacobian ψ r := by
    refine jacobian_eq_of_branchedCover (differentiableAt_of_contDiffOn hU hφ hrU)
      (differentiableAt_of_contDiffOn hc.isOpen_source hc.contDiffOn_map hrV) hφr (fun hp => hS ?_)
      ?_
    · rw [he, B.coverChart_mem_iff hy, ← hφr]
      exact hp
    · filter_upwards [hU.mem_nhds hrU, hc.isOpen_source.mem_nhds hrV] with x hxU hxV
      exact B.injOn_chart j (hm hxU) (hc.mapsTo hxV) ((hover x hxU).trans (hV x hxV).1.symm)
  rw [hj, ← (hV r hrV).2.2.1]
  exact hc.gaugeConnection_sub ((g.2.1 i).mono hVi) (g.2.1 j) (norm_gauge _ i) (norm_gauge _ j)
    (fun x hx => by
      rw [(hV x hx).2.2.1]
      exact B.transition_mem i j x (hVi hx) (ψ x) (hc.mapsTo hx) (hV x hx).1.symm (hV x hx).2.1)
    (fun x hx => by
      rw [(hV x hx).2.2.1]
      exact g.2.2.2 i j x (hVi hx) (ψ x) (hc.mapsTo hx) (hV x hx).1.symm (hV x hx).2.1) hrV μ

/-- The entries of the adjoint action of a smooth gauge transformation are smooth. -/
theorem contDiffOn_adjointMatrix (g : B.smoothGaugeGroup) (i : B.Index) (s t : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => adjointMatrix
      ((g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i x : ℍ[ℝ]) s t) (B.coverDomain i) :=
  (contDiff_adjointMatrix s t).comp_contDiffOn (g.2.1 i)

/-- A smooth matrix acts smoothly. -/
theorem contDiffOn_mulVec {D : Set Coord} {M : Coord → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s t, ContDiffOn ℝ ∞ (fun x => M x s t) D) {v : Coord → Fin 3 → ℝ}
    (hv : ∀ s, ContDiffOn ℝ ∞ (fun x => v x s) D) (s : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => (M x *ᵥ v x) s) D := by
  simp only [mulVec, dotProduct]
  exact ContDiffOn.sum fun t _ => (hM s t).mul (hv t)

variable (B)

/-- The gauge transform of the connection of the bundle minus this connection, as an orbifold
1-form. -/
def gaugeForm (g : B.smoothGaugeGroup) : B.forms 1 where
  val i x idx := (B.coverDomain i).indicator (fun y =>
    gaugeConnection (fun z => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i z) (B.connection i) y
      (idx 0) - B.connection i y (idx 0)) x
  property := by
    refine ⟨fun i idx b => ?_, fun i x hx => ?_, fun i x idx σ => ?_,
      fun i j U φ hU hUi hm hφ hl r hr hS idx => ?_⟩
    · refine ContDiffOn.congr (f := fun x => (gaugeConnection
        (fun z => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i z) (B.connection i) x (idx 0) -
          B.connection i x (idx 0)) b) ?_ fun x hx => by simp only [Set.indicator_of_mem hx]
      have hd := contDiffOn_partialDeriv (B.isOpen_coverDomain i) (g.2.1 i) (idx 0)
      have hs : ContDiffOn ℝ ∞ (fun x => star
          ((g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i x : ℍ[ℝ])) (B.coverDomain i) :=
        starMap.contDiff.comp_contDiffOn (g.2.1 i)
      exact ((contDiffOn_mulVec (contDiffOn_adjointMatrix g i)
        (B.contDiffOn_connection i (idx 0)) b).sub (contDiffOn_const.smul (contDiffOn_pi.1
          (imPart.contDiff.comp_contDiffOn (hd.mul hs)) b))).sub
            (B.contDiffOn_connection i (idx 0) b)
    · funext idx
      exact Set.indicator_of_notMem hx _
    · rw [Subsingleton.elim σ 1]
      simp
    · rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
      have h := gaugeConnection_transition g (hUi hr) (hm hr) (hl r hr).symm hS hU hr hφ rfl hm hl
        (idx 0)
      simpa [Set.indicator_of_mem (hUi hr), Set.indicator_of_mem (hm hr)] using h

theorem connection_add_gaugeForm (g : B.smoothGaugeGroup) {i : B.Index} {r : Coord}
    (hr : r ∈ B.coverDomain i) (μ : Fin 4) :
    B.connection i r μ + (B.gaugeForm g : B.Index → TensorField 1) i r ![μ] =
      gaugeConnection (fun z => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i z) (B.connection i) r
        μ := by
  have h : (B.gaugeForm g : B.Index → TensorField 1) i r ![μ] =
      gaugeConnection (fun z => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i z) (B.connection i)
        r μ - B.connection i r μ :=
    Set.indicator_of_mem hr fun y => gaugeConnection _ (B.connection i) y μ - B.connection i y μ
  rw [h, add_sub_cancel]

/-- The adjoint action of a field of unit quaternions on tensor fields. -/
def adjointField (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) (p : ℕ) :
    (B.Index → TensorField p) →ₗ[ℝ] (B.Index → TensorField p) where
  toFun a i x idx := adjointMatrix (g i x : ℍ[ℝ]) *ᵥ a i x idx
  map_add' _ _ := by funext i x idx; exact mulVec_add _ _ _
  map_smul' c a := by funext i x idx; exact mulVec_smul (adjointMatrix (g i x : ℍ[ℝ])) c (a i x idx)

/-- The adjoint action of a smooth gauge transformation keeps the smooth orbifold forms. -/
theorem adjointField_mem (g : B.smoothGaugeGroup) {a : B.Index → TensorField p}
    (ha : a ∈ B.forms p) : B.adjointField g p a ∈ B.forms p := by
  refine ⟨fun i idx => contDiffOn_mulVec (contDiffOn_adjointMatrix g i) (ha.1 i idx),
    fun i x hx => ?_, fun i x idx σ => ?_, fun i j U φ hU hUi hm hφ hl r hr hS idx => ?_⟩
  · funext idx
    simp [adjointField, ha.2.1 i x hx]
  · simp only [adjointField, LinearMap.coe_mk, AddHom.coe_mk, ha.2.2.1 i x idx σ, mulVec_smul]
  · obtain ⟨h1, h2⟩ := g.2.2.2 i j r (hUi hr) (φ r) (hm hr) (hl r hr).symm hS
    simp only [adjointField, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← adjointMatrix_rotation (B.transition_mem i j r (hUi hr) (φ r) (hm hr) (hl r hr).symm hS)
      h1 h2, ← ha.2.2.2 i j U φ hU hUi hm hφ hl r hr hS idx]
    simp only [mulVec_sum, mulVec_smul]

/-- The adjoint action carries the covariant derivatives by the connection of the bundle to those by
its gauge transform. -/
theorem sobolevNormSq_adjointField (g : B.smoothGaugeGroup) {a : B.Index → TensorField p}
    (ha : a ∈ B.forms p) (k : ℕ) :
    (B.shift (B.gaugeForm g)).sobolevNormSq k (B.adjointField g p a) = B.sobolevNormSq k a := by
  have hJ : ∀ r, jacobian id r = 1 := fun r => by
    ext ν μ
    simp [jacobian, one_apply, Pi.single_apply]
  have hpull : ∀ {q : ℕ} (b : TensorField q) r idx, pullTensor id b r idx = b r idx :=
    fun {q} b r idx => by
      rw [pullTensor, Finset.sum_eq_single idx]
      · simp [hJ]
      · intro idx' _ hne
        obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hJ, one_apply_ne hs]), zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
  have hc : ∀ i, IsChartChange (B.coverDomain i) (B.coverDomain i) id
      (fun x => adjointMatrix ((g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i x : ℍ[ℝ]))
      (B.metric i) (B.metric i) (B.connection i) ((B.shift (B.gaugeForm g)).connection i) :=
    fun i => ⟨B.isOpen_coverDomain i, B.isOpen_coverDomain i, contDiff_id.contDiffOn,
      Set.mapsTo_id _, contDiffOn_adjointMatrix g i, B.contDiffOn_metric i, B.posDef_metric i,
      fun x _ => by simp [hJ], fun x _ => by simp [hJ], fun x hx μ v => by
        rw [← gaugeConnection_cross (differentiableAt_of_contDiffOn (B.isOpen_coverDomain i)
          (g.2.1 i) hx) (Eventually.of_forall (norm_gauge _ i)),
          ← B.connection_add_gaugeForm g hx μ]
        have hs : ∑ ν, jacobian id x ν μ • (B.shift (B.gaugeForm g)).connection i (id x) ν =
            (B.shift (B.gaugeForm g)).connection i x μ := by
          simp [hJ, one_apply]
        rw [hs]
        rfl⟩
  have he : ∀ l x, (B.shift (B.gaugeForm g)).energyDensity l (B.adjointField g p a) x =
      B.energyDensity l a x := fun l x => by
    refine iSup_congr fun i => iSup_congr fun r => iSup_congr fun hr => iSup_congr fun hx => ?_
    exact congrArg (fun t : ℝ => ENNReal.ofReal (t / p.factorial))
      ((hc i).tensorLengthSq_pullTensor hr (adjointMatrix_mem (norm_gauge _ i r))
        ((hc i).pullTensor_iterCovDeriv (B.contDiffOn_metric i) (B.posDef_metric i)
          (B.contDiffOn_connection i) ((B.shift (B.gaugeForm g)).contDiffOn_connection i)
          (fun idx => contDiffOn_form ha i idx)
          (fun idx => contDiffOn_form (B.adjointField_mem g ha) i idx)
          (fun x _ idx => hpull _ x idx) l r hr)).symm
  refine Finset.sum_congr rfl fun l _ => ?_
  exact lintegral_congr fun x => he l x

/-- The adjoint action of a smooth gauge transformation keeps the fields of class `Ľ²_k`. -/
theorem adjointField_mem_sobolevForms (g : B.smoothGaugeGroup) {k : ℕ} {b : B.Index → TensorField p}
    (hb : b ∈ B.sobolevForms p k) : B.adjointField g p b ∈ B.sobolevForms p k := by
  obtain ⟨C, hC⟩ := B.exists_sobolevNormSq_shift_le (B.gaugeForm g) k p
  refine Submodule.span_induction (p := fun b _ => B.adjointField g p b ∈ B.sobolevForms p k)
    (fun b hb => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hb
  obtain ⟨h0, a, ha, hlim⟩ := hb
  refine Submodule.subset_span ⟨fun i x hx => ?_,
    fun n => ⟨B.adjointField g p (a n), B.adjointField_mem g (a n).2⟩, ?_, fun i idx => ?_⟩
  · funext idx
    simp [adjointField, h0 i x hx]
  · have h := ENNReal.Tendsto.const_mul ha (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun mn => ?_
    have hmn := (B.forms p).sub_mem (a mn.1).2 (a mn.2).2
    rw [← B.sobolevNormSq_adjointField g hmn k]
    simpa only [map_sub] using (hC _ (B.adjointField_mem g hmn)).2
  · obtain ⟨L, hL0, hL⟩ := exists_dist_adjointMatrix_le
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx => ?_
    obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hlim i idx) (ε / L)
      (div_pos hε hL0) x hx
    refine ⟨t, ht, h.mono fun n hn y hy => ?_⟩
    refine (hL _ (norm_gauge _ i y) _ _).trans_lt ?_
    rw [mul_comm, ← lt_div_iff₀ hL0]
    exact hn y hy

end ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}

/-- The gauge transform `g A g⁻¹ - (dg) g⁻¹` of a singular connection of class `Ľ²_k` by a smooth
gauge transformation is one. -/
theorem exists_gaugeTransform_mem (B : ConeBundle X S) (g : B.smoothGaugeGroup) {k : ℕ}
    {A : B.Index → Coord → Fin 4 → Fin 3 → ℝ} (hA : A ∈ singularConnectionSpace B k) :
    ∃ A' ∈ singularConnectionSpace B k, ∀ i, ∀ x ∈ B.coverDomain i, ∀ μ,
      A' i x μ = gaugeConnection (fun y => (g : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i y) (A i) x
        μ := by
  rw [singularConnectionSpace, AffineSubspace.mem_mk', vsub_eq_sub] at hA
  obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 hA
  refine ⟨B.connection + B.components ((B.gaugeForm g : B.Index → TensorField 1) +
    B.adjointField g 1 a), ?_, fun i x hx μ => ?_⟩
  · rw [singularConnectionSpace, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.mem_map_of_mem (add_mem (B.forms_le_sobolevForms 1 k (B.gaugeForm g).2)
      (B.adjointField_mem_sobolevForms g ha))
  · have hAi : A i x μ = B.connection i x μ + a i x ![μ] := by
      have h := congrFun (congrFun (congrFun he i) x) μ
      exact (add_eq_of_eq_sub' h).symm
    change B.connection i x μ + ((B.gaugeForm g : B.Index → TensorField 1) i x ![μ] +
      adjointMatrix _ *ᵥ a i x ![μ]) = _
    rw [← add_assoc, B.connection_add_gaugeForm g hx, gaugeConnection, gaugeConnection, hAi,
      mulVec_add]
    abel

end InstantonFloer
