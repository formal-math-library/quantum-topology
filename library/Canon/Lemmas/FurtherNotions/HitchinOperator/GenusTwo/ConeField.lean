/-
The gradient field of a section on the cone over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Invariance
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing
import Canon.Lemmas.FurtherNotions.HitchinOperator.FrameTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeNorm

/-!
# The gradient field of a section on the cone

Hitchin's tensor contracts the derivative of a section of a power of the line bundle to a field on
the cone over the moduli space.  It is the combination of Hamiltonian fields that appears in
Hitchin's operator.

## Main results

* `FurtherNotions.HitchinOperator.sum_dFunction_mul`
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn Disproofs
open scoped ComplexConjugate Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N m r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hfr : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  {s : IrrTotal Q → ℂ} {p : IrrTotal Q} {δ : Fin m → ℂ}

/-- The contraction of Hitchin's tensor with the derivative of a section: its coefficients along the
fields of a frame. -/
def frameContraction (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (s : IrrTotal Q → ℂ) (j : Fin r) (p : IrrTotal Q) :
    ℂ :=
  ∑ k, hitchinCoeff (curvatureMap Q) Y
    (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
    (coordVariation Q C y i) j k (Q.projIrr p) * fieldDeriv (W k) s p

/-- The covector of the image of a vector under the complex structure. -/
theorem isFrameCovector_complexStructure {Z : Q.Total → Fin m → ℂ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {x : EuclideanSpace ℝ (Fin (moduliDim g n))} {β : Fin m → ℂ}
    (hβ : IsFrameCovector Q Z p (Q.complexStructure h hh (Q.projIrr p)) x β) :
    IsFrameCovector Q Z p (Q.complexStructure h hh (Q.projIrr p))
      (Q.complexStructure h hh (Q.projIrr p) x) (-Complex.I • β) := by
  refine ⟨by rw [smul_dotProduct, hβ.apply_self, smul_zero], fun v => ?_⟩
  have h0 : ∀ X Y, Q.curvatureForm (Q.projIrr p) X Y =
      2 * Real.pi * Q.form (Q.projIrr p) X Y := fun _ _ => rfl
  have h1 := form_complexStructure Q h hh (Q.projIrr p) x (Q.dproj p v)
  have h2 : Q.form (Q.projIrr p) (Q.complexStructure h hh (Q.projIrr p) x) (Q.dproj p v) =
      -Q.form (Q.projIrr p) x (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v)) := by
    rw [form_complexStructure_comm, form_swap]
  rw [smul_dotProduct, hβ.apply_mfderiv]
  simp only [h0, h1, h2]
  push_cast
  simp only [smul_eq_mul]
  linear_combination (Real.pi * Q.form (Q.projIrr p) x
    (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v))) * Complex.I_mul_I

include hfr in
/-- The contraction of Hitchin's tensor with the derivative of a section gives sections. -/
theorem frameContraction_mem {k : ℕ+} (hs : s ∈ Q.smoothSections k) (i : Fin N)
    (j : Fin r) :
    frameContraction Q C Y W y i s j ∈ Q.smoothSections k := by
  let := Q.charted
  let := Q.isManifold
  refine ⟨contMDiff_finsetSum fun l _ => contMDiff_complex_mul (contMDiff_moduliCoeff hfr
    (contMDiff_complexStructure_dual (C := C) hfr) y i j l)
      (contMDiff_fieldDeriv hs.1 (hfr.contMDiff_lift l)), fun c p p' hc => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  obtain rfl : rotation Q.toPrequantumModuli t p = p' := Subtype.ext hc
  have h0 : ((Circle.exp t : Circle) : ℂ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have h1 : ∀ x, s (rotation Q.toPrequantumModuli t x) =
      (((Circle.exp t : Circle) : ℂ) ^ (k : ℕ))⁻¹ * s x := fun x => by
    rw [← hs.2 (Circle.exp t) x (rotation Q.toPrequantumModuli t x) rfl, mul_comm (s _),
      inv_mul_cancel_left₀ h0]
  have h2 : Q.projIrr (rotation Q.toPrequantumModuli t p) = Q.projIrr p :=
    Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨Circle.exp t, hc⟩).symm
  simp only [frameContraction, h2, hfr.fieldDeriv_rotation (isCircleConnection Q.toPrequantumModuli)
    rfl (eq_zero_of_curvatureMap Q) hs.1 h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

include hfr hF hy

/-- The contraction of Hitchin's tensor with the derivative of a section, as a one-form. -/
theorem sum_dFunction_mul (i : Fin N) (hδ : δ ⬝ᵥ Z y p.1 = 0)
    (hs : ∀ v, Q.θ p v = 0 → rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v =
      δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v)
    {x : EuclideanSpace ℝ (Fin (moduliDim g n))} {β : Fin m → ℂ} (hβ : IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) x β) :
    ∑ j, (Q.dFunction (H j) (Q.projIrr p) x : ℂ) * frameContraction Q C Y W y i s j p =
      -(2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) := by
  let := Q.charted
  let := Q.isManifold
  have hD := differentiable_complexStructure_lift Q C
  obtain ⟨D, hDs, hDp⟩ := exists_dprojL Q p
  obtain ⟨R, hR⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hDs)
  have hR : ∀ X, Q.dproj p (R X) = X := fun X => (hDp _).trans (LinearMap.congr_fun hR X)
  let L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ :=
    { toFun := fun X => δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p (R X)
      map_add' := fun X X' => by rw [map_add, map_add, dotProduct_add]
      map_smul' := fun t X => by rw [map_smul, map_smul, dotProduct_smul]; rfl }
  have hLJ : ∀ X, L (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) X) =
      Complex.I * L X := fun X =>
    hF.dotProduct_rawDeriv_rotated hy hδ (by rw [hR, hR])
  have hL : ∀ v, L (Q.dproj p v) = δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v := fun v => by
    have h1 : Q.dproj p (R (Q.dproj p v) - v) = 0 := by
      rw [hDp, map_sub, ← hDp, ← hDp, hR, sub_self]
    have h2 := hF.dotProduct_rawDeriv_rotated hy hδ (v := R (Q.dproj p v) - v)
      (v' := R (Q.dproj p v) - v) (by
        rw [h1]
        exact (map_zero (Q.J (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))).symm)
    have h3 : (1 - Complex.I) * δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p (R (Q.dproj p v) - v) = 0 := by
      linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_left fun h => by simpa using congrArg Complex.im h
    rw [map_sub, dotProduct_sub] at h4
    exact sub_eq_zero.1 h4
  have h1 : ∀ j, frameContraction Q C Y W y i s j p =
      L (coordVariation Q C y i (Q.projIrr p) (Y j (Q.projIrr p))) := fun j => by
    have h2 := sum_hitchinCoeff_mul hfr (J' := coordVariation Q C y i) (C.isTeichmullerPoint_lift y)
      (Q.projIrr p) L j
    rw [hLJ] at h2
    have h3 : ∀ k, fieldDeriv (W k) s p = L (X k (Q.projIrr p)) := fun k => by
      exact (hs (W k p) (hfr.form_lift k p)).trans
        ((hL (W k p)).symm.trans (congrArg L (hfr.proj_lift k p)))
    simp only [frameContraction, h3]
    rw [h2]
    linear_combination (-2⁻¹ * L (coordVariation Q C y i (Q.projIrr p) (Y j (Q.projIrr p)))) *
      Complex.I_mul_I
  obtain ⟨v, hv⟩ := hDs (coordVariation Q C y i (Q.projIrr p) x)
  rw [← hDp] at hv
  rw [← hF.dotProduct_rawDeriv_variation hy hD i hβ hδ hv, ← hL, hv]
  simp only [h1]
  have h2 := congrArg L (congrArg (isLinearMap_coordVariation hD y i (Q.projIrr p)).mk'
    (hfr.sum_smul_dual (Q.projIrr p) x))
  simp only [map_sum, map_smul, Complex.real_smul] at h2
  exact h2

/-- The contraction on the derivatives of the coordinates. -/
theorem sum_frameContraction_mul (i : Fin N) (hδ : δ ⬝ᵥ Z y p.1 = 0)
    (hs : ∀ v, Q.θ p v = 0 → rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v =
      δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v)
    {γ : Fin r → Fin m → ℂ} (hγ : ∀ j, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (X j (Q.projIrr p)) (γ j)) {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))} {β : Fin m → ℂ}
    (hβ : IsFrameCovector Q (Z y) p (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)
      (Q.projIrr p)) (Q.dproj p v) β) :
    ∑ j, frameContraction Q C Y W y i s j p * (γ j ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1))
        𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) = 0 ∧
      ∑ j, frameContraction Q C Y W y i s j p * conj (γ j ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1))
        𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) =
          -(2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) := by
  let := Q.charted
  let := Q.isManifold
  have h1 := sum_dFunction_mul hfr hF hy i hδ hs hβ
  have h2 := sum_dFunction_mul hfr hF hy i hδ hs (isFrameCovector_complexStructure hβ)
  have h3 : ∀ j, γ j ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v = ((Q.dFunction (H j) (Q.projIrr p) (Q.dproj p v) : ℂ) -
        Complex.I * Q.dFunction (H j) (Q.projIrr p) (Q.complexStructure (C.lift y)
          (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v))) / 2 := fun j => by
    have h4 : ∀ x, Q.curvatureForm (Q.projIrr p) (X j (Q.projIrr p)) x =
      Q.dFunction (H j) (Q.projIrr p) x := fun x => hfr.form_hamiltonian j (Q.projIrr p) x
    rw [← h4, ← h4]
    exact (hγ j).apply_mfderiv v
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
  simp only [h3, map_div₀, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofNat]
  have h5 : ∀ (a b φ : Fin r → ℂ) (c : ℂ), ∑ j, φ j * ((a j - c * b j) / 2) =
      (∑ j, a j * φ j - c * ∑ j, b j * φ j) / 2 := fun a b φ c => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · rw [h5, h1, h2]
    linear_combination (-(δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) * Complex.I_mul_I
  · rw [h5, h1, h2]
    linear_combination (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β) * Complex.I_mul_I

variable (hm : moduliDim g n + 2 = 2 * m)
include hm

/-- The contraction of Hitchin's tensor with the derivatives of type `(1, 0)` of the functions of a
frame vanishes. -/
theorem sum_frameContraction_smul (i : Fin N) (hδ : δ ⬝ᵥ Z y p.1 = 0)
    (hs : ∀ v, Q.θ p v = 0 → rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v =
      δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v)
    {γ : Fin r → Fin m → ℂ} (hγ : ∀ j, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (X j (Q.projIrr p)) (γ j)) : ∑ j, frameContraction Q C Y W y i s j p • γ j = 0 := by
  refine dotProduct_eq _ _ fun w => ?_
  obtain ⟨v, -, hw⟩ := exists_eq_smul_add_horizontal hF hy hm p w
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), 0)
  have h1 := (sum_frameContraction_mul hfr hF hy i hδ hs hγ
    (hF.isFrameCovector_formDbar hy hm (Prod.ext_iff.1 hv').1)).1
  rw [hw, sum_dotProduct, zero_dotProduct, ← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, dotProduct_add, dotProduct_smul, (hγ j).apply_self, smul_zero, zero_add,
    smul_eq_mul]

/-- **The gradient field on the cone**: the contraction of Hitchin's tensor with the derivatives of
type `(0, 1)` of the functions of a frame. -/
theorem sum_frameContraction_star (i : Fin N) (hδ : δ ⬝ᵥ Z y p.1 = 0)
    (hs : ∀ v, Q.θ p v = 0 → rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v =
      δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v)
    {γ : Fin r → Fin m → ℂ} (hγ : ∀ j, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (X j (Q.projIrr p)) (γ j)) :
    -Complex.I • ∑ j, frameContraction Q C Y W y i s j p • star (γ j) =
      ((2 : ℂ) • evalMatrix (q y i) (Z y p.1) *ᵥ δ -
        (2 * (frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ δ)) • Z y p.1) ᵥ*
          levi (coneNorm Z y) (Z y p.1) := by
  refine dotProduct_eq _ _ fun w => ?_
  obtain ⟨v, hv, hw⟩ := exists_eq_smul_add_horizontal hF hy hm p (star w)
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), 0)
  have hβ := hF.isFrameCovector_formDbar hy hm (Prod.ext_iff.1 hv').1
  have h1 := (sum_frameContraction_mul hfr hF hy i hδ hs hγ hβ).2
  have h2 := levi_coneNorm_rawDeriv hF hy hm hv hβ
  set β := formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v'
  have h3 : ∀ β : Fin m → ℂ, evalMatrix (q y i) (Z y p.1) *ᵥ δ ⬝ᵥ β =
      δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β := fun β => by
    have h4 : (evalMatrix (q y i) (Z y p.1))ᵀ = evalMatrix (q y i) (Z y p.1) :=
      Matrix.ext fun a b => congrArg (MvPolynomial.eval (Z y p.1)) (hF.tensor_symm y hy i b a)
    rw [dotProduct_mulVec, ← mulVec_transpose, h4]
  have h4 : ∑ j, (frameContraction Q C Y W y i s j p • star (γ j)) ⬝ᵥ w =
      -(2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : γ j ⬝ᵥ star w = γ j ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v := by
      rw [hw, dotProduct_add, dotProduct_smul, (hγ j).apply_self, smul_zero, zero_add]
    rw [← h5, smul_dotProduct, smul_eq_mul]
    congr 1
    simp [dotProduct]
  rw [smul_dotProduct, sum_dotProduct, h4, ← dotProduct_mulVec]
  have h5 : levi (coneNorm Z y) (Z y p.1) *ᵥ w =
      conj (frameCovector Z y p ⬝ᵥ star w) • frameCovector Z y p + Complex.I • β := by
    conv_lhs => rw [← star_star w, hw]
    rw [star_add, star_smul, mulVec_add, mulVec_smul, levi_coneNorm_self hF hy hm, h2]
    rfl
  have h6 : Z y p.1 ⬝ᵥ frameCovector Z y p = 1 := by
    rw [dotProduct_comm, hF.frameCovector_dotProduct_self hy hm]
  have h7 : Z y p.1 ⬝ᵥ β = 0 := by rw [dotProduct_comm, hβ.apply_self]
  rw [h5]
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, h3, h6, h7,
    smul_eq_mul]
  rw [dotProduct_comm (frameCovector Z y p) (evalMatrix _ _ *ᵥ _), h3]
  ring

end FurtherNotions.HitchinOperator

end
