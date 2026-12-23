/-
The complex structure of a unit vector field is left multiplication of quaternions.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.EquivariantDeformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ComplexStructure
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Pairs of forms as quaternions

In an orthonormal frame of the orientation a pair of a section and a 1-form is a quaternion with
coefficients in the Lie algebra.  The complex structure of a unit vector field multiplies it on the
left by the field, and the symbol of the extended Hessian multiplies it on the right by minus the
covector.

## Main results

* `InstantonFloer.Admissible.UnitField.quaternion_pairI`: left multiplication by the field.
* `InstantonFloer.Admissible.UnitField.pairI_pairI`: the square is `-1`.
* `InstantonFloer.Admissible.UnitField.pairI_hessianCommutator`: the structure commutes with the
  symbol of the extended Hessian.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set InstantonWeb GaugeAnalysis

noncomputable section

namespace InstantonFloer.Admissible

/-- The quaternion of a number `γ` and a covector `b`, in the frame given by the columns of `E`. -/
def frameQuaternion (E : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ) (b : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨γ, (b ᵥ* E) 0, (b ᵥ* E) 1, (b ᵥ* E) 2⟩

section Frame

variable {E G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm) (hE : Eᵀ * G * E = 1) (h0 : 0 < E.det)

include hE h0 in
/-- The volume of the frame. -/
private theorem inv_sqrt_det : (Real.sqrt G.det)⁻¹ = E.det := by
  have h := congrArg Matrix.det hE
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h1 : G.det = E.det⁻¹ ^ 2 := by
    field_simp
    linarith
  rw [h1, Real.sqrt_sq (inv_nonneg.2 h0.le), inv_inv]

include hG hE h0 in
/-- The star of the product of two covectors is their cross product in the frame. -/
private theorem star_vecMul (p b : Fin 3 → ℝ) :
    ((Real.sqrt G.det)⁻¹ • G *ᵥ (p ⨯₃ b)) ᵥ* E = (p ᵥ* E) ⨯₃ (b ᵥ* E) := by
  have h : E.det • (G * E) = Eᵀ.adjugate := by
    have := congrArg (fun M => Eᵀ.adjugate * M) hE
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.det_transpose] at this
    simpa using this
  rw [inv_sqrt_det hE h0, Matrix.smul_vecMul, ← Matrix.vecMul_transpose, hG.eq,
    Matrix.vecMul_vecMul, ← Matrix.vecMul_smul, h]
  ext j
  fin_cases j <;>
  simp [cross_apply, Matrix.adjugate_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
  ring

include hG hE in
/-- A covector at a vector, in the frame. -/
private theorem dotProduct_vecMul (v b : Fin 3 → ℝ) : (G *ᵥ v) ᵥ* E ⬝ᵥ b ᵥ* E = v ⬝ᵥ b := by
  have h : G * (E * Eᵀ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hE)
  rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.vecMul_transpose, hG.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

end Frame

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A}

section Point

variable {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) {E : Matrix (Fin 3) (Fin 3) ℝ}
  (hE : Eᵀ * g.gram i x * E = 1) (h0 : 0 < E.det) (c : End3 →ₗ[ℝ] ℝ)

include hx in
/-- The matrix of the metric is symmetric. -/
private theorem isSymm_gram : (g.gram i x).IsSymm := by
  have h := (g.posDef_gram i x hx).1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The pair `u` at the point `x` of the chart `i` as a quaternion, through the functional `c`. -/
def FramePair.quaternion (E : Matrix (Fin 3) (Fin 3) ℝ) (c : End3 →ₗ[ℝ] ℝ) (u : FramePair A)
    (i : A.Index) (x : Coord 3) : ℍ[ℝ] :=
  frameQuaternion E (c (u.1 i x)) fun μ => c (u.2 i x μ)

include hx hE h0 in
/-- **The complex structure is left multiplication by the field**, in each orthonormal frame of the
orientation. -/
theorem UnitField.quaternion_pairI (ξ : UnitField g) (u : FramePair A) :
    FramePair.quaternion E c (ξ.pairI u) i x =
      frameQuaternion E 0 (ξ.flat i x) * FramePair.quaternion E c u i x := by
  have hG := isSymm_gram (g := g) hx
  have hflat : ξ.flat i x = g.gram i x *ᵥ ξ.toFun i x := by
    ext μ; simp [UnitField.flat, Matrix.mulVec, dotProduct]
  have h1 : (fun μ => c ((ξ.pairI u).2 i x μ)) = c (u.1 i x) • ξ.flat i x +
      (Real.sqrt (g.gram i x).det)⁻¹ • g.gram i x *ᵥ (ξ.flat i x ⨯₃ fun μ => c (u.2 i x μ)) := by
    ext μ
    fin_cases μ <;>
    simp [UnitField.pairI, starTwo, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring
  have h2 : c ((ξ.pairI u).1 i x) = -(ξ.toFun i x ⬝ᵥ fun μ => c (u.2 i x μ)) := by
    simp [UnitField.pairI, dotProduct]
  rw [FramePair.quaternion, h1, h2, ← dotProduct_vecMul hG hE, ← hflat, frameQuaternion,
    Matrix.add_vecMul, star_vecMul hG hE h0, Matrix.smul_vecMul, FramePair.quaternion]
  simp only [frameQuaternion]
  generalize ξ.flat i x ᵥ* E = p
  generalize (fun μ => c (u.2 i x μ)) ᵥ* E = b
  refine Eq.trans ?_ (QuaternionAlgebra.mk_mul_mk ..).symm
  ext <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

include hE in
/-- The quaternions determine the pair at the point. -/
theorem FramePair.ext_quaternion {u v : FramePair A}
    (h : ∀ c, FramePair.quaternion E c u i x = FramePair.quaternion E c v i x) :
    u.1 i x = v.1 i x ∧ u.2 i x = v.2 i x := by
  have hu : IsUnit E := isUnit_iff_exists_inv'.2 ⟨_, hE⟩
  have hc (c : Module.Dual ℝ End3) : c (u.1 i x) = c (v.1 i x) ∧
      (fun μ => c (u.2 i x μ)) = fun μ => c (v.2 i x μ) := by
    have h := h c
    refine ⟨congrArg (·.re) h, Matrix.vecMul_injective_of_isUnit hu (funext fun j => ?_)⟩
    fin_cases j
    exacts [congrArg (·.imI) h, congrArg (·.imJ) h, congrArg (·.imK) h]
  have hs {a b : End3} (h : ∀ c : Module.Dual ℝ End3, c a = c b) : a = b :=
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun c => by
      rw [map_sub, h, sub_self])
  exact ⟨hs fun c => (hc c).1, funext fun μ => hs fun c => congrFun (hc c).2 μ⟩

end Point

/-- Each point of a chart has an orthonormal frame of the orientation. -/
private theorem exists_orthonormal {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    ∃ E : Matrix (Fin 3) (Fin 3) ℝ, Eᵀ * g.gram i x * E = 1 ∧ 0 < E.det := by
  have hG := g.posDef_gram i x hx
  have hE := FurtherNotions.SpinReduction.posDef_invSqrt hG
  refine ⟨_, ?_, hE.det_pos⟩
  have h := hE.1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h, FurtherNotions.SpinReduction.invSqrt_mul_mul hG]

/-- **The complex structure of a field** has the square `-1`. -/
theorem UnitField.pairI_pairI (ξ : UnitField g) (u : FramePair A) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : (ξ.pairI (ξ.pairI u)).1 i x = -u.1 i x ∧
      (ξ.pairI (ξ.pairI u)).2 i x = -u.2 i x := by
  obtain ⟨E, hE, h0⟩ := exists_orthonormal (g := g) hx
  refine FramePair.ext_quaternion (v := -u) hE fun c => ?_
  have hflat : ξ.flat i x = g.gram i x *ᵥ ξ.toFun i x := by
    ext μ; simp [UnitField.flat, Matrix.mulVec, dotProduct]
  have h1 : (ξ.flat i x ᵥ* E) ⬝ᵥ (ξ.flat i x ᵥ* E) = 1 := by
    have h := dotProduct_vecMul (isSymm_gram (g := g) hx) hE (ξ.toFun i x) (ξ.flat i x)
    rw [← hflat] at h
    rw [h, ← ξ.unit i x hx]
    simp [UnitField.flat, dotProduct, Fin.sum_univ_three]
    ring
  have h2 : frameQuaternion E 0 (ξ.flat i x) * frameQuaternion E 0 (ξ.flat i x) = -1 := by
    simp only [frameQuaternion]
    generalize ξ.flat i x ᵥ* E = p at h1 ⊢
    simp only [dotProduct, Fin.sum_univ_three] at h1
    refine (QuaternionAlgebra.mk_mul_mk ..).trans ?_
    ext <;> simp <;> linarith
  have h3 : FramePair.quaternion E c (-u) i x = -FramePair.quaternion E c u i x := by
    have h4 : (fun μ => c ((-u).2 i x μ)) = -fun μ => c (u.2 i x μ) := by ext μ; simp
    rw [FramePair.quaternion, h4]
    refine Eq.trans ?_ (QuaternionAlgebra.neg_mk ..).symm
    ext <;> simp [frameQuaternion, Matrix.neg_vecMul]
  rw [ξ.quaternion_pairI hx hE h0, ξ.quaternion_pairI hx hE h0, ← mul_assoc, h2, h3, neg_one_mul]

section Commutator

variable {U w : Set M} {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)

/-- A pair times the function with the values `f i` in the chart `i`. -/
def timesFun (f : A.Index → Coord 3 → ℝ) (u : FramePair A) : FramePair A :=
  (fun i x => f i x • u.1 i x, fun i x => f i x • u.2 i x)

variable (g) in
/-- The commutator of the extended Hessian, without perturbation, and the function `f`: the symbol
of the operator at the differential of the function. -/
def hessianCommutator (f : A.Index → Coord 3 → ℝ) (u : FramePair A) : FramePair A :=
  extendedHessian g ([] : Perturbation A U w) L B (timesFun f u) -
    timesFun f (extendedHessian g ([] : Perturbation A U w) L B u)

variable {f : A.Index → Coord 3 → ℝ} (hf : ∀ i, DifferentiableOn ℝ (f i) (A.domain i))
  {u : FramePair A} (hu : u ∈ pairForms P) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)

include hf hu hx

/-- The commutator in the first place. -/
private theorem hessianCommutator_fst : (hessianCommutator g L B f u).1 i x =
    ∑ μ, ∑ ν, (pderiv μ (f i) x * (g.gram i x)⁻¹ μ ν) • u.2 i x ν := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have hr (μ) : DifferentiableAt ℝ (raised g u.2 i μ) x :=
    ((contDiffOn_raised hu.2 i μ).contDiffAt hn).differentiableAt (by simp)
  have h1 (μ) : raised g (timesFun f u).2 i μ = fun y => f i y • raised g u.2 i μ y := by
    funext y
    simp only [raised, timesFun, Pi.smul_apply, Finset.smul_sum]
    simp only [Fin.sum_univ_three]
    module
  have h2 : (hessianCommutator g L B f u).1 i x = (Real.sqrt (g.gram i x).det)⁻¹ •
      ∑ μ, pderiv μ (f i) x • raised g u.2 i μ x := by
    change -covAdjoint g B (timesFun f u).2 i x - f i x • -covAdjoint g B u.2 i x = _
    simp only [covAdjoint, h1, pderiv_smul ((hf i).differentiableAt hn) (hr _), mul_smul_end3,
      smul_mul_end3, Fin.sum_univ_three]
    module
  have h0 : Real.sqrt (g.gram i x).det ≠ 0 := (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [raised, smul_comm _ (Real.sqrt _), smul_smul, inv_mul_cancel₀ h0, one_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ => smul_smul _ _ _

/-- The commutator in the second place. -/
private theorem hessianCommutator_snd (μ : Fin 3) : (hessianCommutator g L B f u).2 i x μ =
    starTwo g (fun j y α β => pderiv α (f j) y • u.2 j y β - pderiv β (f j) y • u.2 j y α) i x μ -
      pderiv μ (f i) x • u.1 i x := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have hfx := (hf i).differentiableAt hn
  have h1 : DifferentiableAt ℝ (u.1 i) x := ((hu.1.1 i).contDiffAt hn).differentiableAt (by simp)
  have h2 (ν) : DifferentiableAt ℝ (fun y => u.2 i y ν) x :=
    ((hu.2.1 i ν).contDiffAt hn).differentiableAt (by simp)
  have hz (b : FrameOneForm A) :
      Perturbation.gradientDeriv ([] : Perturbation A U w) g L B b = 0 := by
    funext j y μ
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  change starTwo g (covCurl B (timesFun f u).2) i x μ +
      Perturbation.gradientDeriv ([] : Perturbation A U w) g L B (timesFun f u).2 i x μ -
        covDeriv B (timesFun f u).1 i x μ - f i x • (starTwo g (covCurl B u.2) i x μ +
          Perturbation.gradientDeriv ([] : Perturbation A U w) g L B u.2 i x μ -
            covDeriv B u.1 i x μ) = _
  rw [hz, hz]
  have h3 (μ ν) : pderiv μ (fun y => (timesFun f u).2 i y ν) x =
      pderiv μ (f i) x • u.2 i x ν + f i x • pderiv μ (fun y => u.2 i y ν) x :=
    pderiv_smul hfx (h2 ν)
  have h4 (μ) : pderiv μ ((timesFun f u).1 i) x =
      pderiv μ (f i) x • u.1 i x + f i x • pderiv μ (u.1 i) x := pderiv_smul hfx h1
  simp only [starTwo, covCurl, covDeriv, h3, h4, Fin.sum_univ_three]
  simp only [timesFun, Pi.smul_apply, mul_smul_end3, smul_mul_end3, Pi.zero_apply]
  module

/-- The commutator is right multiplication by minus the differential of the function. -/
theorem quaternion_hessianCommutator {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : Eᵀ * g.gram i x * E = 1) (h0 : 0 < E.det) (c : End3 →ₗ[ℝ] ℝ) :
    FramePair.quaternion E c (hessianCommutator g L B f u) i x =
      -(FramePair.quaternion E c u i x * frameQuaternion E 0 fun μ => pderiv μ (f i) x) := by
  have hG := isSymm_gram (g := g) hx
  have hdet := (g.posDef_gram i x hx).det_pos.ne'.isUnit
  set η : Fin 3 → ℝ := fun μ => pderiv μ (f i) x with hη
  have h1 : (fun μ => c ((hessianCommutator g L B f u).2 i x μ)) =
      (Real.sqrt (g.gram i x).det)⁻¹ • g.gram i x *ᵥ (η ⨯₃ fun μ => c (u.2 i x μ)) -
        c (u.1 i x) • η := by
    ext μ
    rw [hessianCommutator_snd L B hf hu hx]
    fin_cases μ <;>
    simp [starTwo, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hη] <;>
    ring
  have h2 : c ((hessianCommutator g L B f u).1 i x) =
      (η ᵥ* E) ⬝ᵥ ((fun μ => c (u.2 i x μ)) ᵥ* E) := by
    have h := dotProduct_vecMul hG hE ((g.gram i x)⁻¹ *ᵥ η) fun μ => c (u.2 i x μ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
    rw [h, hessianCommutator_fst L B hf hu hx, ← Matrix.vecMul_transpose,
      Matrix.transpose_nonsing_inv, hG.eq, ← Matrix.dotProduct_mulVec]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, hη, mul_assoc]
  rw [FramePair.quaternion, h1, h2, frameQuaternion, Matrix.sub_vecMul, star_vecMul hG hE h0,
    Matrix.smul_vecMul, FramePair.quaternion]
  simp only [frameQuaternion]
  generalize η ᵥ* E = p
  generalize (fun μ => c (u.2 i x μ)) ᵥ* E = b
  refine Eq.trans ?_ (congrArg Neg.neg (QuaternionAlgebra.mk_mul_mk ..)).symm
  refine Eq.trans ?_ (QuaternionAlgebra.neg_mk ..).symm
  ext <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

end Commutator

/-- **The complex structure of a field commutes with the symbol of the extended Hessian**, the
commutator of the operator and a function. -/
theorem UnitField.pairI_hessianCommutator (hA : A.IsOriented) (ξ : UnitField g) {U w : Set M}
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)
    {f : A.Index → Coord 3 → ℝ} (hf : ∀ i, DifferentiableOn ℝ (f i) (A.domain i)) {u : FramePair A}
    (hu : u ∈ pairForms P) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    (hessianCommutator g L B f (ξ.pairI u)).1 i x = (ξ.pairI (hessianCommutator g L B f u)).1 i x ∧
      (hessianCommutator g L B f (ξ.pairI u)).2 i x =
        (ξ.pairI (hessianCommutator g L B f u)).2 i x := by
  obtain ⟨E, hE, h0⟩ := exists_orthonormal (g := g) hx
  refine FramePair.ext_quaternion hE fun c => ?_
  rw [ξ.quaternion_pairI hx hE h0, quaternion_hessianCommutator L B hf hu hx hE h0,
    quaternion_hessianCommutator L B hf
      (FurtherProofs.InstantonKnot.Official.pairI_mem_pairForms hA ξ hu) hx hE h0,
    ξ.quaternion_pairI hx hE h0, mul_neg, mul_assoc]

end InstantonFloer.Admissible
