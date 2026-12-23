/-
Homogeneous coordinates of the moduli space that depend holomorphically on the point of Teichmüller
space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TwistFrame
import Canon.Lemmas.FurtherNotions.HitchinFormula.RotatedCurve
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.FrameRotation
import Canon.Lemmas.FurtherNotions.HitchinOperator.TurnedFunctions

/-!
# Holomorphic homogeneous coordinates

Near a point of Teichmüller space at which no direction leaves the complex structures of the moduli
space unchanged there are complex coordinates, and linear changes of given homogeneous coordinates
of the moduli space after which these depend holomorphically on the point.

## Main results

* `FurtherNotions.HitchinOperator.exists_turned_direction`: the complex structure of Teichmüller space.
* `FurtherNotions.HitchinOperator.exists_holomorphic_frame`
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Set Topology FurtherNotions.HitchinFormula
open scoped ContDiff

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n}

/-- **The complex structure of Teichmüller space**: with every direction there is a turned one, in
which the complex structures of the moduli space have the turned derivative. -/
theorem exists_turned_direction (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (y v : EuclideanSpace ℝ (Fin N)) : ∃ w : EuclideanSpace ℝ (Fin N), ∀ x X,
      ∑ i, w i • coordVariation Q C y i x X =
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x
          (∑ i, v i • coordVariation Q C y i x X) := by
  have hC : ∀ h h' (e : SameMarkedStructure h h') (x : irreducibleModuli g n d),
      Q.complexStructure h e.1 x = Q.complexStructure h' e.2.1 x :=
    fun h h' e => complexStructure_congr Q e
  have hD := differentiable_complexStructure_lift Q C
  have hc := C.isSmoothMarkingCurve_line y v
  obtain ⟨c', hc', h0, hrot⟩ := exists_isRotatedVariation Q hc 0
  have h1 := complexStructureVariation_eq_sum hC hD hc 0
  have h2 := complexStructureVariation_eq_sum hC hD hc' 0
  have hv : C.dcoord (C.lift (y + (0 : ℝ) • v)) (markingVelocity (fun τ => C.lift (y + τ • v)) 0) =
      v := by
    refine (C.hasDerivAt_coord hc 0).unique ?_
    simp only [C.coord_lift]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hy : y + (0 : ℝ) • v = y := by simp
  beta_reduce at h0 h1 hrot
  rw [hv, C.coord_lift] at h1
  rw [h0, C.coord_lift] at h2
  simp only [hy] at h1 h2 hrot
  refine ⟨_, fun x X => (h2 x X).symm.trans ((hrot x X).trans ?_)⟩
  rw [h1]
  simp only [hy]

variable {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C V Z q)
include hF

/-- The derivatives of the coordinates of a point, after a linear change that depends on the point
of Teichmüller space. -/
theorem fderiv_mulVec_frame {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) y) (p : IrrTotal Q) (a : Fin m)
    (v : EuclideanSpace ℝ (Fin N)) : fderiv ℝ (fun y => (A y *ᵥ Z y p.1) a) y v =
      ((Matrix.of fun a b => fderiv ℝ (fun y => A y a b) y v) *ᵥ Z y p.1 +
        A y *ᵥ ∑ i, v i • frameVelocity Z y i p) a := by
  have h1 : ∀ b, fderiv ℝ (fun y => Z y p.1 b) y v = (∑ i, v i • frameVelocity Z y i p) b :=
    fun b => by
      simp only [Finset.sum_apply, Pi.smul_apply, hF.frameVelocity_apply hy, ← map_smul, ← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
  have h2 : HasFDerivAt (fun y => ∑ b, A y a b * Z y p.1 b) _ y := HasFDerivAt.fun_sum fun b _ =>
    (hA a b).hasFDerivAt.mul (hF.hasFDerivAt_frame hy p b)
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ => L v) h2.fderiv).trans ?_
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, h1, smul_eq_mul,
    Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Holomorphic homogeneous coordinates.** -/
theorem exists_holomorphic_frame [Nonempty (IrrTotal Q)] (hm : moduliDim g n + 2 = 2 * m)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ V) (hsep : ∀ v : Fin N → ℝ, v ≠ 0 →
      ∃ x X, ∑ i, v i • coordVariation Q C y₀ i x X ≠ 0) :
    ∃ (r : ℕ) (c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (Fin r → ℂ))
      (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ), y₀ ∈ c.source ∧ c.source ⊆ V ∧
        ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) c.source) ∧ (∀ y ∈ c.source, IsUnit (A y)) ∧
        ∀ p : IrrTotal Q, DifferentiableOn ℂ (fun w => A (c.symm w) *ᵥ Z (c.symm w) p.1)
          c.target := by
  obtain ⟨k, hk⟩ := hF.exists_isUnit_frame hy₀ hm
  let M : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ :=
    fun y => Matrix.of fun a j => Z y (k j).1 a
  let U := V ∩ {y | (M y).det ≠ 0}
  have hU : IsOpen U := isOpen_det_ne_zero hF.isOpen fun a j => hF.contDiffOn_frame (k j) a
  have hM : ∀ y ∈ U, IsUnit (M y) := fun y hy => (isUnit_iff_isUnit_det _).2 hy.2.isUnit
  have hMA : ∀ y ∈ U, (M y)⁻¹ * M y = 1 := fun y hy => nonsing_inv_mul _ hy.2.isUnit
  have hA : ∀ a b, ContDiffOn ℝ ∞ (fun y => (M y)⁻¹ a b) U := fun a b y hy =>
    (contDiffAt_inv_apply (fun a b => (hF.contDiffOn_frame (k b) a).contDiffAt
      (hF.isOpen.mem_nhds hy.1)) (hM y hy) a b).contDiffWithinAt
  have hd := fun y (hy : y ∈ U) => fderiv_mulVec_frame hF hy.1 (A := fun y => (M y)⁻¹) fun a b =>
    ((hA a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h0 : y₀ ∈ U := ⟨hy₀, ((isUnit_iff_isUnit_det _).1 hk).ne_zero⟩
  have hf : ∀ i : IrrTotal Q × Fin m,
      ContDiffOn ℝ ∞ (fun y => ((M y)⁻¹ *ᵥ Z y i.1.1) i.2) U := fun i => by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun b _ => (hA i.2 b).mul
      ((hF.contDiffOn_frame i.1 b).mono inter_subset_left)
  have hturn : ∀ y ∈ U, ∀ v, ∃ w, ∀ i : IrrTotal Q × Fin m,
      fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y i.1.1) i.2) y w =
        Complex.I * fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y i.1.1) i.2) y v := fun y hy v => by
    obtain ⟨w, hw⟩ := exists_turned_direction Q C y v
    obtain ⟨B, hB⟩ := exists_sum_frameVelocity_eq hF hy.1 hm hw
    let A' (v : EuclideanSpace ℝ (Fin N)) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) y v
    let R := A' w - Complex.I • A' v + (M y)⁻¹ * B
    have hR : ∀ (p : IrrTotal Q) a, (R *ᵥ Z y p.1) a =
        fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y p.1) a) y w -
          Complex.I * fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y p.1) a) y v := fun p a => by
      rw [hd y hy, hd y hy, hB, mulVec_add, mulVec_smul, mulVec_mulVec, add_mulVec, sub_mulVec,
        smul_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A']
      ring
    have hk : ∀ j a v, fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y (k j).1) a) y v = 0 := fun j a v => by
      have h1 : (fun y => ((M y)⁻¹ *ᵥ Z y (k j).1) a) =ᶠ[𝓝 y]
          fun _ => (1 : Matrix (Fin m) (Fin m) ℂ) a j := by
        filter_upwards [hU.mem_nhds hy] with y hy
        rw [← hMA y hy]
        rfl
      rw [h1.fderiv_eq, fderiv_fun_const]
      rfl
    have hRM : R * M y = 0 := by
      ext a j
      refine (hR (k j) a).trans ?_
      rw [hk, hk, mul_zero, sub_zero, Matrix.zero_apply]
    have hR0 : R = 0 := (hM y hy).mul_left_eq_zero.1 hRM
    refine ⟨w, fun i => sub_eq_zero.1 ?_⟩
    rw [← hR, hR0, zero_mulVec, Pi.zero_apply]
  have hsep' : ∀ v, (∀ i : IrrTotal Q × Fin m,
      fderiv ℝ (fun y => ((M y)⁻¹ *ᵥ Z y i.1.1) i.2) y₀ v = 0) → v = 0 := fun v hv => by
    by_contra hv0
    obtain ⟨x, X, hxX⟩ := hsep v fun h => hv0 (by ext i; exact congrFun h i)
    let A' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) y₀ v
    refine hxX (sum_coordVariation_eq_zero hF hy₀ hm (B := -(M y₀ * A')) (fun p => ?_) x X)
    have h1 : A' *ᵥ Z y₀ p.1 + (M y₀)⁻¹ *ᵥ ∑ i, v i • frameVelocity Z y₀ i p = 0 :=
      funext fun a => (hd y₀ h0 p a v).symm.trans (hv (p, a))
    have h2 := congrArg (M y₀ *ᵥ ·) h1
    beta_reduce at h2
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ h0.2.isUnit, one_mulVec,
      mulVec_zero] at h2
    rw [neg_mulVec]
    exact eq_neg_of_add_eq_zero_right h2
  obtain ⟨r, c, hc0, hcU, hc, hc', hcf⟩ := exists_holomorphic_coordinates hU h0 hf hturn hsep'
  exact ⟨r, c, fun y => (M y)⁻¹, hc0, hcU.trans inter_subset_left, hc, hc',
    fun i j => (hA i j).mono hcU, fun y hy => (isUnit_nonsing_inv_iff).2 (hM y (hcU hy)),
    fun p => differentiableOn_pi.2 fun a => hcf (p, a)⟩

end FurtherNotions.HitchinOperator
