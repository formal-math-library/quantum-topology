/-
The variation of the connection forms of a family of representations over a fixed surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Rotation
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent

/-!
# Harmonic variations

A family of equivariant invertible matrices `u` over a family of representations gives, for an
equivariant map `w` of the half-plane from a fixed marked surface, the connection forms
`u⁻¹ (∂ - ν ∂̄) u`, where `∂ - ν ∂̄` is the derivative along `w`.  Up to an infinitesimal gauge
transformation the derivative of the connection form along a tangent vector is the pullback of the
twisted holomorphic form of this vector.

## Main results

* `FurtherTheory.Faithful.exists_twistedForm`: the twisted forms of the tangent vectors.
* `FurtherTheory.Faithful.exists_harmonicVariation`: the derivatives of the connection forms.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivatives of a product. -/
theorem dz_mul {f f' : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hf' : DifferentiableAt ℝ f' z) :
    dz (fun w => f w * f' w) z = dz f z * f' z + f z * dz f' z ∧
      dzbar (fun w => f w * f' w) z = dzbar f z * f' z + f z * dzbar f' z := by
  refine dz_eq_of_hasFDerivAt (hf.hasFDerivAt.mul' hf'.hasFDerivAt) fun v => ?_
  simp only [_root_.add_apply, _root_.smul_apply, fderiv_apply_eq_dz, smul_add, smul_eq_mul,
    mul_add, op_smul_eq_mul, smul_mul_assoc, mul_smul_comm]
  abel

/-- The derivative along a map `w` of the plane: `∂ - ν ∂̄` with `ν` the conjugate of the Beltrami
coefficient of `w`, so that it vanishes on the conjugate of `w`. -/
def dzAlong (w : ℂ → ℂ) (f : ℂ → V) (z : ℂ) : V :=
  dz f z - conj (dzbar w z / dz w z) • dzbar f z

/-- The derivative along a map of a product. -/
theorem dzAlong_mul (w : ℂ → ℂ) {f f' : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hf' : DifferentiableAt ℝ f' z) :
    dzAlong w (fun x => f x * f' x) z = dzAlong w f z * f' z + f z * dzAlong w f' z := by
  obtain ⟨h1, h2⟩ := dz_mul hf hf'
  rw [dzAlong, h1, h2, dzAlong, dzAlong, sub_mul, mul_sub, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- The derivative along a map of a sum. -/
theorem dzAlong_add (w : ℂ → ℂ) {f f' : ℂ → V} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hf' : DifferentiableAt ℝ f' z) :
    dzAlong w (fun x => f x + f' x) z = dzAlong w f z + dzAlong w f' z := by
  obtain ⟨h1, h2⟩ := dz_add hf hf'
  rw [dzAlong, show (fun x => f x + f' x) = f + f' from rfl, h1, h2, dzAlong, dzAlong, smul_add]
  abel

/-- The derivative of a composite with `w` along `w`. -/
theorem dzAlong_comp {P : ℂ → V} {w : ℂ → ℂ} {z : ℂ} (hP : DifferentiableAt ℝ P (w z))
    (hw : DifferentiableAt ℝ w z) (h0 : dz w z ≠ 0) :
    dzAlong w (fun x => P (w x)) z = dzAlong w w z • dz P (w z) := by
  have h : dz (fun x => P (w x)) z = dz w z • dz P (w z) + conj (dzbar w z) • dzbar P (w z) ∧
      dzbar (fun x => P (w x)) z = dzbar w z • dz P (w z) + conj (dz w z) • dzbar P (w z) := by
    refine dz_eq_of_hasFDerivAt (hP.hasFDerivAt.comp z hw.hasFDerivAt) fun v => ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz, fderiv_apply_eq_dz]
    simp only [smul_eq_mul, map_add, map_mul, conj_conj]
    module
  have h1 : conj (dz w z) ≠ 0 := (map_ne_zero _).2 h0
  rw [dzAlong, h.1, h.2, dzAlong, map_div₀]
  match_scalars
  · simp only [smul_eq_mul]
    ring
  · field_simp
    ring

/-- Derivatives in a parameter and in the plane commute. -/
theorem fderiv_fderiv_comm {u : E × ℂ → V} {p : E} {z : ℂ} (hu : ContDiffAt ℝ ∞ u (p, z)) (e : E)
    (a : ℂ) :
    DifferentiableAt ℝ (fun q => fderiv ℝ (fun w => u (q, w)) z a) p ∧
      fderiv ℝ (fun q => fderiv ℝ (fun w => u (q, w)) z a) p e =
        fderiv ℝ (fun w => fderiv ℝ (fun q => u (q, w)) p e) z a := by
  have hd : ∀ᶠ x in 𝓝 (p, z), DifferentiableAt ℝ u x :=
    ((hu.of_le (by norm_cast) : ContDiffAt ℝ 1 u (p, z)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ (fderiv ℝ u) (p, z) :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : (fun q => fderiv ℝ (fun w => u (q, w)) z a) =ᶠ[𝓝 p]
      fun q => fderiv ℝ u (q, z) (0, a) := by
    filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually hd] with q hq
    have h := hq.hasFDerivAt.comp z (hasFDerivAt_prodMk_right q z)
    exact (congrArg (fun T : ℂ →L[ℝ] V => T a) h.fderiv).trans (by simp)
  have h2 : (fun w => fderiv ℝ (fun q => u (q, w)) p e) =ᶠ[𝓝 z]
      fun w => fderiv ℝ u (p, w) (e, 0) := by
    filter_upwards [(Continuous.prodMk_right p).continuousAt.eventually hd] with w hw
    have h := HasFDerivAt.comp (f := fun q : E => (q, w)) p hw.hasFDerivAt
      (hasFDerivAt_prodMk_left p w)
    exact (congrArg (fun T : E →L[ℝ] V => T e) h.fderiv).trans (by simp)
  have h3 := ((hφ.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p z)).clm_apply
    (hasFDerivAt_const ((0 : E), a) p)).congr_of_eventuallyEq h1
  have h4 := ((hφ.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)).clm_apply
    (hasFDerivAt_const (e, (0 : ℂ)) z)).congr_of_eventuallyEq h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv, h4.fderiv]
  have hs := (hu.of_le (by norm_cast) : ContDiffAt ℝ 2 u (p, z)).isSymmSndFDerivAt (by simp)
  simpa using hs.eq (e, 0) (0, a)

/-- The derivative along a map commutes with those in a parameter. -/
theorem fderiv_dzAlong {u : E × ℂ → V} {p : E} {z : ℂ} (hu : ContDiffAt ℝ ∞ u (p, z)) (e : E)
    (w : ℂ → ℂ) :
    DifferentiableAt ℝ (fun q => dzAlong w (fun x => u (q, x)) z) p ∧
      fderiv ℝ (fun q => dzAlong w (fun x => u (q, x)) z) p e =
        dzAlong w (fun x => fderiv ℝ (fun q => u (q, x)) p e) z := by
  obtain ⟨h1, e1⟩ := fderiv_fderiv_comm hu e 1
  obtain ⟨h2, e2⟩ := fderiv_fderiv_comm hu e I
  have h3 := ((h1.hasFDerivAt.sub (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ)).sub
    (((h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ)).const_smul
      (conj (dzbar w z / dz w z)))
  refine ⟨h3.differentiableAt,
    (congrArg (fun T : E →L[ℝ] V => T e) h3.fderiv).trans ?_⟩
  simp [dzAlong, dz, dzbar, e1, e2]

variable [HasSummableGeomSeries A]

/-- The connection form of a smooth family is differentiable in the parameter. -/
theorem differentiableAt_inverse_mul_dzAlong {u : E × ℂ → A} {p : E} {z : ℂ}
    (hu : ContDiffAt ℝ ∞ u (p, z)) (h1 : IsUnit (u (p, z))) (w : ℂ → ℂ) :
    DifferentiableAt ℝ (fun q => Ring.inverse (u (q, z)) * dzAlong w (fun x => u (q, x)) z) p := by
  obtain ⟨U, hU⟩ := h1
  have hq : DifferentiableAt ℝ (fun q => u (q, z)) p :=
    (hu.differentiableAt (by simp)).comp p (hasFDerivAt_prodMk_left p z).differentiableAt
  exact (HasFDerivAt.comp (f := fun q => u (q, z)) p
    (hU ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) U) hq.hasFDerivAt).differentiableAt.mul
      (fderiv_dzAlong hu 0 w).1

/-- **The variation of a connection form.**  If the derivative of `u` in the direction `e` is `η u`,
then that of the connection form of `u` is the conjugate under `u` of the derivative of `η`. -/
theorem fderiv_inverse_mul_dzAlong {u : E × ℂ → A} {p : E} {z : ℂ} (hu : ContDiffAt ℝ ∞ u (p, z))
    (h1 : IsUnit (u (p, z))) (e : E) (w : ℂ → ℂ) {η : ℂ → A} (hη : DifferentiableAt ℝ η z)
    (he : ∀ᶠ x in 𝓝 z, fderiv ℝ (fun q => u (q, x)) p e = η x * u (p, x)) :
    fderiv ℝ (fun q => Ring.inverse (u (q, z)) * dzAlong w (fun x => u (q, x)) z) p e =
      Ring.inverse (u (p, z)) * dzAlong w η z * u (p, z) := by
  obtain ⟨U, hU⟩ := h1
  obtain ⟨h2, e2⟩ := fderiv_dzAlong hu e w
  have hd := hu.differentiableAt (by simp)
  have hq : DifferentiableAt ℝ (fun q => u (q, z)) p :=
    hd.comp p (hasFDerivAt_prodMk_left p z).differentiableAt
  have hw : DifferentiableAt ℝ (fun w => u (p, w)) z :=
    hd.comp z (hasFDerivAt_prodMk_right p z).differentiableAt
  have h3 := HasFDerivAt.comp (f := fun q => u (q, z)) p
    (hU ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) U) hq.hasFDerivAt
  have e3 : dzAlong w (fun x => fderiv ℝ (fun q => u (q, x)) p e) z =
      dzAlong w η z * u (p, z) + η z * dzAlong w (fun x => u (p, x)) z := by
    rw [← dzAlong_mul w hη hw, dzAlong, (dz_congr he).1, (dz_congr he).2, dzAlong]
  refine (congrArg (fun T : E →L[ℝ] A => T e) (h3.mul' h2.hasFDerivAt).fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, e2, e3,
    he.self_of_nhds, ← hU, Function.comp_apply, Ring.inverse_unit, smul_eq_mul, op_smul_eq_mul,
    _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_add, neg_mul, mul_assoc,
    Units.mul_inv_cancel_left]
  abel

/-- The conjugate of `ξ` under `u`, and its derivative. -/
theorem dzAlong_inverse_mul_mul {u ξ : ℂ → A} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hξ : DifferentiableAt ℝ ξ z) (h1 : IsUnit (u z)) (w : ℂ → ℂ) :
    dzAlong w (fun x => Ring.inverse (u x) * ξ x * u x) z =
      Ring.inverse (u z) * dzAlong w ξ z * u z -
        (Ring.inverse (u z) * dzAlong w u z * (Ring.inverse (u z) * ξ z * u z) -
          Ring.inverse (u z) * ξ z * u z * (Ring.inverse (u z) * dzAlong w u z)) := by
  obtain ⟨U, hU⟩ := h1
  have h3 := HasFDerivAt.comp z (hU ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) U) hu.hasFDerivAt
  have hi : DifferentiableAt ℝ (fun x => Ring.inverse (u x)) z := h3.differentiableAt
  have e1 : dz (fun x => Ring.inverse (u x)) z = -(Ring.inverse (u z) * dz u z *
      Ring.inverse (u z)) ∧ dzbar (fun x => Ring.inverse (u x)) z =
        -(Ring.inverse (u z) * dzbar u z * Ring.inverse (u z)) := by
    refine dz_eq_of_hasFDerivAt h3 fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, fderiv_apply_eq_dz, ← hU, Ring.inverse_unit, mul_add,
      add_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    abel
  have e2 : dzAlong w (fun x => Ring.inverse (u x)) z =
      -(Ring.inverse (u z) * dzAlong w u z * Ring.inverse (u z)) := by
    rw [dzAlong, e1.1, e1.2, dzAlong, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    abel
  rw [dzAlong_mul w (hi.fun_mul hξ) hu, dzAlong_mul w hi hξ, e2, ← hU, Ring.inverse_unit]
  simp only [mul_assoc, neg_mul, add_mul, Units.mul_inv_cancel_left]
  abel

end Algebra

open scoped Matrix.Norms.L2Operator

variable {g n : ℕ} {d : ZMod n} {h h₀ : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The harmonic form of a twisted form has a primitive that changes under the marked generators by
a given cocycle in the class of its periods. -/
theorem exists_cocyclePrimitive {ρ : IrreducibleRep g n d} (hh : IsTeichmullerPoint h)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ x, c x = harmonicPeriod h hh hf (PresentedGroup.of (some x)) +
      (X - ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)))) :
    ∃ P : ℂ → Matrix (Fin n) (Fin n) ℂ, ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, dz P w = f w) ∧
      ∀ x, ∀ w ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) w) =
        c x + ρ.holonomy (FreeGroup.of x) * P w * star (ρ.holonomy (FreeGroup.of x)) := by
  obtain ⟨P, hP, -, -, hPd, hPe⟩ := exists_skewPrimitive hh hf
  let T : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  have hT : ∀ p, T p = toVec.symm p := fun p => rfl
  have hTP : ContDiffOn ℝ ∞ (fun w => T (P w)) upperHalfPlaneSet :=
    (T.restrictScalars ℝ).contDiff.comp_contDiffOn hP
  refine ⟨fun w => T (P w) + X, hTP.add contDiffOn_const, fun w hw => ?_, fun x w hw => ?_⟩
  · have hd := (dz_clm T ((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw))).1
    rw [show dz (fun w => T (P w) + X) w = dz (fun w => T (P w)) w by simp [dz, fderiv_add_const],
      hd, (hPd w hw).1, hT, LinearEquiv.symm_apply_apply]
  · obtain ⟨A, hA⟩ := toVec.surjective (P w)
    beta_reduce
    rw [hc, hPe x w hw, ← hA, show (PresentedGroup.of x : RelatorGroup g) =
      PresentedGroup.mk _ (FreeGroup.of x) from rfl, adjointRep_mk]
    simp only [hT, map_add, LinearEquiv.symm_apply_apply, mul_add, add_mul]
    abel

/-- A matrix function equivariant under the generators is equivariant under all words. -/
theorem equivariant_of_generators {ρ : IrreducibleRep g n d} {Z : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hZ : ∀ x, ∀ z ∈ upperHalfPlaneSet, Z (moebius (markedGenerator h x) z) =
      ρ.holonomy (FreeGroup.of x) * Z z * star (ρ.holonomy (FreeGroup.of x)))
    (v : FreeGroup (Fin g × Fin 2)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Z (moebius (FreeGroup.lift (markedGenerator h) v) z) =
      ρ.holonomy v * Z z * star (ρ.holonomy v) := by
  induction v using FreeGroup.induction_on generalizing z with
  | C1 => simp [IrreducibleRep.holonomy, moebius_one hz]
  | of x => simpa using hZ x z hz
  | inv_of x ih =>
    have e := ih (moebius_mem (FreeGroup.lift (markedGenerator h) (FreeGroup.of x))⁻¹ hz)
    have hU : star (ρ.holonomy (FreeGroup.of x)) * ρ.holonomy (FreeGroup.of x) = 1 :=
      mul_eq_one_comm.1 (ρ.holonomy_mul_star _)
    rw [moebius_moebius_inv _ hz] at e
    rw [map_inv, holonomy_inv, star_star, e]
    simp only [← mul_assoc, hU, one_mul]
    rw [mul_assoc, hU, mul_one]
  | mul v w hv hw =>
    rw [map_mul, moebius_mul _ _ hz, hv (moebius_mem _ hz), hw hz, ρ.holonomy_mul, star_mul]
    simp only [mul_assoc]

/-- **Harmonic variations.**  If the derivative of a family of representations is in the class of
the periods of the twisted form `f`, then that of the connection forms is the pullback of `f` up to
an infinitesimal gauge transformation. -/
theorem exists_infinitesimalGauge (hh : IsTeichmullerPoint h) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ x, ∀ z ∈ upperHalfPlaneSet,
      w (moebius (markedGenerator h₀ x) z) = moebius (markedGenerator h x) (w z))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → IrreducibleRep g n d}
    {ρ ρ₀ : IrreducibleRep g n d} {p : E}
    (hρ : F p = ρ) {u : E → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun x : E × ℂ => u x.1 x.2) (p, z))
    (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u p z))
    (hue : ∀ᶠ q in 𝓝 p, ∀ x, ∀ z ∈ upperHalfPlaneSet, u q (moebius (markedGenerator h₀ x) z) =
      (F q).holonomy (FreeGroup.of x) * u q z * star (ρ₀.holonomy (FreeGroup.of x)))
    (hF : ∀ x, DifferentiableAt ℝ (fun q => (F q).holonomy (FreeGroup.of x)) p)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f) (e : E)
    {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ x, fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) p e *
      star (ρ.holonomy (FreeGroup.of x)) =
        harmonicPeriod h hh hf (PresentedGroup.of (some x)) +
          (X - ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)))) :
    ∃ Z : ℂ → Matrix (Fin n) (Fin n) ℂ, ContDiffOn ℝ ∞ Z upperHalfPlaneSet ∧
      (∀ v, ∀ z ∈ upperHalfPlaneSet, Z (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
        ρ₀.holonomy v * Z z * star (ρ₀.holonomy v)) ∧
      ∀ z ∈ upperHalfPlaneSet, fderiv ℝ (fun q => (u q z)⁻¹ * dzAlong w (u q) z) p e =
        dzAlong w w z • ((u p z)⁻¹ * f (w z) * u p z) +
          (dzAlong w Z z + (u p z)⁻¹ * dzAlong w (u p) z * Z z -
            Z z * ((u p z)⁻¹ * dzAlong w (u p) z)) := by
  subst hρ
  have hU := isOpen_upperHalfPlaneSet
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh hf hX
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  -- the derivative of the family, and its quotient by the family
  have hup : ContDiffOn ℝ ∞ (u p) upperHalfPlaneSet := fun z hz =>
    ((hu z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hui : ContDiffOn ℝ ∞ (fun z => Ring.inverse (u p z)) upperHalfPlaneSet := fun z hz => by
    obtain ⟨U, hU'⟩ := hu1 z hz
    exact ContDiffAt.comp_contDiffWithinAt z (hU' ▸ contDiffAt_ringInverse ℝ U) (hup z hz)
  set u' : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => fderiv ℝ (fun q => u q z) p e with hu'
  have hd1 : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (fun q => u q z) p := fun z hz =>
    DifferentiableAt.comp (f := fun q : E => (q, z)) p ((hu z hz).differentiableAt (by simp))
      (hasFDerivAt_prodMk_left p z).differentiableAt
  have hu's : ContDiffOn ℝ ∞ u' upperHalfPlaneSet := by
    have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun x : E × ℂ => u x.1 x.2) (p, z) (e, 0))
        upperHalfPlaneSet := fun z hz =>
      ((((hu z hz).fderiv_right (m := ∞) (by simp)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).contDiffWithinAt
    refine h1.congr fun z hz => ?_
    have h2 := HasFDerivAt.comp (f := fun q : E => (q, z)) p
      ((hu z hz).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left p z)
    exact (congrArg (fun T : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T e) h2.fderiv).trans (by simp)
  set η : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => u' z * Ring.inverse (u p z) with hη
  have hηs : ContDiffOn ℝ ∞ η upperHalfPlaneSet := hu's.mul hui
  have hηu : ∀ z ∈ upperHalfPlaneSet, u' z = η z * u p z := fun z hz => by
    rw [hη, mul_assoc, Ring.inverse_mul_cancel _ (hu1 z hz), mul_one]
  have hPw : ContDiffOn ℝ ∞ (fun z => P (w z)) upperHalfPlaneSet :=
    hP.comp hw fun z hz => (hwU z hz).1
  set ξ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => η z - P (w z) with hξ
  have hξs : ContDiffOn ℝ ∞ ξ upperHalfPlaneSet := hηs.sub hPw
  -- the inverse of the family at a translate
  have hie : ∀ x, ∀ z ∈ upperHalfPlaneSet, Ring.inverse (u p (moebius (markedGenerator h₀ x) z)) =
      ρ₀.holonomy (FreeGroup.of x) * Ring.inverse (u p z) *
        star ((F p).holonomy (FreeGroup.of x)) := fun x z hz => by
    rw [← Matrix.nonsing_inv_eq_ringInverse, hue.self_of_nhds x z hz]
    refine Matrix.inv_eq_right_inv ?_
    have h1 := Ring.mul_inverse_cancel _ (hu1 z hz)
    have h2 : star (ρ₀.holonomy (FreeGroup.of x)) * ρ₀.holonomy (FreeGroup.of x) = 1 :=
      mul_eq_one_comm.1 (ρ₀.holonomy_mul_star _)
    simp only [mul_assoc]
    rw [← mul_assoc (star (ρ₀.holonomy (FreeGroup.of x))), h2, one_mul, ← mul_assoc (u p z), h1,
      one_mul, (F p).holonomy_mul_star]
  have hξe : ∀ x, ∀ z ∈ upperHalfPlaneSet, ξ (moebius (markedGenerator h₀ x) z) =
      (F p).holonomy (FreeGroup.of x) * ξ z * star ((F p).holonomy (FreeGroup.of x)) := by
    intro x z hz
    set R := (F p).holonomy (FreeGroup.of x)
    set R₀ := ρ₀.holonomy (FreeGroup.of x)
    have hR₀ : star R₀ * R₀ = 1 := mul_eq_one_comm.1 (ρ₀.holonomy_mul_star _)
    have e2 : u' (moebius (markedGenerator h₀ x) z) =
        (fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) p e * u p z + R * u' z) *
          star R₀ := by
      have h2 := (((hF x).hasFDerivAt.mul' (hd1 z hz).hasFDerivAt).mul_const'
        (star R₀)).congr_of_eventuallyEq (hue.mono fun q hq => hq x z hz)
      refine (congrArg (fun T : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T e) h2.fderiv).trans ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, op_smul_eq_mul, hu']
      rw [add_comm]
    rw [hξ]
    beta_reduce
    rw [hwe x z hz, hPe x _ (hwU z hz).1, hη]
    beta_reduce
    rw [e2, hie x z hz]
    have e4 : (fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) p e * u p z + R * u' z) *
        star R₀ * (R₀ * Ring.inverse (u p z) * star R) =
        fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) p e * star R +
          R * (u' z * Ring.inverse (u p z)) * star R := by
      rw [mul_assoc _ (star R₀), ← mul_assoc (star R₀), ← mul_assoc (star R₀), hR₀, one_mul,
        add_mul, ← mul_assoc, mul_assoc _ (u p z), Ring.mul_inverse_cancel _ (hu1 z hz), mul_one]
      simp only [mul_assoc]
    rw [e4, mul_sub, sub_mul]
    abel
  set Z : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => Ring.inverse (u p z) * ξ z * u p z with hZ
  refine ⟨Z, (hui.mul hξs).mul hup, fun v z hz => ?_, fun z hz => ?_⟩
  · refine equivariant_of_generators (Z := Z) (fun x z hz => ?_) v hz
    have hR : star ((F p).holonomy (FreeGroup.of x)) * (F p).holonomy (FreeGroup.of x) = 1 :=
      mul_eq_one_comm.1 ((F p).holonomy_mul_star _)
    rw [hZ]
    beta_reduce
    rw [hie x z hz, hξe x z hz, hue.self_of_nhds x z hz]
    simp only [mul_assoc]
    rw [← mul_assoc (star ((F p).holonomy (FreeGroup.of x))), hR, one_mul,
      ← mul_assoc (star ((F p).holonomy (FreeGroup.of x))), hR, one_mul]
  · have hd : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
        DifferentiableAt ℝ f z := fun hf =>
      (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
    have e1 := fderiv_inverse_mul_dzAlong (hu z hz) (hu1 z hz) e w (hd hηs)
      (eventually_of_mem (hU.mem_nhds hz) hηu)
    have e2 := dzAlong_inverse_mul_mul (hd hup) (hd hξs) (hu1 z hz) w
    have h0 : dz w z ≠ 0 := fun h0 => by
      have h1 := (hwU z hz).2
      rw [StableMappingClass.Moduli.det_fderiv, ← dz_eq_wirtinger, h0, map_zero, zero_sub,
        neg_pos] at h1
      exact absurd h1 (normSq_nonneg _).not_gt
    have e3 : dzAlong w η z = dzAlong w w z • f (w z) + dzAlong w ξ z := by
      rw [← hPd _ (hwU z hz).1, ← dzAlong_comp ((hP.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hwU z hz).1)) ((hw.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hz)) h0, ← dzAlong_add w (hd hPw) (hd hξs)]
      exact congrArg (fun f => dzAlong w f z) (funext fun x => (add_sub_cancel _ _).symm)
    refine e1.trans ?_
    rw [e2, e3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel

section Forms

variable {ρ : IrreducibleRep g n d}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- **The twisted forms of the tangent vectors.**  Every tangent vector of the irreducible locus is
the class of the periods of a twisted holomorphic form, and the complex structure is multiplication
of the forms by `√-1`. -/
theorem exists_twistedForm (hg : 2 ≤ g)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    (hh : IsTeichmullerPoint h) {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J) :
    ∃ (f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ)
      (hf : ∀ v, IsAdjointDifferential h ρ (f v)),
      (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
      (∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0) ∧
      ∀ c : ρ.tangentCocycles, ∃ X : Matrix (Fin n) (Fin n) ℂ, ∀ x, c.1 (FreeGroup.of x) =
        harmonicPeriod h hh (hf (L c)) (PresentedGroup.of (some x)) +
          (X - ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x))) := by
  have hiff := isHarmonicPair_iff hL hh
  have hex : ∀ v, ∃ (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : IsAdjointDifferential h ρ f)
      (c c₁ : ρ.tangentCocycles),
      (∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) ∧
      (∀ x, c₁.1 (FreeGroup.of x) = harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x))) ∧
      L c = v ∧ L c₁ = J v := fun v => by
    obtain ⟨w, hw⟩ := hJ.2.1 v
    obtain ⟨c, c₁, ⟨f, hf, h1, h2⟩, hc, hc₁⟩ := (hiff v w).1 hw
    exact ⟨f, hf, c, c₁, h1, h2, hc, hc₁.trans (hJ.2.2 v w hw).symm⟩
  choose f hf c c₁ h1 h2 hc hc₁ using hex
  refine ⟨f, hf, fun v z hz => ?_, fun v hv => ?_, fun c' => ?_⟩
  · -- both forms represent the same class
    obtain ⟨X, -, -, hX⟩ := (hL.eq_zero_iff (c (J v) - c₁ v)).1 (by rw [map_sub, hc, hc₁, sub_self])
    have hadd := isAdjointDifferential_add (hf (J v)) ((hf v).negStar.const_smul ((-1 : ℝ) : ℂ))
    have h0 := eq_zero_of_harmonicPeriod_eq_coboundary hg hh hadd (X := -X) (fun x => by
      rw [harmonicPeriod_add hh (hf (J v)) ((hf v).negStar.const_smul ((-1 : ℝ) : ℂ)),
        harmonicPeriod_smul hh (hf v).negStar, ← h1, ← h2]
      have e := hX (FreeGroup.of x)
      change (c (J v)).1 _ - (c₁ v).1 _ = _ at e
      rw [neg_one_smul, ← sub_eq_add_neg, e]
      simp
      abel) ⟨z, hz⟩
    simpa [negStarDifferential, ← sub_eq_add_neg, sub_eq_zero] using h0
  · have h0 : c v = 0 := tangentCocycles_ext fun x => by
      rw [h1, harmonicPeriod_congr hh _ ((hf v).const_smul ((0 : ℝ) : ℂ))
        (fun z hz' => by simp [hv z hz']), harmonicPeriod_smul hh (hf v)]
      simp
    rw [← hc v, h0, map_zero]
  · obtain ⟨X, -, -, hX⟩ := (hL.eq_zero_iff (c' - c (L c'))).1 (by rw [map_sub, hc, sub_self])
    refine ⟨X, fun x => ?_⟩
    have e := hX (FreeGroup.of x)
    change c'.1 _ - (c (L c')).1 _ = _ at e
    rw [← h1, ← e, add_sub_cancel]

end Forms

/-- The inverse chart of a manifold without boundary has the identity as derivative, on curves. -/
theorem hasMFDerivAt_extChartAt_symm_comp {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] (m : M) {c : ℝ → V} {v : V}
    (h0 : c 0 = extChartAt 𝓘(ℝ, V) m m) (hc : HasDerivAt c v 0) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, V) (fun t => (extChartAt 𝓘(ℝ, V) m).symm (c t)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  have hs : c 0 ∈ (extChartAt 𝓘(ℝ, V) m).target := h0 ▸ mem_extChartAt_target m
  have h1 : (extChartAt 𝓘(ℝ, V) m).symm (c 0) = m := by rw [h0, extChartAt_to_inv]
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ (extChartAt 𝓘(ℝ, V) m).target :=
    hc.continuousAt.eventually ((isOpen_extChartAt_target m).mem_nhds hs)
  have h2 : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, V) (0 : ℝ) fun t =>
      (extChartAt 𝓘(ℝ, V) m).symm (c t)) (ContinuousLinearMap.toSpanSingleton ℝ v) 0 := by
    refine HasFDerivAt.congr_of_eventuallyEq (f := c) hc.hasFDerivAt ?_
    filter_upwards [ht] with t ht
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, h1]
    exact (extChartAt 𝓘(ℝ, V) m).right_inv ht
  exact ⟨ContinuousAt.comp (f := c) (continuousAt_extChartAt_symm'' hs) hc.continuousAt,
    h2.hasFDerivWithinAt⟩

/-- The derivative of a function on a manifold without boundary, read in the chart. -/
theorem hasMFDerivAt_of_comp_symm {V M W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [NormedAddCommGroup W] [NormedSpace ℝ W] {m : M}
    {f : M → W} (hf : DifferentiableAt ℝ (fun y => f ((extChartAt 𝓘(ℝ, V) m).symm y))
      (extChartAt 𝓘(ℝ, V) m m)) :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) f m (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, V) m).symm y))
      (extChartAt 𝓘(ℝ, V) m m)) := by
  refine ⟨?_, hf.hasFDerivAt.hasFDerivWithinAt⟩
  refine (ContinuousAt.comp (f := extChartAt 𝓘(ℝ, V) m) hf.continuousAt
    (continuousAt_extChartAt m)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, V)) m] with x hx
  exact congrArg f ((extChartAt 𝓘(ℝ, V) m).left_inv hx)

section Moduli

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **Harmonic variations of the irreducible locus.**  For smooth local families of representations
over the irreducible locus and of equivariant matrices over them, the derivative of the connection
forms along a tangent vector is the pullback of its twisted holomorphic form, up to an infinitesimal
gauge transformation. -/
theorem exists_harmonicVariation (hA : IsModuliAtlas g n d) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ x, ∀ z ∈ upperHalfPlaneSet,
      w (moebius (markedGenerator h₀ x) z) = moebius (markedGenerator h x) (w z))
    {F : irreducibleModuli g n d → IrreducibleRep g n d} {ρ₀ : IrreducibleRep g n d}
    {m : irreducibleModuli g n d}
    (hF : ∀ᶠ m' in 𝓝 m, (F m').toModuli = m' ∧ IsSmoothFamilyAt (𝓡 (moduliDim g n)) F m')
    {u : irreducibleModuli g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ z ∈ upperHalfPlaneSet, ContMDiffAt ((𝓡 (moduliDim g n)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (fun x : irreducibleModuli g n d × ℂ => u x.1 x.2) (m, z))
    (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u m z))
    (hue : ∀ᶠ m' in 𝓝 m, ∀ x, ∀ z ∈ upperHalfPlaneSet, u m' (moebius (markedGenerator h₀ x) z) =
      (F m').holonomy (FreeGroup.of x) * u m' z * star (ρ₀.holonomy (FreeGroup.of x)))
    {J} (hJ : IsRotationBy (IsHarmonicPair h hh m) J) :
    ∃ f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ v, IsAdjointDifferential h (F m) (f v)) ∧
      (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
      (∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0) ∧
      ∀ v, ∃ Z : ℂ → Matrix (Fin n) (Fin n) ℂ, ContDiffOn ℝ ∞ Z upperHalfPlaneSet ∧
        (∀ x, ∀ z ∈ upperHalfPlaneSet, Z (moebius (FreeGroup.lift (markedGenerator h₀) x) z) =
          ρ₀.holonomy x * Z z * star (ρ₀.holonomy x)) ∧
        ∀ z ∈ upperHalfPlaneSet,
          (mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
            (fun m' => (u m' z)⁻¹ * dzAlong w (u m') z) m v : Matrix (Fin n) (Fin n) ℂ) =
          dzAlong w w z • ((u m z)⁻¹ * f v (w z) * u m z) +
            (dzAlong w Z z + (u m z)⁻¹ * dzAlong w (u m) z * Z z -
              Z z * ((u m z)⁻¹ * dzAlong w (u m) z)) := by
  have hFm : (F m).toModuli = m := hF.self_of_nhds.1
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (zero_lt_two.trans_le hg) (F m)
  obtain ⟨f, hf, hfJ, hf0, hfL⟩ := exists_twistedForm hg hL hh (hFm.symm ▸ hJ)
  refine ⟨f, hf, hfJ, hf0, fun v => ?_⟩
  -- everything in the chart
  set φ := extChartAt (𝓡 (moduliDim g n)) m with hφ
  have hφm : φ.symm (φ m) = m := extChartAt_to_inv m
  have hφt : ∀ᶠ y in 𝓝 (φ m), y ∈ φ.target := extChartAt_target_mem_nhds m
  have hφs : ∀ y ∈ φ.target, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n)))
      (𝓡 (moduliDim g n)) ∞ φ.symm y := fun y hy =>
    (contMDiffOn_extChartAt_symm m).contMDiffAt ((isOpen_extChartAt_target m).mem_nhds hy)
  have hφc : Tendsto φ.symm (𝓝 (φ m)) (𝓝 m) := by
    have h := (hφs _ (mem_extChartAt_target m)).continuousAt.tendsto
    rwa [hφm] at h
  have hF' : ∀ᶠ y in 𝓝 (φ m), IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun y => F (φ.symm y)) y := by
    filter_upwards [hφt, hφc.eventually hF] with y h1 h2
    exact h2.2.comp (hφs y h1)
  obtain ⟨c, hc0, hcv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF' v
  have hγ0 : F (φ.symm (c 0)) = F m := by rw [hc0, hφm]
  have hLv : L (hc.velocityCocycle hγ0) = v := by
    rw [← hL.mfderiv_eq _ hc hγ0]
    have e : (fun t => (F (φ.symm (c t))).toModuli) =ᶠ[𝓝 0] fun t => φ.symm (c t) := by
      have h := hcv.continuousAt.tendsto
      rw [hc0] at h
      exact (h.eventually (hφc.eventually hF)).mono fun t ht => ht.1
    have h := ((hasMFDerivAt_extChartAt_symm_comp m hc0 hcv).congr_of_eventuallyEq e).mfderiv
    exact (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => T 1) h).trans
      (one_smul ℝ v)
  have hFd : ∀ x, DifferentiableAt ℝ (fun y => (F (φ.symm y)).holonomy (FreeGroup.of x)) (φ m) :=
    fun x => by
    have h := (contMDiffAt_pi_space.1 hF'.self_of_nhds.contMDiffAt_values x).contDiffAt
    simp only [values_tuple] at h
    exact h.differentiableAt (by simp)
  obtain ⟨X, hX⟩ := hfL (hc.velocityCocycle hγ0)
  have hu' : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (moduliDim g n)) × ℂ => u (φ.symm x.1) x.2) (φ m, z) := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n)) × ℂ)
        ((𝓡 (moduliDim g n)).prod 𝓘(ℝ, ℂ)) ∞
        (fun x : EuclideanSpace ℝ (Fin (moduliDim g n)) × ℂ => (φ.symm x.1, x.2)) (φ m, z) :=
      (ContMDiffAt.comp (φ m, z) (hφs _ (mem_extChartAt_target m))
        contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
    exact (ContMDiffAt.comp (φ m, z) (by rw [hφm]; exact hu z hz) h1).contDiffAt
  obtain ⟨Z, hZ, hZe, hZd⟩ := exists_infinitesimalGauge (h₀ := h₀) (F := fun y => F (φ.symm y))
    (ρ := F m) (ρ₀ := ρ₀) (p := φ m) (u := fun y => u (φ.symm y)) hh hw hwU hwe (by rw [hφm]) hu'
    (fun z hz => by rw [hφm]; exact hu1 z hz) (hφc.eventually hue) hFd (hf v) v (X := X) fun x => by
      have h2 := (hFd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcv hc0.symm
      have h3 : ∀ i j, deriv (fun t => (F (φ.symm (c t))).holonomy (FreeGroup.of x) i j) 0 =
          fderiv ℝ (fun y => (F (φ.symm y)).holonomy (FreeGroup.of x)) (φ m) v i j := fun i j =>
        ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
          h2).deriv
      have h4 : velocity (fun t => F (φ.symm (c t))) (FreeGroup.of x) =
          fderiv ℝ (fun y => (F (φ.symm y)).holonomy (FreeGroup.of x)) (φ m) v *
            star ((F m).holonomy (FreeGroup.of x)) := by
        rw [velocity, hγ0]
        simp only [h3]
        rfl
      have h5 : ∀ v', v' = v → harmonicPeriod h hh (hf v') (PresentedGroup.of (some x)) =
          harmonicPeriod h hh (hf v) (PresentedGroup.of (some x)) := by
        rintro _ rfl
        rfl
      rw [← h4, ← h5 _ hLv]
      exact hX x
  refine ⟨Z, hZ, hZe, fun z hz => ?_⟩
  have h1 := hZd z hz
  simp only [hφm] at h1
  rw [← h1]
  have h2 := differentiableAt_inverse_mul_dzAlong (hu' z hz)
    (by rw [hφm]; exact hu1 z hz) w
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at h2
  exact congrArg (fun T : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
    T v) (hasMFDerivAt_of_comp_symm (f := fun m' => (u m' z)⁻¹ * dzAlong w (u m') z) h2).mfderiv

end Moduli

end FurtherTheory.Faithful
