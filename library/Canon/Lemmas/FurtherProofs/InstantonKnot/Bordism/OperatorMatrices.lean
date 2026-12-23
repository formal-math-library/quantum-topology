/-
The matrices of the operators are integrals over the solutions on the cylinder.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OperatorForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.UniversalClass

/-!
# The matrices of the operators

The operators of surfaces and of a point on the instanton complex are given by integrals of forms
over the solutions on the cylinder, up to factors which are the same for all manifolds.

## Main definitions

* `FurtherProofs.InstantonKnot.surfaceFactor`: the factor for surfaces.
* `FurtherProofs.InstantonKnot.pointFactor`: the factor for a point.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.isClassIntegral_dualForm`,
  `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.isClassIntegral_point`: the classes
  have one integral over each moduli space.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.surfaceMatrix_eq`: surfaces.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.pointMatrix_eq`: points.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The factor between the operators of surfaces on the instanton complex and integrals over the
solutions on the cylinder. -/
def surfaceFactor : ℝ := coordinateSign 2 * -(1 / (4 * Real.pi ^ 2))

/-- The factor between the operator of a point on the instanton complex and integrals over the
solutions on the cylinder. -/
def pointFactor : ℝ := coordinateSign 4 * -(1 / (2 * Real.pi ^ 2))

theorem surfaceFactor_ne_zero : surfaceFactor ≠ 0 := by
  simp [surfaceFactor, left_ne_zero_of_mul_eq_one (coordinateSign_mul_self 2)]

theorem pointFactor_ne_zero : pointFactor ≠ 0 := by
  simp [pointFactor, left_ne_zero_of_mul_eq_one (coordinateSign_mul_self 4)]

namespace FloerSlice

variable {N : FloerSlice} {η : ℤ} {d : OrientationData N.data} {o : N.datum.Signs}
  {τ : N.data.CriticalClass → FrameZeroForm N.data.atlas}

section Value

private theorem isConnection {B : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.datum.bundle.IsConnection B) : N.reference.bundle.IsConnection (N.connection B) :=
  Official.isConnection_add_ofForm (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection hB

private theorem toForm_sub {B : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.datum.bundle.IsConnection B) :
    Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
      (N.connection B - N.reference.form) = B :=
  Official.toForm_ofForm_add N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.reference.isConnection hB

variable {B : FrameOneForm N.data.atlas} {f : ℝ}

private theorem toForm_mem_irreducibles (hB : N.reference.bundle.IsIrreducible B) :
    Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (B - N.reference.form) ∈ N.datum.bundle.irreducibles :=
  ⟨Official.isConnection_toForm N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.reference.isConnection (isOneForm_sub hB.1 N.reference.isConnection),
    (Official.isIrreducible_toForm_iff N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection hB.1).2 hB⟩

private theorem eq_of_isDualClassValue {θ : N.Space → ℂ} (hθ : IsCircleMap θ)
    {b : Fin 2 → FrameOneForm N.data.atlas} (h : IsDualClassValue N.data.metric
      N.reference.bundle N.marked.orientation (Manifold.angularForm (𝓡 3) θ) B b f) :
    f = -(1 / (4 * Real.pi ^ 2)) * N.datum.surfaceForm θ (Official.toForm (I := 𝓡 3)
      (M := N.Space) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        (B - N.reference.form)) fun j => Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric
          N.data.isOriented (fun i => (N.data.isPositive i).1) (b j) := by
  borelize N.Space
  have h2 := isClosedBivector_angularForm (T := N.frame) hθ.contMDiff hθ.norm_eq_one
  have h3 := toForm_mem_irreducibles h.2.1
  have h4 := Official.eq_of_isDualClassValue N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.data.isPositive N.reference.isConnection h.2.1.1
      h2.isSmooth h3.2 h
  exact h4.trans (congrArg _ (QuaternionBundle.surfaceForm_eq_surfaceValue
    (F := N.datum.bundle) h2 h3 fun l => Official.isConnection_toForm N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1) N.reference.isConnection
        (h.2.2.1 l)).symm)

private theorem eq_of_isPointClassValue {b : Fin 4 → FrameOneForm N.data.atlas}
    (h : IsPointClassValue N.data.metric N.reference.bundle N.marked.orientation B b f) :
    f = -(1 / (2 * Real.pi ^ 2)) * N.datum.pointForm (Official.toForm (I := 𝓡 3)
      (M := N.Space) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        (B - N.reference.form)) fun j => Official.toForm (I := 𝓡 3) (M := N.Space) N.data.metric
          N.data.isOriented (fun i => (N.data.isPositive i).1) (b j) := by
  borelize N.Space
  have h3 := toForm_mem_irreducibles h.2.1
  have h4 := Official.eq_of_isPointClassValue N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.data.isPositive N.reference.isConnection h.2.1.1 h3.2 h
  rw [average_eq] at h4
  exact h4.trans (congrArg (fun r => -(1 / (2 * Real.pi ^ 2)) *
    ((N.datum.frame.volume.real univ)⁻¹ • r)) (QuaternionBundle.pointClassForm_apply
      (F := N.datum.bundle) h3 fun l => Official.isConnection_toForm N.data.metric
        N.data.isOriented (fun i => (N.data.isPositive i).1) N.reference.isConnection
          (h.2.2.1 l)).symm)

end Value

private theorem matrix_capOperator {k : ℕ} {V : N.data.CriticalClass → FrameOneForm N.data.atlas →
    (Fin k → FrameOneForm N.data.atlas) → ℝ → Prop} {x y : N.data.CriticalClass} {r : ℝ}
    (h : N.orientation.IsClassIntegral x y (V x) r)
    (hu : ∀ r', N.orientation.IsClassIntegral x y (V x) r' → r' = r) :
    N.matrix (N.orientation.capOperator V) x y = r := by
  have h1 : ∃ r, N.orientation.IsClassIntegral x y (V x) r := ⟨r, h⟩
  refine (AdmissibleFloer.operatorOfMatrix_single_apply _ x 1 y).trans ?_
  rw [one_mul, dif_pos h1, hu _ h1.choose_spec]

variable (ho : N.HasOfficialSigns η d o) (hc : Official.IsCarried N.orientation d τ)
  (ho' : ∀ x, (o x).IsInvariant)
include ho hc ho'

/-- **The class of a surface** has one integral over each moduli space. -/
theorem HasOfficialSigns.isClassIntegral_dualForm {θ : N.Space → ℂ} (hθ : IsCircleMap θ)
    (s t : N.datum.CriticalClass) : ∃ r : ℝ, N.datum.integral o (N.datum.surfaceForm θ) s t = r ∧
      N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t)
        (IsDualClassValue N.data.metric (N.orientation.rep (N.classEquiv s)).bundle
          N.marked.orientation (Manifold.angularForm (𝓡 3) θ)) (surfaceFactor * r) ∧
      ∀ r', N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t)
        (IsDualClassValue N.data.metric (N.orientation.rep (N.classEquiv s)).bundle
          N.marked.orientation (Manifold.angularForm (𝓡 3) θ)) r' → r' = surfaceFactor * r := by
  have h2 := isClosedBivector_angularForm (T := N.frame) hθ.contMDiff hθ.norm_eq_one
  have h3 : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles (N.datum.surfaceForm θ) 0 :=
    QuaternionBundle.isExtDeriv_surfaceForm h2
  exact ho.isClassIntegral hc ho' even_two two_ne_zero (by norm_num) h3
    (QuaternionBundle.isBasic_surfaceForm h2) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    (W := fun P => IsDualClassValue N.data.metric P N.marked.orientation
      (Manifold.angularForm (𝓡 3) θ)) (fun B hB b hb => by
        borelize N.Space
        exact ⟨_, Official.isDualClassValue N.data.metric N.data.isOriented
          (fun i => (N.data.isPositive i).1) N.data.isPositive N.reference.isConnection
            (isConnection hB.1) h2.isSmooth ((toForm_sub hB.1).symm ▸ hB.2)
              (CircleLattice.smooth_closed_angularForm hθ.contMDiff hθ.norm_eq_one) hb⟩)
    (fun _ _ _ => eq_of_isDualClassValue hθ) (fun h => h.2.1.1)
    (fun hσ hc _ hB' b r => Official.isDualClassValue_conjForm N.data.metric hσ hc hB') s t

/-- **The class of a point** has one integral over each moduli space. -/
theorem HasOfficialSigns.isClassIntegral_point (s t : N.datum.CriticalClass) :
    ∃ r : ℝ, N.datum.integral o N.datum.pointForm s t = r ∧
      N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t) (IsPointClassValue
        N.data.metric (N.orientation.rep (N.classEquiv s)).bundle N.marked.orientation)
          (pointFactor * r) ∧
      ∀ r', N.orientation.IsClassIntegral (N.classEquiv s) (N.classEquiv t) (IsPointClassValue
        N.data.metric (N.orientation.rep (N.classEquiv s)).bundle N.marked.orientation) r' →
          r' = pointFactor * r := by
  have h3 : N.datum.bundle.forms.IsExtDeriv N.datum.bundle.irreducibles N.datum.pointForm
      ((N.datum.frame.volume.real univ)⁻¹ • 0) :=
    QuaternionBundle.isExtDeriv_pointClassForm.const_smul _
  exact ho.isClassIntegral hc ho' ⟨2, rfl⟩ four_ne_zero le_rfl h3
    (QuaternionBundle.isBasic_pointClassForm.const_smul _)
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => smul_zero _⟩
    (W := fun P => IsPointClassValue N.data.metric P N.marked.orientation) (fun B hB b hb => by
      borelize N.Space
      have := N.data.connectedSpace
      exact ⟨_, Official.isPointClassValue N.data.metric N.data.isOriented
        (fun i => (N.data.isPositive i).1) N.data.isPositive N.reference.isConnection
          (isConnection hB.1) ((toForm_sub hB.1).symm ▸ hB.2) hb⟩)
    (fun _ _ _ => eq_of_isPointClassValue) (fun h => h.2.1.1)
    (fun hσ hc _ hB' b r => Official.isPointClassValue_conjForm N.data.metric hσ hc hB') s t

/-- **The matrix of the operator of a surface** is an integral over the solutions on the cylinder,
up to a factor which is the same for all manifolds. -/
theorem HasOfficialSigns.surfaceMatrix_eq {θ : N.Space → ℂ} (hθ : IsCircleMap θ)
    (s t : N.datum.CriticalClass) : N.surfaceMatrix θ (N.classEquiv s) (N.classEquiv t) =
      surfaceFactor * N.datum.integral o (N.datum.surfaceForm θ) s t := by
  obtain ⟨r, hr, h, hu⟩ := ho.isClassIntegral_dualForm hc ho' hθ s t
  rw [hr, ← Complex.ofReal_mul]
  exact matrix_capOperator h hu

/-- **The matrix of the operator of a point** is an integral over the solutions on the cylinder, up
to a factor which is the same for all manifolds. -/
theorem HasOfficialSigns.pointMatrix_eq (s t : N.datum.CriticalClass) :
    N.pointMatrix (N.classEquiv s) (N.classEquiv t) =
      pointFactor * N.datum.integral o N.datum.pointForm s t := by
  obtain ⟨r, hr, h, hu⟩ := ho.isClassIntegral_point hc ho' s t
  rw [hr, ← Complex.ofReal_mul]
  exact matrix_capOperator h hu

end FloerSlice

end FurtherProofs.InstantonKnot
