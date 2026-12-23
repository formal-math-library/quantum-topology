/-
The normal operators of the trivial cylinder over the elliptic axis are bijective.
-/
import Canon.Lemmas.FloerApplications.Taubes.TwistCylinderFields
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Sections along the cylinder over the elliptic axis

For the twist form of speed one every deformed normal operator of the cylinder over the axis is
complex linear and bijective, so the empty border frames it and is carried to itself along every
family of deformations.

## Main results

* `FarFloer.Taubes.TwistCylinder.isFraming_emptyAlong`: the empty border is a framing.
* `FarFloer.Taubes.TwistCylinder.transportSign_emptyAlong`: it is carried to itself.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact SingularInstanton

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open SaddleCylinder (cyl)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- A border without unknowns and equations, along the cylinder. -/
def emptyAlong : Border (SectionAlong cyl) (FormAlong cyl) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- There is one border of level zero. -/
theorem eq_of_level_zero {U T : Type*} {b b' : Border U T} (h : b.m = 0 ∧ b.n = 0)
    (h' : b'.m = 0 ∧ b'.n = 0) : b = b' := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := h'
  change m' = 0 at h1
  change n' = 0 at h2
  subst h1 h2
  obtain rfl : ψ = ψ' := funext fun j => j.elim0
  obtain rfl : Q = Q' := funext fun u => funext fun i => i.elim0
  obtain rfl : M = M' := Matrix.ext fun i => i.elim0
  rfl

/-- The correspondence of admitted functions and sections, as a linear map. -/
def ofFieldLinear : CylinderField →ₗ[ℝ] SectionAlong cyl where
  toFun := ofField
  map_add' u v := by
    funext k x
    induction x using OnePoint.rec with
    | infty => exact (add_zero _).symm
    | coe w =>
      show planeVector (toCoordinate (u + v) w) =
        planeVector (toCoordinate u w) + planeVector (toCoordinate v w)
      simp only [toCoordinate]
      rw [planeVector_eq, planeVector_eq, planeVector_eq]
      split_ifs <;> simp [add_smul]
      abel
  map_smul' r u := by
    funext k x
    induction x using OnePoint.rec with
    | infty => exact (smul_zero (A := ℝ × Space) r).symm
    | coe w =>
      show planeVector (toCoordinate (r • u) w) = r • planeVector (toCoordinate u w)
      simp only [toCoordinate]
      rw [planeVector_eq, planeVector_eq]
      split_ifs <;> simp [smul_smul]

/-- The correspondence of admitted functions and forms, as a linear map. -/
def formLinear : CylinderField →ₗ[ℝ] FormAlong cyl where
  toFun := formOfField
  map_add' u v := by
    funext k x
    cases k
    induction x using OnePoint.rec with
    | infty => exact (add_zero _).symm
    | coe w =>
      rcases eq_or_ne w 0 with rfl | hw
      · show (if (0 : ℂ) = 0 then (0 : ℂ →L[ℝ] ℝ × Space) else _) = (if (0 : ℂ) = 0 then
          (0 : ℂ →L[ℝ] ℝ × Space) else _) + (if (0 : ℂ) = 0 then (0 : ℂ →L[ℝ] ℝ × Space) else _)
        simp
      · ext1 h
        show _ = formOfField u () (w : OnePoint ℂ) h + formOfField v () (w : OnePoint ℂ) h
        rw [formOfField_apply _ hw, formOfField_apply _ hw, formOfField_apply _ hw,
          planeVector_eq, planeVector_eq, planeVector_eq]
        simp only [toCoordinate, if_neg hw, Pi.add_apply, mul_add, Complex.add_re, Complex.add_im,
          add_smul]
        abel
  map_smul' r u := by
    funext k x
    cases k
    induction x using OnePoint.rec with
    | infty => exact (smul_zero (A := ℂ →L[ℝ] ℝ × Space) r).symm
    | coe w =>
      rcases eq_or_ne w 0 with rfl | hw
      · show (if (0 : ℂ) = 0 then (0 : ℂ →L[ℝ] ℝ × Space) else _) =
          r • (if (0 : ℂ) = 0 then (0 : ℂ →L[ℝ] ℝ × Space) else _)
        rw [if_pos rfl, if_pos rfl]
        exact (smul_zero (A := ℂ →L[ℝ] ℝ × Space) r).symm
      · ext1 h
        show _ = r • formOfField u () (w : OnePoint ℂ) h
        rw [formOfField_apply _ hw, formOfField_apply _ hw, planeVector_eq, planeVector_eq]
        simp only [toCoordinate, if_neg hw, Pi.smul_apply, smul_add, smul_smul, mul_smul_comm,
          Complex.smul_re, Complex.smul_im, smul_eq_mul]

theorem formOfField_injective {F G : CylinderField} (hF : ∀ s, Function.Periodic (F s) 1)
    (hG : ∀ s, Function.Periodic (G s) 1) (h : formOfField F = formOfField G) : F = G := by
  funext S t
  have h1 := congrArg (fun φ : FormAlong cyl => planeCoord (φ () (expPoint S t : OnePoint ℂ)
    ((2 * Real.pi : ℝ) * expPoint S t))) h
  simp only [formOfField_apply _ (expPoint_ne_zero S t), planeCoord_planeVector,
    toCoordinate_expPoint hF, toCoordinate_expPoint hG,
    mul_div_cancel_right₀ _ (expPoint_ne_zero S t), Complex.conj_ofReal] at h1
  rwa [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'), one_mul, one_mul] at h1

theorem ofField_injective {u v : CylinderField} (hu : ∀ s, Function.Periodic (u s) 1)
    (hv : ∀ s, Function.Periodic (v s) 1) (h : ofField u = ofField v) : u = v := by
  funext S t
  have h1 := congrArg (fun η : SectionAlong cyl => planeCoord (η () (expPoint S t : OnePoint ℂ))) h
  have e : ∀ y, planeCoord (ofField y () (expPoint S t : OnePoint ℂ)) =
      toCoordinate y (expPoint S t) := fun y => planeCoord_planeVector _
  simp only [e, toCoordinate_expPoint hu, toCoordinate_expPoint hv] at h1
  exact h1

variable (b : (k : Unit) → (cyl k).Domain → ℝ)

/-- The deformed operators are linear on the admitted sections. -/
theorem isLinearOn_normalOperator (c : ℝ) :
    IsLinearOn (normalOperator (form c) (str c) cyl b) (normalSections (form c) (str c) cyl)
      (normalTargets (form c) (str c) cyl) := by
  rw [normalSections_eq, normalTargets_eq]
  obtain ⟨⟨E, hE, hadd, hsmul⟩, -⟩ := isLinearOn_scalar (-c)
  refine ⟨⟨cylinderSubmodule.map ofFieldLinear, Submodule.map_coe _ _, ?_, ?_⟩,
    cylinderSubmodule.map formLinear, Submodule.map_coe _ _⟩
  · rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    show normalOperator _ _ _ b (ofFieldLinear u + ofFieldLinear v) =
      normalOperator _ _ _ b (ofFieldLinear u) + normalOperator _ _ _ b (ofFieldLinear v)
    rw [← map_add]
    show normalOperator _ _ _ b (ofField (u + v)) =
      normalOperator _ _ _ b (ofField u) + normalOperator _ _ _ b (ofField v)
    rw [normalOperator_ofField c b (isPeriodicField_of_mem (cylinderSubmodule.add_mem hu hv)),
      normalOperator_ofField c b (isPeriodicField_of_mem hu),
      normalOperator_ofField c b (isPeriodicField_of_mem hv)]
    have h := hadd ⟨u, (Set.ext_iff.1 hE u).2 hu⟩ ⟨v, (Set.ext_iff.1 hE v).2 hv⟩
    exact (congrArg formOfField h).trans (formLinear.map_add _ _)
  · rintro r ⟨_, u, hu, rfl⟩
    show normalOperator _ _ _ b (r • ofFieldLinear u) =
      r • normalOperator _ _ _ b (ofFieldLinear u)
    rw [← map_smul]
    show normalOperator _ _ _ b (ofField (r • u)) = r • normalOperator _ _ _ b (ofField u)
    rw [normalOperator_ofField c b (isPeriodicField_of_mem (cylinderSubmodule.smul_mem r hu)),
      normalOperator_ofField c b (isPeriodicField_of_mem hu)]
    have h := hsmul r ⟨u, (Set.ext_iff.1 hE u).2 hu⟩
    exact (congrArg formOfField h).trans (formLinear.map_smul _ _)

/-- The empty border frames every deformed operator. -/
theorem isFraming_emptyAlong {c : ℝ} :
    emptyAlong.IsFraming (normalOperator (form c) (str c) cyl b)
      (normalSections (form c) (str c) cyl) (normalTargets (form c) (str c) cyl)
      (normalForms cyl) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun u _ v _ => funext fun i => i.elim0,
    fun r u _ => funext fun i => i.elim0, fun φ hφ y => ?_⟩
  rw [normalTargets_eq] at hφ
  obtain ⟨F, hF, rfl⟩ := hφ
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := existsUnique_cylinderFields (-c) hF
  rw [normalSections_eq]
  refine ⟨(ofField u, Fin.elim0), ⟨⟨u, hu, rfl⟩, Prod.ext ?_ (funext fun i => i.elim0)⟩,
    fun x hx => Prod.ext ?_ (funext fun i => i.elim0)⟩
  · simp only [Border.extend, normalOperator_ofField c b (isPeriodicField_of_mem hu), hu']
    exact add_eq_left.2 (Finset.sum_eq_zero fun j _ => j.elim0)
  · obtain ⟨⟨v, hv, hv'⟩, hx'⟩ := hx
    have h := congrArg Prod.fst hx'
    simp only [Border.extend] at h
    rw [Finset.sum_eq_zero fun j _ => j.elim0, add_zero, ← hv',
      normalOperator_ofField c b (isPeriodicField_of_mem hv)] at h
    rw [← hv']
    refine congrArg ofField (huniq v ⟨hv, formOfField_injective ?_ hF.2.1 h⟩)
    intro s t
    have hp := (isPeriodicField_of_mem hv)
    simp only [cylinderOperator_scalar, hp.timeDerivative.periodic s t,
      hp.circleDerivative.periodic s t, hp.periodic s t]

/-- **Along every family of deformations the empty border is carried to itself with the sign
one.** -/
theorem transportSign_emptyAlong (s : ℝ → (k : Unit) → (cyl k).Domain → ℝ) :
    TransportSign (fun r => normalOperator (form 1) (str 1) cyl (s r))
      (normalSections (form 1) (str 1) cyl) (normalTargets (form 1) (str 1) cyl)
      (normalForms cyl) emptyAlong emptyAlong 1 := by
  have hop : ∀ b b' : (k : Unit) → (cyl k).Domain → ℝ, ∀ η ∈ normalSections (form 1) (str 1) cyl,
      normalOperator (form 1) (str 1) cyl b η = normalOperator (form 1) (str 1) cyl b' η := by
    rintro b b' η hη
    rw [normalSections_eq] at hη
    obtain ⟨u, hu, rfl⟩ := hη
    rw [normalOperator_ofField 1 b (isPeriodicField_of_mem hu),
      normalOperator_ofField 1 b' (isPeriodicField_of_mem hu)]
  refine ⟨fun t _ => isLinearOn_normalOperator _ 1, 0, ![0, 1], fun _ => emptyAlong, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ t _ => isFraming_emptyAlong _, fun i φ hφ y => ?_, ?_⟩
  · refine ⟨(continuousOn_const (c := fun _ : Fin emptyAlong.m => (0 : ℝ))).congr
      fun t _ => funext fun j => j.elim0, fun q hq => ?_⟩
    refine (continuousOn_const (c := q (Border.solve
      (normalOperator (form 1) (str 1) cyl (s 0))
      (normalSections (form 1) (str 1) cyl) emptyAlong.ψ emptyAlong.Q emptyAlong.M (φ, y)).1)).congr
      fun t _ => ?_
    have h1 := Border.solve_spec ((isFraming_emptyAlong (s t)).2.2.2.2 φ hφ y).exists
    obtain ⟨x, hx, hu⟩ := (isFraming_emptyAlong (s 0)).2.2.2.2 φ hφ y
    have h0 := Border.solve_spec ⟨x, hx⟩
    refine congrArg q ((congrArg Prod.fst (hu _ ?_)).trans (congrArg Prod.fst (hu _ h0)).symm)
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    simp only [Border.extend] at h2 ⊢
    rwa [hop (s 0) (s t) _ h1.1]
  · have h0 : (0 : SectionAlong cyl) ∈ normalSections (form 1) (str 1) cyl := by
      rw [normalSections_eq]
      exact ⟨0, cylinderSubmodule.zero_mem, ofFieldLinear.map_zero⟩
    have hz : ∀ r, normalOperator (form 1) (str 1) cyl (s r) 0 = 0 := fun r => by
      obtain ⟨⟨E, hE, hlin⟩, -⟩ := isLinearOn_normalOperator (s r) 1
      exact (IsLinearMap.mk' _ hlin).map_zero
    have ht : (0 : FormAlong cyl) ∈ normalTargets (form 1) (str 1) cyl := by
      rw [normalTargets_eq]
      exact ⟨0, cylinderSubmodule.zero_mem, formLinear.map_zero⟩
    simp [relSign_self (isFraming_emptyAlong _) h0 ht (hz _)]

end FarFloer.Taubes.TwistCylinder

end
