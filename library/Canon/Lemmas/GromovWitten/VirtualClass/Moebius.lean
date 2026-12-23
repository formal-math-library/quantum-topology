/-
Möbius transformations act on the stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Space
import Canon.Lemmas.Hyperbolic.SphereAction

/-!
# Möbius transformations of stable maps

A Möbius transformation `A` of the sphere sends a stable map `f` to the stable map `A ∘ f`.  So
`GL (Fin 2) ℂ` acts on the stable maps and on their isomorphism classes.  The multiplicative group
acts by `z ↦ t z`.

## Main definitions

* `GromovWitten.FixedMaps.dilation`: the Möbius transformations `z ↦ t z`.

## Main results

* `GromovWitten.FixedMaps.mdifferentiable_smul`: Möbius transformations are holomorphic.
* `GromovWitten.FixedMaps.exists_gl_smul_eq`: three points are sent to `∞`, `0` and `1`.
* `GromovWitten.FixedMaps.StableMap.circle_smul_eq`: the circle acts by `z ↦ c z`.
-/

open Function Set OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Möbius transformations are holomorphic. -/
theorem mdifferentiable_smul (A : GL (Fin 2) ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun q : OnePoint ℂ => A • q := by
  have hfin : {z : ℂ | A 1 0 * z + A 1 1 = 0}.Finite := by
    by_cases h : A 1 0 = 0
    · have h1 : A 1 1 ≠ 0 := fun h1 => A.det_ne_zero (by rw [Matrix.det_fin_two, h, h1]; ring)
      simp [h, h1]
    · refine (finite_singleton (-A 1 1 / A 1 0)).subset fun z hz => ?_
      have hz' : A 1 0 * z + A 1 1 = 0 := hz
      rw [mem_singleton_iff, eq_div_iff h]
      linear_combination hz'
  refine ComplementaryLemmas.Plumbing.mdifferentiable_of_finite (OnePoint.continuous_gl_smul A) hfin
    (g := fun z => (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) fun z hz => ⟨?_, ?_⟩
  · exact ((differentiableAt_id.const_mul _).add_const _).div
      ((differentiableAt_id.const_mul _).add_const _) hz
  · exact (OnePoint.gl_smul_coe_eq_ite A z).trans (if_neg hz)

/-- The Möbius transformation `z ↦ t z`. -/
def dilation : ℂˣ →* GL (Fin 2) ℂ :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) ℂ : (Fin 2 → ℂ) →* Matrix (Fin 2) (Fin 2) ℂ)).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin 2 => ℂˣ) 0))

@[simp]
theorem dilation_smul_coe (t : ℂˣ) (z : ℂ) :
    dilation t • (z : OnePoint ℂ) = ((t * z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.gl_smul_coe_eq_ite]
  simp [dilation]

@[simp]
theorem dilation_smul_infty (t : ℂˣ) : dilation t • (∞ : OnePoint ℂ) = ∞ := by
  rw [smul_infty_eq_self_iff]
  simp [dilation]

/-- **Three different points of the sphere** are the images of `∞`, `0` and `1` under a Möbius
transformation. -/
theorem exists_gl_smul_eq {q : Fin 3 → OnePoint ℂ} (hq : Injective q) :
    ∃ A : GL (Fin 2) ℂ, A • q 0 = ∞ ∧ A • q 1 = ((0 : ℂ) : OnePoint ℂ) ∧
      A • q 2 = ((1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨A, hA⟩ : ∃ A : GL (Fin 2) ℂ, A • q 0 = ∞ := by
    generalize q 0 = x
    induction x using OnePoint.rec with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe a =>
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a] (by simp), ?_⟩
      rw [smul_some_eq_ite]
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  obtain ⟨b, hb⟩ := ne_infty_iff_exists.1 fun h : A • q 1 = ∞ =>
    hq.ne (by decide : (0 : Fin 3) ≠ 1) (smul_left_cancel A (hA.trans h.symm))
  set B : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -b; 0, 1] (by simp) with hB
  have hBi : B • (∞ : OnePoint ℂ) = ∞ := by
    rw [smul_infty_eq_self_iff]
    simp [hB, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hBb : B • (b : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [smul_some_eq_ite]
    simp [hB, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have h0 : (B * A) • q 0 = ∞ := by rw [mul_smul, hA, hBi]
  have h1 : (B * A) • q 1 = ((0 : ℂ) : OnePoint ℂ) := by rw [mul_smul, ← hb, hBb]
  obtain ⟨c, hc⟩ := ne_infty_iff_exists.1 fun h : (B * A) • q 2 = ∞ =>
    hq.ne (by decide : (0 : Fin 3) ≠ 2) (smul_left_cancel _ (h0.trans h.symm))
  have hc0 : c ≠ 0 := fun h => hq.ne (by decide : (1 : Fin 3) ≠ 2)
    (smul_left_cancel _ (h1.trans (by rw [← hc, h])))
  lift c to ℂˣ using isUnit_iff_ne_zero.2 hc0 with t
  refine ⟨dilation t⁻¹ * (B * A), ?_, ?_, ?_⟩
  · rw [mul_smul, h0, dilation_smul_infty]
  · rw [mul_smul, h1, dilation_smul_coe, mul_zero]
  · rw [mul_smul, ← hc, dilation_smul_coe, Units.inv_mul]

namespace StableMap

variable {g n d : ℕ}

/-- Möbius transformations act on the stable maps. -/
instance : MulAction (GL (Fin 2) ℂ) (StableMap g n d) where
  smul A f :=
    { f with
      toFun := fun x => A • f.toFun x
      mdifferentiable := (mdifferentiable_smul A).comp f.mdifferentiable
      toFun_node := fun k => congrArg (A • ·) (f.toFun_node k)
      finite_ncard_ne := (f.finite_ncard_ne.image (A • ·)).subset fun q hq =>
        ⟨A⁻¹ • q, fun h => hq ((congrArg ncard (ext fun x =>
          (eq_inv_smul_iff.symm : A • f.toFun x = q ↔ f.toFun x = A⁻¹ • q))).trans h),
          smul_inv_smul A q⟩
      stable := fun x hx => f.stable x fun y hy => smul_left_cancel A (hx y hy) }
  one_smul _ := StableMap.ext rfl (heq_of_eq (funext fun _ => one_smul _ _))
  mul_smul A B _ := StableMap.ext rfl (heq_of_eq (funext fun _ => mul_smul A B _))

@[simp]
theorem curve_gl_smul (A : GL (Fin 2) ℂ) (f : StableMap g n d) : (A • f).curve = f.curve :=
  rfl

@[simp]
theorem gl_smul_toFun (A : GL (Fin 2) ℂ) (f : StableMap g n d) (x : f.curve.carrier) :
    (A • f).toFun x = A • f.toFun x :=
  rfl

/-- Möbius transformations act on the isomorphism classes. -/
instance : MulAction (GL (Fin 2) ℂ) (Moduli g n d) where
  smul A := Quotient.map (A • ·) fun _ _ ⟨e, h⟩ =>
    ⟨e, h.1, h.2.1, fun x => congrArg (A • ·) (h.2.2 x)⟩
  one_smul := Quotient.ind fun f => congrArg (Quotient.mk _) (one_smul (GL (Fin 2) ℂ) f)
  mul_smul A B := Quotient.ind fun f => congrArg (Quotient.mk _) (mul_smul A B f)

theorem gl_smul_toModuli (A : GL (Fin 2) ℂ) (f : StableMap g n d) :
    A • f.toModuli = (A • f).toModuli :=
  rfl

/-- The fibre of `A • f` over `A • p` is that of `f` over `p`. -/
theorem preimage_gl_smul (A : GL (Fin 2) ℂ) (f : StableMap g n d) (p : OnePoint ℂ) :
    (A • f).toFun ⁻¹' {A • p} = f.toFun ⁻¹' {p} :=
  ext fun _ => smul_left_cancel_iff A

/-- The fibres of `A • f` over the points `A • q i` are those of `f` over the points `q i`. -/
theorem isFibreCurve_gl_smul_iff {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
    {C : StableNodalCurve g (n + 3 * d)} (A : GL (Fin 2) ℂ) :
    IsFibreCurve (A • f) (A • q) C ↔ IsFibreCurve f q C :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => by rw [Pi.smul_apply, preimage_gl_smul]

/-- Möbius transformations are homeomorphisms of the space of stable maps. -/
instance : ContinuousConstSMul (GL (Fin 2) ℂ) (Moduli g n d) where
  continuous_const_smul A := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨q, O, hq, hO, rfl⟩
    refine TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨A⁻¹ • q, O, (MulAction.injective A⁻¹).comp hq, hO, ?_⟩
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨f, C, hf, hC, hCO⟩
      refine ⟨A⁻¹ • f, C, ?_, (isFibreCurve_gl_smul_iff _).2 hC, hCO⟩
      rw [← gl_smul_toModuli, hf, inv_smul_smul]
    · rintro ⟨f, C, rfl, hC, hCO⟩
      refine ⟨A • f, C, rfl, ?_, hCO⟩
      rwa [← isFibreCurve_gl_smul_iff A⁻¹, inv_smul_smul]

/-- The circle acts by the Möbius transformations `z ↦ c z`. -/
theorem circle_smul_eq (c : Circle) (f : StableMap g n d) :
    c • f = dilation (Circle.toUnits c) • f := by
  refine StableMap.ext rfl (heq_of_eq (funext fun x => ?_))
  change turn c (f.toFun x) = dilation (Circle.toUnits c) • f.toFun x
  induction f.toFun x using OnePoint.rec <;> simp

/-- The multiplicative group acts by the Möbius transformations `z ↦ t z`. -/
instance : MulAction (Unit → ℂˣ) (Moduli g n d) :=
  MulAction.compHom _ (dilation.comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))

end StableMap

end GromovWitten.FixedMaps
