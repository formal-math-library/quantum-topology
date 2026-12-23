/-
The levels of the circle on the torus.
-/
import Canon.Lemmas.ChernSimons.CircleAction.TorusTransport
import Canon.Lemmas.ChernSimons.FormUnique
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.TransportCurvature
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.LevelZero

/-!
# The levels of the circle on the torus

The invariant form of a multiple of a level is the multiple of its form.  So at `k` times the square
of the first Chern class the form `-2 ∫ ⟨a ∧ b⟩` of the circle bundle on the torus is `-2k` at the
two variations with the coordinate vectors as periods.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.axisVariation`: the variations with the coordinate vectors
  as periods.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.isFormOfLevel_zsmul`
* `FurtherTheory.ChernSimons.TorusModuli.isAtiyahBottForm_level`, `torusForm_axisVariation`
-/

open Bundle MulOpposite Set AlgebraicTopology
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.CircleTorus _root_.ChernSimons.CircleAction

section Level

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} {pol : LieGroup.InvariantQuadraticForm I G}

/-- The form of a multiple of a level is the multiple of its form. -/
theorem isFormOfLevel_zsmul (h : IsFormOfLevel I G ξ lam pol) (k : ℤ) :
    IsFormOfLevel I G ξ (k • lam) ((k : ℝ) • pol) := by
  refine ⟨h.1, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ z hz α hα
  obtain ⟨α₀, hα₀⟩ := Submodule.Quotient.mk_surjective _ lam
  obtain ⟨β, hβ⟩ : α.1 - k • α₀.1 ∈ singularCoboundariesB ℤ BG ℤ 4 :=
    (Submodule.Quotient.eq ((singularCoboundariesB ℤ BG ℤ 4).submoduleOf
      (singularCocyclesB ℤ BG ℤ 4)) (x := α) (y := k • α₀)).1 (by rw [hα, ← hα₀]; rfl)
  have hsum : (z.sum fun σ m => m * singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular) =
      k * z.sum fun σ m => m * singularCochainMap ℤ ℤ 4 γ α₀.1 σ.toSingular := by
    rw [show α.1 = k • α₀.1 + singularCoboundary ℤ _ ℤ 3 β by rw [hβ, add_sub_cancel], map_add,
      map_zsmul]
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, smul_eq_mul]
    rw [Finsupp.sum_add, CircleLevel.sum_singularCochainMap_coboundary γ β
      (CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz), add_zero, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
  rw [hsum, Int.cast_mul]
  rcases eq_or_ne (k : ℝ) 0 with hk | hk
  · rw [hk, zero_smul] at hΩ
    rw [Manifold.eq_zero_of_pullback_eq_zero P.surjective_proj
      (fun p => hP.surjective_mfderiv_proj p) (hΩ.trans (chernWeilForm_zero Θ)),
      Manifold.chainIntegral_zero, hk, zero_mul]
  · have e := h.2 X o IP P hP Θ hΘ ((k : ℝ)⁻¹ • Ω)
      (by rw [Manifold.pullback_smul, hΩ, LieGroup.chernWeilForm_smul, inv_smul_smul₀ hk])
      γ hγ z hz α₀ hα₀
    rw [Manifold.chainIntegral_const_smul] at e
    rw [← e, mul_inv_cancel_left₀ hk]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The two-form on the connections is linear in the invariant form. -/
theorem isAtiyahBottForm_smul {P : SurfaceBundle I G}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (h : IsAtiyahBottForm P pol (-w)) (c : ℝ) :
    IsAtiyahBottForm P (c • pol) (-(c • w)) := fun a b => by
  obtain ⟨β, hβ, hpull, hint⟩ := h a b
  refine ⟨c • β, hβ.const_smul c, fun q u v => ?_, fun y => ?_⟩
  · show c * β _ _ = c * pol.1 _ - c * pol.1 _
    rw [hpull, mul_sub]
  · have e : -w a b = _ := hint y
    show -(c * w a b) = _
    rw [← mul_neg, e, Manifold.chainIntegral_const_smul]
    ring

end Level

attribute [local instance] torusAction

/-- The variations with the coordinate vectors as periods. -/
def axisVariation (i : Fin 2) : torusBundle.Variation :=
  (2 * π * CircleLevel.expSpeed) • coordVariation i

/-- Their periods. -/
theorem varPeriods_axisVariation (i : Fin 2) : varPeriods (axisVariation i) = axis i := by
  refine PiLp.ext fun j => ?_
  have h : ∀ z e : Plane, varCoeff (axisVariation i) z e = 2 * π * e i := fun z e => by
    have := CircleLevel.expSpeed_ne_zero
    rw [axisVariation, varCoeff_smul, smul_apply, varCoeff_coordVariation, smul_eq_mul]
    field_simp
  show period (varCoeff (axisVariation i)) j = _
  simp only [period_apply, h, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [inv_mul_cancel_left₀ (by positivity)]
  simp [axis, eq_comm]

/-- The translates with periods in a rectangle with sides `r` and `s` are a smooth family with these
variations. -/
theorem model_rectangle (r s : ℝ) :
    torusBundle.IsSmoothFamily
        (fun z : ℝ × ℝ => model ((r * z.1) • axis 0 + (s * z.2) • axis 1)) ∧
      ∀ z, torusBundle.HasVariation
          (fun z : ℝ × ℝ => model ((r * z.1) • axis 0 + (s * z.2) • axis 1)) z (1, 0)
            (r • axisVariation 0) ∧
        torusBundle.HasVariation
          (fun z : ℝ × ℝ => model ((r * z.1) • axis 0 + (s * z.2) • axis 1)) z (0, 1)
            (s • axisVariation 1) := by
  have e : (fun z : ℝ × ℝ => model ((r * z.1) • axis 0 + (s * z.2) • axis 1)) =
      SurfaceBundle.affineSquare flatConnection (r • axisVariation 0) (s • axisVariation 1) := by
    funext z
    refine Subtype.ext ?_
    show (SurfaceBundle.affineSquare flatConnection (axisVariation 0) (axisVariation 1) _).1 = _
    simp [SurfaceBundle.affineSquare, axis, smul_smul, mul_comm]
  rw [e]
  exact SurfaceBundle.affineSquare_spec _ _ _

/-- They are closed at every flat connection. -/
theorem axisVariation_mem_flatTangentSpace (A : torusBundle.Connection) (i : Fin 2) :
    (axisVariation i).1 ∈
      torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1 := by
  refine ⟨(axisVariation i).2, fun q x y => ?_⟩
  obtain ⟨hsm, hv⟩ := model_rectangle 1 1
  have h : (axisVariation i).1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ
      torusBundle.isSmooth (model ((1 * (0 : ℝ × ℝ).1) • axis 0 + (1 * (0 : ℝ × ℝ).2) • axis 1)).1 := by
    fin_cases i
    · exact one_smul ℝ (axisVariation 0) ▸
        mem_flatTangentSpace_of_hasVariation hsm (fun _ => model_mem_flatConnections _) (hv 0).1
    · exact one_smul ℝ (axisVariation 1) ▸
        mem_flatTangentSpace_of_hasVariation hsm (fun _ => model_mem_flatConnections _) (hv 0).2
  have h' := h.2 q x y
  simp only [PrincipalBundle.covariantExtDerivOneForm, CircleLevel.lie_eq_zero] at h' ⊢
  exact h'

/-- The form of the product of coordinates at these variations. -/
theorem torusForm_axisVariation :
    torusForm (axisVariation 0) (axisVariation 1) = 2 / levelScale := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : ℝ) (x y : V),
      B (c • x) (c • y) = c * (c * B x y) := fun B c x y => by simp
  refine (key torusForm _ (coordVariation 0) (coordVariation 1)).trans ?_
  have h := CircleLevel.expSpeed_ne_zero
  rw [torusForm_coordVariation, levelScale]
  field_simp
  norm_num

/-- The form at `k` times the square of the first Chern class. -/
theorem form_eq_zsmul {k : ℤ}
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (k • Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    D.form = (k : ℝ) • CircleLevel.levelForm :=
  D.isFormOfLevel.eq (isFormOfLevel_zsmul CircleLevel.isFormOfLevel_windingSquare k)

/-- **The two-form at level `k`.** -/
theorem isAtiyahBottForm_level {k : ℝ} {pol : LieGroup.invariantForms (𝓡 1) Circle 2}
    (hpol : pol = k • CircleLevel.levelForm) :
    IsAtiyahBottForm torusBundle pol (-(k • levelScale • torusForm)) := by
  subst hpol
  exact isAtiyahBottForm_smul (isAtiyahBottForm_levelScale rfl) k

/-- The form `2 ∫ ⟨a ∧ b⟩` of level `k` is `2k` at the variations with the coordinate vectors as
periods. -/
theorem smul_torusForm_axisVariation (k : ℝ) :
    (k • levelScale • torusForm) (axisVariation 0) (axisVariation 1) = 2 * k := by
  show k * (levelScale * torusForm (axisVariation 0) (axisVariation 1)) = _
  rw [torusForm_axisVariation, mul_div_cancel₀ _ levelScale_ne_zero]
  ring

/-- So every form `-2 ∫ ⟨a ∧ b⟩` of level `k` is `-2k` there, and `2k` in the other order. -/
theorem apply_axisVariation {k : ℝ} {pol : LieGroup.invariantForms (𝓡 1) Circle 2}
    (hpol : pol = k • CircleLevel.levelForm)
    {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle pol w) :
    w (axisVariation 0) (axisVariation 1) = -2 * k ∧
      w (axisVariation 1) (axisVariation 0) = 2 * k := by
  have hw' : IsAtiyahBottForm torusBundle pol (- -w) := (neg_neg w).symm ▸ hw
  have e := LinearMap.congr_fun₂ (hw'.unique (isAtiyahBottForm_level hpol)) (axisVariation 0)
    (axisVariation 1)
  rw [smul_torusForm_axisVariation] at e
  have e1 : w (axisVariation 0) (axisVariation 1) = -2 * k := by
    have e2 : -w (axisVariation 0) (axisVariation 1) = 2 * k := e
    linarith
  refine ⟨e1, ?_⟩
  have e3 : -w (axisVariation 1) (axisVariation 0) = - -w (axisVariation 0) (axisVariation 1) :=
    hw'.apply_swap (axisVariation 0) (axisVariation 1)
  linarith

end FurtherTheory.ChernSimons.TorusModuli
