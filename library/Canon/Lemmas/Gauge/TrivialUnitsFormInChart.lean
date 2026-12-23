/-
Chart expressions of the forms `unitsForm A` on the trivial principal bundle of units, and their
exterior derivatives.
-/
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Gauge.TrivialUnitsCurvature
import Canon.Lemmas.Gauge.UnitsLieAlgebra

/-!
# Chart expressions of forms on the trivial bundle of units

On the total space `B × Rˣ` of the trivial principal bundle of the units of a complete normed
algebra `R` over a normed space `B`, whose single chart is the inclusion in `B × R`:

* `PrincipalBundle.formInChart_unitsForm`: the chart expression of `unitsForm A` is
  `PrincipalBundle.unitsFormChart A` near the chart point;
* `PrincipalBundle.extDerivWithin_formInChart_unitsForm_add_lie`: the structure equation
  `dΘ + ½[Θ ∧ Θ] = a⁻¹ (dA + A ∧ A) a` for `Θ = unitsForm A`;
* `PrincipalBundle.extDerivWithin_formInChart_unitsForm`,
  `PrincipalBundle.extDerivWithin_formInChart_unitsForm_sub`: the exterior derivatives in the
  chart of `unitsForm A` and of the difference `unitsForm η - unitsForm 0`, the form
  `(u, w) ↦ a⁻¹ (η b u) a`, are those of their expressions on `B × R`, with the value
  `PrincipalBundle.extDerivWithin_formInChart_unitsForm_sub_apply` of the latter;
* `PrincipalBundle.differentiableWithinAt_formInChart_unitsForm`: the chart expression of
  `unitsForm A` is differentiable at the points over which `A` is.
-/

open scoped Manifold ContDiff Topology
open Set Bundle MulOpposite

universe u

namespace PrincipalBundle

open LieGroup

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Near the chart point, the chart expression of the form `unitsForm A` on the trivial bundle of
units is `(u, w) ↦ y₂⁻¹ w + y₂⁻¹ (A y₁ u) y₂`. -/
theorem formInChart_unitsForm (A : B → B →L[ℝ] R) (p : (trivial B Rˣ).E) :
    formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A) p
      =ᶠ[𝓝 ((p : B × Rˣ).1, ((p : B × Rˣ).2 : R))]
      fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y) := by
  have ho : IsOpen {y : B × R | IsUnit y.2} := Units.isOpen.preimage continuous_snd
  filter_upwards [ho.mem_nhds (show IsUnit ((p : B × Rˣ).2 : R) from (p : B × Rˣ).2.isUnit)]
    with y hy
  obtain ⟨a', ha'⟩ := hy
  obtain ⟨b', y2⟩ := y
  simp only at ha'
  subst ha'
  ext z
  simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have e1 : (mfderivWithin 𝓘(ℝ, B × R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p).symm (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (b', (a' : R)) : B × R →L[ℝ] B × R) (z 0) = z 0 :=
    congrArg (fun L : B × R →L[ℝ] B × R ↦ L (z 0))
      (mfderivWithin_extChartAt_symm_trivialUnits p (b', a'))
  have key : ∀ (q q' : B × Rˣ) (_ : q = q') (c : B × R),
      unitsFormAt A q c = unitsFormAt A q' c := by
    intro q q' h c
    rw [h]
  exact (congrArg (fun c : B × R ↦ unitsFormAt A
      ((extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p).symm (b', (a' : R))) c) e1).trans
    ((key _ _ (extChartAt_symm_trivialUnits p (b', a')) _).trans
      (congrArg (fun L : B × R →L[ℝ] R ↦ L (z 0)) (unitsFormChart_coe A (b', a')).symm))

/-- Near the chart point, the chart expression of the difference `unitsForm η - unitsForm 0` on
the trivial bundle of units is `(u, w) ↦ y₂⁻¹ (η y₁ u) y₂`. -/
theorem formInChart_unitsForm_sub (η : B → B →L[ℝ] R) (p : (trivial B Rˣ).E) :
    formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm η - unitsForm 0) p
      =ᶠ[𝓝 ((p : B × Rˣ).1, ((p : B × Rˣ).2 : R))]
      fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart η y - unitsFormChart 0 y) := by
  rw [formInChart_sub]
  filter_upwards [formInChart_unitsForm η p, formInChart_unitsForm (0 : B → B →L[ℝ] R) p]
    with y h1 h2
  rw [Pi.sub_apply, h1, h2]
  ext z
  rfl

omit [CompleteSpace R] in
/-- The model of the trivial bundle of units has the whole space `B × R` as range. -/
theorem range_modelWithCorners_trivialUnits :
    range (𝓘(ℝ, B).prod 𝓘(ℝ, R)) = (univ : Set (B × R)) := by
  rw [ModelWithCorners.range_prod]
  simp

/-- The exterior derivative of `unitsForm A` in the chart of the trivial bundle of units is that
of `(u, w) ↦ y₂⁻¹ w + y₂⁻¹ (A y₁ u) y₂` on `B × R`. -/
theorem extDerivWithin_formInChart_unitsForm (A : B → B →L[ℝ] R) (b : B) (a : Rˣ) :
    extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) =
      extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y)) (b, (a : R)) := by
  rw [range_modelWithCorners_trivialUnits, extDerivWithin_univ]
  exact (formInChart_unitsForm A ((b, a) : (trivial B Rˣ).E)).extDeriv_eq

/-- The structure equation in the chart of the trivial bundle of units: for the form
`Θ = unitsForm A` of a potential `A` on the base, `dΘ(v, w) + ⁅Θ v, Θ w⁆` is at `(b, a)` the
curvature `dA + A ∧ A` of the potential carried by `Ad a⁻¹`, on the components of the vectors
along the base. -/
theorem extDerivWithin_formInChart_unitsForm_add_lie {A : B → B →L[ℝ] R} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] R} (hA : HasFDerivAt A A' b) (a : Rˣ) (v w : B × R) :
    @id R (extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) ![v, w]) +
      @id R (⁅unitsForm A ((b, a) : (trivial B Rˣ).E) v,
        unitsForm A ((b, a) : (trivial B Rˣ).E) w⁆ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      ↑a⁻¹ * (A' v.1 w.1 - A' w.1 v.1 + (A b v.1 * A b w.1 - A b w.1 * A b v.1)) * a := by
  have h1 : extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) ![v, w] =
      extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y)) (b, (a : R)) ![v, w] :=
    congrArg (fun η : (B × R) [⋀^Fin 2]→L[ℝ] R ↦ η ![v, w])
      (extDerivWithin_formInChart_unitsForm A b a)
  have h2 : @id R (⁅unitsForm A ((b, a) : (trivial B Rˣ).E) v,
      unitsForm A ((b, a) : (trivial B Rˣ).E) w⁆ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      unitsFormChart A (b, (a : R)) v * unitsFormChart A (b, (a : R)) w -
        unitsFormChart A (b, (a : R)) w * unitsFormChart A (b, (a : R)) v := by
    rw [Units.lie_eq_mul_sub_mul, unitsFormChart_coe A (b, a)]
    rfl
  exact (congrArg₂ (fun x y : R ↦ x + y) h1 h2).trans (extDeriv_unitsFormChart_add hA a v w)

/-- The exterior derivative in the chart of the trivial bundle of units of the difference
`unitsForm η - unitsForm 0`, the form `(u, w) ↦ a⁻¹ (η b u) a` at `(b, a)`, is that of
`(u, w) ↦ y₂⁻¹ (η y₁ u) y₂` on `B × R`. -/
theorem extDerivWithin_formInChart_unitsForm_sub (η : B → B →L[ℝ] R) (b : B) (a : Rˣ) :
    extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm η - unitsForm 0)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) =
      extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart η y - unitsFormChart 0 y)) (b, (a : R)) := by
  rw [range_modelWithCorners_trivialUnits, extDerivWithin_univ]
  exact (formInChart_unitsForm_sub η ((b, a) : (trivial B Rˣ).E)).extDeriv_eq

/-- The value of the exterior derivative in the chart of the trivial bundle of units of the
difference `unitsForm η - unitsForm 0`, the form `(u, w) ↦ a⁻¹ (η b u) a` at `(b, a)`: besides
`a⁻¹ dη a` on the components along the base, it has the terms in which one of the two vectors
is taken along the fibre. -/
theorem extDerivWithin_formInChart_unitsForm_sub_apply {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (a : Rˣ) (v w : B × R) :
    extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm η - unitsForm 0)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) ![v, w] =
      ↑a⁻¹ * (η' v.1 w.1 - η' w.1 v.1) * a +
        (↑a⁻¹ * (η b w.1 * v.2) - ↑a⁻¹ * v.2 * ↑a⁻¹ * (η b w.1 * a)) -
        (↑a⁻¹ * (η b v.1 * w.2) - ↑a⁻¹ * w.2 * ↑a⁻¹ * (η b v.1 * a)) :=
  (congrArg (fun ζ : (B × R) [⋀^Fin 2]→L[ℝ] R ↦ ζ ![v, w])
    (extDerivWithin_formInChart_unitsForm_sub η b a)).trans (extDeriv_unitsFormChart_sub hη a v w)

/-- At a point `(b, 1)` and on two vectors along the base, the exterior derivative in the chart of
the difference `unitsForm η - unitsForm 0` is `dη`. -/
theorem extDerivWithin_formInChart_unitsForm_sub_one {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (u u' : B) :
    extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm η - unitsForm 0)
      ((b, 1) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, 1) : (trivial B Rˣ).E) (b, 1))
        ![((u, 0) : B × R), (u', 0)] = η' u u' - η' u' u :=
  (extDerivWithin_formInChart_unitsForm_sub_apply hη 1 (u, 0) (u', 0)).trans (by simp)

/-- At a point `(b, 1)`, on a vector `ξ` along the fibre and a vector `u` along the base, the
exterior derivative in the chart of the difference `unitsForm η - unitsForm 0` is the commutator
`η b u * ξ - ξ * η b u`: the form is not closed on the total space when `η b u` is not central. -/
theorem extDerivWithin_formInChart_unitsForm_sub_one_vertical {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (ξ : R) (u : B) :
    extDerivWithin (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm η - unitsForm 0)
      ((b, 1) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, 1) : (trivial B Rˣ).E) (b, 1))
        ![((0, ξ) : B × R), (u, 0)] = η b u * ξ - ξ * η b u :=
  (extDerivWithin_formInChart_unitsForm_sub_apply hη 1 (0, ξ) (u, 0)).trans (by simp)

/-- The value of the difference `unitsForm η - unitsForm 0` at `(b, 1)` on `(u, w)` is
`η b u`. -/
theorem unitsForm_sub_one_apply (η : B → B →L[ℝ] R) (b : B) (v : B × R) :
    @id R ((unitsForm η - unitsForm (0 : B → B →L[ℝ] R)) ((b, 1) : (trivial B Rˣ).E) v) =
      η b v.1 := by
  show unitsFormAt η (b, 1) v - unitsFormAt 0 (b, 1) v = η b v.1
  rw [unitsFormAt_apply, unitsFormAt_apply]
  simp

/-- The bracket at `(b, 1)` of the value of `unitsForm A` on a vector `u` along the base with the
value of the difference `unitsForm η - unitsForm 0` on a vector `v` is the commutator
`A b u * η b v₁ - η b v₁ * A b u`. -/
theorem lie_unitsForm_one_unitsForm_sub (A η : B → B →L[ℝ] R) (b u : B) (v : B × R) :
    @id R (⁅unitsForm A ((b, 1) : (trivial B Rˣ).E) ((u, 0) : B × R),
      (unitsForm η - unitsForm (0 : B → B →L[ℝ] R)) ((b, 1) : (trivial B Rˣ).E) v⁆ :
        GroupLieAlgebra 𝓘(ℝ, R) Rˣ) = A b u * η b v.1 - η b v.1 * A b u := by
  rw [Units.lie_eq_mul_sub_mul, unitsForm_sub_one_apply, unitsForm_one_apply]

/-- The chart expression of `unitsForm A` is differentiable at the chart point `(b, a)` when `A`
is differentiable at `b`. -/
theorem differentiableWithinAt_formInChart_unitsForm {A : B → B →L[ℝ] R} {b : B}
    (hA : DifferentiableAt ℝ A b) (a : Rˣ) :
    DifferentiableWithinAt ℝ (formInChart 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E)) (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ((b, a) : (trivial B Rˣ).E) (b, a)) := by
  have h : DifferentiableAt ℝ (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R
      (0 : Fin 1) (unitsFormChart A y)) (b, (a : R)) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B × R) (F := R)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp (b, (a : R))
        (differentiableAt_unitsFormChart hA a)
  exact ((formInChart_unitsForm A ((b, a) : (trivial B Rˣ).E)).differentiableAt_iff.2
    h).differentiableWithinAt

end PrincipalBundle
