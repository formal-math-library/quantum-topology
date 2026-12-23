/-
Pure gauge connections of the special linear group and of SU(2).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Gauge.Holonomy.Primitive
import Canon.Published2.GaugeTheory.PureGauge

/-!
# Pure gauge connections

For a smooth map `g` from a manifold to `SL(n, ℂ)` the connection
`Gauge.GaugeTransformation.maurerCartan g` is `Published2.GaugeTheory.pureGauge g`, the form
`g⁻¹ dg`.

A primitive of an `SU(2)`-connection `A` on an open set `U`, `Gauge.IsPrimitiveOn A U h`, is a map
`h` for which `A` is pure gauge on `U`, `Published2.GaugeTheory.IsPureGaugeOn A U h`.

## Main results

* `Published2.Links.Gauge.maurerCartan_eq_pureGauge`: the two forms `g⁻¹ dg` agree.
* `Published2.Links.Gauge.isPrimitiveOn_iff_isPureGaugeOn`: the two notions of a primitive agree.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverse of a matrix of determinant one is its adjugate. -/
theorem ringInverse_eq_adjugate (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    Ring.inverse (g x) = (g x).adjugate := by
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  exact Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, g.det_eq_one, one_smul])

/-- **The form `g⁻¹ dg`** of a smooth map to the special linear group is the pure gauge connection
form of the map. -/
theorem maurerCartan_eq_pureGauge (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    g.maurerCartan x = pureGauge I g x := by
  ext1 v
  rw [show v = ![v 0] by funext i; fin_cases i; rfl, g.maurerCartan_apply, g.differentialForm_apply,
    ← ringInverse_eq_adjugate]
  rfl

/-- **Primitives.**  A map to `SU(2)` is a primitive of a connection on an open set exactly when the
connection is pure gauge there by this map. -/
theorem isPrimitiveOn_iff_isPureGaugeOn
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) {U : Set M} (hU : IsOpen U)
    (h : M → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsPrimitiveOn A U h ↔
      IsPureGaugeOn I (Matrix.specialUnitaryGroup (Fin 2) ℂ) A U fun x => (h x : Matrix _ _ ℂ) := by
  have hu : ∀ x, IsUnit (h x : Matrix (Fin 2) (Fin 2) ℂ) := fun x => ((Group.isUnit (h x)).map
    (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype)
  have hinv : ∀ x, Ring.inverse (h x : Matrix (Fin 2) (Fin 2) ℂ) =
      ((h x)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) := fun x => by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one])
  have hpure : ∀ x (v : TangentSpace I x),
      pureGauge I (fun x => (h x : Matrix (Fin 2) (Fin 2) ℂ)) x ![v] =
        Ring.inverse (h x : Matrix (Fin 2) (Fin 2) ℂ) *
          NormedSpace.fromTangentSpace (h x : Matrix (Fin 2) (Fin 2) ℂ)
            (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
              (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v) := fun x v => rfl
  constructor
  · intro hA
    refine ⟨hU, fun x hx => (hA.contMDiffAt x hx).contMDiffWithinAt, fun x _ => hu x,
      fun x _ => (h x).2, fun x _ => hinv x ▸ (h x)⁻¹.2, fun x hx => ?_⟩
    ext1 v
    rw [show v = ![v 0] by funext i; fin_cases i; rfl, hpure, hA.deriv_eq x hx, ← mul_assoc,
      Ring.inverse_mul_cancel _ (hu x), one_mul]
  · intro hA
    refine ⟨fun x hx => (hA.contMDiffOn x hx).contMDiffAt (hU.mem_nhds hx), fun x hx v => ?_⟩
    rw [hA.eq_pureGauge x hx, hpure, ← mul_assoc, Ring.mul_inverse_cancel _ (hu x), one_mul]

end Published2.Links.Gauge
