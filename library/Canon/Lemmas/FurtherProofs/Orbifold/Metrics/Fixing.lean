/-
The equation which fixes the gauge, for another Riemannian metric on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyDeformation

/-!
# Gauge fixing for another metric

Let a Riemannian metric on an orbifold be changed on a compact set.  The terms which fix the gauge
near a connection for the two metrics differ by a bounded operator from the one-forms of class
`L²_1` to `L²`.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.Stretch.exists_fixingPart`: the operator.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginaryPart scalarPart scalarPart_apply toForm
  toForm_imaginaryPart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The terms which fix the gauge** for two metrics which are equal off a compact set. -/
theorem MetricFrame.Stretch.exists_fixingPart (G : T.Stretch) {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (hA : F.IsConnection A) :
    ∃ B : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
        ∀ᵐ x ∂T.volume, toForm (B J x) = F.theory.fixing G A (fun y => toForm (w y)) x -
          WithLp.toLp 2 (Fin.cons (F.divergence (fun y => toForm (w y)) x +
            ∑ k, ⁅A x k, toForm (w x) k⁆) 0) := by
  obtain ⟨B, -, hB⟩ := (MetricFrame.isSmoothFamily_const (P := ℝ) G).exists_contDiff_deformation hK
    (fun _ => h) hA.1
  refine ⟨(imaginaryPart ∘L scalarPart).compLpL 2 T.volume ∘L B 0, fun J w hJ => ?_⟩
  filter_upwards [hB 0 J w hJ, (imaginaryPart ∘L scalarPart).coeFn_compLpL (p := 2) (B 0 J)]
    with x h1 h2
  have hw := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have h3 {T : MetricFrame I X 4} {F : QuaternionBundle T} {A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
      (ha : F.IsConnection a) : (F.deformation A a x 0).re = 0 := by
    rw [← F.deformation_lift]
    exact InstantonKnot.QuaternionBundle.re_deformation_zero
      (QuaternionBundle.isConnection_comp_proj_iff.2 ha) _
  have h4 (i : Fin 4) : (scalarPart (B 0 J x) i).re = 0 := by
    rw [scalarPart_apply]
    refine Fin.cases ?_ (fun i => rfl) i
    show (B 0 J x 0).re = 0
    rw [h1, PiLp.sub_apply, Quaternion.re_sub, h3 hw, h3 ((F.isConnection_components G).2 hw),
      sub_zero]
  refine (congrArg toForm h2).trans ((toForm_imaginaryPart h4).trans ?_)
  rw [h1, map_sub, ← QuaternionBundle.fixing_eq, scalarPart_apply]
  rfl

end FurtherProofs.Orbifold
