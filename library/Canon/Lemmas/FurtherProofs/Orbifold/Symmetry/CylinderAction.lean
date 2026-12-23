/-
Automorphisms of a slice act on the forms over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap

/-!
# Automorphisms of a slice act on the forms over the cylinder

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction N u a b`: the automorphism `u` acts on the
  forms over the cylinder by `a` and `b`.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isCylinderAction`: **the action.**
* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.coeFn_apply`,
  `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.isJet_apply`: its values.
-/

open scoped Manifold Quaternion
open Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm formMap_one_apply toForm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- The automorphism `u` of the bundle of the slice `N` acts on the forms over the cylinder by `a`
and `b`. -/
structure IsCylinderAction (N : SliceDatum I) (u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets)
    (b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) : Prop where
  toForm_apply (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    ∀ᵐ p ∂N.frame.cylinder.volume, ∀ i, toForm (b f p) i = (u p.2).symm (toForm (f p) i)
  jetValue_apply (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (a K) =
      b (N.bundle.cylinder.imaginaryForms.jetValue K)

variable {N : SliceDatum I} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c)
include h

/-- **An automorphism acts on the forms over the cylinder.** -/
theorem exists_isCylinderAction : ∃ a b, N.IsCylinderAction u a b := by
  obtain ⟨a, -, ha⟩ := h.cylinder.exists_jetEquiv
  obtain ⟨b, hb⟩ := h.cylinder.exists_lpEquiv
  refine ⟨a, b, fun f => ?_, fun K => Lp.ext ((ha K).trans (hb _).symm)⟩
  filter_upwards [hb f] with p hp i
  rw [hp, h.cylinder.toForm_variation, formMap_one_apply]

variable {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a b)
include hab

omit [I.Boundaryless] in
/-- The action on square integrable forms. -/
theorem IsCylinderAction.coeFn_apply (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    b f =ᵐ[N.frame.cylinder.volume] fun p => h.cylinder.variation (0, p.2) (f p) := by
  filter_upwards [hab.toForm_apply f] with p hp
  refine toForm.injective (PiLp.ext fun i => ?_)
  rw [hp, h.cylinder.toForm_variation, formMap_one_apply]

/-- The action on one-forms of class `L²_1`. -/
theorem IsCylinderAction.isJet_apply (K : N.bundle.cylinder.imaginaryForms.jets)
    (w : ℝ × N.Slice → ImaginaryForm 4) (hK : N.bundle.cylinder.imaginaryForms.IsJet K.1 w) :
    N.bundle.cylinder.imaginaryForms.IsJet (a K).1
      fun p => h.cylinder.variation (0, p.2) (w p) := by
  obtain ⟨e, he, he'⟩ := h.cylinder.exists_jetEquiv
  have h1 : a K = e K := N.bundle.cylinder.imaginaryForms.injective_jetValue <|
    (hab.jetValue_apply K).trans (Lp.ext ((hab.coeFn_apply h _).trans (he' K).symm))
  rw [h1]
  exact (he K w).2 hK

end FurtherProofs.Orbifold.SliceDatum
