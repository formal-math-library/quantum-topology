/-
The derivatives of perturbations on the slices of an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge

/-!
# Perturbations on the slices of an end

The restrictions of a connection to the slices of an end are connections.  Where a perturbation is
the term of the slices, its derivative is that of this term, so it commutes with the functions of
the time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.End.isConnection_slice`: the restriction of a
  connection to a slice.
* `FurtherProofs.Orbifold.QuaternionBundle.End.slice_gaugeTransform`: the slices of the
  transform of a connection.
* `FurtherProofs.Orbifold.QuaternionBundle.End.IsSliceTermAfter.deriv_eq`: the derivative of
  a perturbation on an end.
* `FurtherProofs.Orbifold.IsEndSystem.exists_deriv_smul`: functions of the time.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace}

/-- One-forms on a slice as one-forms on the cylinder, as a linear map. -/
private def liftFormL : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := liftForm
      map_add' := fun _ _ => PiLp.ext fun i => Fin.cases (add_zero 0).symm (fun _ => rfl) i
      map_smul' := fun r _ => PiLp.ext fun i => Fin.cases (smul_zero r).symm (fun _ => rfl) i }

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.End

variable (e : F.End J)

/-- **The restriction of a connection to a slice of an end** is a connection. -/
theorem isConnection_slice (hA : F.IsConnection A) {t : ℝ} (ht : 0 < e.toEnd.sign * t) :
    e.bundle.IsConnection (e.slice A t) :=
  QuaternionBundle.isConnection_slice e.isIdentification
    (fun y => (e.toEnd.mem_source_map (t, y)).2 ht) hA

/-- The slices of a gauge transformation. -/
theorem slice_mem_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) {t : ℝ}
    (ht : 0 < e.toEnd.sign * t) : (fun y => u (e.toEnd.map (t, y))) ∈ e.bundle.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun y => ((e.isIdentification.isSmoothAt_comp_iff
    ((e.toEnd.mem_source_map (t, y)).2 ht)).2 (hu.1.isSmoothAt _)).slice, fun _ => hu.2 _⟩

/-- **The slices of the transform of a connection.** -/
theorem slice_gaugeTransform {u : M → ℍ[ℝ]} (hu : F.IsSmooth u) (A : M → FormSpace) {t : ℝ}
    (ht : 0 < e.toEnd.sign * t) : e.slice (F.gaugeTransform u A) t =
      e.bundle.gaugeTransform (fun y => u (e.toEnd.map (t, y))) (e.slice A t) :=
  funext fun y => PiLp.ext fun i => by
    have hp := (e.toEnd.mem_source_map (t, y)).2 ht
    have h1 := hu.isDiffAt (e.toEnd.map (t, y))
    refine congrArg (fun v => (u (e.toEnd.map (t, y)))⁻¹ * A (e.toEnd.map (t, y)) i.succ *
      u (e.toEnd.map (t, y)) + (u (e.toEnd.map (t, y)))⁻¹ * v) ?_
    rw [← e.isIdentification.deriv_comp hp h1]
    exact MetricBundle.cylinder_deriv_succ ((e.isIdentification.isDiffAt_comp_iff hp).2 h1) i

variable {e} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {P : Perturbation F} {R : ℝ}

/-- The derivative of a perturbation at a point of an end where it is a multiple of a term of the
slices. -/
theorem deriv_eq_smul {S : SliceTerm e.bundle} {c t : ℝ} {y : e.toEnd.Slice}
    (h : ∀ B, F.IsConnection B →
      P.toFun B (e.toEnd.map (t, y)) = c • liftForm (S.toFun (e.slice B t) y))
    (hA : F.IsConnection A) (ha : F.IsConnection a) (ht : 0 < e.toEnd.sign * t)
    (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) (e.toEnd.map (t, y)) ≠ ⊤) :
    P.deriv A a (e.toEnd.map (t, y)) = c • liftForm (S.deriv (e.slice A t) (e.slice a t) y) := by
  have h1 := Perturbation.hasDerivAt_toFun hA ha _ hx
  have h2 := S.hasDerivAt 0 y ((e.isConnection_slice hA ht).line (e.isConnection_slice ha ht))
  have h3 (z : e.toEnd.Slice) :
      deriv (fun s : ℝ => (e.slice A t + s • e.slice a t) z) 0 = e.slice a t z := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).smul_const (e.slice a t z)).const_add (e.slice A t z)).deriv
  simp only [h3, zero_smul, add_zero] at h2
  exact h1.unique (((liftFormL.hasFDerivAt.comp_hasDerivAt 0 h2).const_smul c).congr_of_eventuallyEq
    (.of_forall fun s => h _ (hA.add (ha.const_smul s))))

/-- **The derivative of a perturbation on an end** is that of the term of the slices. -/
theorem IsSliceTermAfter.deriv_eq (h : e.IsSliceTermAfter P.toFun R) (hR : 0 ≤ R)
    (hA : F.IsConnection A) (ha : F.IsConnection a) {t : ℝ} {y : e.toEnd.Slice}
    (ht : R < e.toEnd.sign * t)
    (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) (e.toEnd.map (t, y)) ≠ ⊤) :
    P.deriv A a (e.toEnd.map (t, y)) = liftForm (e.term.deriv (e.slice A t) (e.slice a t) y) :=
  (deriv_eq_smul (fun B hB => (h B hB t y ht).trans (one_smul ℝ _).symm) hA ha (hR.trans_lt ht)
    hx).trans (one_smul ℝ _)

end QuaternionBundle.End

namespace IsEndSystem

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  {τ : M → ℝ} {Φ : κ → F.End J} {P : Perturbation F} {R : ℝ}

/-- **Far out the derivative of a perturbation commutes with the functions of the time.** -/
theorem exists_deriv_smul (h : IsEndSystem τ fun k => (Φ k).toEnd) (hR : 0 ≤ R)
    (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) :
    ∃ R', ∀ ψ : ℝ → ℝ, IsSmoothFunction I (fun x => ψ (τ x)) → (∀ t ≤ R', ψ t = 0) →
      ∀ {A a : M → FormSpace}, F.IsConnection A → F.IsConnection a → ∀ {x : M},
        P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤ →
        P.majorant.toFun (fun y => ‖ψ (τ y) • a y‖ₑ) x ≠ ⊤ →
          P.deriv A (fun y => ψ (τ y) • a y) x = ψ (τ x) • P.deriv A a x := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact (h.isCompact_le R)
  obtain ⟨R', hR'⟩ := (hL.image h.contMDiff.continuous).bddAbove
  refine ⟨max R R', fun ψ hψ h0 A a hA ha x hx hx' => ?_⟩
  have ha' : F.IsConnection fun y => ψ (τ y) • a y := ha.smul hψ
  rcases le_or_gt (τ x) R with hτ | hτ
  · have h1 := P.enorm_deriv_le x hA ha'
    rw [hPL _ (fun _ => 0) (fun y hy => ?_) hτ] at h1
    · have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
        simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
      rw [h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
      rw [h1, h0 _ (hτ.trans (le_max_left _ _)), zero_smul]
    · show ‖ψ (τ y) • a y‖ₑ = 0
      rw [h0 _ ((hR' (mem_image_of_mem τ hy)).trans (le_max_right _ _)), zero_smul, enorm_zero]
  · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := h.exists_map_eq (hR.trans_lt hτ)
    have ht := h.apply_map k (t, y) hp
    have ht' : R < (Φ k).toEnd.sign * t := hτ.trans_eq ht
    rw [(hP k).deriv_eq hR hA ha' ht' hx', (hP k).deriv_eq hR hA ha ht' hx, ht]
    have h1 : (Φ k).slice (fun y => ψ (τ y) • a y) t =
        ψ ((Φ k).toEnd.sign * t) • (Φ k).slice a t := funext fun z => by
      have h2 := h.apply_map k (t, z) (((Φ k).toEnd.mem_source_map _).2 (hR.trans_lt ht'))
      ext i : 1
      exact congrArg (fun r => ψ r • a ((Φ k).toEnd.map (t, z)) i.succ) h2
    rw [h1, (Φ k).term.deriv_smul _ ((Φ k).isConnection_slice hA (hR.trans_lt ht'))
      ((Φ k).isConnection_slice ha (hR.trans_lt ht'))]
    exact map_smul liftFormL _ _

end IsEndSystem

end FurtherProofs.Orbifold
