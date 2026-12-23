/-
The derivatives of weighted terms of the slices on an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Mean
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation

/-!
# Derivatives of weighted terms of the slices

On an end let a perturbation be a sum of two terms of the slices, whose weights are smooth functions
of the time.  Then its derivative is the sum of their derivatives with the same weights.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.End.deriv_eq_add`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {e : F.End J} {P : Perturbation F}
  {S S' : SliceTerm e.bundle} {φ ψ : ℝ → ℝ}

/-- **The derivative of a perturbation on an end** where it is a sum of weighted terms of the
slices. -/
theorem deriv_eq_add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ B, F.IsConnection B → ∀ t y, 0 < e.toEnd.sign * t → P.toFun B (e.toEnd.map (t, y)) =
      liftForm (φ t • S.toFun (e.slice B t) y + ψ t • S'.toFun (e.slice B t) y))
    (hA : F.IsConnection A) (ha : F.IsConnection a) {t : ℝ} (ht : 0 < e.toEnd.sign * t)
    (y : e.toEnd.Slice) : P.deriv A a (e.toEnd.map (t, y)) = liftForm
      (φ t • S.deriv (e.slice A t) (e.slice a t) y +
        ψ t • S'.deriv (e.slice A t) (e.slice a t) y) := by
  obtain ⟨K, hK, htK, hK0⟩ := exists_compact_subset
    (isOpen_lt continuous_const (continuous_const_mul e.toEnd.sign)) ht
  obtain ⟨χ, δ, χ', h1, hχ⟩ := e.toEnd.exists_isSharedCutoff hK hK0
  have hp {a : M → FormSpace} (ha : F.IsConnection a) :
      e.bundle.IsConnectionPath fun t => χ t • e.slice a t :=
    ⟨(MetricBundle.isSmooth_forms_cylinder_iff.1
      (hχ.isSmooth_smul_comp e.isIdentification.forms ha.1)).2, fun t y i => by
        simp [slice, ha.2]⟩
  let b (t : ℝ) : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    φ t • S.deriv (χ t • e.slice A t) (χ t • e.slice a t) +
      ψ t • S'.deriv (χ t • e.slice A t) (χ t • e.slice a t)
  have hs {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {w : ℝ → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hw : e.bundle.IsConnectionPath w) :
      e.bundle.forms.cylinder.IsSmooth fun p : ℝ × e.toEnd.Slice => g p.1 • w p.1 p.2 :=
    hw.isSmooth.smul (hg.contMDiff.comp contMDiff_fst)
  have hb : e.bundle.cylinder.values.IsSmooth fun p : ℝ × e.toEnd.Slice =>
      liftForm (b p.1 p.2) := by
    have h2 := e.bundle.toMetricBundle.isParallel_headForm.isSmooth
      ((hs hφ (S.isConnectionPath_deriv (hp hA) (hp ha))).add
        (hs hψ (S'.isConnectionPath_deriv (hp hA) (hp ha))))
    exact e.bundle.toMetricBundle.cylinder_values ▸ h2
  have hK' : interior K ×ˢ (univ : Set e.toEnd.Slice) ⊆ e.toEnd.map.source := fun p hp =>
    (e.toEnd.mem_source_map p).2 (hK0 (interior_subset hp.1))
  refine (MetricBundle.eqOn_of_ae_eq (F := F.values)
    (e.toEnd.map.isOpen_image_of_subset_source (isOpen_interior.prod isOpen_univ) hK')
    (g := fun x => liftForm (b (e.toEnd.map.symm x).1 (e.toEnd.map.symm x).2))
    (fun x _ => (P.isSmooth_deriv hA ha).isSmoothAt x) ?_ ?_
    ⟨(t, y), ⟨htK, mem_univ _⟩, rfl⟩).trans ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [← e.isIdentification.values.isSmoothAt_comp_iff (hK' hp)]
    refine (hb.isSmoothAt p).congr_of_eventuallyEq ?_
    filter_upwards [e.toEnd.map.open_source.mem_nhds (hK' hp)] with q hq
    simp [e.toEnd.map.left_inv hq]
  · filter_upwards [P.ae_majorant_ne_top_of_isConnection ha] with x hx
    rintro ⟨p, hp, rfl⟩
    rw [e.toEnd.map.left_inv (hK' hp)]
    have h3 : χ p.1 = 1 := h1 _ (interior_subset hp.1)
    have h4 := deriv_eq_smul (S := φ p.1 • S + ψ p.1 • S') (c := 1) (t := p.1) (y := p.2)
      (fun B hB => ?_) hA ha (hK0 (interior_subset hp.1)) hx
    · rw [one_smul] at h4
      simp only [b, h3, one_smul]
      exact h4
    · rw [one_smul]
      exact h B hB p.1 p.2 (hK0 (interior_subset hp.1))
  · have h3 : χ t = 1 := h1 _ (interior_subset htK)
    simp [b, h3, e.toEnd.map.left_inv (hK' (show (t, y) ∈ _ from ⟨htK, mem_univ _⟩))]

end FurtherProofs.Orbifold.QuaternionBundle.End
