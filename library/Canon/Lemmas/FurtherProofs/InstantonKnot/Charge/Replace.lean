/-
A connection is replaced in an open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Cancel

/-!
# A connection is replaced in an open set

Two connections which are joined by a gauge transformation outside a compact part of a connected
open set can be put together if their charges differ by less than one: there is a connection which
is the one outside the open set and has the energy of the other inside.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isConnection_eq_of_abs_lt`: the connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {w : M → ℍ[ℝ]} {O L : Set M}

/-- **A connection is replaced in an open set** by one which is joined to it by a gauge
transformation near the boundary, if the charges differ by less than one. -/
theorem exists_isConnection_eq_of_abs_lt (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hw : F.IsSmooth w) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hL : IsCompact L) (hLO : L ⊆ O) (hw0 : ∀ x ∈ O, x ∉ L → w x ≠ 0)
    (h : ∀ x ∈ O, x ∉ L → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x)
    (hq : |∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume| < 2 * Real.pi ^ 2) :
    ∃ D, F.IsConnection D ∧ (∀ x ∉ O, D x = A x) ∧
      ∀ x ∈ O, F.energyDensity D x = F.energyDensity B x := by
  classical
  obtain ⟨v, L', hv, hL', hLO', hvw, hv0⟩ :=
    exists_isSmooth_forall_ne_zero_of_abs_lt hE hA hB hw hO hOc hL hLO hw0 h hq
  let u (x : M) : ℍ[ℝ] := ‖v x‖⁻¹ • v x
  have hu {x : M} (hx : x ∈ O) : F.IsSmoothAt u x :=
    isSmoothAt_normalize (hv.isSmoothAt x) (hv0 x hx)
  have hu1 {x : M} (hx : x ∈ O) : ‖u x‖ = 1 := norm_smul_inv_norm (hv0 x hx)
  have hu0 {x : M} (hx : x ∈ O) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 hx])
  let D (x : M) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    if x ∈ O then F.gaugeTransform (fun y => (u y)⁻¹) B x else A x
  have hDO {x : M} (hx : x ∈ O) : D =ᶠ[𝓝 x] F.gaugeTransform (fun y => (u y)⁻¹) B := by
    filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
  have hDA {x : M} (hx : x ∉ L ∪ L') : D x = A x := by
    by_cases hxO : x ∈ O
    · have h1 : B x = F.gaugeTransform u A x := by
        rw [h x hxO fun hxL => hx (.inl hxL)]
        refine gaugeTransform_congr ?_
        filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds fun hxL => hx (.inr hxL)] with z hz
        rw [← hvw z hz]
      have h2 : (u * fun y => (u y)⁻¹) =ᶠ[𝓝 x] 1 := by
        filter_upwards [hO.mem_nhds hxO] with y hy using mul_inv_cancel₀ (hu0 hy)
      have h3 := gaugeTransform_mul_apply (hu hxO).isDiffAt
        (isSmoothAt_inv (hu hxO) (hu0 hxO)).isDiffAt (hu0 hxO) A
      rw [gaugeTransform_congr h2, gaugeTransform_one] at h3
      rw [(hDO hxO).self_of_nhds, h3]
      ext i : 1
      rw [gaugeTransform_apply, gaugeTransform_apply, h1]
    · exact if_neg hxO
  have hD (x : M) : F.forms.IsSmoothAt D x ∧ ∀ i, (D x i).re = 0 := by
    by_cases hxO : x ∈ O
    · have h1 := hB.isSmoothAt_gaugeTransform (x := x) (u := fun y => (u y)⁻¹) (by
        filter_upwards [hO.mem_nhds hxO] with y hy
          using ⟨isSmoothAt_inv (hu hy) (hu0 hy), by simp [hu1 hy]⟩)
      exact ⟨h1.1.congr_of_eventuallyEq (hDO hxO), (hDO hxO).self_of_nhds ▸ h1.2⟩
    · have hx : x ∉ L ∪ L' := fun hx => hxO (union_subset hLO hLO' hx)
      refine ⟨(hA.1.isSmoothAt x).congr_of_eventuallyEq ?_, hDA hx ▸ hA.2 x⟩
      filter_upwards [(hL.union hL').isClosed.isOpen_compl.mem_nhds hx] with y hy using hDA hy
  refine ⟨D, ⟨MetricBundle.isSmooth_iff.2 fun x => (hD x).1, fun x => (hD x).2⟩,
    fun x hx => if_neg hx, fun x hx => ?_⟩
  have h1 : F.energyDensity D x = F.energyDensity (F.gaugeTransform (fun y => (u y)⁻¹) B) x := by
    simp only [energyDensity, curvature_congr (hDO hx)]
  rw [h1, energyDensity_gaugeTransform (hB.1.isDiffAt x) (isSmoothAt_inv (hu hx) (hu0 hx))
    (inv_ne_zero (hu0 hx))]

end FurtherProofs.InstantonKnot.QuaternionBundle
