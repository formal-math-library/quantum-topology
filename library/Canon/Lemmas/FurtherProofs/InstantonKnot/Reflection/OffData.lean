/-
Metrics and terms of equations on a four-manifold with ends, for terms off a given set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages

/-!
# Data off a set

A symmetry of a four-manifold with ends moves points before the start of the ends.  Then the images
of cylindrical data are cylindrical.  The terms have images if they vanish on a set around these
points and do not depend on the connection there.  Such data are closed under late terms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.image_mem_cylindricalData`: **images**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isLateClosed_isTermOff`: terms off a set.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ}
  {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}

/-- **The images of cylindrical data** under a symmetry which is the identity on the ends. -/
theorem image_mem_cylindricalData (h : z ∈ W.cylindricalData R) {C : Set M} (hC : IsClosed C)
    (hC0 : ∀ x ∈ C, W.time x ≤ 0) {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) : hi.image z ∈ W.cylindricalData R := by
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨η, Ω, t, N', J', { h1 with toIsProductSystem := ?_, eq_one := fun {x} hx => ?_ }, h2⟩
  · exact (MetricFrame.isProductSystem_stretch _).2
      ((MetricFrame.isProductSystem_stretch _).1 h1.toIsProductSystem)
  · have h3 : z.1.toFun x = 1 := h1.eq_one hx
    exact (MetricFrame.Stretch.comap_eq (hi.eventuallyEq 0 hC fun hxC => (hC0 x hxC).not_gt hx) _
      (hi.contMDiff_apply 0) (hi.det_derivMatrix_pos 0) (h3 ▸ Matrix.PosDef.one)).trans h3

/-- Late terms do not depend on the connection on the parts before them. -/
theorem isTermOff_of_mem_lateData (h : z ∈ W.lateData R) (hR : 0 < R) {S : Set M}
    (hS : ∀ x ∈ S, W.time x < R) : F.IsTermOff S z.2 where
  eq_zero A x hx := h.2.1 A x (hS x hx)
  congr {A B} hA hB hAB := funext fun x => by
    rcases lt_or_ge (W.time x) R with hx | hx
    · rw [h.2.1 A x hx, h.2.1 B x hx]
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset (hR.trans_le hx))
    refine h.2.2.eq_of_slice k hA hB hk fun y hy hyx => hAB y fun hy' => ?_
    refine (hS y hy').not_ge (hx.trans_eq ?_)
    rw [time_eq hy, time_eq hk, hyx]

/-- **The cylindrical data with terms off a set** before the start of the ends are closed. -/
theorem isLateClosed_isTermOff [J.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice] (hR : 0 < R)
    {S : Set M} (hS : ∀ x ∈ S, W.time x ≤ 0) :
    W.IsLateClosed {z ∈ W.cylindricalData R | F.IsTermOff S z.2} R where
  lateData_subset z hz := ⟨(isLateClosed_lateData hR).subset_cylindricalData hz,
    isTermOff_of_mem_lateData hz hR fun x hx => (hS x hx).trans_lt hR⟩
  subset_cylindricalData := sep_subset _ _
  add_mem {G τ τ' q a b} h hq hτ := by
    have h1 := isTermOff_of_mem_lateData hq hR fun x hx => (hS x hx).trans_lt hR
    refine ⟨(isLateClosed_cylindricalData hR).add_mem h.1 hq hτ, fun A x hx => (hτ A x).trans <|
      (congrArg₂ (fun v w => a • v + b • w) (h.2.eq_zero A hx) (h1.eq_zero A hx)).trans (by simp),
        fun hA hB hAB => funext fun x => (hτ _ x).trans (Eq.trans ?_ (hτ _ x).symm)⟩
    exact congrArg₂ (fun v w : M → FormSpace => a • v x + b • w x) (h.2.congr hA hB hAB)
      (h1.congr hA hB hAB)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
