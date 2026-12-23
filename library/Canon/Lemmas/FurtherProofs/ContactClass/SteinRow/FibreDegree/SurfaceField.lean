/-
The indices of a field on a closed surface add to the Euler characteristic.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField

/-!
# Fields on a closed surface

The zeros of a field on a closed connected Riemann surface, counted with their indices, are as many
as its Euler characteristic: this is the Euler measure of the constant `1` for no circles.

## Main results

* `FurtherProofs.ContactClass.sum_index_eq_eulerCharacteristic`: the sum of the indices.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily PoleDegree

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S]

/-- **The indices of a field** without zeros off finitely many points of a closed connected surface
add to the Euler characteristic. -/
theorem sum_index_eq_eulerCharacteristic {Z : Finset S} {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source \ ↑Z))
    (hY0 : ∀ p ∉ Z, Y p ≠ 0) {j : S → ℤ}
    (hj : ∀ q ∈ Z, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (j q)) :
    ∑ q ∈ Z, j q = AlgebraicTopology.eulerCharacteristic S := by
  classical
  set e : Fin 0 → Circle → S := fun k => k.elim0
  have he : IsCurveFamily e :=
    ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  have hee : Crosses e e := fun i => i.elim0
  have hoff : offCurves (range ∘ e) (range ∘ e) = univ := by simp [offCurves, curveUnion]
  have h1 := eulerMeasure_eq_sum_of_field he he hee (fun i => i.elim0) (fun i => i.elim0)
    (g := fun _ => 1) (fun R hR s hs => by simp [regionValue, show R.Nonempty from ⟨s, hs⟩])
    (by rw [hoff]; exact subset_univ _) hY hY0 hj (Ta := fun i => i.elim0) (Tb := fun i => i.elim0)
    (A := fun i => i.elim0) (B := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0
  have h2 := eulerMeasure_add_const he he hee (fun i => i.elim0) (fun i => i.elim0)
    (f := fun _ => 0) (fun R hR s hs => by simp [regionValue]) 1
  have h3 : eulerMeasure (range ∘ e) (range ∘ e) (fun _ : S => 0) = 0 := by
    simp [eulerMeasure, regionValue]
  simp only [zero_add, h3, h1] at h2
  have h4 : ((∑ q ∈ Z, j q : ℤ) : ℚ) = AlgebraicTopology.eulerCharacteristic S := by simpa using h2
  exact_mod_cast h4

end FurtherProofs.ContactClass
