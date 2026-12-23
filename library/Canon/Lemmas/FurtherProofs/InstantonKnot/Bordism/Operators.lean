/-
The operators of surfaces and of a point, and the maps of bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Values
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maps of bordisms and operators

A bordism with one end on each side belongs to a linear map between two instanton homologies.  The
map commutes with the operators of a surface and of a point.

## Main results

* `FurtherProofs.InstantonKnot.Values.map_mu`: surfaces.
* `FurtherProofs.InstantonKnot.Values.map_muPoint`: a point.
-/

open Set Module Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Values

variable (V : Values) {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {F : N.homology →ₗ[ℂ] N'.homology} {c : ℂ} (hc : c ≠ 0)
  (hF : ∀ x ξ, V.value X x ξ = c * ξ () (F (x ())))
include hc hF

/-- **The map of a bordism commutes with the operators of a surface** in the bordism. -/
theorem map_mu {θ : X.Space → ℂ} {g : N.Space → ℂ} {g' : N'.Space → ℂ}
    (h : X.IsCircleFunction θ (fun _ => g) fun _ => g') (x : N.homology) :
    F (N.orientation.muOfMap g x) = N'.orientation.muOfMap g' (F x) := by
  refine eval_apply_injective ℂ (LinearMap.ext fun ξ => mul_left_cancel₀ hc ?_)
  have h1 := V.value_mu h (fun _ => x) fun _ => ξ
  simpa [hF] using h1

/-- **The map of a bordism commutes with the operator of a point** if the bordism is connected. -/
theorem map_muPoint [PreconnectedSpace X.Space] (x : N.homology) :
    F (N.orientation.muPoint x) = N'.orientation.muPoint (F x) := by
  refine eval_apply_injective ℂ (LinearMap.ext fun ξ => mul_left_cancel₀ hc ?_)
  obtain ⟨y⟩ : Nonempty N.Space := inferInstance
  obtain ⟨y'⟩ : Nonempty N'.Space := inferInstance
  have h1 := V.value_muPoint (X := X) (fun _ => x) (fun _ => ξ) (.inl ()) (.inr ())
    (X.incoming () (-1, y)) ((X.incoming ()).map_source (by simp [X.source_incoming]))
    (X.outgoing () (1, y')) ((X.outgoing ()).map_source (by simp [X.source_outgoing]))
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  simpa [hF] using h1

end FurtherProofs.InstantonKnot.Values
