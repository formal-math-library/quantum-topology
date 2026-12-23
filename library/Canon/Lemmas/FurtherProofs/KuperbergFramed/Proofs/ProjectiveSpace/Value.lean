/-
The trace of the antipode as the scalar of a framed Heegaard diagram.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.NamedValues
import Canon.Lemmas.Kuperberg.ObjectBridge
import Canon.Lemmas.Kuperberg.TiltRotation
import Canon.Lemmas.Manifold.FramingHomotopy

/-!
# The trace of the antipode

A framed Heegaard diagram of genus one whose two circles pass two crossings in the same order, with
equal numbers, has the trace of the antipode as its scalar.

## Main results

* `FurtherProofs.KuperbergFramed.isFramedValue_trace_antipode`.
-/

open Kuperberg HopfAlgebra
open scoped Manifold ContDiff

universe u

namespace FurtherProofs.KuperbergFramed

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- Equal exponents of the tilt at the two crossings do not change the trace of the antipode. -/
theorem framedContraction_pair_eq_trace_antipode {ι : Type*} [Fintype ι] (b : Module.Basis ι k A)
    (P : IntegralPair k A) (t : ℤ) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] (fun _ : Fin 2 => 0) (fun _ => t) =
      LinearMap.trace k A (antipode k) := by
  have h := framedContraction_add_lower b P [(0, [0, 1])] [(0, [0, 1])] (fun _ : Fin 2 => 0)
    (fun _ => 0) (fun x => by fin_cases x <;> rfl) (fun x => by fin_cases x <;> rfl)
    (List.mem_singleton_self _) t
  have h0 : (![0, 0] : Fin 2 → ℤ) = fun _ => 0 := by
    ext x
    fin_cases x <;> rfl
  rw [← Kuperberg.framedContraction_pair_eq_trace_antipode b P, h0, ← h]
  congr 1
  ext x
  fin_cases x <;> simp

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {H₁ H₂ : Set M}
  {α β : Fin 1 → Circle → M} {t : ℤ}

/-- **The trace of the antipode** is the scalar of a framed diagram of genus one with two crossings
which the two circles pass in the same order. -/
theorem isFramedValue_trace_antipode
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun _ => (-(1 / 2), [0, 1]))
      (fun _ => (1 / 2, [0, 1])) (fun _ : Fin 2 => -1) fun _ => t)
    (hpres : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β)
    (Q : Integrals (Hopf.fgObject k A).X) :
    Q.IsFramedValue k o F (LinearMap.trace k A (antipode k)) := by
  obtain ⟨P, hμ, he⟩ := Q.exists_integralPair
  refine Integrals.isFramedValue_iff.2 ⟨F, 1, H₁, H₂, α, β, .refl hcode.1, hpres,
    Integrals.isDiagramValue_iff.2 ⟨inferInstance, inferInstance, 2, _, _, _, _, hcode, ?_⟩⟩
  have hH := isHeegaardCode_of_isFramedHeegaardCode hcode
  rw [Integrals.isCodeValue_fg_iff hμ he (Module.finBasis k A) _ _ _ _ hH.count_lower
    hH.count_upper]
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by norm_num, fun _ => by norm_num, ?_⟩
  rw [← framedContraction_pair_eq_trace_antipode (Module.finBasis k A) P t]
  rfl

end FurtherProofs.KuperbergFramed
