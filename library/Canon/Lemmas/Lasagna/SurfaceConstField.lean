/-
A surface of a vector space with a constant framing.
-/
import Canon.Lasagna.Filling
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Constant framings

A surface of a vector space may be framed by any vector which is tangent to it nowhere.

## Main results

* `Lasagna.Surface.exists_constFraming`: the surface framed by the vector.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Lasagna

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A constant framing.** -/
theorem Surface.exists_constFraming (S : Surface 𝓘(ℝ, V) V) (v : V)
    (hv : ∀ q ∈ S.frames, v ∉ Submodule.span ℝ ({q.1.2, q.2.2} : Set V)) :
    ∃ S' : Surface 𝓘(ℝ, V) V, S'.carrier = S.carrier ∧ S'.boundary = S.boundary ∧
      S'.frames = S.frames ∧
      S'.normal = (fun x => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V)) '' S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, -, -, -, hc, hb, hfr, -⟩ :=
    S.exists_parametrization'
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := (fun x => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V)) '' S.carrier
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => ⟨i s, v⟩, hi, hii, hid, fun s => ?_, fun _ => rfl,
      fun s w h => ?_, hc, hb, hfr, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hi s, contMDiffAt_const (c := v) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp)⟩
  · have hw : (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s w : V) = v :=
      (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2).symm
    obtain ⟨b, hb'⟩ : ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), b.orientation =
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) :=
      ⟨_, Basis.orientation_adjustToOrientation
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) _⟩
    refine hv _ (hfr.ge ⟨s, b, hb', rfl⟩) ((Submodule.mem_span_pair (R := ℝ) (M := V)).2
      ⟨b.repr w 0, b.repr w 1, ?_⟩)
    show b.repr w 0 • (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 0) : V) +
      b.repr w 1 • (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i s (b 1) : V) = v
    refine Eq.trans ?_ hw
    conv_rhs => rw [← b.sum_repr w, Fin.sum_univ_two, map_add, map_smul, map_smul]
  · rw [hc, ← range_comp]
    rfl

end Lasagna

end
