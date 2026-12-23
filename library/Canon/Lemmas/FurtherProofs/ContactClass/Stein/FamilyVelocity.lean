/-
The velocity field of a smooth family of maps.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The velocity field of a smooth family of maps

The velocities at the time zero of a smooth family of maps of a manifold that starts at the identity
form a smooth vector field.

## Main result

* `FurtherProofs.ContactClass.contMDiffAt_velocity`
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The velocities at the time zero of a family of maps that is smooth near a point and starts at
the identity form a vector field that is smooth at this point. -/
theorem contMDiffAt_velocity {G : ℝ → M → M} {y : M}
    (hG : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => G p.1 p.2) (0, y))
    (h0 : ∀ᶠ z in 𝓝 y, G 0 z = z) :
    ContMDiffAt I I.tangent ∞ (fun z => (⟨z, (show E from
      mfderiv 𝓘(ℝ, ℝ) I (fun t => G t z) 0 (1 : ℝ))⟩ : TangentBundle I M)) y := by
  have : IsManifold I 1 M := .of_le (show (1 : WithTop ℕ∞) ≤ ∞ from ENat.LEInfty.out)
  have hG' : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry fun (z : M) (t : ℝ) => G t z)
      (y, 0) :=
    ContMDiffAt.comp (g := fun p : ℝ × M => G p.1 p.2) (y, (0 : ℝ)) hG
      (contMDiff_snd.prodMk contMDiff_fst).contMDiffAt
  have key := ContMDiffAt.mfderiv_apply (m := ∞) (fun (z : M) (t : ℝ) => G t z)
    (fun _ => (0 : ℝ)) id (fun _ => (1 : ℝ)) hG' contMDiffAt_const contMDiffAt_id
    contMDiffAt_const (by simp)
  refine (contMDiffAt_section y).2 (key.congr_of_eventuallyEq ?_)
  filter_upwards [h0, (trivializationAt E (TangentSpace I) y).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' y)] with z hz hzy
  have key' : ∀ (a b : M) (φ : ℝ →L[ℝ] E), a = y → b = z →
      (trivializationAt E (TangentSpace I) y (⟨z, φ 1⟩ : TangentBundle I M)).2 =
        ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) E
          (TangentSpace I : M → Type _) (0 : ℝ) (0 : ℝ) a b φ (1 : ℝ) := by
    rintro a b φ rfl rfl
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ hzy]
    simp
    rfl
  exact key' _ _ _ h0.self_of_nhds hz

end FurtherProofs.ContactClass
