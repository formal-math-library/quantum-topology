/-
Lifted vector fields in the coordinates of a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Lifted fields on a sheet

## Main results

* `FurtherProofs.PropertyP.RootData.liftFrame_eq_mfderiv`: the lift of a vector field to a
  covering by square roots is the velocity of the coordinates of a sheet, if this is so below.
-/

open scoped ContDiff Manifold Topology
open Set

namespace FurtherProofs.PropertyP.RootData

/-- A lifted field in the coordinates of a sheet. -/
theorem liftFrame_eq_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {ι κ : Type*} [Finite ι] {a : RootData ι W}
    {e : κ → (w : W) → TangentSpace I w} {d : Fin 3 → ι → ℤˣ} {p : ℝ × ℂ → a.Cover}
    (hp : IsSheet I d p) {B : ℝ × ℂ → W} (hB : ∀ x ∈ sheet, a.proj (p x) = B x) {x : ℝ × ℂ}
    (hx : x ∈ sheet) {k : κ} {v : ℝ × ℂ} (h : e k (B x) = mfderiv 𝓘(ℝ, ℝ × ℂ) I B x v) :
    a.liftFrame e k (p x) = mfderiv 𝓘(ℝ, ℝ × ℂ) I p x v := by
  have h1 : B =ᶠ[𝓝 x] a.proj ∘ p := by
    filter_upwards [isOpen_sheet.mem_nhds hx] with y hy
    exact (hB y hy).symm
  have h2 : ∀ w, w = B x → (e k w : E) = mfderiv 𝓘(ℝ, ℝ × ℂ) I B x v := by
    rintro _ rfl
    exact h
  refine (isInvertible_mfderiv_proj (I := I) (p x)).injective ?_
  refine (mfderiv_proj_liftFrame k (p x)).trans ((h2 _ (hB x hx)).trans ?_)
  rw [h1.mfderiv_eq]
  exact mfderiv_comp_apply x ((contMDiff_proj (I := I) (n := ∞) _).mdifferentiableAt (by simp))
    ((hp.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp)) v

end FurtherProofs.PropertyP.RootData
