/-
Combinations of the positive frames of a surface.
-/
import Canon.Lasagna.Filling

/-!
# Combinations of positive frames

Two combinations of a positive frame of a surface with positive determinant are a positive frame.

## Main results

* `Lasagna.Surface.mem_frames_of_combination`: positive combinations of a frame are frames.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

/-- Two combinations of a positive frame of a surface with positive determinant are a positive
frame. -/
theorem Surface.mem_frames_of_combination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] (S : Surface I W) {x : W}
    {p q : TangentSpace I x}
    (h : ((⟨x, p⟩ : TangentBundle I W), (⟨x, q⟩ : TangentBundle I W)) ∈ S.frames) {a b c d : ℝ}
    (hdet : 0 < a * d - b * c) :
    ((⟨x, a • p + b • q⟩ : TangentBundle I W), (⟨x, c • p + d • q⟩ : TangentBundle I W)) ∈
      S.frames := by
  obtain ⟨T, _, _, _, _, _, oT, ι, ν, -, -, -, -, -, -, -, -, hfr, -⟩ := S.exists_parametrization'
  rw [hfr] at h ⊢
  obtain ⟨s, e, he, hpq⟩ := h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
  obtain rfl : x = ι s := congrArg Bundle.TotalSpace.proj h1
  have hp : p = mfderiv (𝓡∂ 2) I ι s (e 0) :=
    eq_of_heq (Bundle.TotalSpace.mk.injEq .. ▸ h1).2
  have hq : q = mfderiv (𝓡∂ 2) I ι s (e 1) :=
    eq_of_heq (Bundle.TotalSpace.mk.injEq .. ▸ h2).2
  set v : Fin 2 → TangentSpace (𝓡∂ 2) s := ![a • e 0 + b • e 1, c • e 0 + d • e 1]
  have hd : e.det v = a * d - b * c := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, v]
    ring
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 (hd ▸ hdet.ne'))
  refine ⟨s, Module.Basis.mk hli hsp.ge, Eq.trans ?_ he, ?_⟩
  · refine ((Module.Basis.orientation_eq_iff_det_pos e _).2 ?_).symm
    rw [Module.Basis.coe_mk, hd]
    exact hdet
  · simp only [Module.Basis.mk_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      map_smul, hp, hq]

end Lasagna

end
