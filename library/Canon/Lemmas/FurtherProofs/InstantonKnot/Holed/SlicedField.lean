/-
The fields of lines over slices of the product of a surface and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Lines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedLine

/-!
# Lines over slices

## Main result

* `FurtherProofs.InstantonKnot.IsLineField.sliced`: the restriction of a line over the product of
  a surface and a torus to a slice.
-/

open scoped Manifold ContDiff
open Manifold

namespace FurtherProofs.InstantonKnot

theorem contMDiff_torusPoint (t : AddCircle (1 : ℝ)) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ fun q => torusPoint q t := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff FlatTorus.proj_surjective).1 ?_
  rw [show (fun q => torusPoint q (t : AddCircle (1 : ℝ))) ∘ FlatTorus.proj = _ from
    funext fun y => torusPoint_proj y t]
  refine (FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- **The line of a slice** is a smooth field of lines. -/
theorem IsLineField.sliced {E H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
    {m n : ℕ} {Q : B → Matrix (Fin m) (Fin m) ℂ} (hQ : IsLineField I Q)
    {g : FlatTorus 2 → Matrix (Fin n) (Fin n) ℂ} (hg : IsLineField (𝓡 2) g) {f : B → FlatTorus 2}
    (hf : ContMDiff I (𝓡 2) ∞ f) (t : AddCircle (1 : ℝ)) :
    IsLineField (I.prod (𝓡 1)) (slicedLine g Q f t) :=
  (hQ.tensor_translate hg hf).comp
    (contMDiff_fst.prodMk ((contMDiff_torusPoint t).comp contMDiff_snd))

end FurtherProofs.InstantonKnot
