import Canon.Lemmas.FurtherNotions.FilledBordism.Faces

/-!
# Faces in more free coordinates

## Main results

* `FurtherNotions.IsFace.pad`: more free coordinates do not change a face.
-/

open Set HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {F : Set (Ambient × (Fin 4 → Ambient))} {A : Set Ambient} {f : Ambient → ℝ} {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) N} {r r' : ℕ} {j : N → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- The space `ℝ^r × ℝ⁴` in `ℝ^r' × ℝ⁴`, filled up with zeros. -/
def pad (r r' : ℕ) : ((Fin r → ℝ) × (Fin 4 → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin 4 → ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin r' => if h : (i : ℕ) < r then
    ContinuousLinearMap.proj (⟨i, h⟩ : Fin r) else 0).prodMap (ContinuousLinearMap.id ℝ _)

/-- It does not change the points of `ℝ^∞ × ℝ⁴`. -/
theorem extend_pad (h : r ≤ r') (v : (Fin r → ℝ) × (Fin 4 → ℝ)) :
    extend (pad r r' v) = extend v := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < r
  · simp [extend, extendZero, pad, hi, hi.trans_le h]
  · by_cases hi' : i < r' <;> simp [extend, extendZero, pad, hi, hi']

/-- More free coordinates do not change a face. -/
theorem IsFace.pad (h : IsFace F A f o j) (hr : r ≤ r') :
    IsFace F A f o (FurtherNotions.pad r r' ∘ j) := by
  obtain ⟨hj, hinj, hrange, hf⟩ := h
  refine ⟨(FurtherNotions.pad r r').contMDiff.comp hj, fun x y hxy => hinj ?_, ?_, fun x => ?_⟩
  · have h1 := congrArg extend hxy
    dsimp only [Function.comp_apply] at h1
    rw [extend_pad hr, extend_pad hr] at h1
    exact Prod.ext (extendZero_injective r (congrArg Prod.fst h1))
      (congrArg (fun v : Ambient => v.2) h1)
  · simpa only [Function.comp_apply, extend_pad hr] using hrange
  · obtain ⟨b, ν, hb, hν, hF⟩ := hf x
    refine ⟨b, ν, hb, hν, ?_⟩
    have hd : ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) (FurtherNotions.pad r r' ∘ j) x v =
        FurtherNotions.pad r r' (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v) := fun v => by
      rw [mfderiv_comp x (FurtherNotions.pad r r').differentiableAt.mdifferentiableAt
        (hj.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    exact (congrArg₂ (fun (y : Ambient) (w : Fin 3 → Ambient) =>
      (y, Fin.cons (α := fun _ => Ambient) ν w) ∈ F) (extend_pad hr (j x))
        (funext fun i => (congrArg extend (hd _)).trans (extend_pad hr _))).mpr hF

end FurtherNotions
