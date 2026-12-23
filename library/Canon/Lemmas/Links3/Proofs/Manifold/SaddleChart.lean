/-
Saddle charts of vector fields on three-manifolds.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Sutured.DiagramOfField.Saddle
import Canon.Published2.Morse.GradientLike

/-!
# Saddle charts of vector fields on three-manifolds

The proof that a sutured manifold has a diagram uses charts in which a vector field is a linear
saddle with one contracting coordinate, which may be any of the three. After an exchange of two
coordinates they are the linear charts of index one.

## Main result

* `Published3.Links.SaddleChart.isSaddleChart_iff`
-/

open Published2.Morse
open scoped Manifold ContDiff

namespace Published3.Links.SaddleChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Saddle charts.** The field `v` is a linear saddle that contracts the coordinate `k` of the
chart `Φ` exactly when the chart is linear of index one for the field after the exchange of the
first coordinate and the coordinate `k`. -/
theorem isSaddleChart_iff (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (p : M) (k : Fin 3)
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    Sutured.IsSaddleChart v p k Φ ↔ IsLinearChart (𝓡∂ 3) v p 1 (Φ.transHomeomorph
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 k)).toHomeomorph) := by
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 k)
  have hL : ContMDiff (𝓡 3) (𝓡 3) ∞ L := L.toContinuousLinearEquiv.contDiff.contMDiff
  have hL' : ContMDiff (𝓡 3) (𝓡 3) ∞ L.symm := L.symm.toContinuousLinearEquiv.contDiff.contMDiff
  -- the linear saddle in the two orders of the coordinates
  have hsaddle : ∀ x : EuclideanSpace ℝ (Fin 3),
      L (WithLp.toLp 2 fun i => Sutured.saddleSign k i * x i) = standardField 1 (L x) := fun x => by
    refine PiLp.ext fun i => ?_
    change Sutured.saddleSign k (Equiv.swap 0 k i) * x (Equiv.swap 0 k i) =
      if (i : ℕ) < 1 then -x (Equiv.swap 0 k i) else x (Equiv.swap 0 k i)
    have h : Equiv.swap 0 k i = k ↔ (i : ℕ) < 1 := by
      rw [Nat.lt_one_iff, Fin.val_eq_zero_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [Sutured.saddleSign, h]
    split_ifs <;> simp
  -- the field in the two charts
  have hread : ∀ q, MDifferentiableAt (𝓡∂ 3) (𝓡 3) Φ q →
      mfderiv (𝓡∂ 3) (𝓡 3) (L ∘ Φ) q (v q) = L (mfderiv (𝓡∂ 3) (𝓡 3) Φ q (v q)) := fun q hq => by
    rw [mfderiv_comp_apply q (hL.mdifferentiable (by simp) _) hq, mfderiv_eq_fderiv]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      f (mfderiv (𝓡∂ 3) (𝓡 3) Φ q (v q))) L.toContinuousLinearEquiv.fderiv
  have hdiff : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ Φ Φ.source → ∀ q ∈ Φ.source,
      MDifferentiableAt (𝓡∂ 3) (𝓡 3) Φ q := fun h q hq =>
    (h.contMDiffAt (Φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  constructor
  · intro h
    refine ⟨⟨hL.comp_contMDiffOn h.smooth, h.smooth_symm.comp hL'.contMDiffOn subset_rfl, h.mem,
      ?_⟩, by norm_num, fun q hq => ?_⟩
    · change L (Φ p) = 0
      rw [h.apply_eq_zero, map_zero]
    · exact (hread q (hdiff h.smooth q hq)).trans
        ((congrArg L (h.reading q hq)).trans (hsaddle (Φ q)))
  · intro h
    have hs : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ Φ Φ.source :=
      (hL'.comp_contMDiffOn h.contMDiffOn).congr fun q _ => (L.symm_apply_apply (Φ q)).symm
    refine ⟨h.mem_source, ?_, fun q hq => ?_, hs, ?_, fun q hq => ?_⟩
    · exact L.injective (h.apply_eq_zero.trans (map_zero L).symm)
    · exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ q).2 ⟨Φ, hq⟩
    · refine (h.contMDiffOn_symm.comp hL.contMDiffOn fun x hx => ?_).congr fun x _ => ?_
      · change L.symm (L x) ∈ Φ.target
        rwa [L.symm_apply_apply]
      · exact congrArg Φ.symm (L.symm_apply_apply x).symm
    · exact L.injective ((hread q (hdiff hs q hq)).symm.trans
        ((h.mfderiv_apply q hq).trans (hsaddle (Φ q)).symm))

end Published3.Links.SaddleChart
