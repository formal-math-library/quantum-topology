/-
Sheared structures on the product with planes are tamed paths for the lines and the shifted
submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ProductOrientation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.ShiftMotion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedProduct

/-!
# Sheared structures on the product with planes are tamed

The structures are sheared only near the origins of the planes, and the shifted submanifold does not
meet this region.  Where it is absent, the Kähler form of the manifold and a large multiple of the
standard form of the planes tame the structures; elsewhere the Kähler form of the product does.

## Main results

* `SymplecticKhovanov.half_le_norm_of_mem_cross`: shifted crosses do not pass near the origin.
* `SymplecticKhovanov.IsResolved.isTamedPath`: the path is tamed.
-/

open Set HeegaardFloer EmbeddedKahler FloerAnalysis FloerAnalysis.Orientation SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- A shifted cross does not pass near the origin. -/
theorem half_le_norm_of_mem_cross {ζ : ℂ} (h : ζ ∈ diagonalShift 1 '' cross) : 1 / 2 ≤ ‖ζ‖ := by
  obtain ⟨w, hw, rfl⟩ := h
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_diagonalShift, im_diagonalShift]
  have h0 := Real.smoothTransition.nonneg (9 - (w.re - w.im) ^ 2)
  have h1 := Real.smoothTransition.le_one (9 - (w.re - w.im) ^ 2)
  have h2 : (w.re - w.im) ^ 2 ≤ 8 → Real.smoothTransition (9 - (w.re - w.im) ^ 2) = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  rcases mul_eq_zero_or_of_mem_cross hw with h3 | h3
  · rcases le_or_gt ((w.re - w.im) ^ 2) 8 with h4 | h4
    · rw [h2 h4]
      nlinarith [sq_nonneg (w.re + w.im - 2), sq_nonneg (w.re + w.im)]
    · generalize Real.smoothTransition (9 - (w.re - w.im) ^ 2) = g at h0 h1
      nlinarith [sq_nonneg (w.re + w.im - 4 * g)]
  · rw [h2 (by nlinarith [sq_nonneg (w.re + w.im)])]
    nlinarith [sq_nonneg (w.re - 1 / 2), sq_nonneg w.im, sq_nonneg (w.im - 1 / 2)]

variable {d N : ℕ}

/-- The tangent vectors of the lines `x + y = 0` are the real multiples of `1 - i`. -/
theorem exists_eq_of_mem_tangentVectors_antidiagonal {ζ t : Fin N → ℂ} (hζ : ζ ∈ antidiagonal N)
    (ht : t ∈ tangentVectors (d := N) (antidiagonal N) ζ) :
    ∃ x : Fin N → ℝ, (fun k => (x k : ℂ) * (1 - Complex.I)) = t := by
  have h : ∀ z, z ∈ antidiagonal N ↔ ∃ x : Fin N → ℝ, (fun k => (x k : ℂ) * (1 - Complex.I)) = z :=
    fun z => ⟨fun h => ⟨fun k => (z k).re, funext fun k => Complex.ext (by simp)
      (by simpa using (eq_neg_of_add_eq_zero_right (h k)).symm)⟩, by
        rintro ⟨x, rfl⟩ k
        simp⟩
  rwa [tangentVectors_multiples h hζ, h] at ht

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {s R : ℝ} {C L₀ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}

/-- **Sheared structures are a tamed path** for the lines and the shifted submanifold. -/
theorem IsResolved.isTamedPath (hV : IsResolved (d := d) L V) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedStructure ι C J) (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (h₀ : IsExactSubset (d := d) ι L₀) (hs₀ : GLUB.IsFlattened (d := d) L₀) (hs : 0 < s)
    (h : IsExactSubset (d := d + N) (planesEmbedding s N ι) V) :
    IsTamedPath (d := d + N) (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A := by
  refine ⟨hA.isAlmostComplexPath, fun p => ?_⟩
  have hL : ∀ v ∈ tangentVectors (d := d + N) (L₀ ×ˢ antidiagonal N) p, p ∈ L₀ ×ˢ antidiagonal N →
      ∃ u ∈ tangentVectors (d := d) L₀ p.1, ∃ x : Fin N → ℝ,
        joinEquiv d N (u, fun k => (x k : ℂ) * (1 - Complex.I)) = v := fun v hv hp => by
    obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ := (tangentVectors_prod _ _ p).subset hv
    obtain ⟨x, rfl⟩ := exists_eq_of_mem_tangentVectors_antidiagonal hp.2 ht
    exact ⟨u, hu, x, rfl⟩
  by_cases hp : p ∈ shiftPlanes 1 '' V
  · have hO : p ∉ planeShears N ι R := by
      rintro ⟨-, ⟨k, hk⟩, -⟩
      obtain ⟨q, hq, rfl⟩ := hp
      exact hk.not_ge (half_le_norm_of_mem_cross (mem_image_of_mem _ (hV.mem_cross q hq k)))
    have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
    refine ⟨_, isTamingForm_kahlerForm hι' p, fun r hr v hv => ?_, fun hp v hv w hw => ?_,
      fun _ v hv w hw => ?_⟩
    · have h1 : A r p = withPlanes N J r p := (hA.eq_product r hr p hO).trans
        (ContinuousLinearMap.ext fun v => congrArg (joinEquiv d N) (Prod.ext (add_zero _) rfl))
      have h2 := (isTamedStructure_withPlanes hs hι hJ).pos r hr p v hv
      rwa [← h1] at h2
    · obtain ⟨v, hv', x, rfl⟩ := hL v hv hp
      obtain ⟨w, hw', y, rfl⟩ := hL w hw hp
      refine (inducedForm_planesEmbedding hs.ne' hι.1.contMDiff p _ _).trans ?_
      rw [h₀.inducedForm_eq_zero hι hs₀ p.1 hp.1 v hv' w hw', zero_add]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      simp
    · have h3 : shiftPlanes 0 = (id : M × (Fin N → ℂ) → M × (Fin N → ℂ)) := funext fun q =>
        Prod.ext rfl (funext fun k => by simp [shiftPlanes, diagonalShift])
      exact (isExactMotion_shiftPlanes hs hι h).inducedForm_eq_zero hι'.1.contMDiff
        (by rw [h3, image_id]; exact hV.isFlattened) ⟨zero_le_one, le_rfl⟩ hp hv hw
  · obtain ⟨c, hc, h1⟩ := hA.exists_shearForm_pos p (β := kahlerForm (d := d) ι p.1) 0
      fun r hr v hv => hJ.pos r hr p.1 v hv
    refine ⟨_, isTamingForm_shearForm (isTamingForm_kahlerForm hι p.1) 0 hc, h1,
      fun hp v hv w hw => ?_, fun h => absurd h hp⟩
    obtain ⟨v, hv', x, rfl⟩ := hL v hv hp
    obtain ⟨w, hw', y, rfl⟩ := hL w hw hp
    rw [shearForm_apply, standardForm_eq_zero x y fun _ => 1 - Complex.I, mul_zero, add_zero,
      zero_apply, zero_apply, add_zero, add_zero]
    exact h₀.inducedForm_eq_zero hι hs₀ p.1 hp.1 v hv' w hw'

end SymplecticKhovanov
