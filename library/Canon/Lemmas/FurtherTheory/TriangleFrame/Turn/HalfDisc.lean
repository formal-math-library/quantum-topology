/-
A half-disc at a side of a face.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FaceChart
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.Coordinates
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Skein.Stated

/-!
# A half-disc at a side of a face

The half-plane, squeezed into the triangle with its boundary on the side `b`, gives a chart of the
surface at this side that preserves the orientation.

## Main results

* `FurtherTheory.TriangleFrame.IsFaceChart.isOrientedHalfDisc`: the chart.
-/

open scoped Manifold ContDiff
open Set Module Surface SmoothReparam Skein

noncomputable section

namespace FurtherTheory.TriangleFrame

/-- The half-plane is squeezed into the triangle, and only its boundary to the side. -/
theorem squeeze_mem {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    squeeze z 0 ∈ Ico 0 13 ∧ |squeeze z 1| < 13 ∧ (squeeze z 0 = 0 ↔ z 0 = 0) := by
  have h13 : (0 : ℝ) < 13 := by norm_num
  refine ⟨⟨shrink_nonneg h13 hz, shrink_lt h13 _⟩, abs_lt.2 ⟨neg_lt_neg (shrink_lt h13 _), ?_⟩, ?_⟩
  · show -shrink 13 (-shrink 13 (z 1)) < 13
    rcases le_or_gt (-shrink 13 (z 1)) (13 / 4) with h | h
    · rw [shrink_of_le h13 h, neg_neg]
      exact shrink_lt h13 _
    · have := shrink_nonneg h13 (show 0 ≤ -shrink 13 (z 1) by linarith)
      linarith
  · exact ⟨fun h => (strictMono_shrink h13).injective (h.trans (shrink_zero h13).symm),
      fun h => (congrArg (shrink 13) h).trans (shrink_zero h13)⟩

/-- The squeezing map is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have hs := contDiff_shrink 13
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hs.comp (contDiff_piLp_apply 2 (i := (0 : Fin 2)))
  · exact (hs.comp (hs.comp (contDiff_piLp_apply 2 (i := (1 : Fin 2)))).neg).neg

/-- The differential of the squeezing map stretches the axes. -/
theorem exists_fderiv_squeeze (z : EuclideanSpace ℝ (Fin 2)) : ∃ r : Fin 2 → ℝ, (∀ i, 0 < r i) ∧
    ∀ i, fderiv ℝ squeeze z (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1 := by
  have h13 : (0 : ℝ) < 13 := by norm_num
  have hd : ∀ t, HasDerivAt (shrink 13) (deriv (shrink 13) t) t := fun t =>
    ((contDiff_shrink 13).differentiable (by simp) t).hasDerivAt
  have h := (contDiff_squeeze.differentiable (by simp) z).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean] at h
  have c (i : Fin 2) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 z i
  have e0 := (h 0).hasFDerivAt_of_univ.unique ((hd _).comp_hasFDerivAt z (c 0))
  have e1 := (h 1).hasFDerivAt_of_univ.unique
    ((hd _).comp_hasFDerivAt z ((hd _).comp_hasFDerivAt z (c 1)).neg).neg
  refine ⟨![deriv (shrink 13) (z 0),
    deriv (shrink 13) (-shrink 13 (z 1)) * deriv (shrink 13) (z 1)], fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact deriv_shrink_pos h13 _
    · exact mul_pos (deriv_shrink_pos h13 _) (deriv_shrink_pos h13 _)
  · ext j
    fin_cases j
    · refine (DFunLike.congr_fun e0 (EuclideanSpace.single i 1)).trans ?_
      fin_cases i <;> simp
    · refine (DFunLike.congr_fun e1 (EuclideanSpace.single i 1)).trans ?_
      fin_cases i <;> simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] {F E : Type*} {o : Manifold.Orientation I D} {τ : IdealTriangulation D F E}
  {f : F} {g : EuclideanSpace ℝ (Fin 2) → D} {h : D → EuclideanSpace ℝ (Fin 2)}

/-- **The half-disc at the side `b`.** -/
theorem IsFaceChart.isOrientedHalfDisc (hg : IsFaceChart o τ f g h) (b : Fin 3) :
    IsOrientedHalfDisc o fun x : EuclideanHalfSpace 2 => g (spread b (squeeze x.1)) := by
  have hm (x : EuclideanHalfSpace 2) :
      spread b (squeeze x.1) ∈ planeToTriangle ⁻¹' idealTriangle := by
    obtain ⟨⟨h0, h0'⟩, h1, -⟩ := squeeze_mem x.2
    exact spread_mem h0 (by linarith) (by linarith) (by linarith)
  refine ⟨hg.contMDiffOn.comp_contMDiff (((contDiff_spread b).comp contDiff_squeeze).contMDiff.comp
    (𝓡∂ 2).contMDiff) hm, fun x => ?_, fun x hx y hy e => ?_, fun x => ?_⟩
  · obtain ⟨r, hr, hA⟩ := exists_fderiv_squeeze x.1
    obtain ⟨c, hc, hco⟩ := hg.exists_basis _ (hm x)
    have hgd := ((hg.contMDiffOn _ (hm x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hq : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : EuclideanHalfSpace 2 => spread b (squeeze y.1)) x
        (((spreadLinear b).comp (fderiv ℝ squeeze x.1)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      ((hasFDerivAt_spread b _).comp x.1
        (contDiff_squeeze.differentiable (by simp) x.1).hasFDerivAt).hasMFDerivAt.comp x
        (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2))
    have hd : HasMFDerivAt (𝓡∂ 2) I (fun y : EuclideanHalfSpace 2 => g (spread b (squeeze y.1))) x
        ((mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (spread b (squeeze x.1))).comp (((spreadLinear b).comp (fderiv ℝ squeeze x.1)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) := by
      rw [← hasMFDerivWithinAt_univ]
      exact HasMFDerivWithinAt.comp x hgd hq.hasMFDerivWithinAt fun y _ => hm y
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      hg.finrank_eq (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c
      (Basis.orientation_reindex _ _).symm hco.symm ?_
    have hbas : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
        EuclideanSpace.single i (1 : ℝ) := fun i => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have hG : ∀ v : EuclideanSpace ℝ (Fin 2),
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (spread b (squeeze x.1)) v = v 0 • c 0 + v 1 • c 1 := fun v => by
      have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp
      rw [hc 0, hc 1]
      conv_lhs => rw [e]
      exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
    rw [hd.mfderiv]
    have hS : ∀ i, spreadLinear b (fderiv ℝ squeeze x.1 (EuclideanSpace.single i 1)) =
        r i • spreadLinear b (EuclideanSpace.single i 1) := fun i => by rw [hA, map_smul]
    have hr' : 0 < r 0 * r 1 * (1 / 1352) := mul_pos (mul_pos (hr 0) (hr 1)) (by norm_num)
    refine lt_of_lt_of_eq hr' (Eq.trans ?_ (congrArg c.det (funext fun i =>
      (hG (r i • spreadLinear b (EuclideanSpace.single i 1))).symm.trans (congrArg _
        ((hS i).symm.trans
          (congrArg (fun v => spreadLinear b (fderiv ℝ squeeze x.1 v)) (hbas i).symm))))))
    rw [Basis.det_apply, Matrix.det_fin_two]
    fin_cases b <;> simp [Basis.toMatrix_apply, spreadLinear] <;> ring
  · have hle : ∀ x ∈ standardHalfDisc, x.1 0 ≤ 13 / 4 ∧ |x.1 1| ≤ 13 / 4 := fun x hx =>
      ⟨(le_abs_self _).trans ((hx 0).trans (by norm_num)), (hx 1).trans (by norm_num)⟩
    have e' := spread_injective b (hg.injOn (hm x) (hm y) e)
    rw [squeeze_eq (hle x hx).1 (hle x hx).2, squeeze_eq (hle y hy).1 (hle y hy).2] at e'
    exact Subtype.ext e'
  · obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := squeeze_mem x.2
    obtain ⟨e0, e1, e2⟩ := planeToTriangle_spread b (squeeze x.1)
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    refine (hg.mem_boundary_iff (hm x)).trans (Iff.trans ⟨?_, fun e => ⟨b, ?_⟩⟩ h2)
    · rintro ⟨k, hk⟩
      rcases (by decide : ∀ b i : Fin 3, i = b ∨ i = b + 1 ∨ i = b + 2) b (k + 2) with e | e | e <;>
        rw [e] at hk <;> linarith
    · rw [e2, e, zero_div]

end FurtherTheory.TriangleFrame
