/-
The limits of the first connection on the cylinder over a slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveStart

/-!
# The limits of the first connection

The first connection on the cylinder over a slice is zero on the left, and on the right it is a flat
connection of the slice which does not depend on time.

## Main results

* `FurtherProofs.PropertyP.isConstantAt_curveStart_zero`: the left end.
* `FurtherProofs.PropertyP.exists_isConstantAt_curveStart`: the right end.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {l : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)

/-- The points of the slice at the time `t`, in the coordinates of the covering. -/
theorem exists_cylinderCover_eq_of_slice (y : (circleProductRoots α l).Cover) :
    ∃ (s : ℝ) (p : curveRoots.Cover), |s| < 3 / 4 ∧
      ∀ t : ℝ, cylinderCover h l (⟨t, s⟩, p) = (t, y) := by
  obtain ⟨z, hz, hzy⟩ := exists_cylinderCover_eq h l (0, y)
  have h1 : sliceCover h l (z.1.im, z.2) = y := congrArg Prod.snd hzy
  exact ⟨z.1.im, z.2, abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, fun t => Prod.ext rfl h1⟩

include hr hj in
/-- The covering of the cylinder over a slice. -/
theorem isStripCover_curve : IsStripCover (endSign l) (coverFrame n u) e τ
    fun z => j (cylinderCover h l z) :=
  isStripCover_cylinderCover h l hr hj

/-- **The left end**: the connection is zero. -/
theorem isConstantAt_curveStart_zero {t : ℝ} (ht : t < -3 / 2) : IsConstantAt (fun _ => 1) j
    (curveStart (isStripCover_curve h hr hj)) 0 t := fun y => by
  obtain ⟨s, p, hs, hy⟩ := exists_cylinderCover_eq_of_slice h y
  have h1 : ∀ i, curveStart (isStripCover_curve h hr hj) i (j (t, y)) = 0 := fun i => by
    rw [← hy t]
    refine ((isStripCover_curve h hr hj).descend_apply (isStripFun_stripStart _ i)
      (z := (⟨t, s⟩, p)) hs).trans (stripStart_of_re_lt i _ ht)
  simp [productForm, h1]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **The right end**: the connection is flat and does not depend on time. -/
theorem exists_isConstantAt_curveStart (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ) :
    ∃ x : Fin 3 → (circleProductRoots α l).Cover → ℍ[ℝ], IsConnection (𝓡 3) pairTwist x ∧
      (∀ i k y, curvature hf x i k y = 0) ∧ ∀ t, 3 / 2 < t → IsConstantAt (fun _ => 1) j
        (curveStart (isStripCover_curve h hr hj)) x t := by
  set hP := isStripCover_curve h hr hj
  have h0 := isConnection_curveStart hn hP
  have h1 : ∀ y, ∃ (s : ℝ) (p : curveRoots.Cover), ∀ t i,
      curveStart hP i (j (t, y)) = stripStart n u i (⟨t, s⟩, p) := fun y => by
    obtain ⟨s, p, hs, hy⟩ := exists_cylinderCover_eq_of_slice h y
    refine ⟨s, p, fun t i => ?_⟩
    rw [← hy t]
    exact hP.descend_apply (isStripFun_stripStart _ i) (z := (⟨t, s⟩, p)) hs
  have hj1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ j := hj.isLocalDiffeomorph.contMDiff
  refine ⟨fun i y => curveStart hP i.succ (j (2, y)), fun i => ⟨(h0 i.succ).1.comp
    (hj1.comp (contMDiff_const.prodMk contMDiff_id)), fun y => (h0 i.succ).2.1 _, fun g y => ?_⟩,
      fun i k y => ?_, fun t ht y => ?_⟩
  · beta_reduce
    rw [hj.smul g 2 y (mem_univ _), (h0 i.succ).2.2]
  · have h2 := curvature_cylinderFrame_succ_succ hf (A := fun i p => curveStart hP i (j p))
      (fun i => (h0 i).1.comp hj1) i k 2 y
    rw [← h2, curvature_eq_of_mfderiv he _ hj1 hj.mfderiv_eq_of_one fun i =>
      ((h0 i).1 _).mdifferentiableAt (by simp)]
    refine curvature_curveStart hn hu hP he _ _ ?_
    rw [hj.height _ (mem_univ _)]
    norm_num
  · obtain ⟨s, p, hy⟩ := h1 y
    have h2 : ∀ i, productForm (fun _ => 1) j (curveStart hP) i (t, y) =
        curveStart hP i (j (t, y)) := fun i => by simp [productForm, Matrix.one_apply]
    refine ⟨?_, fun i => ?_⟩
    · rw [h2, hy]
      exact stripStart_zero_of_lt_re _ ht
    · beta_reduce
      rw [h2, hy, hy]
      exact stripStart_congr_of_lt_re (w := ⟨t, s⟩) (w' := ⟨2, s⟩) _ ht (by norm_num) rfl p

end FurtherProofs.PropertyP
