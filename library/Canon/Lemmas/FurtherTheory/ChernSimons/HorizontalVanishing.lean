/-
The Chern–Simons form along families of curves that are horizontal in the parameter.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace
import Canon.Lemmas.Gauge.HyperplaneFlat

/-!
# The Chern–Simons form along horizontal families of curves

Let `K : M × S → P` be a smooth family of curves in the total space of a bundle with connection
that is horizontal in the parameter: the connection vanishes on the derivatives of `K` along `M`.
The form induced on `M × S` is a multiple of the one-form of the curve `S`, and so is its
curvature, so the Chern–Simons three-form pulls back to zero.

## Main results

* `PrincipalBundle.pullback_chernSimonsForm_eq_zero_of_horizontal`: the vanishing.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IB I IP}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
  [IsManifold (𝓡 1) ∞ S]

/-- **The Chern–Simons form vanishes along families of curves that are horizontal in the
parameter.** -/
theorem pullback_chernSimonsForm_eq_zero_of_horizontal (pol : LieGroup.invariantForms I G (1 + 1))
    (Θ : P.connections I IP hP) {K : M × S → P.E} (hK : ContMDiff (IM.prod (𝓡 1)) IP ∞ K)
    (h : ∀ q (v : EM), Θ.1 (K q) (mfderiv (IM.prod (𝓡 1)) IP K q
      ((v, 0) : EM × EuclideanSpace ℝ (Fin 1))) = 0) :
    Manifold.pullback (IM.prod (𝓡 1)) IP K (P.chernSimonsForm I IP (k := 1) pol Θ) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  let σ : ℝ × (M × S) → ℝ × (P.E × G) := fun q => (q.1, (K q.2, 1))
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (IP.prod I)) ∞ σ :=
    contMDiff_fst.prodMk ((hK.comp contMDiff_snd).prodMk contMDiff_const)
  have hd := fun r => LieGroup.differentiableWithinAt_formInChart (contMDiff_diagonalSegment Θ) r
  have hW : Manifold.pullback (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (IP.prod I)) σ
      (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
          ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩)) = 0 := by
    rw [← LieGroup.chernWeilForm_comp_mfderiv hσ pol hd]
    funext q
    obtain ⟨t, m, s⟩ := q
    let j : ℝ × M → ℝ × (M × S) := fun r => (r.1, (r.2, s))
    have hj : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) ∞ j :=
      contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
    -- the tangent vectors of the slice through the point `s` of the curve
    have hjv : ∀ (r : ℝ × M) (v : ℝ × EM),
        mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) j r v =
          ((v.1, (v.2, 0)) : ℝ × (EM × EuclideanSpace ℝ (Fin 1))) := by
      intro r v
      rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_snd.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)), mfderiv_fst,
        mfderiv_prodMk (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp))
          (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd, mfderiv_const]
      rfl
    let ℓ : (ℝ × (EM × EuclideanSpace ℝ (Fin 1))) →L[ℝ] ℝ :=
      EuclideanSpace.proj 0 ∘L ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin 1)) ∘L
        ContinuousLinearMap.snd ℝ ℝ (EM × EuclideanSpace ℝ (Fin 1))
    refine LieGroup.chernWeilForm_eq_zero_of_hyperplane pol ℓ
      (e := ((0, (0, EuclideanSpace.single 0 1)) : ℝ × (EM × EuclideanSpace ℝ (Fin 1))))
      (show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp) fun v w hv hw => ?_
    have hv' : ∀ u : ℝ × (EM × EuclideanSpace ℝ (Fin 1)), ℓ u = 0 →
        u = mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) j (t, m) (u.1, u.2.1) := by
      intro u hu
      rw [hjv]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext i
      rw [Subsingleton.elim i 0]
      exact hu
    rw [hv' v hv, hv' w hw]
    refine (LieGroup.curvatureForm_comp_mfderiv hσ hd (j (t, m)) _ _).trans ?_
    -- the curvature of the form induced on the slice, which vanishes
    have hc := LieGroup.curvatureForm_comp_mfderiv (hσ.comp hj) hd (t, m) (v.1, v.2.1) (w.1, w.2.1)
    rw [mfderiv_comp (t, m) (hσ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))] at hc
    refine hc.symm.trans ?_
    have h0 : (fun r : ℝ × M => LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
        ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩ ((σ ∘ j) r) ∘L
          mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I)) (σ ∘ j) r) = 0 := by
      funext r
      refine ContinuousLinearMap.ext fun u => ?_
      rw [mfderiv_comp r (hσ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
      refine (segment_cylinder_apply hP.contMDiff_smul Θ.1 hK (j r) _).trans ?_
      exact (congrArg (r.1 • ·) ((congrArg (fun w : ℝ × (EM × EuclideanSpace ℝ (Fin 1)) =>
        Θ.1 (K (j r).2) (mfderiv (IM.prod (𝓡 1)) IP K (j r).2 w.2)) (hjv r u)).trans
          (h _ _))).trans (smul_zero _)
    rw [h0]
    exact LieGroup.curvatureForm_zero _ _ _
  funext m
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_chernSimonsForm_eq_integral pol Θ hK m
    (intervalIntegrable_diagonalSegment pol Θ (K m)) v).trans ?_
  rw [show Manifold.pullback (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (IP.prod I))
    (fun q : ℝ × (M × S) => (q.1, (K q.2, (1 : G)))) _ = 0 from hW]
  exact intervalIntegral.integral_zero

end PrincipalBundle
