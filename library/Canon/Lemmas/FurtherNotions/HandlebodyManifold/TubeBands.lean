/-
The bands of half tubes in the boundary are a framed link.
-/
import Canon.Lemmas.Manifold.BoundaryLift
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OrientedFace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation

/-!
# Every attachment of 2-handles is a relative 2-handlebody

The half tubes along which 2-handles are attached meet the front boundary in tubes, whose bands
`S¹ × [-1, 1]` are a framed link.  So the 4-manifolds that arise from `M_{s,t} × [0, 1]` by
attaching 1-handles and then 2-handles to the front face are the total spaces of relative
2-handlebodies.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHalfTubeFamily.exists_framedLink`: the bands of half tubes.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isTotalSpace`: every attachment of 2-handles
  is a total space.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The strip `ℝ × [-1, 1]` over the band of a half tube. -/
def stripPoint (q : ℝ × ℝ) : Circle × EuclideanHalfSpace 3 :=
  (Circle.exp (2 * Real.pi * q.1), ⟨!₂[0, q.2, 0], le_rfl⟩)

/-- The strip is smooth. -/
theorem contMDiff_stripPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 3)) ∞ stripPoint := by
  refine ContMDiff.prodMk ?_ ?_
  · exact contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff
  · refine isSmoothDomain_halfSpace.contMDiff_of_comp (ContDiff.contMDiff ?_)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_snd
    · exact contDiff_const

/-- The strip is immersed. -/
theorem injective_mfderiv_stripPoint (q : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 3)) stripPoint q) := by
  let P : Circle × EuclideanHalfSpace 3 → ℂ × EuclideanSpace ℝ (Fin 3) := fun p => (p.1, p.2.1)
  have hP : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) P
      (stripPoint q) :=
    (((Manifold.contMDiff_circle_coe (n := 1)).comp contMDiff_fst).prodMk_space
      (contMDiff_val_halfSpace.comp contMDiff_snd)).mdifferentiableAt one_ne_zero
  have h1 := hP.hasMFDerivAt.comp q
    ((contMDiff_stripPoint q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I)) _ q :=
    ((Complex.ofRealCLM.hasFDerivAt.comp q
      (hasFDerivAt_fst.const_mul (2 * Real.pi))).mul_const Complex.I).cexp
  have h3 := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h4 := DFunLike.congr_fun (h3.fst.unique h2)
  have h5 := DFunLike.congr_fun
    (((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp q h3.snd).unique hasFDerivAt_snd)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h6 : (mfderiv ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) P (stripPoint q))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 3)) stripPoint q v) = 0 := by
    rw [hv, map_zero]
  have h7 := (h4 v).symm.trans (congrArg Prod.fst h6)
  have h8 := (h5 v).symm.trans (congrArg (fun z : ℂ × EuclideanSpace ℝ (Fin 3) => z.2 1) h6)
  have h9 : Complex.exp (((2 * Real.pi * q.1 : ℝ) : ℂ) * Complex.I) •
      (Complex.I • (((2 * Real.pi) • v.1 : ℝ) : ℂ)) = 0 := h7
  refine Prod.ext (show v.1 = 0 from ?_) h8
  simpa [Real.pi_ne_zero] using h9

/-- **The bands of half tubes are a framed link** in the front boundary. -/
theorem IsHalfTubeFamily.exists_framedLink {R : Region} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → R.Body} (hT : IsHalfTubeFamily T) :
    ∃ L : FramedLink (𝓡 3) R.Front, R.frontFace '' L =
      {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x} := by
  have hmem : ∀ i q, T i (stripPoint q) ∈ range R.frontFace := by
    intro i q
    rw [← R.boundary_body]
    refine ((hT.isLocalDiffeomorph i (stripPoint q)).isBoundaryPoint_iff (by simp)).1 ?_
    have h1 : stripPoint q ∈ ((𝓡 1).prod (𝓡∂ 3)).boundary (Circle × EuclideanHalfSpace 3) := by
      rw [ModelWithCorners.boundary_of_boundaryless_left]
      exact ⟨mem_univ _, Manifold.HalfSpace.mem_boundary_iff.2 rfl⟩
    exact h1
  choose b hb using hmem
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 3) R.Front,
      ((Manifold.Orientation.euclidean 3).restrictOpens R.outside).Preserves o R.toFront :=
    R.exists_orientation _
  have hc : ∀ i, R.frontFace ∘ b i = T i ∘ stripPoint := fun i => funext fun q => hb i q
  have hTs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) ∞ (T i ∘ stripPoint) := fun i =>
    (hT.isLocalDiffeomorph i).contMDiff.comp contMDiff_stripPoint
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i) := fun i =>
    (R.isBoundary_frontFace ho).contMDiff_of_comp R.contMDiff_frontFace (hc i ▸ hTs i)
  have hband : IsBandFamily (𝓡 3) b := by
    refine ⟨hs, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
      fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
    · refine R.injective_frontFace ?_
      rw [hb, hb]
      have h1 : Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
        rw [mul_add, mul_one]
        exact Circle.periodic_exp _
      exact congrArg (fun u => T i (u, _)) h1
    · have h1 := (R.contMDiff_frontFace.mdifferentiable (by simp) _).hasMFDerivAt.comp (s, t)
        ((hs i).mdifferentiable (by simp) (s, t)).hasMFDerivAt
      have h2 := ((hT.isLocalDiffeomorph i (stripPoint (s, t))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp (s, t)
        (contMDiff_stripPoint.mdifferentiable (by simp) (s, t)).hasMFDerivAt
      rw [hc] at h1
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2)
      have h4 := (((hT.isLocalDiffeomorph i (stripPoint (s, t))).mfderivToContinuousLinearEquiv
        (by simp)).injective).comp (injective_mfderiv_stripPoint (s, t))
      exact fun v w h => h4 ((h3 v).symm.trans ((congrArg _ h).trans (h3 w)))
    · obtain ⟨h1, h2⟩ := hT.injective _ _ _ _
        ((hb i _).symm.trans ((congrArg _ h).trans (hb j _)))
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h2).symm
      refine ⟨h1, congrArg (fun p : Circle × EuclideanHalfSpace 3 => p.2.1 1) h2, k, ?_⟩
      have h3 : 2 * Real.pi * s' = 2 * Real.pi * (s + k) := by
        rw [hk]
        ring
      exact mul_left_cancel₀ (by positivity) h3
  refine ⟨⟨bandSet b, _, b, hband, rfl⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, _, t, abs_le.1 ht, (hb i (s, t)).symm⟩
  · rintro ⟨i, u, r, hr, rfl⟩
    refine ⟨b i ((u : ℂ).arg / (2 * Real.pi), r), ⟨i, _, r, abs_le.2 hr, rfl⟩, ?_⟩
    rw [hb, stripPoint, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- **Completeness.**  Every oriented 4-manifold that arises from the 4-manifold of the 1-handles
`V` by attaching 2-handles along half tubes is the total space of a relative 2-handlebody. -/
theorem OneHandlebody.exists_isTotalSpace {s t : ℕ} (V : OneHandlebody s t) {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → V.region.Body} {f : V.region.Body → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h)
    (ho : ∀ x ∉ attachingCircles T, V.region.bodyOrientation.PreservesAt o f x) :
    ∃ L : FramedLink (𝓡 3) V.region.Front, Handlebody.IsTotalSpace ⟨V, L⟩ o T f h := by
  obtain ⟨L, hL⟩ := hT.exists_framedLink
  exact ⟨L, hT, hL, hX, ho⟩

end FurtherNotions.RelativeHandlebody

end
