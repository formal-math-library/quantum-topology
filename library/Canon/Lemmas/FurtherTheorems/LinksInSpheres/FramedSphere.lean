/-
A small framed 2-sphere in the middle of a thickened 3-sphere.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Barrel
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FloatingSurface

/-!
# A framed sphere in a thickened 3-sphere

## Main results

* `FurtherTheorems.LinksInSpheres.exists_framedSphere`: a small framed 2-sphere away from the boundary.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A framed surface without its framing is an oriented surface. -/
theorem exists_orientedSurface {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] [T2Space W] (S : Surface I W) : ∃ P : OrientedSurface I W,
      S.carrier = P.carrier ∧ S.boundary = P.boundary ∧ S.frames = P.frames := by
  obtain ⟨X, h₁, h₂, h₃, h₄, h₅, o, ι, ν, hι, hi, hd, -, -, -, hc, hb, hf, -⟩ :=
    S.exists_parametrization'
  exact ⟨⟨S.carrier, S.boundary, S.frames, X, h₁, h₂, h₃, h₄, h₅, o, ι, hι, hi, hd, hc, hb, hf⟩,
    rfl, rfl, rfl⟩

/-- There is a small framed 2-sphere in the cylinder over a 3-sphere, away from the two ends. -/
theorem exists_framedSphere (M : ClosedOrientedManifold 3)
    (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) :
    ∃ (S : Surface (𝓡∂ (3 + 1)) (cylinder M).carrier)
      (P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier),
      (S.carrier = P.carrier ∧ S.boundary = P.boundary ∧ S.frames = P.frames) ∧
      P.carrier.Nonempty ∧ P.boundary = ∅ ∧
      Disjoint P.carrier ((𝓡∂ (3 + 1)).boundary (cylinder M).carrier) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 4 →
        (cylinder M).inCollar p ∉ P.carrier ∧ (cylinder M).outCollar p ∉ P.carrier := by
  let f : EuclideanSpace ℝ (Fin 3) → E4 := fun y =>
    (1 / 8 : ℝ) • TubeNeck.flat y + EuclideanSpace.single 0 (3 / 4)
  have hf (p : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt f ((1 / 8 : ℝ) • TubeNeck.flat) p :=
    (TubeNeck.flat.hasFDerivAt.const_smul (1 / 8 : ℝ)).add_const _
  have h0 (y : EuclideanSpace ℝ (Fin 3)) (h : TubeNeck.flat y = 0) : y = 0 :=
    norm_eq_zero.1 (by rw [← TubeNeck.norm_flat, h, norm_zero])
  have h8 : (1 / 8 : ℝ) ≠ 0 := by norm_num
  obtain ⟨S, hc, hb, -, -⟩ := TubeNeck.exists_sphereSurface (f := f)
    (show ContDiff ℝ ∞ f by fun_prop).contDiffOn
    (fun x _ y _ h => sub_eq_zero.1 (h0 _ (by
      rw [map_sub, sub_eq_zero]
      exact smul_right_injective E4 h8 (add_right_cancel h))))
    (fun p w _ _ h => h0 w (by
      rw [(hf p).fderiv] at h
      exact (smul_eq_zero_iff_right h8).1 h))
    (EuclideanSpace.single 3 1) fun p w _ h => by
      rw [(hf p).fderiv] at h
      simpa [(TubeNeck.flat_apply w).2.2.2] using congrArg (· 3) h
  have hn : ∀ v ∈ S.carrier, ‖v‖ ∈ Icc (5 / 8 : ℝ) (7 / 8) := by
    rw [hc]
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖(1 / 8 : ℝ) • TubeNeck.flat y‖ = 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), TubeNeck.norm_flat,
        mem_sphere_zero_iff_norm.1 hy, mul_one]
    have h2 : ‖(EuclideanSpace.single 0 (3 / 4) : E4)‖ = 3 / 4 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have h3 := norm_add_le ((1 / 8 : ℝ) • TubeNeck.flat y) (EuclideanSpace.single 0 (3 / 4))
    have h4 := norm_sub_le_norm_add (EuclideanSpace.single 0 (3 / 4) : E4)
      ((1 / 8 : ℝ) • TubeNeck.flat y)
    rw [add_comm (EuclideanSpace.single 0 (3 / 4) : E4)] at h4
    exact ⟨by linarith, by linarith⟩
  let e := unitSphereProduct (cylinderDiffeomorph M) ν
  have h := isSpaceEmbedding_shellMap e
  let U : Set E4 := {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hSU : S.carrier ⊆ U := fun v hv =>
    ⟨by linarith [(hn v hv).1], by linarith [(hn v hv).2]⟩
  have hUr : U ⊆ range (shellMap e) := fun v hv => mem_range_shellMap e (Ioo_subset_Icc_self hv)
  have hκ : ∀ v ∈ U, shellMap e (shellInverse e v) = v := fun v hv => by
    obtain ⟨w, rfl⟩ := hUr hv
    rw [h.leftInverse]
  obtain ⟨S', hc', hb', -, -⟩ := S.exists_image (I' := 𝓡∂ (3 + 1)) hU.uniqueMDiffOn hSU
    (h.contMDiffOn_inverse.mono hUr) (fun v hv w hw hvw => by
      rw [← hκ v (hSU hv), ← hκ w (hSU hw), hvw]) fun v hv => by
    have h1 := ((h.contMDiffOn_inverse.mono hUr) v (hSU hv)).mdifferentiableWithinAt (by simp)
    have h2 := (((h.contMDiff (shellInverse e v)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt v h1.hasMFDerivWithinAt).hasMFDerivAt
        (hU.mem_nhds (hSU hv))
    have h3 := hasMFDerivAt_unique (h2.congr_of_eventuallyEq (f₁ := id)
      (by filter_upwards [hU.mem_nhds (hSU hv)] with w hw using (hκ w hw).symm)) (hasMFDerivAt_id v)
    exact LeftInverse.injective (g := mfderiv (𝓡∂ 4) (𝓡 4) (shellMap e) (shellInverse e v))
      fun w => DFunLike.congr_fun h3 w
  obtain ⟨P, hP, hPb, hPf⟩ := exists_orientedSurface S'
  refine ⟨S', P, ⟨hP, hPb, hPf⟩, ?_, by rw [← hPb, hb', hb, image_empty],
    disjoint_boundary_of_height fun w hw => ?_⟩
  · rw [← hP, hc', hc]
    exact ((NormedSpace.sphere_nonempty.2 zero_le_one).image f).image _
  · rw [← hP, hc'] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h1 : ‖shellMap e (shellInverse e v)‖ =
        (1 + height (cylinderDiffeomorph M) (shellInverse e v)) / 2 := norm_shellMap _ _
    rw [hκ v (hSU hv)] at h1
    exact ⟨by linarith [(hn v hv).1], by linarith [(hn v hv).2]⟩

end FurtherTheorems.LinksInSpheres

end
