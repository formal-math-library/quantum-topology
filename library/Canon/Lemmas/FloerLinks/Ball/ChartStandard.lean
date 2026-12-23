/-
Rotated stereographic charts of the boundary of a linked ball.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartSphere
import Canon.Lemmas.FloerLinks.Ball.ProjectionImage
import Canon.Lemmas.FoamCategories.Ball.ChartConnected
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Rotated stereographic charts

For a parametrisation of a linked ball and a rotation of `ℝ⁴`, stereographic projection turned by
the rotation is a chart of the boundary off the image of the pole.  Every chart off the same
point is this one after a positive diffeomorphism of space, so it sees a link.

## Main results

* `FloerLinks.Ball.isChart_rotatedChart`: the rotated projection is a chart.
* `FloerLinks.Ball.exists_transition`: every chart is one after a positive diffeomorphism.
* `FloerLinks.Ball.exists_linkChart`: every chart with a point off the link sees a link.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Metric Set Manifold Function

noncomputable section

namespace FloerLinks.Ball

open FoamCat

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {X : BallLink} {φ : E₄ → X.space}

/-- Stereographic projection turned by a rotation, inverted and read in the ball. -/
def rotatedChart (φ : E₄ → X.space) (R : E₄ ≃ₗᵢ[ℝ] E₄) (x : E₃) : X.space :=
  φ (R (Knot.stereoInv x : E₄))

/-- The turned projection lands on the unit sphere. -/
theorem norm_rotated (R : E₄ ≃ₗᵢ[ℝ] E₄) (x : E₃) : ‖R (Knot.stereoInv x : E₄)‖ = 1 :=
  (R.norm_map _).trans (norm_eq_of_mem_sphere (Knot.stereoInv x))

/-- The turned projection lands in the closed ball. -/
theorem rotated_mem_ball (R : E₄ ≃ₗᵢ[ℝ] E₄) (x : E₃) :
    R (Knot.stereoInv x : E₄) ∈ closedBall (0 : E₄) 1 :=
  mem_closedBall_zero_iff.2 (norm_rotated R x).le

/-- The rotated projection is smooth. -/
theorem contMDiff_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (rotatedChart φ R) :=
  h.1.comp_contMDiff (R.toContinuousLinearEquiv.contDiff.comp Knot.contDiff_coe_stereoInv).contMDiff
    (rotated_mem_ball R)

/-- The differential of the rotated projection. -/
theorem mfderiv_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) (x v : E₃) :
    mfderiv (𝓡 3) (𝓡∂ 4) (rotatedChart φ R) x v =
      ballDeriv φ (R (Knot.stereoInv x : E₄))
        (R (fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) x v)) := by
  have hd : HasFDerivAt (fun y : E₃ => R (Knot.stereoInv y : E₄))
      ((R.toContinuousLinearEquiv : E₄ →L[ℝ] E₄).comp
        (fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) x)) x :=
    (R.toContinuousLinearEquiv : E₄ →L[ℝ] E₄).hasFDerivAt.comp x
      (Knot.contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  have hc := HasMFDerivWithinAt.comp (f := fun y : E₃ => R (Knot.stereoInv y : E₄)) (u := closedBall 0 1)
    (s := univ) x
    (mdifferentiableWithinAt_ball h (rotated_mem_ball R x)).hasMFDerivWithinAt
    hd.hasMFDerivAt.hasMFDerivWithinAt (fun y _ => rotated_mem_ball R y)
  rw [hasMFDerivWithinAt_univ] at hc
  exact DFunLike.congr_fun hc.mfderiv v

/-- A vector with positive radial component in front of the turned frame of the projection gives
a positive determinant. -/
theorem det_rotated_frame_pos {R : E₄ ≃ₗᵢ[ℝ] E₄}
    (hR : 0 < LinearMap.det (R.toLinearEquiv : E₄ →ₗ[ℝ] E₄)) (x : E₃) {a : E₄}
    (ha : 0 < ⟪R (Knot.stereoInv x : E₄), a⟫) :
    0 < stdBasis.det (Fin.cons a fun i =>
      R (fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) x (EuclideanSpace.single i (1 : ℝ)))) := by
  have ha' : 0 < ⟪(Knot.stereoInv x : E₄), R.symm a⟫ := by
    rwa [← R.inner_map_map, R.apply_symm_apply]
  have e : (Fin.cons a fun i => R (fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) x
      (EuclideanSpace.single i (1 : ℝ))) : Fin 4 → E₄) =
      (R.toLinearEquiv : E₄ →ₗ[ℝ] E₄) ∘ (Fin.cons (R.symm a) fun i =>
        fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) x (EuclideanSpace.single i (1 : ℝ))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (R.apply_symm_apply a).symm
    · rfl
  rw [e, Basis.det_comp]
  exact mul_pos hR (UnitBall.det_chart_frame_pos x ha')

/-- The rotated projection is an immersion. -/
theorem injective_mfderiv_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) (x : E₃) :
    Injective (mfderiv (𝓡 3) (𝓡∂ 4) (rotatedChart φ R) x) := fun v w e => by
  have e := ((mfderiv_rotatedChart h R x v).symm.trans e).trans (mfderiv_rotatedChart h R x w)
  exact Knot.fderiv_coe_stereoInv_injective x
    (R.injective ((bijective_ballDeriv h (rotated_mem_ball R x)).1 e))

/-- The rotated projection is injective. -/
theorem injective_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) : Injective (rotatedChart φ R) := fun x y e =>
  Knot.stereoInv_injective (Subtype.ext
    (R.injective (h.2.1 (rotated_mem_ball R x) (rotated_mem_ball R y) e)))

/-- The rotated projection covers the boundary less the image of the turned pole. -/
theorem range_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) :
    range (rotatedChart φ R) =
      (𝓡∂ 4).boundary X.space \ {φ (R (EuclideanSpace.single 3 1))} := by
  have hN : R (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) ∈ closedBall (0 : E₄) 1 :=
    mem_closedBall_zero_iff.2 (by rw [R.norm_map]; simp)
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨(isBoundaryPoint_iff_norm h (rotated_mem_ball R x)).2 (norm_rotated R x), fun e =>
      Knot.stereoInv_ne_pole x (R.injective (h.2.1 (rotated_mem_ball R x) hN e))⟩
  · obtain ⟨z, hz, rfl⟩ := h.2.2.1.ge (mem_univ w)
    have hz1 := (isBoundaryPoint_iff_norm h hz).1 hw.1
    obtain ⟨x, hx⟩ := exists_stereoInv_eq (y := R.symm z) ((R.symm.norm_map z).trans hz1)
      fun e => hw.2 (mem_singleton_iff.2 (congrArg φ (by rw [← e, R.apply_symm_apply])))
    exact ⟨x, congrArg φ (by rw [hx, R.apply_symm_apply])⟩

/-- The rotated projection is a topological embedding. -/
theorem isEmbedding_rotatedChart (h : IsBallParametrization X.orientation φ)
    (R : E₄ ≃ₗᵢ[ℝ] E₄) : Topology.IsEmbedding (rotatedChart φ R) :=
  ((sphereEmbedding h).2.1.comp
    (Manifold.sphereDiffeomorph (n := 3) R).toHomeomorph.isEmbedding).comp
      Knot.isOpenEmbedding_stereoInv.isEmbedding

/-- **The rotated projection is a chart.** -/
theorem isChart_rotatedChart (h : IsBallParametrization X.orientation φ)
    {R : E₄ ≃ₗᵢ[ℝ] E₄} (hR : 0 < LinearMap.det (R.toLinearEquiv : E₄ →ₗ[ℝ] E₄))
    (hoff : φ (R (EuclideanSpace.single 3 1)) ∉ X.link.carrier) :
    X.IsChart (φ (R (EuclideanSpace.single 3 1))) (rotatedChart φ R) := by
  refine ⟨?_, hoff, contMDiff_rotatedChart h R, injective_rotatedChart h R,
    injective_mfderiv_rotatedChart h R, range_rotatedChart h R, fun x ν hν => ?_⟩
  · exact (isBoundaryPoint_iff_norm h (mem_closedBall_zero_iff.2 (by rw [R.norm_map]; simp))).2
      (by rw [R.norm_map]; simp)
  · obtain ⟨a, rfl⟩ := (bijective_ballDeriv h (rotated_mem_ball R x)).2 ν
    have hpos := det_rotated_frame_pos hR x
      (inner_pos_of_isOutwardPointing h (norm_rotated R x) hν)
    have := (isPositiveFrame_iff_det_pos h (rotated_mem_ball R x) _).2 hpos
    obtain ⟨b, hb, hbo⟩ := this
    refine ⟨b, fun i => (hb i).trans ?_, hbo⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (mfderiv_rotatedChart h R x _).symm

/-- A linear map applied to the last three vectors of a determinant multiplies it by its own. -/
theorem det_cons_comp (a : E₄) (d : E₃ →ₗ[ℝ] E₄) (L : E₃ →ₗ[ℝ] E₃) :
    stdBasis.det (Fin.cons a fun i => d (L (EuclideanSpace.single i (1 : ℝ)))) =
      LinearMap.det L *
        stdBasis.det (Fin.cons a fun i => d (EuclideanSpace.single i (1 : ℝ))) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : ⇑e = fun i => EuclideanSpace.single i (1 : ℝ) := funext fun i => by simp [e]
  let F : E₃ [⋀^Fin 3]→ₗ[ℝ] ℝ := (stdBasis.det.curryLeft a).compLinearMap d
  have hF : ∀ v : Fin 3 → E₃, F v = stdBasis.det (Fin.cons a fun i => d (v i)) := fun v => rfl
  have hs := F.eq_smul_basis_det e
  rw [← hF, ← hF, hs]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  have h1 : e.det (fun i => L (EuclideanSpace.single i (1 : ℝ))) = LinearMap.det L * e.det e := by
    rw [← Basis.det_comp, he]
    rfl
  rw [h1, ← he]
  ring

/-- **Every chart is a rotated projection after a positive diffeomorphism of space.** -/
theorem exists_transition (h : IsBallParametrization X.orientation φ)
    {R : E₄ ≃ₗᵢ[ℝ] E₄} (hR : 0 < LinearMap.det (R.toLinearEquiv : E₄ →ₗ[ℝ] E₄))
    {ψ : E₃ → X.space} (hψ : X.IsChart (φ (R (EuclideanSpace.single 3 1))) ψ) :
    ∃ g : E₃ → E₃, IsPositiveDiffeo g ∧ ∀ x, rotatedChart φ R (g x) = ψ x := by
  obtain ⟨-, -, hs, hi, hd, hr, ho⟩ := hψ
  obtain ⟨f, hf, hfe⟩ := exists_lift h hs fun x => (hr.le (mem_range_self x)).1
  have hne : ∀ x, R.symm (f x : E₄) ≠ EuclideanSpace.single 3 1 := fun x e =>
    (hr.le (mem_range_self x)).2 (mem_singleton_iff.2 (by rw [← hfe x, ← e, R.apply_symm_apply]))
  have h3 : ∀ x, (R.symm (f x : E₄)) 3 ≠ 1 := fun x e => by
    obtain ⟨y, hy⟩ := exists_stereoInv_eq
      ((R.symm.norm_map _).trans (norm_eq_of_mem_sphere (f x))) (hne x)
    exact Knot.stereoInv_apply_three_ne_one y (by rw [hy]; exact e)
  let g : E₃ → E₃ := fun x => Knot.stereoProj (R.symm (f x : E₄))
  have hg : ∀ x, rotatedChart φ R (g x) = ψ x := fun x => by
    obtain ⟨y, hy⟩ := exists_stereoInv_eq
      ((R.symm.norm_map _).trans (norm_eq_of_mem_sphere (f x))) (hne x)
    show φ (R (Knot.stereoInv (Knot.stereoProj (R.symm (f x : E₄))) : E₄)) = ψ x
    rw [← hy, Knot.stereoProj_stereoInv, hy, R.apply_symm_apply, hfe]
  have hgs : ContDiff ℝ ∞ g := by
    refine contMDiff_iff_contDiff.1 fun x => ?_
    refine ContMDiffAt.comp (g := Knot.stereoProj) (f := fun x => R.symm (f x : E₄)) x
      (Knot.contDiffOn_stereoProj.contDiffAt
        ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (h3 x))).contMDiffAt ?_
    exact (R.symm.toContinuousLinearEquiv.contDiff.contMDiff _).comp x
      ((contMDiff_coe_sphere (n := 3) (m := ∞) _).comp x (hf x))
  refine ⟨g, ⟨hgs, ⟨fun x y e => hi ((hg x).symm.trans ((congrArg _ e).trans (hg y))),
    fun y => ?_⟩, fun x => ?_⟩, hg⟩
  · obtain ⟨x, hx⟩ : rotatedChart φ R y ∈ range ψ :=
      hr.ge ((range_rotatedChart h R).le (mem_range_self y))
    exact ⟨x, injective_rotatedChart h R ((hg x).trans hx)⟩
  · obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
      (hr.le (mem_range_self x)).1
    have hx := hg x
    have hpos := ho x ν hν
    have hm : ∀ v, mfderiv (𝓡 3) (𝓡∂ 4) ψ x v =
        mfderiv (𝓡 3) (𝓡∂ 4) (rotatedChart φ R) (g x) (fderiv ℝ g x v) := fun v => by
      rw [show ψ = rotatedChart φ R ∘ g from funext fun y => (hg y).symm,
        mfderiv_comp x ((contMDiff_rotatedChart h R _).mdifferentiableAt (by simp))
          ((hgs.differentiable (by simp) x).mdifferentiableAt), mfderiv_eq_fderiv]
      rfl
    set z : E₄ := R (Knot.stereoInv (g x) : E₄) with hzdef
    have hzx : φ z = ψ x := hx
    obtain ⟨a, ha⟩ : ∃ a : E₄, ballDeriv φ z a = ν :=
      (bijective_ballDeriv h (rotated_mem_ball R (g x))).2 ν
    have hout : IsOutwardPointing (𝓡∂ 4) (φ z) (ballDeriv φ z a) := by
      rw [ha]
      exact hzx.symm ▸ hν
    have hin := inner_pos_of_isOutwardPointing h (norm_rotated R (g x)) hout
    let d : E₃ →ₗ[ℝ] E₄ := (R.toLinearEquiv : E₄ →ₗ[ℝ] E₄).comp
      (fderiv ℝ (fun y : E₃ => (Knot.stereoInv y : E₄)) (g x)).toLinearMap
    have hframe : IsPositiveFrame X.orientation (φ z) (fun i => ballDeriv φ z
        ((Fin.cons a fun j => d (fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ))) :
          Fin 4 → E₄) i)) := by
      obtain ⟨b, hb, hbo⟩ := hpos
      refine hzx.symm ▸ ⟨b, fun i => (hb i).trans ?_, hbo⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha.symm
      · refine (hm _).trans ?_
        exact mfderiv_rotatedChart h R (g x) _
    have hdet := (isPositiveFrame_iff_det_pos h (rotated_mem_ball R (g x)) _).1 hframe
    erw [det_cons_comp a d (fderiv ℝ g x).toLinearMap] at hdet
    exact pos_of_mul_pos_left hdet (det_rotated_frame_pos hR (g x) hin).le

/-- The turn that carries the pole to a point of the sphere. -/
def poleRot (v : sphere (0 : E₄) 1) : E₄ ≃ₗᵢ[ℝ] E₄ :=
  (Lasagna.Pole.turn v).symm

/-- The turn carries the pole to the point. -/
theorem poleRot_pole (v : sphere (0 : E₄) 1) :
    poleRot v (EuclideanSpace.single 3 1) = v := by
  rw [poleRot, LinearIsometryEquiv.symm_apply_eq, Lasagna.Pole.turn_self]
  rfl

/-- The turn preserves orientation. -/
theorem det_poleRot (v : sphere (0 : E₄) 1) :
    0 < LinearMap.det ((poleRot v).toLinearEquiv : E₄ →ₗ[ℝ] E₄) := by
  have h : LinearMap.det ((poleRot v).toLinearEquiv : E₄ →ₗ[ℝ] E₄) *
      LinearMap.det ((Lasagna.Pole.turn v).toLinearEquiv : E₄ →ₗ[ℝ] E₄) = 1 := by
    rw [← LinearMap.det_comp]
    convert LinearMap.det_id (A := ℝ) (M := E₄)
    exact LinearMap.ext fun x => (Lasagna.Pole.turn v).symm_apply_apply x
  rw [Lasagna.Pole.det_turn, mul_one] at h
  rw [h]
  exact one_pos

/-- Every boundary point is the image of a point of the sphere. -/
theorem exists_sphere_eq (h : IsBallParametrization X.orientation φ) {p : X.space}
    (hp : p ∈ (𝓡∂ 4).boundary X.space) : ∃ v : sphere (0 : E₄) 1, φ v = p :=
  (sphereEmbedding h).2.2.2.ge hp

/-- Smooth curves in space that the map of a chart carries onto a link form a link. -/
theorem exists_link_of_comp {ψ : E₃ → X.space} (hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ψ)
    (hi : Injective ψ) (γ : Fin X.numComponents → ℝ → E₃)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) (he : ∀ i t, ψ (γ i t) = X.link i t) :
    ∃ K : Knot.Link (𝓡 3) E₃ X.numComponents,
      (∀ i t, ψ (K i t) = X.link i t) ∧ ∀ i t, K i t = γ i t := by
  refine ⟨⟨γ, hγ, fun i t => hi ?_, fun i t h0 => ?_, fun i j s t e => ?_⟩, he, fun _ _ => rfl⟩
  · rw [he, he, X.link.periodic i t]
  · refine X.link.mfderiv_ne_zero i t ?_
    rw [show X.link i = ψ ∘ γ i from funext fun s => (he i s).symm,
      mfderiv_comp t ((hs _).mdifferentiableAt (by simp))
        ((hγ i t).mdifferentiableAt (by simp)), h0, ContinuousLinearMap.comp_zero]
  · exact X.link.injective (by rw [← he, ← he, e])

/-- **Every chart sees a link.** -/
theorem exists_linkChart (X : BallLink) (p : X.space) (ψ : E₃ → X.space) (hψ : X.IsChart p ψ) :
    ∃ c : LinkChart X, c.point = p ∧ c.toFun = ψ := by
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨v, rfl⟩ := exists_sphere_eq h hψ.1
  set R := poleRot v
  have hp : φ (R (EuclideanSpace.single 3 1)) = φ v := by rw [poleRot_pole]
  obtain ⟨g, hg, hge⟩ := exists_transition h (det_poleRot v) (hp.symm ▸ hψ)
  have hb : ∀ i t, X.link i t ∈ (𝓡∂ 4).boundary X.space := fun i t =>
    X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  choose γ hγe using fun i t => ((range_rotatedChart h R).ge
    ⟨hb i t, fun e => hψ.2.1 (hp ▸ mem_singleton_iff.1 e ▸ mem_iUnion.2 ⟨i, t, rfl⟩)⟩ :
      X.link i t ∈ range (rotatedChart φ R))
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i) := fun i t =>
    Manifold.contMDiffAt_of_immersion_comp (contMDiff_rotatedChart h R)
      (isEmbedding_rotatedChart h R).isInducing
      (injective_mfderiv_rotatedChart h R _)
      ((X.link.contMDiff i t).congr_of_eventuallyEq (Filter.Eventually.of_forall (hγe i)))
  obtain ⟨K₀, hK₀, -⟩ := exists_link_of_comp (contMDiff_rotatedChart h R)
    (injective_rotatedChart h R) γ hγ hγe
  obtain ⟨K, hK⟩ := hg.exists_preimage_link K₀
  exact ⟨⟨φ v, ψ, hψ, K, ⟨_, hψ⟩, fun i t => by rw [← hge, hK]; exact hK₀ i t⟩, rfl, rfl⟩

end FloerLinks.Ball
