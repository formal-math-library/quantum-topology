/-
The plane with a handle over the closed ball.
-/
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Level
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The ball with a handle

The part of the plane with a handle over the closed unit ball is a compact three-manifold with
boundary, which agrees with the ball near the boundary.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.piece`: the manifold.
* `FurtherProofs.InstantonKnot.Handle.toBall`: its projection to the ball.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- The part of the plane with a handle over the closed unit ball. -/
def piece : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {p | level p = 0 ∧ 0 ≤ 1 - ‖p.2‖ ^ 2}

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem norm_le_one (x : piece) : ‖x.1.2‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 (sub_nonneg.1 x.2.2)

theorem exists_domainChart (x : piece) : ∃ c : DomainChart (𝓡∂ 3) piece, (x : _ × _) ∈ c.source ∧
    (0 < c.coord x 0 ↔ 0 < 1 - ‖x.1.2‖ ^ 2) := by
  refine exists_domainChart_sublevel (m := 2) (Φ := level) (H := fun p => 1 - ‖p.2‖ ^ 2)
    contDiff_level (fun x hx => ?_) (contDiff_const.sub (contDiff_snd.norm_sq ℝ)) (fun _ => Iff.rfl)
    (fun x hx hx' => ?_) (by simp) x
  · exact LinearMap.surjective (f := (fderiv ℝ level x).toLinearMap) fun h =>
      fderiv_level_ne_zero hx (ContinuousLinearMap.coe_injective h)
  · have h1 : ‖x.2‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le]
      linarith
    have h2 := level_eventuallyEq (p := x) (by rw [h1]; norm_num)
    have h3 : HasDerivAt ramp 1 x.1 := by
      rw [ramp_eq_zero_iff.1 (h2.self_of_nhds.symm.trans hx), ← deriv_ramp_zero]
      exact (contDiff_ramp.differentiable (by simp) 0).hasDerivAt
    have h4 := ((h3.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ))).congr_of_eventuallyEq h2).prodMk
      (((hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ))).const_sub 1)
    rw [show fderiv ℝ (fun y => (level y, 1 - ‖y.2‖ ^ 2)) x = _ from h4.fderiv]
    rintro ⟨a, b⟩
    refine ⟨(a, (-b / 2) • x.2), Prod.ext (by simp) ?_⟩
    simp [h1]
    ring

theorem exists_mem_source (x : piece) :
    ∃ c : DomainChart (𝓡∂ 3) piece, (x : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ c.source :=
  ⟨_, (exists_domainChart x).choose_spec.1⟩

instance : ChartedSpace (EuclideanHalfSpace 3) piece := DomainChart.chartedSpace exists_mem_source

instance : IsManifold (𝓡∂ 3) ∞ piece := DomainChart.isManifold exists_mem_source

theorem isInteriorPoint_iff {x : piece} : (𝓡∂ 3).IsInteriorPoint x ↔ ‖x.1.2‖ < 1 := by
  obtain ⟨c, hc, hcx⟩ := exists_domainChart x
  refine (DomainChart.isInteriorPoint_iff exists_mem_source c x hc).trans ?_
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hcx.trans (sub_pos.trans (sq_lt_one_iff₀ (norm_nonneg _)))

theorem boundary_eq : (𝓡∂ 3).boundary piece = {x | ‖x.1.2‖ = 1} := by
  ext x
  refine ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).trans ?_
  rw [isInteriorPoint_iff, not_lt]
  exact ⟨(norm_le_one x).antisymm, ge_of_eq⟩

instance : CompactSpace piece := by
  refine isCompact_iff_compactSpace.1 (((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).of_isClosed_subset ?_ fun p hp => ?_)
  · exact (isClosed_eq contDiff_level.continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.sub (continuous_snd.norm.pow 2)))
  · refine ⟨abs_le.1 (not_lt.1 fun h => ?_), mem_closedBall_zero_iff.2 (norm_le_one ⟨p, hp⟩)⟩
    have h1 := hp.1
    rw [level, bump_eq_zero_iff.2 (spread_of_two_le h.le), sub_zero, ramp_eq_zero_iff] at h1
    rw [h1] at h
    norm_num at h

theorem contMDiff_val : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
    (Subtype.val : piece → ℝ × EuclideanSpace ℝ (Fin 3)) :=
  DomainChart.contMDiff_val exists_mem_source

/-- The projection of the ball with a handle to the ball. -/
def toBall (x : piece) : ClosedBall 3 := .mk x.1.2 (norm_le_one x)

theorem contMDiff_toBall : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ toBall :=
  ClosedBall.contMDiff_mk (contDiff_snd.contMDiff.comp contMDiff_val) norm_le_one

/-- **The orientation of the ball with a handle.**  The projection to the ball preserves it wherever
the function grows upwards. -/
theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡∂ 3) piece, ∀ x : piece,
    0 < fderiv ℝ level x (1, 0) → o.PreservesAt (ClosedBall.orientation 3) toBall x := by
  let ι : piece → EuclideanSpace ℝ (Fin 3) × ℝ := fun x => (x.1.2, x.1.1)
  let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun q => level (q.2, q.1)
  let w₁ := (Module.finBasis ℝ ℝ).orientation
  have hι : ContMDiff (𝓡∂ 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ ι :=
    (contDiff_snd.contMDiff.comp contMDiff_val).prodMk (contDiff_fst.contMDiff.comp contMDiff_val)
  have hF : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    contDiff_level.contMDiff.comp (contMDiff_snd.prodMk_space contMDiff_fst)
  have hs : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (Prod.swap : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_snd.prodMk_space contMDiff_fst
  have hFl (q v : EuclideanSpace ℝ (Fin 3) × ℝ) :
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F q v = fderiv ℝ level q.swap v.swap := by
    have h : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F q ((fderiv ℝ level q.swap).comp
        (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toContinuousLinearMap) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((contDiff_level.differentiable (by simp) _).hasFDerivAt.comp q
        (ContinuousLinearEquiv.prodComm ℝ _ ℝ).hasFDerivAt).hasMFDerivAt
    exact DFunLike.congr_fun h.mfderiv v
  have hinj (x : piece) : Injective (mfderiv (𝓡∂ 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ι x) := by
    have h := DomainChart.injective_mfderiv_val exists_mem_source x
    rw [show (Subtype.val : piece → _) = Prod.swap ∘ ι from rfl,
      mfderiv_comp x (hs.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) _)] at h
    exact fun v w hvw => h (congrArg (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × _) Prod.swap (ι x)) hvw)
  have hreg (x : piece) : mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) F (ι x) ≠ 0 := fun h =>
    fderiv_level_ne_zero x.2.1 (ContinuousLinearMap.ext fun v =>
      (hFl (ι x) v.swap).symm.trans (DFunLike.congr_fun h v.swap))
  obtain ⟨o, ho⟩ := ((Orientation.euclidean 3).prod
    (Orientation.ofModel 𝓘(ℝ, ℝ) w₁)).exists_coorientation (I := 𝓡∂ 3) (ι := ι) (F := F) w₁
      (hι.of_le (by simp)) (hF.of_le (by simp)) (fun x => x.2.1) hinj hreg (by simp)
  refine ⟨o, fun x hx => ?_⟩
  have h1 := ho x (0, 1) (hx.trans_eq (hFl (ι x) (0, 1)).symm)
  have h2 : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (fun x : piece => x.1.2) x :=
    (hι.mdifferentiable (by simp) x).fst
  have h3 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x : piece => x.1.1) x :=
    (hι.mdifferentiable (by simp) x).snd
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡 3) (fun x : piece => x.1.2) x
  let μ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x : piece => x.1.1) x
  have h4 : mfderiv (𝓡∂ 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ι x = A.prod μ := h2.mfderiv_prod h3
  have h5 : normalExtension (A.prod μ) (0, 1) = (A.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      (μ.comp (ContinuousLinearMap.fst ℝ _ ℝ) + (1 : ℝ) • ContinuousLinearMap.snd ℝ _ ℝ) := by
    ext v <;> simp
  let w := (Orientation.euclidean 3).toFun x.1.2
  have h6 : CarriesOrientation (E := EuclideanSpace ℝ (Fin 3)) (E' := EuclideanSpace ℝ (Fin 3))
      (o.toFun x) w A :=
    carriesOrientation_of_triangular_left (w₁ := w₁) one_pos (h5 ▸ h4 ▸ h1)
  exact (ClosedBall.preserves_val (toBall x)).of_comp_left
    (show o.PreservesAt (Orientation.euclidean 3) (fun x : piece => x.1.2) x from h6)
    (ClosedBall.contMDiff_val.mdifferentiable (by simp) _)
      (contMDiff_toBall.mdifferentiable (by simp) x)

end FurtherProofs.InstantonKnot.Handle

end
