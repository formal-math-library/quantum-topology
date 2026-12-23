/-
Motions of a manifold with boundary and ambient isotopies fixed near the boundary.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Motions fixed near the boundary

A motion of a manifold in the proofs, `Canon.LinkMotion`, is an ambient isotopy each stage of which
fixes all points near the boundary.  The neighbourhood may depend on the time.  An ambient isotopy
that is fixed near the boundary in the official sense, `Published2.AmbientIsotopy.FixesNear`, has
one neighbourhood for all times, so it is a motion; on the half-line there is a motion for which no
neighbourhood serves for all times.

## Main statements

* `Published2.Links.Manifold.linkMotionEquiv`: the motions of a manifold.
* `Published2.Links.Manifold.exists_linkMotion_of_fixesNear`: official isotopies are motions.
* `Published2.Links.Manifold.exists_linkMotion_not_fixesNear`: the example.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable (I M) in
/-- The motions of a manifold are the ambient isotopies each stage of which fixes all points of a
neighbourhood of the boundary. -/
def linkMotionEquiv : Canon.LinkMotion I M ≃
    {F : AmbientIsotopy I M // ∀ t, ∀ᶠ x in 𝓝ˢ (I.boundary M), F.stage t x = x} where
  toFun T := ⟨{
      track :=
        { toFun := fun p => (p.1, T.toFun p.1 p.2)
          invFun := fun p => (p.1, T.invFun p.1 p.2)
          left_inv := fun p => Prod.ext rfl (T.left_inv p.1 p.2)
          right_inv := fun p => Prod.ext rfl (T.right_inv p.1 p.2)
          contMDiff_toFun := contMDiff_fst.prodMk T.contMDiff_toFun
          contMDiff_invFun := contMDiff_fst.prodMk T.contMDiff_invFun }
      fst_track := fun _ => rfl
      track_zero := fun x => Prod.ext rfl (T.zero x) },
    fun t => eventually_nhdsSet_iff_forall.2 fun x hx => T.boundary t x hx⟩
  invFun F :=
    { toFun := fun t x => F.1.stage t x
      invFun := fun t x => (F.1.stage t).symm x
      contMDiff_toFun := F.1.contMDiff_stage
      contMDiff_invFun := F.1.contMDiff_stage_symm
      left_inv := fun t => (F.1.stage t).symm_apply_apply
      right_inv := fun t => (F.1.stage t).apply_symm_apply
      zero := fun x => DFunLike.congr_fun F.1.stage_zero x
      boundary := fun t x hx => eventually_nhdsSet_iff_forall.1 (F.2 t) x hx }
  left_inv _ := rfl
  right_inv _ := Subtype.ext (AmbientIsotopy.ext_stage fun _ _ => rfl)

/-- A motion and its ambient isotopy move all points in the same way. -/
@[simp] theorem stage_linkMotionEquiv (T : Canon.LinkMotion I M) (t : ℝ) (x : M) :
    (linkMotionEquiv I M T).1.stage t x = T.toFun t x := rfl

/-- An ambient isotopy that is fixed near the boundary is a motion. -/
theorem exists_linkMotion_of_fixesNear {F : AmbientIsotopy I M} (hF : F.FixesNear (I.boundary M)) :
    ∃ T : Canon.LinkMotion I M, ∀ t x, T.toFun t x = F.stage t x :=
  ⟨(linkMotionEquiv I M).symm ⟨F, fun t => hF.mono fun _ hx => hx t⟩, fun _ _ => rfl⟩

/-! ### A motion of the half-line -/

namespace HalfLine

/-- The family `x ↦ x + t² θ ((1 + t²) x - 1)` of maps of the line, with the smooth transition `θ`
from `0` to `1`. -/
def slide (t x : ℝ) : ℝ := x + t ^ 2 * Real.smoothTransition ((1 + t ^ 2) * x - 1)

theorem contDiff_slide : ContDiff ℝ ∞ fun p : ℝ × ℝ => slide p.1 p.2 := by
  have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  unfold slide
  fun_prop

theorem slide_of_zero (x : ℝ) : slide 0 x = x := by simp [slide]

theorem le_slide (t x : ℝ) : x ≤ slide t x :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (Real.smoothTransition.nonneg _))

theorem slide_of_le {t x : ℝ} (h : (1 + t ^ 2) * x ≤ 1) : slide t x = x := by
  rw [slide, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem slide_of_eq {t x : ℝ} (h : (1 + t ^ 2) * x = 2) : slide t x = x + t ^ 2 := by
  rw [slide, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem strictMono_slide (t : ℝ) : StrictMono (slide t) := fun x y h =>
  add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h.le (by positivity)) 1)) (sq_nonneg t))

/-- The maps are the stages of an ambient isotopy of the line. -/
theorem exists_stage_eq_slide :
    ∃ F : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ, ∀ t x, F.stage t x = slide t x := by
  have hs : ∀ t, ContDiff ℝ ∞ (slide t) := fun t =>
    contDiff_slide.comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ t, Bijective (slide t) := fun t => by
    refine ⟨(strictMono_slide t).injective, (hs t).continuous.surjective
      (Filter.tendsto_atTop_mono (le_slide t) Filter.tendsto_id)
      (Filter.tendsto_atBot_mono (fun x => ?_)
        (Filter.tendsto_atBot_add_const_right _ (t ^ 2) Filter.tendsto_id))⟩
    exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg t) (Real.smoothTransition.le_one _)) x
  have hd : ∀ t x, deriv (slide t) x ≠ 0 := fun t x => by
    have hm : Monotone fun x => slide t x - x := fun x y h => by
      simp only [slide, add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
        (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) 1)) (sq_nonneg t)
    have h := (((hs t).differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id x)).deriv
    have h0 : 0 ≤ deriv (slide t) x - 1 := h ▸ hm.deriv_nonneg
    linarith
  have hl : ∀ t, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (slide t) := fun t x => by
    refine _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => (hs t).contMDiff q)
      ?_
    have hi : Injective (fderiv ℝ (slide t) x) := fun v w h => by
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at h
      exact mul_right_cancel₀ (hd t x) h
    rw [mfderiv_eq_fderiv]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (slide t) x).toLinearMap)).1 hi⟩
  obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq
    (fun t => (hl t).diffeomorphOfBijective (hb t)) (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_slide.contMDiff) fun x => slide_of_zero x
  exact ⟨F, fun t x => by rw [hF]; rfl⟩

/-- The coordinate of a point of the half-line. -/
abbrev coord (x : EuclideanHalfSpace 1) : ℝ := (𝓡∂ 1) x 0

/-- The point of the half-line with a given coordinate, which should not be negative. -/
def point (a : ℝ) : EuclideanHalfSpace 1 := (𝓡∂ 1).symm (EuclideanSpace.single (0 : Fin 1) a)

theorem coord_nonneg (x : EuclideanHalfSpace 1) : 0 ≤ coord x := x.2

theorem single_mem_range {a : ℝ} (ha : 0 ≤ a) :
    EuclideanSpace.single (0 : Fin 1) a ∈ range (𝓡∂ 1) :=
  ⟨⟨EuclideanSpace.single (0 : Fin 1) a, by simpa using ha⟩, rfl⟩

theorem coord_point {a : ℝ} (ha : 0 ≤ a) : coord (point a) = a := by
  rw [coord, point, (𝓡∂ 1).right_inv (single_mem_range ha)]
  simp

theorem point_coord (x : EuclideanHalfSpace 1) : point (coord x) = x := by
  have : EuclideanSpace.single (0 : Fin 1) (coord x) = (𝓡∂ 1) x := by
    ext i
    fin_cases i
    simp [coord]
  rw [point, this, (𝓡∂ 1).left_inv]

theorem contDiff_single : ContDiff ℝ ∞ fun a : ℝ => EuclideanSpace.single (0 : Fin 1) a :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    simp only [Fin.zero_eta, PiLp.single_apply, ↓reduceIte]
    exact contDiff_id

/-- A smooth function without negative values, as a map into the half-line. -/
theorem contMDiff_point {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {h : N → ℝ} (hh : ContMDiff J 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, 0 ≤ h x) :
    ContMDiff J (𝓡∂ 1) ∞ fun x => point (h x) :=
  (𝓡∂ 1).contMDiffOn_symm.comp_contMDiff (contDiff_single.contMDiff.comp hh)
    fun x => single_mem_range (h0 x)

theorem contMDiff_coord : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ coord :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff

/-- The boundary points of the half-line have the coordinate `0`. -/
theorem coord_eq_zero {x : EuclideanHalfSpace 1} (hx : (𝓡∂ 1).IsBoundaryPoint x) :
    coord x = 0 := by
  have h := ModelWithCorners.isBoundaryPoint_iff.1 hx
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact h.symm

/-- The origin is a boundary point of the half-line. -/
theorem isBoundaryPoint_point_zero : (𝓡∂ 1).IsBoundaryPoint (point 0) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact (coord_point le_rfl).symm

end HalfLine

open HalfLine in
/-- On the half-line there is a motion in the sense of the proofs for which no neighbourhood of the
boundary rests at all times: at the time `t` the point `2 / (1 + t²)` moves. -/
theorem exists_linkMotion_not_fixesNear : ∃ T : Canon.LinkMotion (𝓡∂ 1) (EuclideanHalfSpace 1),
    ¬(linkMotionEquiv _ _ T).1.FixesNear ((𝓡∂ 1).boundary (EuclideanHalfSpace 1)) := by
  obtain ⟨F, hF⟩ := exists_stage_eq_slide
  have h0 : ∀ t x, 0 ≤ slide t (coord x) := fun t x => (coord_nonneg x).trans (le_slide t _)
  have h0' : ∀ t x, 0 ≤ (F.stage t).symm (coord x) := fun t x => by
    rw [← (strictMono_slide t).le_iff_le, ← hF t ((F.stage t).symm _), (F.stage t).apply_symm_apply,
      slide_of_le (by simp)]
    exact coord_nonneg x
  let T : Canon.LinkMotion (𝓡∂ 1) (EuclideanHalfSpace 1) :=
    { toFun := fun t x => point (slide t (coord x))
      invFun := fun t x => point ((F.stage t).symm (coord x))
      contMDiff_toFun := by
        refine contMDiff_point (h := fun p : ℝ × EuclideanHalfSpace 1 => slide p.1 (coord p.2)) ?_
          fun p => h0 p.1 p.2
        have h := F.contMDiff_stage
        simp only [hF] at h
        exact h.comp (contMDiff_fst.prodMk (contMDiff_coord.comp contMDiff_snd))
      contMDiff_invFun := by
        refine contMDiff_point
          (h := fun p : ℝ × EuclideanHalfSpace 1 => (F.stage p.1).symm (coord p.2)) ?_
          fun p => h0' p.1 p.2
        exact F.contMDiff_stage_symm.comp
          (contMDiff_fst.prodMk (contMDiff_coord.comp contMDiff_snd))
      left_inv := fun t x => by
        rw [coord_point (h0 t x), ← hF, (F.stage t).symm_apply_apply, point_coord]
      right_inv := fun t x => by
        rw [coord_point (h0' t x), ← hF, (F.stage t).apply_symm_apply, point_coord]
      zero := fun x => by rw [slide_of_zero, point_coord]
      boundary := fun t x hx => by
        have : ∀ᶠ y in 𝓝 x, (1 + t ^ 2) * coord y < 1 :=
          (continuous_const.mul contMDiff_coord.continuous).continuousAt.eventually_lt_const
            (by rw [Pi.mul_apply, coord_eq_zero hx]; simp)
        filter_upwards [this] with y hy
        rw [slide_of_le hy.le, point_coord, id] }
  refine ⟨T, fun h => ?_⟩
  have h1 : ∀ᶠ x in 𝓝 (point 0), ∀ t, T.toFun t x = x :=
    eventually_nhdsSet_iff_forall.1 h _ isBoundaryPoint_point_zero
  have h2 : Filter.Tendsto (fun t : ℝ => point (2 / (1 + t ^ 2))) Filter.atTop (𝓝 (point 0)) := by
    have hc : Continuous point := (𝓡∂ 1).continuous_symm.comp contDiff_single.continuous
    refine (hc.tendsto 0).comp (Filter.Tendsto.div_atTop tendsto_const_nhds ?_)
    exact Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero)
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and (Filter.eventually_gt_atTop 0)).exists
  have hp : (0 : ℝ) ≤ 2 / (1 + t ^ 2) := by positivity
  have h3 := congrArg coord (ht t)
  change coord (point (slide t (coord (point (2 / (1 + t ^ 2)))))) = _ at h3
  rw [coord_point (h0 t _), coord_point hp,
    slide_of_eq (mul_div_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0))] at h3
  exact (pow_pos ht0 2).ne' (by linarith)

end

end Published2.Links.Manifold
