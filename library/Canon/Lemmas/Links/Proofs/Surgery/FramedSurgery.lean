/-
Surgery on framed links: the two definitions agree.
-/
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Surgery on framed links in two descriptions

Surgery on a framed link of an oriented 3-manifold is a relation in two places of the library.
`Canon.IsFramedSurgery` gives the link by open solid tori `τ i : S¹ × ℂ → M`, and
`Clasper.IsFramedSurgery` by closed solid tori `κ i : ℝ × ℂ → M`, used for `‖w‖ ≤ 1` and of period
`2π` in the angle; in both the components are the cores and the framing is that of the parallels.
Either kind of link gives the other: the closed solid tori in the `τ i` are
`Canon.solidTorusCover (τ i)`, and the open solid tori in the `κ i`, stretched to `S¹ × ℂ`, are
`openTube (κ i)`. This file shows that both have the same results of surgery, on every manifold
without boundary and for the same orientations.

On a manifold with boundary `Canon.IsFramedSurgery` asks in addition that the map which presents
the result is open at the boundary points, and nothing else; an example shows that without this
condition there are more results.

## Main results

* `Published.Links.FramedSurgery.isFramedSurgery_iff`: the results agree for open solid tori.
* `Published.Links.FramedSurgery.exists_isFramedSurgery_iff`: they agree for closed solid tori.
* `Published.Links.FramedSurgery.exists_isFramedSurgeryGluing_iff`: on every manifold, with or
  without boundary, the maps which present the results differ by the openness condition only.
* `Published.Links.FramedSurgery.isFramedSurgery_wrap_and_not`: the condition cannot be dropped.
-/

noncomputable section

open Module Set Topology Metric Filter
open scoped Manifold ContDiff

namespace Published.Links.FramedSurgery

open Canon (solidTorusCover coreCircle exchangeCircles IsFramedLinkTubes IsFramedSurgeryGluing)
open Clasper (IsFramedTubes)
open Clasper.GraphClasper (tubeCores)

/-- The orientation of `ℝ × ℂ` by the line followed by the plane. -/
abbrev stdRC : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

section Coordinates

/-- The coordinates `(v₀, v₁ + i v₂)` carry the standard orientation of space to that of
`ℝ × ℂ`. -/
theorem preservesOrientationAt_splitEquiv (v : EuclideanSpace ℝ (Fin 3)) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 3) stdRC.toOther
      Canon.UnknotTube.splitEquiv v := by
  refine Canon.preservesOrientationAt_of_isPositiveFrame_single
    (h := Manifold3.finrank_real_prod_complex) ?_
  have hstd : Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex
      (Manifold3.realComplexBasis.reindex
        (finCongr Manifold3.finrank_real_prod_complex.symm)) := by
    rw [Manifold3.stdOrientationRealComplex_eq]
    exact Canon.isPositiveFrame_orientation_self _
  refine (congrArg (Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex)
    (funext fun k => ?_)).mpr hstd
  have hd : Canon.differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Canon.UnknotTube.splitEquiv v =
      (Canon.UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ) :=
    (Canon.UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt
      |>.hasMFDerivAt.mfderiv
  rw [hd]
  simp only [Basis.reindex_apply, finCongr_symm, finCongr_apply]
  generalize Fin.cast _ k = j
  fin_cases j <;>
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Complex.ext_iff, Canon.UnknotTube.splitEquiv]

/-- The exchange of the two circles of a punctured solid torus, in the coordinates of `ℝ × ℂ` near
`(0, 1 / 2)` and with one of the angles run backwards: `(s, v) ↦ (arg v, |v| exp (-i s))`. -/
def swap (q : ℝ × ℂ) : ℝ × ℂ :=
  ((Complex.log q.2).im, Complex.exp (((Complex.log q.2).re : ℂ) - (q.1 : ℂ) * Complex.I))

/-- The exchange of the two circles, with one angle run backwards, has positive Jacobian. -/
theorem exists_hasFDerivAt_swap : ∃ D : ℝ × ℂ →L[ℝ] ℝ × ℂ,
    HasFDerivAt swap D ((0 : ℝ), ((1 / 2 : ℝ) : ℂ)) ∧ 0 < D.det := by
  set q₀ : ℝ × ℂ := ((0 : ℝ), ((1 / 2 : ℝ) : ℂ)) with hq₀
  have hlog : HasFDerivAt (fun q : ℝ × ℂ => Complex.log q.2)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) q₀ := by
    have h : HasFDerivAt Complex.log _ q₀.2 :=
      (Complex.hasStrictDerivAt_log (x := q₀.2) (by simp [hq₀, Complex.slitPlane])).hasDerivAt
        |>.hasFDerivAt |>.restrictScalars ℝ
    refine (h.comp q₀ hasFDerivAt_snd).congr_fderiv ?_
    ext v <;> simp [hq₀, mul_comm]
  have him := Complex.imCLM.hasFDerivAt.comp q₀ hlog
  have hre := Complex.ofRealCLM.hasFDerivAt.comp q₀ (Complex.reCLM.hasFDerivAt.comp q₀ hlog)
  have hs : HasFDerivAt (fun q : ℝ × ℂ => (q.1 : ℂ) * Complex.I)
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I) q₀ :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight
      Complex.I).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun v => by simp)
  have h : HasFDerivAt swap _ q₀ := him.prodMk (hre.sub hs).cexp
  refine ⟨_, h, ?_⟩
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hq₀]
  rw [Complex.exp_ofReal_re]
  positivity

end Coordinates

section Radial

/-- The radial map of the plane which multiplies a complex number by a factor that depends on its
norm. -/
def radial (c : ℝ → ℝ) (w : ℂ) : ℂ := (c ‖w‖ : ℂ) * w

/-- The radial map with factor `c` embeds the open unit disc smoothly in the plane and keeps the
arguments. -/
structure IsRadialChart (c : ℝ → ℝ) : Prop where
  /-- The factor is positive on the unit disc. -/
  pos : ∀ r, 0 ≤ r → r < 1 → 0 < c r
  /-- The map is a local diffeomorphism of the open unit disc. -/
  isLocalDiffeomorphAt : ∀ w : ℂ, ‖w‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (radial c) w
  /-- The map is injective on the open unit disc. -/
  injOn : InjOn (radial c) (ball 0 1)

/-- The identity is a radial chart. -/
theorem isRadialChart_one : IsRadialChart fun _ => 1 where
  pos _ _ _ := one_pos
  isLocalDiffeomorphAt w _ := by
    rw [show radial (fun _ => 1) = id from funext fun w => by simp [radial]]
    exact (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w
  injOn := fun _ _ _ _ h => by simpa [radial] using h

/-- The factor of the radial map of the open unit disc onto the plane. -/
def discFactor (r : ℝ) : ℝ := (√(1 - r ^ 2))⁻¹

/-- The radial map with factor `discFactor` is the inverse of the standard map of the plane onto
the open unit disc. -/
theorem radial_discFactor (w : ℂ) :
    radial discFactor w = OpenPartialHomeomorph.univUnitBall.symm w := by
  simp [radial, discFactor, OpenPartialHomeomorph.univUnitBall_symm_apply, Complex.real_smul]

/-- The map of the open unit disc onto the plane is a radial chart. -/
theorem isRadialChart_discFactor : IsRadialChart discFactor where
  pos r h0 h1 := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    exact inv_pos.2 (Real.sqrt_pos.2 this)
  isLocalDiffeomorphAt w hw := by
    rw [show radial discFactor = OpenPartialHomeomorph.univUnitBall.symm from
      funext radial_discFactor]
    refine ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.symm.toPartialEquiv
              open_source := OpenPartialHomeomorph.univUnitBall.symm.open_source
              open_target := OpenPartialHomeomorph.univUnitBall.symm.open_target
              contMDiffOn_toFun :=
                OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn
              contMDiffOn_invFun :=
                OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn },
      mem_ball_zero_iff.2 hw, fun _ _ => rfl⟩
  injOn := by
    rw [show radial discFactor = OpenPartialHomeomorph.univUnitBall.symm from
      funext radial_discFactor]
    exact OpenPartialHomeomorph.univUnitBall.symm.injOn

end Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' N} {ι : Type*}

section Tubes

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- A local diffeomorphism of the open solid torus, read on `ℝ × ℂ`, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_solidTorusCover {τ : Circle × ℂ → M}
    (h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ) (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (solidTorusCover τ) q :=
  (Canon.SolidTorus.isLocalDiffeomorph_cover q).comp J M (h _)

/-- An oriented tube, read on `ℝ × ℂ`, preserves orientation. -/
theorem preservesAt_solidTorusCover {K : Set M} {τ : Circle × ℂ → M}
    (h : Canon.IsOrientedTube o.toOther K τ) (q : ℝ × ℂ) :
    stdRC.PreservesAt o (solidTorusCover τ) q := by
  have hq : Canon.UnknotTube.splitEquiv (Canon.UnknotTube.splitEquiv.symm q) = q :=
    Canon.UnknotTube.splitEquiv.apply_symm_apply q
  have h1 := (preservesOrientationAt_splitEquiv (Canon.UnknotTube.splitEquiv.symm q)).of_comp_right
    (g := solidTorusCover τ) (o'' := o.toOther) (h.preservesOrientationAt_coord _)
    ((isLocalDiffeomorphAt_solidTorusCover h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((Canon.UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
      |>.differentiableAt.mdifferentiableAt)
  rw [hq] at h1
  exact (stdRC.preservesAt_iff_other o _ _).2 h1

/-- An injective local diffeomorphism of the open solid torus which, read on `ℝ × ℂ`, preserves
orientation is an oriented tube. -/
theorem isOrientedTube_of_preservesAt {τ : Circle × ℂ → M} (hinj : Function.Injective τ)
    (hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ)
    (hor : ∀ q, stdRC.PreservesAt o (solidTorusCover τ) q) :
    Canon.IsOrientedTube o.toOther (coreCircle τ) τ where
  isOpenEmbedding := .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj
    hloc.isOpenMap
  isLocalDiffeomorph := hloc
  range_core := rfl
  orientation v := by
    have h1 : Canon.PreservesOrientationAt stdRC.toOther o.toOther (solidTorusCover τ)
        (Canon.UnknotTube.splitEquiv v) := (stdRC.preservesAt_iff_other o _ _).1 (hor _)
    obtain ⟨hd, h⟩ := Canon.PreservesOrientationAt.comp h1 (preservesOrientationAt_splitEquiv v)
      ((isLocalDiffeomorphAt_solidTorusCover hloc _).mdifferentiableAt (by simp))
      ((Canon.UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
        |>.differentiableAt.mdifferentiableAt)
    refine ⟨hd.trans finrank_euclideanSpace_fin, (h fun i =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_⟩
    show Canon.IsPositiveFrame (Canon.euclideanOrientation 3) _
    convert Canon.isPositiveFrame_orientation_self
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
    all_goals first | rfl | (funext i; simp)

/-- A framed link given by open solid tori `S¹ × ℂ` is given by the closed solid tori in them:
read on `ℝ × ℂ`, the tubes of an `IsFramedLinkTubes` form an `IsFramedTubes`. -/
theorem isFramedTubes_solidTorusCover {τ : ι → Circle × ℂ → M}
    (h : IsFramedLinkTubes o.toOther τ) : IsFramedTubes o fun i => solidTorusCover (τ i) := by
  refine ⟨h.finite, fun i q _ => (isLocalDiffeomorphAt_solidTorusCover
    (h.tube i).isLocalDiffeomorph q).contMDiffAt.contMDiffWithinAt,
    fun i q _ => preservesAt_solidTorusCover (h.tube i) q, fun i j q _ q' _ => ⟨fun e => ?_, ?_⟩⟩
  · obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
    have hp := (h.tube i).isOpenEmbedding.injective e
    exact ⟨rfl, (Prod.ext_iff.1 hp).2, (Canon.circleExp_eq_iff_cexp _ _).1 (Prod.ext_iff.1 hp).1⟩
  · rintro ⟨rfl, h2, he⟩
    exact congrArg (τ i) (Prod.ext ((Canon.circleExp_eq_iff_cexp _ _).2 he) h2)

/-- The open solid torus `‖w‖ < 1` of a map of `ℝ × ℂ` which is periodic in the angle, stretched
to `S¹ × ℂ`. -/
def openTube (κ : ℝ × ℂ → M) (p : Circle × ℂ) : M :=
  κ (Complex.arg (p.1 : ℂ), OpenPartialHomeomorph.univUnitBall p.2)

/-- The standard map of the plane onto the open unit disc is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univUnitBall :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) := fun w =>
  ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
     open_source := OpenPartialHomeomorph.univUnitBall.open_source
     open_target := OpenPartialHomeomorph.univUnitBall.open_target
     contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
     contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
    mem_univ w, fun _ _ => rfl⟩

/-- The map of `ℝ × ℂ` which keeps the line and shrinks the plane to the open unit disc. -/
def shrink (q : ℝ × ℂ) : ℝ × ℂ := (q.1, OpenPartialHomeomorph.univUnitBall q.2)

/-- Shrinking the plane to the open unit disc is a local diffeomorphism of `ℝ × ℂ`. -/
theorem isLocalDiffeomorph_shrink :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ shrink := fun q => by
  have h := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1).prodMap
    (isLocalDiffeomorph_univUnitBall q.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- Shrinking the plane to the open unit disc preserves orientation. -/
theorem preservesAt_shrink (q : ℝ × ℂ) : stdRC.PreservesAt stdRC shrink q := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun x _ => isLocalDiffeomorph_shrink x)
    (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ q)
  have hn : ContDiff ℝ 1 fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity).inv
      fun w => by positivity
  have hd : HasFDerivAt (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (.id ℝ ℂ) 0 :=
    (((hn.differentiable one_ne_zero 0).hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv
      (by ext; simp)).congr_of_eventuallyEq
        (.of_forall fun w => by simp [OpenPartialHomeomorph.univUnitBall_apply])
  have h : HasFDerivAt shrink (.id ℝ (ℝ × ℂ)) 0 :=
    (hasFDerivAt_fst.prodMk ((show HasFDerivAt _ _ (0 : ℝ × ℂ).2 from hd).comp
      (0 : ℝ × ℂ) hasFDerivAt_snd)).congr_fderiv (by ext <;> simp)
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [h.fderiv]
  simp [ContinuousLinearMap.det]

/-- A framed link given by closed solid tori is given by the open solid tori in them: the open
solid tori of an `IsFramedTubes`, stretched to `S¹ × ℂ`, form an `IsFramedLinkTubes`. -/
theorem isFramedLinkTubes_openTube {κ : ι → ℝ × ℂ → M} (h : IsFramedTubes o κ) :
    IsFramedLinkTubes o.toOther fun i => openTube (κ i) := by
  have hball : ∀ w : ℂ, ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 := fun w =>
    mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hcover : ∀ i, solidTorusCover (openTube (κ i)) = κ i ∘ shrink := fun i => funext fun q =>
    (h.apply_eq_iff (hball _).le (hball _).le).2 ⟨rfl, rfl,
      (Canon.circleExp_eq_iff_cexp _ _).1 (Circle.exp_arg _)⟩
  have hκ : ∀ i (q : ℝ × ℂ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (κ i) (shrink q) := fun i q => by
    have hq : shrink q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
      ⟨mem_univ _, mem_ball_zero_iff.2 (hball q.2)⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.1 i _ hq))
    filter_upwards [hopen.mem_nhds hq] with y hy
    exact (h.2.1 i).contMDiffAt (mem_of_superset (hopen.mem_nhds hy)
      (prod_mono subset_rfl ball_subset_closedBall))
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (openTube (κ i)) := fun i p => by
    obtain ⟨q, rfl⟩ := Canon.SolidTorus.surjective_cover p
    refine Manifold.isLocalDiffeomorphAt_of_comp_right
      (Canon.SolidTorus.isLocalDiffeomorph_cover q) ?_
    exact (congrArg (fun f => IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ f q) (hcover i)).mpr
      ((isLocalDiffeomorph_shrink q).comp J M (hκ i q))
  have hdisj : ∀ i j p q, openTube (κ i) p = openTube (κ j) q → i = j ∧ p = q := by
    intro i j p q e
    obtain ⟨hij, h2, h1⟩ := (h.apply_eq_iff (hball _).le (hball _).le).1 e
    refine ⟨hij, Prod.ext ?_ (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      h2)⟩
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1, Canon.circleExp_eq_iff_cexp]
    exact h1
  refine ⟨fun i => isOrientedTube_of_preservesAt (fun p q e => (hdisj i i p q e).2) (hloc i)
    fun q => ?_, fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      hij (hdisj i j p q (hp.trans hq.symm)).1, h.1⟩
  rw [hcover]
  exact Manifold.Orientation.PreservesAt.comp
    (h.2.2.1 i _ ⟨mem_univ _, mem_ball_zero_iff.2 (hball q.2)⟩) (preservesAt_shrink q)
    ((hκ i q).mdifferentiableAt (by simp)) ((isLocalDiffeomorph_shrink q).mdifferentiableAt
      (by simp))

end Tubes

section Gluing

variable {c : ℝ → ℝ} {κ : ι → ℝ × ℂ → M} {τ : ι → Circle × ℂ → M}

/-- A radial map keeps the origin. -/
theorem radial_zero : radial c 0 = 0 := by simp [radial]

/-- A radial chart vanishes at the origin only. -/
theorem radial_ne_zero (hc : IsRadialChart c) {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) :
    radial c w ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (hc.pos _ (norm_nonneg w) hw).ne') h0

/-- A radial map keeps the angle. -/
theorem radial_mul_exp (r φ : ℝ) (hr : 0 ≤ r) :
    radial c ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      ((c r * r : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  simp [radial, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr, mul_assoc]

omit [TopologicalSpace M] in
/-- The cores of the solid tori read through a radial chart. -/
theorem tubeCores_eq (hκτ : ∀ i t w, ‖w‖ < 1 → κ i (t, w) = τ i (Circle.exp t, radial c w)) :
    tubeCores κ = ⋃ i, coreCircle (τ i) := by
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨Circle.exp t, by simp only [hκτ i t 0 (by simp), radial_zero]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨Complex.arg (z : ℂ), by simp only [hκτ i _ 0 (by simp), radial_zero, Circle.exp_arg]⟩

/-- Near a point of a punctured tube the cores of the tubes can be left out. -/
theorem compl_cores_mem_nhds (hτ : IsFramedLinkTubes o.toOther τ) (i : ι) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) : (⋃ j, coreCircle (τ j))ᶜ ∈ 𝓝 (τ i p) := by
  refine mem_of_superset ((hτ.tube i).isOpenEmbedding.isOpenMap.image_mem_nhds
    ((isOpen_ne.preimage continuous_snd).mem_nhds hp)) ?_
  rintro _ ⟨q, hq, rfl⟩ hm
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hτ.disjoint hij) ⟨q, rfl⟩ ⟨_, hz⟩
  exact hq (congrArg Prod.snd ((hτ.tube i).isOpenEmbedding.injective hz)).symm

/-- The new solid tori of a gluing, read through a radial chart on `ℝ × ℂ` and run backwards. -/
def newTube (c : ℝ → ℝ) (σ : Circle × ℂ → N) (q : ℝ × ℂ) : N :=
  σ (Circle.exp (-q.1), radial c q.2)

/-- The change of coordinates between a new solid torus on the circle and the same one read on
`ℝ × ℂ` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turn (hc : IsRadialChart c) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : ℝ × ℂ => (Circle.exp (-q.1), radial c q.2)) q := by
  have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) q.1 :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph q.1
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (Prod.map (fun t : ℝ => -t) (radial c)) q := by
    have h := hn.prodMap (hc.isLocalDiffeomorphAt q.2 hq)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  exact h.comp _ _ (Canon.SolidTorus.isLocalDiffeomorph_cover _)

/-- A point of a new solid torus off its core is the image of a point of the old one. -/
theorem newTube_eq {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) (i : ι) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) : σ i p = ψ (τ i (exchangeCircles p)) := by
  rw [g.gluing i (exchangeCircles p).1 _ (Canon.exchangeCircles_snd_ne_zero hp), Prod.mk.eta,
    Canon.exchangeCircles_exchangeCircles hp]

/-- The new solid tori of a gluing are embedded and disjoint. -/
theorem eq_of_newTube_eq {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) {i j : ι} {p q : Circle × ℂ}
    (e : σ i p = σ j q) : i = j ∧ p = q := by
  have hoff : ∀ k {r : Circle × ℂ}, r.2 ≠ 0 →
      τ k (exchangeCircles r) ∈ (⋃ l, coreCircle (τ l))ᶜ := fun k r hr =>
    mem_of_mem_nhds (compl_cores_mem_nhds g.link k (Canon.exchangeCircles_snd_ne_zero hr))
  have hcore : ∀ k {r : Circle × ℂ}, r.2 = 0 → σ k r ∈ coreCircle (σ k) := fun k r hr =>
    ⟨r.1, congrArg (σ k) (Prod.ext rfl hr.symm)⟩
  have hne : ∀ k l {r s : Circle × ℂ}, r.2 = 0 → s.2 ≠ 0 → σ k r ≠ σ l s := fun k l r s hr hs h =>
    g.image_compl.subset ⟨_, hoff l hs, (newTube_eq g l hs).symm⟩
      (h ▸ mem_iUnion.2 ⟨k, hcore k hr⟩)
  suffices i = j by
    subst this
    exact ⟨rfl, (g.newTube_isOpenEmbedding i).injective e⟩
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
  · by_contra hij
    exact disjoint_left.1 (g.newTube_disjoint hij) (hcore i hp) (e ▸ hcore j hq)
  · exact absurd e (hne i j hp hq)
  · exact absurd e.symm (hne j i hq hp)
  · rw [newTube_eq g i hp, newTube_eq g j hq] at e
    by_contra hij
    exact disjoint_left.1 (g.link.disjoint hij) (mem_range_self _)
      ⟨_, (g.injOn (hoff i hp) (hoff j hq) e).symm⟩

/-- A gluing of surgery on a framed link presents a surgery along closed solid tori in its tubes,
with the same map. -/
theorem isFramedSurgery_of_gluing (hc : IsRadialChart c) (hκ : IsFramedTubes o κ)
    (hκτ : ∀ i t w, ‖w‖ < 1 → κ i (t, w) = τ i (Circle.exp t, radial c w))
    {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) :
    Clasper.IsFramedSurgery o κ o' ψ fun i => newTube c (σ i) := by
  have hlt : ∀ {q : ℝ × ℂ}, q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 → ‖q.2‖ < 1 := fun hq =>
    mem_ball_zero_iff.1 hq.2
  have hloc : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J' ∞ (newTube c (σ i)) q := fun i q hq =>
    (isLocalDiffeomorphAt_turn hc (hlt hq)).comp J' N (g.newTube_isLocalDiffeomorph i _)
  have hor : ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ, o.PreservesAt o' ψ p := fun p hp =>
    (o.preservesAt_iff_other o' ψ p).2 (g.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))
  have hglue : ∀ i (t φ r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      ψ (κ i (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        newTube c (σ i) (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    intro i t φ r hr
    have hr' : 0 < c r * r := mul_pos (hc.pos r hr.1.le hr.2) hr.1
    rw [hκτ i t _ (by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2),
      newTube, radial_mul_exp _ _ hr.1.le, radial_mul_exp _ _ hr.1.le,
      g.gluing i _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') (Complex.exp_ne_zero _)),
      Canon.exchangeCircles_exp _ _ _ hr', neg_neg]
  refine ⟨hκ, ?_⟩
  rw [Clasper.IsTubeRegluing, tubeCores_eq hκτ]
  refine ⟨g.contMDiffOn, g.injOn, hor, fun i q hq => (hloc i q hq).contMDiffAt.contMDiffWithinAt,
    fun i q hq => ?_, fun i j q hq q' hq' => ⟨fun e => ?_, ?_⟩, fun i s => ?_, ?_, hglue⟩
  · -- near one point the new solid torus is the old one with the two circles exchanged
    set q₀ : ℝ × ℂ := ((0 : ℝ), ((1 / 2 : ℝ) : ℂ)) with hq₀
    have hn : ‖q₀.2‖ < 1 := by simp [hq₀]; norm_num
    have h0 : q₀.2 ≠ 0 := by simp [hq₀]
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected) (hloc i)
      (x₀ := q₀) ⟨mem_univ _, mem_ball_zero_iff.2 hn⟩ ?_ hq
    have hswap : ∀ q : ℝ × ℂ, q.2 ≠ 0 → swap q =
        (Complex.arg q.2, (‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)) := by
      intro q hq
      refine Prod.ext (Complex.log_im _) ?_
      simp only [swap]
      rw [sub_eq_add_neg, Complex.exp_add, Complex.log_re, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.2 hq)]
      push_cast
      ring_nf
    have hs1 : ‖(swap q₀).2‖ < 1 := by
      rw [hswap q₀ h0, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_norm]
      exact hn
    have hs0 : (swap q₀).2 ≠ 0 := Complex.exp_ne_zero _
    have hsmem : swap q₀ ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
      ⟨mem_univ _, mem_ball_zero_iff.2 hs1⟩
    have hnhds : (⋃ j, coreCircle (τ j))ᶜ ∈ 𝓝 (κ i (swap q₀)) := by
      rw [show κ i (swap q₀) = _ from hκτ i _ _ hs1]
      exact compl_cores_mem_nhds g.link i (radial_ne_zero hc hs1 hs0)
    obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_swap
    have p1 : stdRC.PreservesAt stdRC swap q₀ :=
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hD.fderiv ▸ hdet)
    have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) swap q₀ :=
      hD.differentiableAt.mdifferentiableAt
    have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) J (κ i) (swap q₀) :=
      ((hκ.2.1 i).contMDiffAt (mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds hsmem)
        (prod_mono subset_rfl ball_subset_closedBall))).mdifferentiableAt (by simp)
    have d3 : MDifferentiableAt J J' ψ (κ i (swap q₀)) :=
      (g.contMDiffOn.contMDiffAt hnhds).mdifferentiableAt (by simp)
    refine (Manifold.Orientation.PreservesAt.comp (g := ψ) (f := κ i ∘ swap)
      (hor _ (mem_of_mem_nhds hnhds)) (Manifold.Orientation.PreservesAt.comp
        (hκ.2.2.1 i _ hsmem) p1 d2 d1) d3 (d2.comp q₀ d1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
      (show q₀ ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 from ⟨mem_univ _, mem_ball_zero_iff.2 hn⟩),
      (isOpen_ne.preimage continuous_snd).mem_nhds h0] with q hq1 hq0
    have h := hglue i (Complex.arg q.2) (-q.1) ‖q.2‖ ⟨norm_pos_iff.2 hq0, hlt hq1⟩
    rw [neg_neg, Complex.norm_mul_exp_arg_mul_I, ← hswap q hq0] at h
    exact h
  · obtain ⟨hij, h⟩ := eq_of_newTube_eq g e
    refine ⟨hij, hc.injOn hq.2 hq'.2 (Prod.ext_iff.1 h).2, (Canon.circleExp_eq_iff_cexp _ _).1 ?_⟩
    simpa using (Prod.ext_iff.1 h).1
  · rintro ⟨rfl, h2, he⟩
    rw [newTube, newTube, h2, Circle.exp_neg, Circle.exp_neg,
      (Canon.circleExp_eq_iff_cexp _ _).2 he]
  · rw [g.image_compl]
    exact fun hn => hn (mem_iUnion.2 ⟨i, Circle.exp (-s), by simp [newTube, radial_zero]⟩)
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ ⋃ i, coreCircle (σ i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0),
        ⟨mem_univ _, mem_ball_self one_pos⟩, by simp [newTube, radial_zero, Circle.exp_arg]⟩)
    · exact Or.inl (g.image_compl ▸ hy)

/-- The new solid tori of a surgery along closed solid tori in the tubes of a framed link,
extended to `S¹ × ℂ`. -/
def extendedTube (τ : ι → Circle × ℂ → M) (f : M → N) (ν : ι → ℝ × ℂ → N) (i : ι)
    (p : Circle × ℂ) : N :=
  open Classical in
  if p.2 = 0 then ν i (-Complex.arg (p.1 : ℂ), 0) else f (τ i (exchangeCircles p))

/-- A surgery along closed solid tori in the tubes of a framed link is a gluing of surgery on the
link, with the same map, if this map is open at the boundary points. -/
theorem isFramedSurgeryGluing_extendedTube (hc : IsRadialChart c)
    (hτ : IsFramedLinkTubes o.toOther τ)
    (hκτ : ∀ i t w, ‖w‖ < 1 → κ i (t, w) = τ i (Circle.exp t, radial c w))
    {f : M → N} {ν : ι → ℝ × ℂ → N} (h : Clasper.IsFramedSurgery o κ o' f ν)
    (hb : ∀ p ∉ tubeCores κ, J.IsBoundaryPoint p → 𝓝 (f p) ≤ (𝓝 p).map f) :
    IsFramedSurgeryGluing o.toOther o'.toOther τ (extendedTube τ f ν) f := by
  have himg := h.image_compl_tubeCores_eq
  obtain ⟨-, hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hglue⟩ := h
  rw [tubeCores_eq hκτ] at himg hf hinj hor hcore hcover hb
  have hball : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hoff : ∀ i {p : Circle × ℂ}, p.2 ≠ 0 →
      extendedTube τ f ν i p = f (τ i (exchangeCircles p)) := fun i p hp => if_neg hp
  have hon : ∀ i (z : Circle), extendedTube τ f ν i (z, 0) = ν i (-Complex.arg (z : ℂ), 0) :=
    fun i z => if_pos rfl
  have hmem : ∀ i {p : Circle × ℂ}, p.2 ≠ 0 →
      τ i (exchangeCircles p) ∈ (⋃ j, coreCircle (τ j))ᶜ := fun i p hp =>
    mem_of_mem_nhds (compl_cores_mem_nhds hτ i (Canon.exchangeCircles_snd_ne_zero hp))
  have hcoreν : ∀ i (z : Circle) (s : ℝ), Circle.exp (-s) = z →
      ν i (-Complex.arg (z : ℂ), 0) = ν i (s, 0) := by
    rintro i z s rfl
    refine (hνinj i i _ ⟨mem_univ _, mem_ball_self one_pos⟩ _
      ⟨mem_univ _, mem_ball_self one_pos⟩).2 ⟨rfl, rfl, (Canon.circleExp_eq_iff_cexp _ _).1 ?_⟩
    simp only [Circle.exp_neg, Circle.exp_arg, inv_inv]
  -- on the open solid torus `‖v‖ < 1` the extended tube is the given one
  have hread : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 →
      extendedTube τ f ν i (Circle.exp (-q.1), radial c q.2) = ν i q := by
    rintro i ⟨s, v⟩ hv
    by_cases hv0 : v = 0
    · subst hv0
      rw [radial_zero, hon]
      exact hcoreν i _ s rfl
    · have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, hv⟩
      have h1 := hglue i (Complex.arg v) (-s) ‖v‖ hr
      have h2 := radial_mul_exp (c := c) ‖v‖ (Complex.arg v) hr.1.le
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h1
      rw [Complex.norm_mul_exp_arg_mul_I] at h2
      rw [hoff i (radial_ne_zero hc hv hv0), ← h1, hκτ i _ _ (by simpa [Complex.norm_exp] using hv),
        radial_mul_exp _ _ hr.1.le]
      simp only [h2]
      rw [Canon.exchangeCircles_exp _ _ _ (mul_pos (hc.pos _ hr.1.le hr.2) hr.1)]
  -- the extended tube is a local diffeomorphism
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J' ∞ (extendedTube τ f ν i) := by
    intro i p
    by_cases hp : p.2 = 0
    · have hq : ‖((-Complex.arg (p.1 : ℂ), 0) : ℝ × ℂ).2‖ < 1 := by simp
      have hq' : ((-Complex.arg (p.1 : ℂ), 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
        ⟨mem_univ _, mem_ball_self one_pos⟩
      have hν' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J' ∞ (ν i) (-Complex.arg (p.1 : ℂ), 0) := by
        refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint ?_
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hνor i _ hq'))
        filter_upwards [hball.mem_nhds hq'] with y hy
        exact (hν i).contMDiffAt (hball.mem_nhds hy)
      have := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_turn hc hq)
        hν' (ψ := extendedTube τ f ν i) (by
          filter_upwards [hball.mem_nhds hq'] with y hy
          exact hread i y (mem_ball_zero_iff.1 hy.2))
      rwa [show (Circle.exp (-(-Complex.arg (p.1 : ℂ), (0 : ℂ)).1),
        radial c (-Complex.arg (p.1 : ℂ), (0 : ℂ)).2) = p from
          Prod.ext (by simp [Circle.exp_arg]) (by simp [radial_zero, hp])] at this
    · have hτi := (hτ.tube i).isLocalDiffeomorph (exchangeCircles p)
      have hnhds := compl_cores_mem_nhds hτ i (Canon.exchangeCircles_snd_ne_zero hp)
      have hf' : IsLocalDiffeomorphAt J J' ∞ f (τ i (exchangeCircles p)) := by
        refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          ((hτi.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) ?_
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor _ (hmem i hp)))
        filter_upwards [eventually_mem_nhds_iff.2 hnhds] with y hy
        exact hf.contMDiffAt hy
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((Canon.isLocalDiffeomorphAt_exchangeCircles hp).comp J M hτi).comp J' N hf') ?_
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with y hy
      exact (hoff i hy).symm
  have hzero : ∀ i {p : Circle × ℂ}, p.2 = 0 →
      extendedTube τ f ν i p = ν i (-Complex.arg (p.1 : ℂ), 0) := fun i p hp => if_pos hp
  have hcoreinj : ∀ i j {p q : Circle × ℂ}, p.2 = 0 → q.2 = 0 →
      extendedTube τ f ν i p = extendedTube τ f ν j q → i = j ∧ p = q := by
    intro i j p q hp hq e
    rw [hzero i hp, hzero j hq] at e
    obtain ⟨hij, -, h1⟩ := (hνinj i j _ ⟨mem_univ _, mem_ball_self one_pos⟩ _
      ⟨mem_univ _, mem_ball_self one_pos⟩).1 e
    refine ⟨hij, Prod.ext ?_ (hp.trans hq.symm)⟩
    have h2 := (Canon.circleExp_eq_iff_cexp _ _).2 h1
    simpa only [Circle.exp_neg, Circle.exp_arg, inv_inj] using h2
  have hinjσ : ∀ i, Function.Injective (extendedTube τ f ν i) := by
    intro i p q e
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
    · exact (hcoreinj i i hp hq e).2
    · rw [hzero i hp, hoff i hq] at e
      exact absurd ⟨_, hmem i hq, e.symm⟩ (hcore i _)
    · rw [hoff i hp, hzero i hq] at e
      exact absurd ⟨_, hmem i hp, e⟩ (hcore i _)
    · rw [hoff i hp, hoff i hq] at e
      rw [← Canon.exchangeCircles_exchangeCircles hp, ← Canon.exchangeCircles_exchangeCircles hq,
        (hτ.tube i).isOpenEmbedding.injective (hinj (hmem i hp) (hmem i hq) e)]
  have hcores : tubeCores ν = ⋃ i, coreCircle (extendedTube τ f ν i) := by
    refine iUnion_congr fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨Circle.exp (-s), (hon i _).trans (hcoreν i _ s rfl)⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, (hon i z).symm⟩
  exact
    { link := hτ
      newTube_isOpenEmbedding := fun i => .of_continuous_injective_isOpenMap
        (hloc i).contMDiff.continuous (hinjσ i) (hloc i).isOpenMap
      newTube_isLocalDiffeomorph := hloc
      newTube_disjoint := fun i j hij => disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        hij (hcoreinj i j rfl rfl (hp.trans hq.symm)).1
      contMDiffOn := hf
      injOn := hinj
      image_compl := himg.trans (congrArg _ hcores)
      orientation := fun p hp => (o.preservesAt_iff_other o' f p).1
        (hor p fun hm => (mem_iUnion.1 hm).elim hp)
      gluing := fun i z x hx => by
        rw [hoff i (Canon.exchangeCircles_snd_ne_zero hx),
          Canon.exchangeCircles_exchangeCircles hx]
      nhds_le_map := fun p hp => hb p fun hm => (mem_iUnion.1 hm).elim hp }

end Gluing

/-- The same map `f : M → N` presents `N` as the result of surgery on a framed link, given by open
solid tori `τ i` on `S¹ × ℂ`, in the sense of `Canon.IsFramedSurgeryGluing` and, for the closed
solid tori in them, in the sense of `Clasper.IsFramedSurgery`; at the boundary points of `M`, if
there are any, only the first asks that `f` is open. -/
theorem exists_isFramedSurgeryGluing_iff {τ : ι → Circle × ℂ → M} {f : M → N} :
    (∃ σ, IsFramedSurgeryGluing o.toOther o'.toOther τ σ f) ↔
      IsFramedLinkTubes o.toOther τ ∧
        (∃ ν, Clasper.IsFramedSurgery o (fun i => solidTorusCover (τ i)) o' f ν) ∧
        ∀ p, (∀ i, p ∉ coreCircle (τ i)) → J.IsBoundaryPoint p → 𝓝 (f p) ≤ (𝓝 p).map f := by
  have hread : ∀ i t w, ‖w‖ < 1 →
      solidTorusCover (τ i) (t, w) = τ i (Circle.exp t, radial (fun _ => 1) w) := fun i t w _ => by
    simp [solidTorusCover, radial]
  constructor
  · rintro ⟨σ, g⟩
    exact ⟨g.link, ⟨_, isFramedSurgery_of_gluing isRadialChart_one
      (isFramedTubes_solidTorusCover g.link) hread g⟩, g.nhds_le_map⟩
  · rintro ⟨hτ, ⟨ν, h⟩, hb⟩
    refine ⟨_, isFramedSurgeryGluing_extendedTube isRadialChart_one hτ hread h fun p hp => ?_⟩
    rw [tubeCores_eq hread] at hp
    exact hb p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)

/-- **Surgery on a framed link given by open solid tori.** In a manifold without boundary the
results of surgery `Canon.IsFramedSurgery` on the framed link with tubes `τ i : S¹ × ℂ → M` are the
results of surgery `Clasper.IsFramedSurgery` along the closed solid tori in these tubes. -/
theorem isFramedSurgery_iff [BoundarylessManifold J M] {τ : ι → Circle × ℂ → M} :
    Canon.IsFramedSurgery o.toOther o'.toOther τ ↔ IsFramedLinkTubes o.toOther τ ∧
      ∃ (f : M → N) (ν : ι → ℝ × ℂ → N),
        Clasper.IsFramedSurgery o (fun i => solidTorusCover (τ i)) o' f ν := by
  constructor
  · rintro ⟨σ, f, g⟩
    obtain ⟨hτ, ⟨ν, h⟩, -⟩ := exists_isFramedSurgeryGluing_iff.1 ⟨σ, g⟩
    exact ⟨hτ, f, ν, h⟩
  · rintro ⟨hτ, f, ν, h⟩
    obtain ⟨σ, g⟩ := exists_isFramedSurgeryGluing_iff.2
      ⟨hτ, ⟨ν, h⟩, fun p _ hp => absurd hp (Canon.not_isBoundaryPoint p)⟩
    exact ⟨σ, f, g⟩

/-- **Surgery on a framed link given by closed solid tori.** In a manifold without boundary the
results of surgery `Clasper.IsFramedSurgery` along the solid tori `κ i` are the results of surgery
`Canon.IsFramedSurgery` on the framed link whose tubes are the open solid tori in the `κ i`,
stretched to `S¹ × ℂ`. -/
theorem exists_isFramedSurgery_iff [BoundarylessManifold J M] {κ : ι → ℝ × ℂ → M} :
    (∃ (f : M → N) (ν : ι → ℝ × ℂ → N), Clasper.IsFramedSurgery o κ o' f ν) ↔
      IsFramedTubes o κ ∧ Canon.IsFramedSurgery o.toOther o'.toOther fun i => openTube (κ i) := by
  have hread : IsFramedTubes o κ → ∀ i t w, ‖w‖ < 1 →
      κ i (t, w) = openTube (κ i) (Circle.exp t, radial discFactor w) := fun hκ i t w hw => by
    rw [openTube, radial_discFactor,
      OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hw)]
    exact (hκ.apply_eq_iff hw.le hw.le).2
      ⟨rfl, rfl, ((Canon.circleExp_eq_iff_cexp _ _).1 (Circle.exp_arg _)).symm⟩
  constructor
  · rintro ⟨f, ν, h⟩
    exact ⟨h.1, _, f, isFramedSurgeryGluing_extendedTube isRadialChart_discFactor
      (isFramedLinkTubes_openTube h.1) (hread h.1) h
      fun p _ hp => absurd hp (Canon.not_isBoundaryPoint p)⟩
  · rintro ⟨hκ, σ, f, g⟩
    exact ⟨f, _, isFramedSurgery_of_gluing isRadialChart_discFactor hκ (hread hκ) g⟩

section Boundary

open Manifold (halfLineCoord halfLineMk)

/-- The map `t ↦ exp (2 π i t / (1 + t))` of the half line `[0, ∞)` to the circle. -/
def wrap (p : EuclideanHalfSpace 1) : Circle :=
  Circle.exp (2 * Real.pi * (halfLineCoord p / (1 + halfLineCoord p)))

/-- On a manifold with boundary the two notions differ: the half line wraps smoothly and
bijectively onto the circle, which makes the circle a result of surgery on the half line along the
empty link in the sense of `Clasper.IsFramedSurgery`, but not in the sense of
`Canon.IsFramedSurgery`. -/
theorem isFramedSurgery_wrap_and_not (κ : Empty → ℝ × ℂ → EuclideanHalfSpace 1)
    (ν : Empty → ℝ × ℂ → Circle) (τ : Empty → Circle × ℂ → EuclideanHalfSpace 1) :
    Clasper.IsFramedSurgery BordismB.halfLine κ Surface.circleOrientation wrap ν ∧
      ¬ Canon.IsFramedSurgery BordismB.halfLine.toOther Surface.circleOrientation.toOther τ := by
  have hpi := Real.two_pi_pos
  have hpos : ∀ p : EuclideanHalfSpace 1, 0 < 1 + halfLineCoord p := fun p => by
    linarith [Manifold.halfLineCoord_nonneg p]
  constructor
  · have hc : (tubeCores κ)ᶜ = univ := by simp [tubeCores]
    have hd : ∀ p : EuclideanHalfSpace 1, HasDerivAt (fun t : ℝ => 2 * Real.pi * (t / (1 + t)))
        (2 * Real.pi * (1 / (1 + halfLineCoord p) ^ 2)) (halfLineCoord p) := fun p => by
      have h := ((hasDerivAt_id (halfLineCoord p)).div
        ((hasDerivAt_id (halfLineCoord p)).const_add 1) (hpos p).ne').const_mul (2 * Real.pi)
      exact h.congr_deriv (by simp)
    have hs : ∀ p : EuclideanHalfSpace 1,
        ContDiffAt ℝ ∞ (fun t : ℝ => 2 * Real.pi * (t / (1 + t))) (halfLineCoord p) := fun p =>
      contDiffAt_const.mul (contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (hpos p).ne')
    have hsm : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ wrap := fun p =>
      (contMDiff_circleExp.contMDiffAt).comp p
        ((hs p).contMDiffAt.comp p Manifold.contMDiff_halfLineCoord.contMDiffAt)
    refine ⟨⟨inferInstance, nofun, nofun, nofun⟩, hc ▸ hsm.contMDiffOn, ?_, fun p _ => ?_, nofun,
      nofun, nofun, nofun, ?_, nofun⟩
    · rintro p - q - e
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hfrac : ∀ p : EuclideanHalfSpace 1, 0 ≤ halfLineCoord p / (1 + halfLineCoord p) ∧
          halfLineCoord p / (1 + halfLineCoord p) < 1 := fun p =>
        ⟨div_nonneg (Manifold.halfLineCoord_nonneg p) (hpos p).le,
          (div_lt_one (hpos p)).2 (by linarith)⟩
      have h : halfLineCoord p / (1 + halfLineCoord p) =
          halfLineCoord q / (1 + halfLineCoord q) + m := by
        refine mul_left_cancel₀ hpi.ne' ?_
        rw [hm]
        ring
      obtain ⟨hp0, hp1⟩ := hfrac p
      obtain ⟨hq0, hq1⟩ := hfrac q
      have h1 : (m : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < m := by linarith
      norm_cast at h1 h2
      obtain rfl : m = 0 := by omega
      rw [Int.cast_zero, add_zero, div_eq_div_iff (hpos p).ne' (hpos q).ne'] at h
      exact Manifold.halfLine_ext (by linarith)
    · have hg := (hs p).contMDiffAt.mdifferentiableAt (by simp)
      have hl := (Manifold.contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (x := p) (by simp)
      refine Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
        (f := (fun t : ℝ => 2 * Real.pi * (t / (1 + t))) ∘ halfLineCoord)
        (Surface.preserves_circleExp _) (Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
          (Manifold.preservesAt_halfLineCoord p) hg hl)
        (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp)) (hg.comp p hl)
      have := hpos p
      rw [(hd p).hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]
      positivity
    · rw [hc]
      refine eq_univ_of_forall fun z => Or.inl ?_
      -- the angle of `z` between `0` and `2 π`
      obtain ⟨a, ⟨ha0, ha1⟩, hz⟩ := Circle.periodic_exp.exists_mem_Ico₀ hpi (Complex.arg (z : ℂ))
      have h : 0 < 2 * Real.pi - a := sub_pos.2 ha1
      refine ⟨halfLineMk (a / (2 * Real.pi - a)), mem_univ _, ?_⟩
      rw [wrap, Manifold.halfLineCoord_mk_of_nonneg (by positivity), ← Circle.exp_arg z, hz]
      congr 1
      field_simp
      ring
  · rintro ⟨σ, ψ, g⟩
    have hc : (⋃ i, coreCircle (τ i))ᶜ = univ := by simp
    have hsm : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ ψ := contMDiffOn_univ.1 (hc ▸ g.contMDiffOn)
    have hopen : ∀ p, 𝓝 (ψ p) ≤ (𝓝 p).map ψ := fun p => by
      by_cases hp : (𝓡∂ 1).IsBoundaryPoint p
      · exact g.nhds_le_map p nofun hp
      · have hb := ((BordismB.halfLine.preservesAt_iff_other Surface.circleOrientation ψ p).2
          (g.orientation p nofun))
        exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
          ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).2 hp)
          (.of_forall fun q => hsm q)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt hb)).map_nhds_eq'.ge
    have hbij : Function.Bijective ψ := by
      refine ⟨injOn_univ.1 (hc ▸ g.injOn), range_eq_univ.1 ?_⟩
      rw [← image_univ, ← hc, g.image_compl]
      simp
    -- the half line would be compact, being homeomorphic to the circle
    let e : EuclideanHalfSpace 1 ≃ₜ Circle := (Equiv.ofBijective ψ
      hbij).toHomeomorphOfContinuousOpen hsm.continuous (isOpenMap_iff_nhds_le.2 hopen)
    have hcomp : CompactSpace (EuclideanHalfSpace 1) := e.symm.compactSpace
    obtain ⟨C, hC⟩ := (isCompact_range Manifold.continuous_halfLineCoord).bddAbove
    have h := hC ⟨halfLineMk (|C| + 1), rfl⟩
    rw [Manifold.halfLineCoord_mk_of_nonneg (by positivity)] at h
    linarith [le_abs_self C]

end Boundary

end Published.Links.FramedSurgery
