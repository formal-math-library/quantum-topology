/-
Surgery on framed links: official framed solid tori shrunk into open tubes on the circle.
-/
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Gluing

/-!
# Every official surgery on a framed link is a gluing

The framed solid tori `κ i` of the official `Clasper.IsFramedSurgery` are given on the closed unit
disc, the tubes of `Canon.IsFramedSurgeryGluing` on the whole plane.  Here the open unit disc is
stretched over the plane, which turns framed solid tori into tubes about the same framed link, and
the surgeries along both are shown to be given by the same maps.

## Main results

* `Published2.Links.FramedSurgery.isFramedLinkTubes_openTube`: framed solid tori give a framed link
  of tubes.
* `Published2.Links.FramedSurgery.exists_isFramedSurgery_iff`: the official surgeries along framed
  solid tori are the gluings for these tubes.
-/

noncomputable section

open Set Topology Metric Filter Module
open scoped Manifold ContDiff

namespace Published2.Links.FramedSurgery

/-- The squeezing of the disc coordinate of `ℝ × ℂ` into the open unit disc. -/
def squeezeDisc (q : ℝ × ℂ) : ℝ × ℂ := (q.1, Canon.BorromeanTubes.squeeze 1 q.2)

/-- The squeezing of the disc coordinate is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_squeezeDisc (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ squeezeDisc q := by
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (Canon.BorromeanTubes.squeeze 1)) q :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1).prodMap
      (Canon.BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero q.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The squeezing of the disc coordinate has the identity as derivative on the core. -/
theorem hasFDerivAt_squeezeDisc :
    HasFDerivAt squeezeDisc (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0 : ℝ × ℂ) := by
  have hfun : Canon.BorromeanTubes.squeeze 1 = fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
    funext x
    simp [Canon.BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply]
  have hc : DifferentiableAt ℝ (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiff_const.add (contDiff_norm_sq ℝ (n := 1))).differentiable (by simp) 0).sqrt
      (by simp)).inv (by simp)
  have hd : HasFDerivAt (Canon.BorromeanTubes.squeeze 1) (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
    rw [hfun]
    simpa [Pi.smul_def] using hc.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : ℂ))
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := 0)).prodMk
    (HasFDerivAt.comp (g := Canon.BorromeanTubes.squeeze 1) (0 : ℝ × ℂ) hd
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  exact h2

/-- The squeezing of the disc coordinate preserves the orientation of `ℝ × ℂ`. -/
theorem preservesAt_squeezeDisc (q : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      squeezeDisc q := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun x _ => isLocalDiffeomorphAt_squeezeDisc x)
    (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ q)
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hasFDerivAt_squeezeDisc.fderiv, ContinuousLinearMap.det]
  simp

/-- The squeezed disc coordinate lies in the open unit disc. -/
theorem squeezeDisc_mem (q : ℝ × ℂ) : squeezeDisc q ∈ univ ×ˢ ball (0 : ℂ) 1 :=
  ⟨mem_univ _, mem_ball_zero_iff.2 (Canon.BorromeanTubes.norm_squeeze_lt one_pos _)⟩

/-- The squeezed disc coordinate lies in the closed unit disc. -/
theorem squeezeDisc_mem_closedBall (q : ℝ × ℂ) : squeezeDisc q ∈ univ ×ˢ closedBall (0 : ℂ) 1 :=
  ⟨mem_univ _, ball_subset_closedBall (squeezeDisc_mem q).2⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N] {ι : Type*}
  {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' N}
  {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}

/-- The solid tori `κ i`, with an angle as first coordinate, as tubes on the circle: the closed unit
disc is cut down to the open one, and this is stretched over the plane. -/
def openTube (κ : ι → ℝ × ℂ → M) (i : ι) (p : Circle × ℂ) : M :=
  κ i (squeezeDisc (Complex.arg (p.1 : ℂ), p.2))

/-- The angle of a point of the circle, up to multiples of `2π`. -/
theorem cexp_arg_circleExp (t : ℝ) :
    Complex.exp ((Complex.arg (Circle.exp t : ℂ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) :=
  (Canon.circleExp_eq_iff_cexp _ _).1 (Circle.exp_arg _)

omit [FiniteDimensional ℝ E] in
/-- The tubes on the circle of framed solid tori, read on `ℝ × ℂ`. -/
theorem solidTorusCover_openTube (hκ : Clasper.IsFramedTubes o κ) (i : ι) :
    Canon.solidTorusCover (openTube κ i) = κ i ∘ squeezeDisc :=
  funext fun q => (hκ.2.2.2 i i _ (squeezeDisc_mem_closedBall _) _
    (squeezeDisc_mem_closedBall _)).2 ⟨rfl, rfl, cexp_arg_circleExp q.1⟩

/-- Framed solid tori give a framed link of tubes on the circle. -/
theorem isFramedLinkTubes_openTube (hκ : Clasper.IsFramedTubes o κ) :
    Canon.IsFramedLinkTubes o.toOther (openTube κ) := by
  have hinj : ∀ i j (p q : Circle × ℂ), openTube κ i p = openTube κ j q → i = j ∧ p = q := by
    intro i j p q e
    obtain ⟨hij, h2, h1⟩ := (hκ.2.2.2 i j _ (squeezeDisc_mem_closedBall _) _
      (squeezeDisc_mem_closedBall _)).1 e
    refine ⟨hij, Prod.ext ?_ (Canon.BorromeanTubes.injective_squeeze one_ne_zero h2)⟩
    have h3 := (Canon.circleExp_eq_iff_cexp _ _).2 h1
    simpa [squeezeDisc, Circle.exp_arg] using h3
  have hκl : ∀ i, ∀ q ∈ (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (κ i) q := fun i q hq =>
    (hκ.2.2.1 i q hq).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      ((eventually_mem_nhds_iff.2 ((isOpen_univ.prod isOpen_ball).mem_nhds hq)).mono fun y hy =>
        ((hκ.2.1 i).mono (prod_mono_right ball_subset_closedBall)).contMDiffAt hy)
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (openTube κ i) := by
    rintro i ⟨z, w⟩
    have h := isLocalDiffeomorphAt_solidTorusCover_iff (J := J) (τ := openTube κ i)
      (q := (Complex.arg (z : ℂ), w))
    rw [Circle.exp_arg] at h
    refine h.1 ?_
    rw [solidTorusCover_openTube hκ]
    exact (isLocalDiffeomorphAt_squeezeDisc _).comp _ _ (hκl i _ (squeezeDisc_mem _))
  refine ⟨fun i => ⟨.of_continuous_injective_isOpenMap (hloc i).contMDiff.continuous
    (fun p q e => (hinj i i p q e).2) (hloc i).isOpenMap, hloc i, rfl, fun v => ?_⟩,
    fun i j hij => disjoint_left.2 ?_, hκ.1⟩
  · refine (exists_isPositiveFrame_iff (hloc i) v).2 ?_
    rw [solidTorusCover_openTube hκ]
    exact Manifold.Orientation.PreservesAt.comp (g := κ i) (f := squeezeDisc)
      (hκ.2.2.1 i _ (squeezeDisc_mem _)) (preservesAt_squeezeDisc _)
      ((hκl i _ (squeezeDisc_mem _)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_squeezeDisc _).mdifferentiableAt (by simp))
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hinj i j p q hq.symm).1

omit [FiniteDimensional ℝ E] in
/-- The tubes on the circle have the cores of the framed solid tori. -/
theorem iUnion_coreCircle_openTube (hκ : Clasper.IsFramedTubes o κ) :
    (⋃ i, Canon.coreCircle (openTube κ i)) = Clasper.GraphClasper.tubeCores κ := by
  rw [← Canon.tubeCores_solidTorusCover]
  refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
  change Canon.solidTorusCover (openTube κ i) (t, 0) = _
  rw [solidTorusCover_openTube hκ]
  simp [squeezeDisc, Canon.BorromeanTubes.squeeze_zero]

/-- The new solid tori of an official framed surgery as tubes on the circle, run backwards: the open
unit disc is stretched over the plane. -/
def openNewTube (ν : ι → ℝ × ℂ → N) (i : ι) (p : Circle × ℂ) : N :=
  ν i (squeezeDisc (-Complex.arg (p.1 : ℂ), p.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The new tubes on the circle, read on `ℝ × ℂ`. -/
theorem reversedCover_openNewTube (h : Clasper.IsFramedSurgery o κ o' f ν) (i : ι) :
    Manifold3.reversedCover (openNewTube ν i) = ν i ∘ squeezeDisc :=
  funext fun q => (h.2.2.2.2.2.2.1 i i _ (squeezeDisc_mem _) _ (squeezeDisc_mem _)).2
    ⟨rfl, rfl, (Canon.circleExp_eq_iff_cexp _ _).1 (by
      simp only [squeezeDisc, Circle.exp_neg, Circle.exp_arg, inv_inv])⟩

/-- An official framed surgery is a gluing for the tubes on the circle of its solid tori. -/
theorem isFramedSurgeryGluing_openTube (h : Clasper.IsFramedSurgery o κ o' f ν)
    (hbd : ∀ p ∉ Clasper.GraphClasper.tubeCores κ, J.IsBoundaryPoint p → 𝓝 (f p) ≤ (𝓝 p).map f) :
    Canon.IsFramedSurgeryGluing o.toOther o'.toOther (openTube κ) (openNewTube ν) f := by
  have hκ := h.1
  have hτ := isFramedLinkTubes_openTube hκ
  have hcov := reversedCover_openNewTube h
  have hcores := iUnion_coreCircle_openTube hκ
  obtain ⟨-, hsm, hinj, hor, hνs, hνo, hνi, hcore, hcover, hglue⟩ := h
  have hνl : ∀ i, ∀ q ∈ (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J' ∞ (ν i) q := fun i q hq =>
    (hνo i q hq).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      ((eventually_mem_nhds_iff.2 ((isOpen_univ.prod isOpen_ball).mem_nhds hq)).mono fun y hy =>
        (hνs i).contMDiffAt hy)
  have hpolar : ∀ i (p : Circle × ℂ), p.2 ≠ 0 →
      f (openTube κ i p) = openNewTube ν i (Canon.exchangeCircles p) := by
    rintro i ⟨z, x⟩ hx
    have h0 : Canon.BorromeanTubes.squeeze 1 x ≠ 0 := fun h0 => hx
      (Canon.BorromeanTubes.injective_squeeze one_ne_zero
        (h0.trans (Canon.BorromeanTubes.squeeze_zero 1).symm))
    have h1 := hglue i (Complex.arg (z : ℂ)) (Complex.arg (Canon.BorromeanTubes.squeeze 1 x))
      ‖Canon.BorromeanTubes.squeeze 1 x‖
      ⟨norm_pos_iff.2 h0, Canon.BorromeanTubes.norm_squeeze_lt one_pos x⟩
    have hz := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hz
    rw [Complex.norm_mul_exp_arg_mul_I, hz] at h1
    have h2 := Canon.exchangeCircles_squeeze one_pos z x
    have h3 : Canon.exchangeCircles (z, Canon.BorromeanTubes.squeeze 1 x) =
      (Circle.exp (Complex.arg (Canon.BorromeanTubes.squeeze 1 x)),
        (‖Canon.BorromeanTubes.squeeze 1 x‖ : ℂ) * z) := rfl
    rw [h3] at h2
    have h4 := congrArg Prod.fst h2
    have h5 := congrArg Prod.snd h2
    refine h1.trans (congrArg (ν i) (Prod.ext ?_ h5))
    change -Complex.arg _ = -Complex.arg ((Canon.exchangeCircles (z, x)).1 : ℂ)
    rw [← h4, Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)]
  refine isFramedSurgeryGluing hτ ⟨isFramedTubes hτ, ?_⟩
    (fun i p hp => hpolar i p (norm_pos_iff.1 (one_pos.trans_le hp)))
    fun p hp => hbd p fun hm => (mem_iUnion.1 (hcores ▸ hm)).elim hp
  rw [Clasper.IsTubeRegluing, Canon.tubeCores_solidTorusCover, hcores]
  refine ⟨hsm, hinj, hor, fun i q _ => ?_, fun i q _ => ?_, fun i j q _ q' _ => ?_, fun i s => ?_,
    eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_, fun i t φ r hr => ?_⟩
  · change ContMDiffWithinAt _ _ _ (Manifold3.reversedCover (openNewTube ν i)) _ _
    rw [hcov]
    exact ((isLocalDiffeomorphAt_squeezeDisc q).comp _ _
      (hνl i _ (squeezeDisc_mem q))).contMDiffAt.contMDiffWithinAt
  · change Manifold.Orientation.PreservesAt _ _ (Manifold3.reversedCover (openNewTube ν i)) _
    rw [hcov]
    exact Manifold.Orientation.PreservesAt.comp (g := ν i) (f := squeezeDisc)
      (hνo i _ (squeezeDisc_mem _)) (preservesAt_squeezeDisc _)
      ((hνl i _ (squeezeDisc_mem _)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_squeezeDisc _).mdifferentiableAt (by simp))
  · rw [hcov, hcov]
    refine (hνi i j _ (squeezeDisc_mem q) _ (squeezeDisc_mem q')).trans
      (and_congr_right fun _ => and_congr_left fun _ => ?_)
    exact (Canon.BorromeanTubes.injective_squeeze one_ne_zero).eq_iff
  · rw [hcov]
    simpa [squeezeDisc, Canon.BorromeanTubes.squeeze_zero] using hcore i s
  · obtain ⟨i, ⟨s, w⟩, hw, rfl⟩ := mem_iUnion.1 ((hcover.symm.subset (mem_univ y)).resolve_left hy)
    have hw0 : w = 0 := by
      by_contra hw0
      have h1 := hglue i (Complex.arg w) (-s) ‖w‖ ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw.2⟩
      rw [Complex.norm_mul_exp_arg_mul_I, neg_neg] at h1
      rw [← h1] at hy
      refine hy (mem_image_of_mem f fun hm => ?_)
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 hm
      have h2 := ((hκ.2.2.2 j i (t, 0) ⟨mem_univ _, mem_closedBall_self zero_le_one⟩ _
        ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩).1 ht).2.1
      · simp [hw0] at h2
      · simpa [Complex.norm_exp] using (mem_ball_zero_iff.1 hw.2).le
    subst hw0
    refine mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, ?_⟩
    rw [hcov]
    simp [squeezeDisc, Canon.BorromeanTubes.squeeze_zero]
  · change f (openTube κ i (Circle.exp t, _)) = openNewTube ν i (Circle.exp (- -φ), _)
    rw [hpolar i _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)),
      Canon.exchangeCircles_exp _ _ _ hr.1, neg_neg]

/-- The stretching of the open unit disc over the plane, on the disc coordinate of `ℝ × ℂ`. -/
def stretchDisc (q : ℝ × ℂ) : ℝ × ℂ := (q.1, OpenPartialHomeomorph.univUnitBall.symm q.2)

/-- Stretching undoes squeezing. -/
theorem stretchDisc_squeezeDisc (q : ℝ × ℂ) : stretchDisc (squeezeDisc q) = q := by
  have h : OpenPartialHomeomorph.univUnitBall.symm (OpenPartialHomeomorph.univUnitBall q.2) = q.2 :=
    OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)
  simp [stretchDisc, squeezeDisc, Canon.BorromeanTubes.squeeze, h]

/-- Squeezing undoes stretching on the open unit disc. -/
theorem squeezeDisc_stretchDisc {q : ℝ × ℂ} (hq : q ∈ univ ×ˢ ball (0 : ℂ) 1) :
    squeezeDisc (stretchDisc q) = q := by
  have h : OpenPartialHomeomorph.univUnitBall (OpenPartialHomeomorph.univUnitBall.symm q.2) = q.2 :=
    OpenPartialHomeomorph.univUnitBall.right_inv hq.2
  simp [stretchDisc, squeezeDisc, Canon.BorromeanTubes.squeeze, h]

/-- Stretching in polar coordinates. -/
theorem stretchDisc_polar (t φ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    stretchDisc (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (t, (((√(1 - r ^ 2))⁻¹ * r : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
  simp [stretchDisc, OpenPartialHomeomorph.univUnitBall_symm_apply, Complex.norm_exp,
    abs_of_nonneg hr, mul_assoc]

/-- A gluing for the tubes on the circle of framed solid tori is an official framed surgery along
these solid tori. -/
theorem isFramedSurgery_of_openTube (hκ : Clasper.IsFramedTubes o κ) {σ : ι → Circle × ℂ → N}
    (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther (openTube κ) σ f) :
    Clasper.IsFramedSurgery o κ o' f fun i => Manifold3.reversedCover (σ i) ∘ stretchDisc := by
  have hcomp : ∀ i, (Manifold3.reversedCover (σ i) ∘ stretchDisc) ∘ squeezeDisc =
      Manifold3.reversedCover (σ i) := fun i => funext fun q =>
    congrArg (Manifold3.reversedCover (σ i)) (stretchDisc_squeezeDisc q)
  have hloc : ∀ i, ∀ q ∈ (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ)
      J' ∞ (Manifold3.reversedCover (σ i) ∘ stretchDisc) q := fun i q hq => by
    rw [← squeezeDisc_stretchDisc hq]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_squeezeDisc _) ?_
    rw [hcomp]
    exact isLocalDiffeomorphAt_reversedCover_iff.2 (g.newTube_isLocalDiffeomorph i _)
  have h := isFramedSurgery g
  refine ⟨hκ, ?_⟩
  obtain ⟨-, h⟩ := h
  rw [Clasper.IsTubeRegluing, Canon.tubeCores_solidTorusCover, iUnion_coreCircle_openTube hκ] at h
  obtain ⟨hsm, hinj, hor, -, -, -, hcore, -, -⟩ := h
  refine ⟨hsm, hinj, hor, fun i q hq => (hloc i q hq).contMDiffAt.contMDiffWithinAt,
    fun i q hq => ?_, fun i j q hq q' hq' => ?_, fun i s => ?_,
    eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_, fun i t φ r hr => ?_⟩
  · have h1 := hloc i q hq
    rw [← squeezeDisc_stretchDisc hq] at h1 ⊢
    refine (preservesAt_squeezeDisc _).of_comp_right ?_ (h1.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_squeezeDisc _).mdifferentiableAt (by simp))
    rw [hcomp]
    exact preservesAt_reversedCover g i _
  · refine (reversedCover_eq_iff g i j _ _).trans
      (and_congr_right fun _ => and_congr_left fun _ => ?_)
    exact OpenPartialHomeomorph.univUnitBall.symm.injOn.eq_iff hq.2 hq'.2
  · simpa [stretchDisc] using hcore i s
  · rw [← iUnion_coreCircle_openTube hκ] at hy
    obtain ⟨i, s, rfl⟩ := exists_reversedCover_eq g hy
    exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, by simp [stretchDisc]⟩
  · have hmem : (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈ univ ×ˢ ball (0 : ℂ) 1 :=
      ⟨mem_univ _, by simpa [Complex.norm_exp, abs_of_pos hr.1] using hr.2⟩
    have hpos : 0 < (√(1 - r ^ 2))⁻¹ * r :=
      mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [hr.1, hr.2]))) hr.1
    have h1 := gluing_polar g i t φ hpos
    have h2 := congrFun (solidTorusCover_openTube hκ i)
      (stretchDisc (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
    rw [Function.comp_apply, squeezeDisc_stretchDisc hmem, stretchDisc_polar _ _ hr.1.le] at h2
    change f _ = Manifold3.reversedCover (σ i) (stretchDisc _)
    rw [stretchDisc_polar _ _ hr.1.le, ← h1, ← h2]
    rfl

/-- **Every official surgery on a framed link is a gluing.**  Let `κ` be framed solid tori in the
sense of the official `Clasper.IsFramedTubes`, in an oriented manifold without boundary, and let
`f` be a map to a second oriented manifold.  Some new solid tori `ν` make `f` an official framed
surgery along `κ` exactly when some `σ` make it a gluing `Canon.IsFramedSurgeryGluing` for the same
framed link, given by the tubes `openTube κ` on the circle. -/
theorem exists_isFramedSurgery_iff [BoundarylessManifold J M] (hκ : Clasper.IsFramedTubes o κ)
    (o' : Manifold.Orientation J' N) (f : M → N) :
    (∃ ν, Clasper.IsFramedSurgery o κ o' f ν) ↔
      ∃ σ, Canon.IsFramedSurgeryGluing o.toOther o'.toOther (openTube κ) σ f :=
  ⟨fun ⟨_, h⟩ => ⟨_, isFramedSurgeryGluing_openTube h fun _ _ hp =>
      absurd hp (Canon.not_isBoundaryPoint _)⟩, fun ⟨_, g⟩ => ⟨_, isFramedSurgery_of_openTube hκ g⟩⟩

end Published2.Links.FramedSurgery
