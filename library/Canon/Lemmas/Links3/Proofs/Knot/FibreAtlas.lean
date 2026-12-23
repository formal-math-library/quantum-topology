import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Links3.Knot.IntervalBundle
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Atlas
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.MarkBase

/-!
# Fibre atlases of interval bundles

`Canon.FibreAtlas` reads an oriented interval bundle over a surface in positively oriented
coordinates, a plane chart and a height over every point of the surface.  The official notion is
`Published3.IntervalBundle`.  Each of them determines the other.

* A fibre atlas gives an official interval bundle.  Its coordinates are all product coordinates in
  which the points have the heights of the atlas up to sign, and those of the atlas are among them.
  The sign is that of the change of plane coordinates.
* An official interval bundle gives a fibre atlas for any choice of the plane coordinates and of the
  open sets over which they are used, and only one.

The fibres of the official notion may be closed intervals, and it has coordinates of the interior
only; a fibre atlas has coordinates of all points, and its fibres are open.  So the interval bundle
must extend over the boundary in the second case, which is no condition if there is no boundary.
In general, the official interval bundles are the fibre atlases of the interiors; see
`Canon.Lemmas.Links3.Proofs.Knot.FibreAtlasInterior`.

## Main definitions

* `Published3.Links.FibreAtlas.SameHeights`: a fibre atlas and an official interval bundle belong
  together.
* `Published3.Links.FibreAtlas.ExtendsOverBoundary`: an official interval bundle extends over the
  boundary.

## Main results

* `Published3.Links.FibreAtlas.exists_intervalBundle`: the interval bundle of a fibre atlas.
* `Published3.Links.FibreAtlas.exists_fibreAtlas`: an interval bundle has a fibre atlas with given
  plane coordinates exactly when it extends over the boundary.
* `Published3.Links.FibreAtlas.SameHeights.agree`: this fibre atlas is unique.
* `Published3.Links.FibreAtlas.SameHeights.height_eq`: the heights in an interval bundle, with their
  signs, from those in its fibre atlas.
* `Published3.Links.FibreAtlas.isMarkedAt_iff`: the marked crossings of a moving link are the
  positive ones.
-/

noncomputable section

namespace Published3.Links.FibreAtlas

open Canon Filter Set
open scoped Manifold ContDiff Topology

/-- The plane of pairs as the Euclidean plane. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- A point of the plane and a height as a point of Euclidean space. -/
def spaceEquiv : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1.1, q.1.2, q.2]
      map_add' := fun q r => by ext i; fin_cases i <;> rfl
      map_smul' := fun c q => by ext i; fin_cases i <;> rfl
      invFun := fun q => ((q 0, q 1), q 2)
      left_inv := fun q => rfl
      right_inv := fun q => by ext i; fin_cases i <;> rfl }

/-- The projection of a point to the plane. -/
theorem vertProj_spaceEquiv (q : (ℝ × ℝ) × ℝ) :
    Diagram.vertProj (spaceEquiv q) = planeEquiv q.1 := by
  ext i
  fin_cases i <;> rfl

/-- The identification of the spaces preserves their orientations. -/
theorem preservesOrientationAt_spaceEquiv (q : (ℝ × ℝ) × ℝ) :
    PreservesOrientationAt spaceOrientation (standardOrientation 3) spaceEquiv q := by
  have hd : ∀ v : (ℝ × ℝ) × ℝ,
      differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) spaceEquiv q v = spaceEquiv v := fun v => by
    change mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) spaceEquiv q v = _
    rw [mfderiv_eq_fderiv, spaceEquiv.fderiv]
    rfl
  have hbij : Function.Bijective
      (differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) spaceEquiv q) := by
    rw [show ⇑(differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) spaceEquiv q) = spaceEquiv from funext hd]
    exact spaceEquiv.bijective
  refine (preservesOrientationAt_or_neg hbij).resolve_right fun ⟨h, hn⟩ => ?_
  have h1 := (hn _).1 ((isPositiveFrame_space q ((1, 0), 0) ((0, 1), 0) 1).2 (by
    norm_num [Link.planeCross]))
  have e : frameMap (differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) spaceEquiv q).toLinearMap h
      (fun k => ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)] (Fin.cast finrank_space k)) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) := by
    funext k
    obtain ⟨i, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).surjective k
    refine (hd _).trans ?_
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [spaceEquiv] <;> rfl
  rw [e] at h1
  exact (isPositiveFrame_orientation_self _).not_neg h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {p : M → F}

section ToOfficial

variable {o : ManifoldOrientation J M} (A : Canon.FibreAtlas I J hM o p) (b : F)

/-- The chart of the surface near `b`, at interior points. -/
def baseChart : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
  ((Manifold.interiorChartAt I b).restrOpen (A.base b) (A.isOpen_base b)).transHomeomorph
    (A.model.trans planeEquiv).toHomeomorph

/-- Its values are those of the plane coordinates. -/
theorem baseChart_apply (x : F) : baseChart A b x = planeEquiv (surfaceCoord I A.model b x) :=
  rfl

/-- The chart is defined at the interior points near `b`. -/
theorem mem_baseChart_source [IsManifold I ∞ F] {x : F} :
    x ∈ (baseChart A b).source ↔ I.IsInteriorPoint x ∧ x ∈ A.base b := by
  change x ∈ (Manifold.interiorChartAt I b).source ∩ A.base b ↔ _
  refine and_congr_left fun hx => ⟨fun h =>
    Manifold.isInteriorPoint_of_mem_interiorChartAt_source (n := ∞) (by simp) h, fun h => ?_⟩
  have hs := A.base_subset b hx
  refine ⟨hs, interior_mono (extChartAt_target_subset_range b) ?_⟩
  exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H b)
    (by rwa [← extChartAt_source I])).1 h

variable {b}

/-- Points over interior points are interior points. -/
theorem isInteriorPoint_of_proj {y : M} (hb : p y ∈ A.base b) (hy : I.IsInteriorPoint (p y)) :
    J.IsInteriorPoint y := by
  have hd : MDifferentiableAt J (I.prod 𝓘(ℝ)) (fun w => (p w, A.height b w)) y :=
    (A.contMDiff_proj.mdifferentiableAt (by simp)).prodMk
      ((A.contMDiffAt_height hb).mdifferentiableAt (by simp))
  have hl : MDifferentiableAt (I.prod 𝓘(ℝ)) J (fun w : F × ℝ => A.point b w.1 w.2)
      (p y, A.height b y) :=
    (A.contMDiffAt_point hb (A.height_mem b y hb)).mdifferentiableAt (by simp)
  have he : (fun w : F × ℝ => A.point b w.1 w.2) ∘ (fun w => (p w, A.height b w)) =ᶠ[𝓝 y] id := by
    filter_upwards [((A.isOpen_base b).preimage A.contMDiff_proj.continuous).mem_nhds hb] with w hw
    exact A.point_height b w hw
  have hc := mfderiv_comp y hl hd
  rw [he.mfderiv_eq, mfderiv_id] at hc
  have hi : (I.prod 𝓘(ℝ)).IsInteriorPoint (p y, A.height b y) := by
    change (p y, A.height b y) ∈ (I.prod 𝓘(ℝ)).interior (F × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hy, BoundarylessManifold.isInteriorPoint⟩
  have h1 := hl.isInteriorPoint_of_surjective_mfderiv
    (fun z => ⟨_, (DFunLike.congr_fun hc z).symm⟩) hi
  rwa [A.point_height b y hb] at h1

variable [IsManifold I ∞ F]

/-- The coordinates are smooth over the open set round `b`. -/
theorem contMDiffAt_spaceEquiv_coordMap {y : M} (hb : p y ∈ A.base b) :
    ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun y => spaceEquiv ((A.fibreCoordinate b).coordMap A.model b y)) y :=
  spaceEquiv.contDiff.contMDiff.contMDiffAt.comp y
    ((A.fibreCoordinate b).contMDiffAt_coordMap A.contMDiff_proj hb (A.base_subset b hb))

/-- The plane coordinates followed by the height are positively oriented. -/
theorem preservesOrientationAt_coordMap {y : M} (hb : p y ∈ A.base b) :
    PreservesOrientationAt o spaceOrientation ((A.fibreCoordinate b).coordMap A.model b) y := by
  have hs := A.base_subset b hb
  rcases (A.fibreCoordinate b).eventually_signed (o := o) (L := A.model) A.contMDiff_proj hM hb
    hs with h | ⟨-, he⟩
  · exact h.1
  exfalso
  obtain ⟨za, zb, zc, hc, hc1, hab⟩ :=
    (A.fibreCoordinate b).exists_unit_frame (L := A.model) A.contMDiff_proj hM hb hs
  have h1 := A.positive b y hb za zb zc hc
  rw [(A.fibreCoordinate b).positive_signed (o := o) (L := A.model) A.contMDiff_proj hM hb hs za zb
    zc hc, hab, one_mul, one_mul] at h1
  have h2 : differential J 𝓘(ℝ) ((A.fibreCoordinate b).signed o A.model b) y zc = -1 := by
    refine (congrArg (fun B : E' →L[ℝ] ℝ => B zc) (he.mfderiv_eq.trans
      (((((A.fibreCoordinate b).contMDiffAt_coord A.contMDiff_proj.continuous hb).mdifferentiableAt
        (by simp)).hasMFDerivAt.neg).mfderiv))).trans ?_
    exact congrArg Neg.neg hc1
  have h3 : differential J 𝓘(ℝ) (A.height b) y zc = 1 := hc1
  rw [h2, h3] at h1
  norm_num at h1

variable (b)

/-- The chart of the space over the chart near `b`. -/
def totalChart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) where
  toFun y := spaceEquiv ((A.fibreCoordinate b).coordMap A.model b y)
  invFun q := A.point b ((baseChart A b).symm (Diagram.vertProj q)) (q 2)
  source := p ⁻¹' (baseChart A b).source
  target := {q | Diagram.vertProj q ∈ (baseChart A b).target ∧ q 2 ∈ Ioo (-1) 1}
  map_source' y hy := by
    refine ⟨?_, A.height_mem b y hy.2⟩
    rw [vertProj_spaceEquiv]
    exact (baseChart A b).map_source hy
  map_target' q hq := by
    have h := (baseChart A b).map_target hq.1
    rw [mem_preimage, A.proj_point b _ h.2 _ hq.2]
    exact h
  left_inv' y hy := by
    rw [vertProj_spaceEquiv]
    change A.point b ((baseChart A b).symm (baseChart A b (p y))) (A.height b y) = y
    rw [(baseChart A b).left_inv hy, A.point_height b y hy.2]
  right_inv' q hq := by
    have h := (baseChart A b).map_target hq.1
    have h1 : planeEquiv (surfaceCoord I A.model b ((baseChart A b).symm (Diagram.vertProj q))) =
        Diagram.vertProj q := (baseChart A b).right_inv hq.1
    have h2 : (A.fibreCoordinate b).coordMap A.model b
        (A.point b ((baseChart A b).symm (Diagram.vertProj q)) (q 2)) = spaceEquiv.symm q := by
      refine Prod.ext ?_ (A.height_point b _ h.2 _ hq.2)
      change surfaceCoord I A.model b (p (A.point b _ _)) = _
      rw [A.proj_point b _ h.2 _ hq.2, ← planeEquiv.symm_apply_apply (surfaceCoord _ _ _ _), h1]
      rfl
    rw [h2, spaceEquiv.apply_symm_apply]
  open_source := (baseChart A b).open_source.preimage A.contMDiff_proj.continuous
  open_target := ((baseChart A b).open_target.preimage Diagram.vertProjL.continuous).inter
    (isOpen_Ioo.preimage (by fun_prop))
  continuousOn_toFun := fun y hy =>
    (contMDiffAt_spaceEquiv_coordMap A hy.2).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    refine (A.contMDiffOn_point b).continuousOn.comp
      (f := fun q => ((baseChart A b).symm (Diagram.vertProj q), q 2)) ?_ fun q hq => ?_
    · exact (((baseChart A b).continuousOn_symm.comp Diagram.vertProjL.continuous.continuousOn
        fun q hq => hq.1).prodMk (by fun_prop))
    · exact ⟨((baseChart A b).map_target hq.1).2, hq.2⟩

/-- **The coordinates of a fibre atlas are product coordinates.** -/
theorem isProductChart : IsProductChart (Manifold.Orientation.ofOther o) I p
    (totalChart A b) (baseChart A b) where
  contMDiffOn := fun y hy => (contMDiffAt_spaceEquiv_coordMap A hy.2).contMDiffWithinAt
  preservesAt y hy := by
    rw [Manifold.Orientation.preservesAt_iff_other]
    have h1 : PreservesOrientationAt o (standardOrientation 3)
        (spaceEquiv ∘ (A.fibreCoordinate b).coordMap A.model b) y :=
      (preservesOrientationAt_spaceEquiv _).comp (preservesOrientationAt_coordMap A hy.2)
        spaceEquiv.differentiableAt.mdifferentiableAt
        (((A.fibreCoordinate b).contMDiffAt_coordMap A.contMDiff_proj hy.2
          (A.base_subset b hy.2)).mdifferentiableAt (by simp))
    rw [← Manifold.Orientation.toOther_euclidean] at h1
    exact h1
  base := by
    refine ⟨fun x hx => ?_, ?_⟩
    · have h := ((mem_baseChart_source A b).1 hx).2
      exact ((A.model.trans planeEquiv).contDiff.contMDiff.contMDiffAt.comp x
        (contMDiffAt_extChartAt' (by
          rw [← extChartAt_source I]
          exact A.base_subset b h))).contMDiffWithinAt
    · refine (contMDiffOn_extChartAt_symm b).comp
        ((A.model.trans planeEquiv).symm.contDiff.contMDiff.contMDiffOn) fun q hq => ?_
      exact hq.1.1
  domain := by
    refine ⟨?_, rfl⟩
    ext y
    refine ⟨fun hy => ⟨isInteriorPoint_of_proj A hy.2 ((mem_baseChart_source A b).1 hy).1, hy⟩,
      fun hy => hy.2⟩
  vertProj_eq y _ := vertProj_spaceEquiv _

include A in
omit [IsManifold I ∞ F] in
/-- The projection of a fibre atlas is a smooth fibre bundle, with lines as fibres. -/
theorem isSmoothFiberBundle : Manifold.IsSmoothFiberBundle I J ℝ p := fun b => by
  let u : OpenPartialHomeomorph ℝ ℝ := .univUnitBall
  have ht : u.target = Ioo (-1) 1 := Real.ball_zero_eq_Ioo 1
  have hu : ∀ v, u v ∈ Ioo (-1 : ℝ) 1 := fun v => ht.le (u.map_source (mem_univ v))
  have h1 : ContMDiffOn J (I.prod 𝓘(ℝ)) ∞ (fun y => (p y, u.symm (A.height b y)))
      (p ⁻¹' A.base b) := by
    refine A.contMDiff_proj.contMDiffOn.prodMk (ContMDiffOn.comp (t := u.target)
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn (A.contMDiffOn_height b) ?_)
    exact fun y hy => ht.ge (A.height_mem b y hy)
  have h2 : ContMDiffOn (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => A.point b z.1 (u z.2))
      (A.base b ×ˢ univ) :=
    (A.contMDiffOn_point b).comp (contMDiff_fst.prodMk
      (OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.comp contMDiff_snd)).contMDiffOn
      fun z hz => ⟨hz.1, hu z.2⟩
  exact ⟨A.base b, (A.isOpen_base b).mem_nhds (A.mem_base b),
    { toFun := fun y => (p y, u.symm (A.height b y))
      invFun := fun z => A.point b z.1 (u z.2)
      source := p ⁻¹' A.base b
      target := A.base b ×ˢ univ
      map_source' := fun y hy => ⟨hy, mem_univ _⟩
      map_target' := fun z hz => (A.proj_point b _ hz.1 _ (hu z.2) ▸ hz.1 :)
      left_inv' := fun y hy => by
        rw [u.right_inv (ht.ge (A.height_mem b y hy)), A.point_height b y hy]
      right_inv' := fun z hz => Prod.ext (A.proj_point b _ hz.1 _ (hu _)) (by
        rw [A.height_point b _ hz.1 _ (hu _), u.left_inv (mem_univ _)])
      open_source := (A.isOpen_base b).preimage A.contMDiff_proj.continuous
      open_target := (A.isOpen_base b).prod isOpen_univ
      continuousOn_toFun := h1.continuousOn
      continuousOn_invFun := h2.continuousOn }, ⟨h1, h2, fun _ _ => rfl⟩, rfl, rfl⟩

omit [IsManifold I ∞ F] in
/-- The height of a point does not depend on the coordinates, up to sign. -/
theorem abs_height_eq {y : M} (hy : p y ∈ A.base b) : |A.height b y| = |A.height (p y) y| :=
  abs_eq_abs.2 (A.height_compat (p y) b y (A.mem_base _) hy)

/-- **A fibre atlas determines an official interval bundle.**  Its coordinates are all the product
coordinates in which the points have the heights of the atlas up to sign, so it contains every
interval bundle with these heights.  The plane coordinates of the atlas near any point `b` of the
surface, with the height there, are among them. -/
theorem exists_intervalBundle [T2Space F] :
    ∃ B : IntervalBundle (Manifold.Orientation.ofOther o) I p,
      (∀ c, c ∈ B.charts ↔ IsProductChart (Manifold.Orientation.ofOther o) I p c.1 c.2 ∧
        ∀ y ∈ c.1.source, |c.1 y 2| = |A.height (p y) y|) ∧
      ∀ b, (totalChart A b, baseChart A b) ∈ B.charts := by
  have h : ∀ b, ∀ y ∈ (totalChart A b).source, |totalChart A b y 2| = |A.height (p y) y| :=
    fun b y hy => abs_height_eq A b hy.2
  exact ⟨⟨.inl (isSmoothFiberBundle A), {c | IsProductChart (Manifold.Orientation.ofOther o) I p
    c.1 c.2 ∧ ∀ y ∈ c.1.source, |c.1 y 2| = |A.height (p y) y|}, fun c hc => hc.1,
    fun x hx => ⟨(totalChart A x, baseChart A x), ⟨isProductChart A x, h x⟩,
      (mem_baseChart_source A x).2 ⟨hx, A.mem_base x⟩⟩,
    fun c hc c' hc' y hy => by rw [hc'.2 y hy.2, hc.2 y hy.1]⟩, fun c => Iff.rfl,
    fun b => ⟨isProductChart A b, h b⟩⟩

end ToOfficial

section Crossing

variable [IsManifold I ∞ F] {o : ManifoldOrientation J M} {A : Canon.FibreAtlas I J hM o p}
  {G : SurfaceFamily A} {τ : ℝ} {a b : Fin G.numComponents × ℝ}

/-- The determinant of two vectors of the plane. -/
theorem planeDet_planeEquiv (u v : ℝ × ℝ) :
    Diagram.planeDet (planeEquiv u) (planeEquiv v) = Link.planeCross u v :=
  rfl

/-- The velocity of the projection in the coordinates. -/
theorem deriv_baseChart {x : F} (hx : G.shadow a.1 (τ, a.2) ∈ A.base x) :
    deriv (baseChart A x ∘ p ∘ fun u => G.curve a.1 (τ, u)) a.2 =
      planeEquiv (partialParam (G.plane x a.1) (τ, a.2)) := by
  have h1 : DifferentiableAt ℝ (G.plane x a.1) (τ, a.2) :=
    (G.contDiffAt_plane hx).differentiableAt (by simp)
  exact (planeEquiv.hasFDerivAt.comp_hasDerivAt a.2 (hasDerivAt_param h1)).deriv

/-- **A crossing of a moving link is marked exactly when it is positive.** -/
theorem isMarkedAt_iff (hτ : τ ∈ Icc (0 : ℝ) 1) : G.IsMarkedAt τ a b ↔
    IsPositiveCrossing (Manifold.Orientation.ofOther o) I p (fun u => G.curve a.1 (τ, u))
      (fun u => G.curve b.1 (τ, u)) a.2 b.2 := by
  set x := G.shadow a.1 (τ, a.2) with hx
  have hsm : ∀ (i : Fin G.numComponents) (s : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) J (fun u => G.curve i (τ, u)) s := fun i s =>
    ((G.contMDiff i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
  have key : ∀ hp : G.shadow a.1 (τ, a.2) = G.shadow b.1 (τ, b.2),
      IsPositiveCrossing (Manifold.Orientation.ofOther o) I p (fun u => G.curve a.1 (τ, u))
        (fun u => G.curve b.1 (τ, u)) a.2 b.2 ↔
      0 < Link.planeCross (partialParam (G.plane x a.1) (τ, a.2))
        (partialParam (G.plane x b.1) (τ, b.2)) *
        (G.height x a.1 (τ, a.2) - G.height x b.1 (τ, b.2)) := fun hp => by
    have hs : G.shadow a.1 (τ, a.2) ∈ (baseChart A x).source :=
      (mem_baseChart_source A x).2 ⟨G.isInteriorPoint τ hτ a.1 a.2, A.mem_base x⟩
    rw [isPositiveCrossing_iff (isProductChart A x) (hsm _ _) (hsm _ _) hp hs
      (show G.shadow b.1 (τ, b.2) ∈ _ from hp ▸ hs), deriv_baseChart (A.mem_base x),
      deriv_baseChart (hp ▸ A.mem_base x), planeDet_planeEquiv]
    rfl
  constructor
  · rintro ⟨⟨hp, -⟩, h⟩
    exact (key hp).2 h
  · intro h
    have h0 := (key h.1).1 h
    refine ⟨⟨h.1, ?_⟩, h0⟩
    rintro ⟨hab, k, hk⟩
    have h1 : G.curve b.1 (τ, b.2) = G.curve a.1 (τ, a.2) := by
      rw [← hab, hk]
      simpa using (show Function.Periodic (fun t => G.curve a.1 (τ, t)) 1 from
        G.periodic a.1 τ).int_mul k a.2
    have h2 : G.height x a.1 (τ, a.2) - G.height x b.1 (τ, b.2) = 0 :=
      sub_eq_zero.2 (congrArg (A.height x) h1.symm)
    rw [h2, mul_zero] at h0
    exact lt_irrefl _ h0

end Crossing

section Heights

variable [IsManifold I ∞ F] {o : ManifoldOrientation J M} {L : E ≃L[ℝ] ℝ × ℝ}
  {C C' : FibreCoordinate I J p} {b x : F} {y : M} {v : ℝ}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ M] in
/-- Two real functions with the same absolute value near a point, both of which increase in one
direction, have the same value there. -/
theorem eq_of_abs_eq {f g : M → ℝ} (hf : MDifferentiableAt J 𝓘(ℝ) f y)
    (hg : MDifferentiableAt J 𝓘(ℝ) g y) (h : ∀ᶠ w in 𝓝 y, |g w| = |f w|) {z : E'}
    (hfz : 0 < differential J 𝓘(ℝ) f y z) (hgz : 0 < differential J 𝓘(ℝ) g y z) : g y = f y := by
  by_contra hne
  have he : g =ᶠ[𝓝 y] fun w => -f w := by
    filter_upwards [h, (hg.continuousAt.sub hf.continuousAt).eventually_ne (sub_ne_zero.2 hne)]
      with w hw hw'
    exact (abs_eq_abs.1 hw).resolve_left (sub_ne_zero.1 hw')
  have h1 : differential J 𝓘(ℝ) g y z = -differential J 𝓘(ℝ) f y z :=
    congrArg (fun A : E' →L[ℝ] ℝ => A z) (he.mfderiv_eq.trans hf.hasMFDerivAt.neg.mfderiv)
  linarith

omit [IsManifold I ∞ F] in
/-- The signed coordinate is the coordinate up to sign. -/
theorem abs_signed (C : FibreCoordinate I J p) (y : M) : |C.signed o L b y| = |C.coord y| := by
  unfold FibreCoordinate.signed
  split_ifs
  exacts [rfl, abs_neg _]

/-- Two coordinates of the fibres which agree up to sign near a point have the same signed
coordinate there. -/
theorem signed_eq (hp : ContMDiff J I ∞ p) (hM : Module.finrank ℝ E' = 3) (hy : p y ∈ C.domain)
    (hy' : p y ∈ C'.domain) (hb : p y ∈ (extChartAt I b).source)
    (h : ∀ᶠ w in 𝓝 y, |C'.coord w| = |C.coord w|) :
    C'.signed o L b y = C.signed o L b y := by
  obtain ⟨za, zb, zc, hc, hc1, hab⟩ : ∃ za zb zc : E', differential J I p y zc = 0 ∧
      differential J 𝓘(ℝ) (C.signed o L b) y zc = 1 ∧ Link.planeCross
        (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y za))
        (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y zb)) = 1 := by
    obtain ⟨za, zb, zc, hc, hc1, hab⟩ := C.exists_unit_frame (L := L) hp hM hy hb
    rcases C.eventually_signed (o := o) (L := L) hp hM hy hb with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨za, zb, zc, hc, (congrArg (fun A : E' →L[ℝ] ℝ => A zc) h.mfderiv_eq).trans hc1, hab⟩
    · refine ⟨za, zb, -zc, by rw [map_neg, hc, neg_zero], ?_, hab⟩
      refine (congrArg (fun A : E' →L[ℝ] ℝ => A (-zc)) (h.mfderiv_eq.trans
        ((C.contMDiffAt_coord hp.continuous hy).mdifferentiableAt
          (by simp)).hasMFDerivAt.neg.mfderiv)).trans ?_
      change -differential J 𝓘(ℝ) C.coord y (-zc) = 1
      rw [map_neg, hc1, neg_neg]
  have h1 := C.positive_signed (o := o) (L := L) hp hM hy hb za zb zc hc
  have h2 := C'.positive_signed (o := o) (L := L) hp hM hy' hb za zb zc hc
  rw [hab, one_mul, hc1] at h1
  rw [hab, one_mul] at h2
  exact eq_of_abs_eq ((C.contMDiffAt_signed hp hM hy hb).mdifferentiableAt (by simp))
    ((C'.contMDiffAt_signed hp hM hy' hb).mdifferentiableAt (by simp))
    (h.mono fun w hw => by rw [abs_signed, abs_signed, hw]) (hc1 ▸ zero_lt_one)
    (h2.1 (h1.2 zero_lt_one))

variable {A A' : Canon.FibreAtlas I J hM o p}

/-- The height in a fibre atlas is its own signed coordinate. -/
theorem signed_fibreCoordinate (hy : p y ∈ A.base b) :
    (A.fibreCoordinate b).signed o A.model b y = A.height b y :=
  if_pos (preservesOrientationAt_coordMap A hy)

omit [IsManifold I ∞ F] in
variable (A) in
/-- The height up to sign is a continuous function. -/
theorem continuous_abs_height : Continuous fun y => |A.height (p y) y| :=
  continuous_iff_continuousAt.2 fun y => by
    refine (A.contMDiffAt_height (A.mem_base (p y))).continuousAt.abs.congr ?_
    filter_upwards [((A.isOpen_base (p y)).preimage A.contMDiff_proj.continuous).mem_nhds
      (A.mem_base (p y))] with w hw
    exact abs_height_eq A _ hw

/-- **The heights in a fibre atlas are determined** by the plane coordinates and the absolute values
of the heights of the interior points. -/
theorem height_eq (h : ∀ y, J.IsInteriorPoint y → |A'.height (p y) y| = |A.height (p y) y|)
    (hL : A'.model = A.model) (hy : p y ∈ A.base b) (hy' : p y ∈ A'.base b) :
    A'.height b y = A.height b y := by
  have h1 : (fun y => |A'.height (p y) y|) = fun y => |A.height (p y) y| :=
    Continuous.ext_on (J.dense_interior (M := M)) (continuous_abs_height A')
      (continuous_abs_height A) h
  rw [← signed_fibreCoordinate hy, ← signed_fibreCoordinate hy', hL]
  refine signed_eq A.contMDiff_proj hM hy hy' (A.base_subset b hy) ?_
  filter_upwards [(((A.isOpen_base b).inter (A'.isOpen_base b)).preimage
    A.contMDiff_proj.continuous).mem_nhds ⟨hy, hy'⟩] with w hw
  exact (abs_height_eq A' b hw.2).trans ((congrFun h1 w).trans (abs_height_eq A b hw.1).symm)

/-- The points with given heights are determined as well. -/
theorem point_eq (h : ∀ y, J.IsInteriorPoint y → |A'.height (p y) y| = |A.height (p y) y|)
    (hL : A'.model = A.model) (hx : x ∈ A.base b) (hx' : x ∈ A'.base b) (hv : v ∈ Ioo (-1) 1) :
    A'.point b x v = A.point b x v := by
  have h1 := A.proj_point b x hx v hv
  have h2 := A'.point_height b (A.point b x v) (h1.symm ▸ hx')
  rwa [height_eq h hL (h1.symm ▸ hx) (h1.symm ▸ hx'), A.height_point b x hx v hv, h1] at h2

variable (o) in
/-- **Fibre coordinates over all of the surface which agree up to sign belong to a fibre atlas**, in
which the plane coordinates and the open sets are chosen at will. -/
theorem exists_of_coordinates (hp : ContMDiff J I ∞ p) {C : F → FibreCoordinate I J p}
    (hC : ∀ x, x ∈ (C x).domain)
    (habs : ∀ x x' y, p y ∈ (C x).domain → p y ∈ (C x').domain →
      |(C x').coord y| = |(C x).coord y|)
    (L : E ≃L[ℝ] ℝ × ℝ) {U : F → Set F}
    (hU : ∀ b, IsOpen (U b) ∧ b ∈ U b ∧ U b ⊆ (extChartAt I b).source) :
    ∃ A : Canon.FibreAtlas I J hM o p, A.model = L ∧ A.base = U ∧
      ∀ b y, |A.height b y| = |(C (p y)).coord y| := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  -- the sign between the height and the coordinate, over a point of the surface
  let σ : F → F → F → ℝ := fun k b x => 2 * (C k).signed o L b ((C k).lift x (1 / 2))
  have hσ : ∀ k b x, x ∈ (C k).domain → x ∈ U b → (σ k b x = 1 ∨ σ k b x = -1) ∧
      ∀ w, p w = x → (C k).signed o L b w = σ k b x * (C k).coord w := fun k b x hk hx => by
    obtain ⟨s, hs, hw⟩ := (C k).exists_sign (o := o) (L := L) hp hM hk ((hU b).2.2 hx)
    have e : σ k b x = s := by
      simp only [σ]
      rw [hw _ ((C k).proj_lift x hk _ h2), (C k).coord_lift x hk _ h2]
      ring
    rw [e]
    exact ⟨hs, hw⟩
  have hmem : ∀ k b x, x ∈ (C k).domain → x ∈ U b → ∀ v ∈ Ioo (-1 : ℝ) 1,
      σ k b x * v ∈ Ioo (-1 : ℝ) 1 := fun k b x hk hx v hv => by
    rcases (hσ k b x hk hx).1 with e | e <;> rw [e] <;> constructor <;> linarith [hv.1, hv.2]
  have hσσ : ∀ k b x, x ∈ (C k).domain → x ∈ U b → ∀ v, σ k b x * (σ k b x * v) = v :=
    fun k b x hk hx v => by
      rcases (hσ k b x hk hx).1 with e | e <;> rw [e] <;> ring
  -- the height does not depend on the coordinate
  have hsigned : ∀ k b y, p y ∈ (C k).domain → p y ∈ U b →
      (C (p y)).signed o L b y = (C k).signed o L b y := fun k b y hk hy => by
    refine signed_eq hp hM hk (hC _) ((hU b).2.2 hy) ?_
    filter_upwards [(((C k).isOpen_domain.inter (C (p y)).isOpen_domain).preimage
      hp.continuous).mem_nhds ⟨hk, hC _⟩] with w hw
    exact habs _ _ w hw.1 hw.2
  have hev : ∀ b y, p y ∈ U b →
      (fun w => (C (p w)).signed o L b w) =ᶠ[𝓝 y] (C (p y)).signed o L b := fun b y hy => by
    filter_upwards [(((C (p y)).isOpen_domain.inter (hU b).1).preimage hp.continuous).mem_nhds
      ⟨hC _, hy⟩] with w hw
    exact hsigned _ b w hw.1 hw.2
  have hpoint : ∀ k b x, x ∈ (C k).domain → x ∈ U b → ∀ v ∈ Ioo (-1 : ℝ) 1,
      (C x).lift x (σ x b x * v) = (C k).lift x (σ k b x * v) := fun k b x hk hx v hv => by
    set y := (C x).lift x (σ x b x * v) with hy
    have hpy : p y = x := (C x).proj_lift x (hC x) _ (hmem x b x (hC x) hx v hv)
    have h1 : (C x).signed o L b y = v := by
      rw [(hσ x b x (hC x) hx).2 y hpy, hy, (C x).coord_lift x (hC x) _
        (hmem x b x (hC x) hx v hv), hσσ x b x (hC x) hx]
    have h3 := hsigned k b y (hpy ▸ hk) (hpy ▸ hx)
    rw [hpy, h1, (hσ k b x hk hx).2 y hpy] at h3
    rw [h3, hσσ k b x hk hx, ← hpy]
    exact ((C k).lift_coord y (hpy ▸ hk)).symm
  refine ⟨{
    model := L
    base := U
    height := fun b y => (C (p y)).signed o L b y
    point := fun b x v => (C x).lift x (σ x b x * v)
    contMDiff_proj := hp
    isOpen_base := fun b => (hU b).1
    mem_base := fun b => (hU b).2.1
    base_subset := fun b => (hU b).2.2
    height_mem := fun b y hy => (C (p y)).signed_mem (hC _)
    proj_point := fun b x hx v hv => (C x).proj_lift x (hC x) _ (hmem x b x (hC x) hx v hv)
    height_point := fun b x hx v hv => by
      have hpy := (C x).proj_lift x (hC x) _ (hmem x b x (hC x) hx v hv)
      rw [hpy, (hσ x b x (hC x) hx).2 _ hpy,
        (C x).coord_lift x (hC x) _ (hmem x b x (hC x) hx v hv), hσσ x b x (hC x) hx]
    point_height := fun b y hy => by
      rw [(hσ _ b _ (hC _) hy).2 y rfl, hσσ _ b _ (hC _) hy]
      exact (C (p y)).lift_coord y (hC _)
    contMDiffOn_height := fun b y hy =>
      (((C (p y)).contMDiffAt_signed hp hM (hC _) ((hU b).2.2 hy)).congr_of_eventuallyEq
        (hev b y hy)).contMDiffWithinAt
    contMDiffOn_point := fun b => ?_
    height_compat := fun b b' y hy hy' => abs_eq_abs.1 (by rw [abs_signed, abs_signed])
    positive := fun b y hy za zb zc hzc => by
      rw [(C (p y)).positive_signed (o := o) (L := L) hp hM (hC _) ((hU b).2.2 hy) za zb zc hzc]
      have h1 : differential J 𝓘(ℝ) (fun w => (C (p w)).signed o L b w) y zc =
          differential J 𝓘(ℝ) ((C (p y)).signed o L b) y zc :=
        congrArg (fun B : E' →L[ℝ] ℝ => B zc) (hev b y hy).mfderiv_eq
      rw [h1] }, rfl, rfl, fun b y => abs_signed _ y⟩
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h3 := (C x).proj_lift x (hC x) _ h2
  have h4 : ContMDiffAt I 𝓘(ℝ) ∞ (σ x b) x :=
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp x
      (((C x).contMDiffAt_signed (o := o) (L := L) hp hM (h3.symm ▸ hC x)
        (h3.symm ▸ (hU b).2.2 hx)).comp x (((C x).contMDiffAt_lift (hC x) h2).comp x
          (f := fun z : F => (z, (1 / 2 : ℝ))) (contMDiffAt_id.prodMk contMDiffAt_const)))
  have h5 : ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => (C x).lift z.1 (σ x b z.1 * z.2))
      (x, v) :=
    ((C x).contMDiffAt_lift (hC x) (hmem x b x (hC x) hx v hv)).comp (x, v)
      (f := fun z : F × ℝ => (z.1, σ x b z.1 * z.2))
      (contMDiffAt_fst.prodMk ((h4.comp (x, v) contMDiffAt_fst).mul contMDiffAt_snd))
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [(((C x).isOpen_domain.inter (hU b).1).prod isOpen_Ioo).mem_nhds
    (show (x, v) ∈ ((C x).domain ∩ U b) ×ˢ Ioo (-1 : ℝ) 1 from ⟨⟨hC x, hx⟩, hv⟩)] with z hz
  exact hpoint x b z.1 hz.1.1 hz.1.2 z.2 hz.2

end Heights

section OfOfficial

variable {o : Manifold.Orientation J M}

section Chart

variable {φ φ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsProductChart o I p φ e)
  (h' : IsProductChart o I p φ' e')

include h

omit [FiniteDimensional ℝ E'] in
/-- The point with a given height over a point of the surface depends smoothly on both. -/
theorem contMDiffAt_fibrePoint {x : F} {v : ℝ} (hx : x ∈ e.source) (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => IsProductChart.fibrePoint φ e z.1 z.2)
      (x, v) := by
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : F × ℝ => spaceEquiv (planeEquiv.symm (e z.1), z.2)) (x, v) :=
    spaceEquiv.contDiff.contMDiff.contMDiffAt.comp (x, v)
      ((planeEquiv.symm.contDiff.contMDiff.contMDiffAt.comp (x, v)
        ((h.base.1.contMDiffAt (e.open_source.mem_nhds hx)).comp (x, v)
          contMDiffAt_fst)).prodMk_space contMDiffAt_snd)
  have h2 := h.contMDiffAt_symm (h.fibrePoint_mem_source hx hv)
  rw [IsProductChart.fibrePoint, φ.right_inv (h.mem_target hx hv)] at h2
  exact h2.comp (x, v) h1

omit [FiniteDimensional ℝ E'] in
/-- The height in product coordinates as a coordinate of the fibres, if all points over the chart of
the surface have coordinates. -/
def fibreCoordinate (hs : p ⁻¹' e.source ⊆ φ.source) : FibreCoordinate I J p where
  domain := e.source
  coord y := φ y 2
  lift x v := IsProductChart.fibrePoint φ e x v
  isOpen_domain := e.open_source
  coord_mem y hy := h.height_mem (hs hy)
  proj_lift x hx v hv := h.proj_fibrePoint hx hv
  coord_lift x hx v hv := by
    rw [IsProductChart.fibrePoint, φ.right_inv (h.mem_target hx hv)]
    rfl
  lift_coord y hy := h.fibrePoint_eq (hs hy)
  contMDiffOn_coord y hy := by
    have h1 := h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hs hy))
    have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    exact (h2.contMDiff.contMDiffAt.comp y h1).contMDiffWithinAt
  contMDiffOn_lift := fun z hz => (contMDiffAt_fibrePoint h hz.1 hz.2).contMDiffWithinAt

include h'

omit [FiniteDimensional ℝ E'] in
/-- If the heights in two product coordinates agree up to sign, then the sign is that of the
determinant of the change of plane coordinates. -/
theorem height_eq_sign_mul (habs : ∀ w ∈ φ.source ∩ φ'.source, |φ' w 2| = |φ w 2|) {y : M}
    (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    φ' y 2 = (SignType.sign (Diagram.planeDet (fderiv ℝ (e' ∘ e.symm) (e (p y)) !₂[1, 0])
      (fderiv ℝ (e' ∘ e.symm) (e (p y)) !₂[0, 1])) : ℝ) * φ y 2 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hx := h.proj_mem_source hy
  have hm := h.fibrePoint_mem_source hx h0
  have hpm := h.proj_fibrePoint hx h0
  have hm' : IsProductChart.fibrePoint φ e (p y) 0 ∈ φ'.source := by
    rw [h.source_eq] at hm
    rw [h'.source_eq]
    exact ⟨hm.1, by rw [hpm]; exact h'.proj_mem_source hy'⟩
  have hz : φ (IsProductChart.fibrePoint φ e (p y) 0) 2 = 0 := by
    rw [IsProductChart.fibrePoint, φ.right_inv (h.mem_target hx h0)]
    rfl
  have hz' : φ' (IsProductChart.fibrePoint φ e (p y) 0) 2 = 0 := by
    rw [← abs_eq_zero, habs _ ⟨hm, hm'⟩, hz, abs_zero]
  have key := h.mul_height_sub_pos_iff h' hy hm hy' hpm.symm (φ y 2)
  rw [hz, hz', sub_zero, sub_zero] at key
  have h1 := habs y ⟨hy, hy'⟩
  rcases eq_or_ne (φ y 2) 0 with h2 | h2
  · rw [h2, mul_zero, ← abs_eq_zero, h1, h2, abs_zero]
  have h3 := key.2 (mul_self_pos.2 h2)
  rcases abs_eq_abs.1 h1 with h4 | h4
  · rw [h4, mul_assoc] at h3
    rw [h4, sign_pos (pos_of_mul_pos_left h3 (mul_self_pos.2 h2).le), SignType.coe_one, one_mul]
  · rw [h4, mul_assoc, mul_neg, mul_neg, neg_pos] at h3
    rw [h4, sign_neg (neg_of_mul_neg_left h3 (mul_self_pos.2 h2).le), SignType.coe_neg_one,
      neg_one_mul]

end Chart

omit [FiniteDimensional ℝ E'] in
/-- Every interior point has official coordinates. -/
theorem exists_mem_source (B : IntervalBundle o I p) {y : M} (hy : J.IsInteriorPoint y) :
    ∃ c ∈ B.charts, y ∈ c.1.source := by
  obtain ⟨c, hc, hyc⟩ := B.exists_mem_source' _ (B.isBundleOfIntervals.isInteriorPoint_proj y hy)
  refine ⟨c, hc, ?_⟩
  rw [(B.isProductChart' c hc).source_eq]
  exact ⟨hy, hyc⟩

/-- A fibre atlas and an official interval bundle **have the same heights** if every point with
official coordinates has the same height in both, up to sign. -/
def SameHeights (A : Canon.FibreAtlas I J hM o.toOther p) (B : IntervalBundle o I p) : Prop :=
  ∀ c ∈ B.charts, ∀ y ∈ c.1.source, |c.1 y 2| = |A.height (p y) y|

/-- An official interval bundle **extends over the boundary** if the boundary points lie over
boundary points of the surface, that is, the fibres are open intervals, and near each boundary point
of the surface the heights extend to a smooth coordinate of the fibres, up to sign. -/
structure ExtendsOverBoundary (B : IntervalBundle o I p) : Prop where
  /-- The boundary points lie over boundary points of the surface. -/
  isBoundaryPoint_proj : ∀ y, J.IsBoundaryPoint y → I.IsBoundaryPoint (p y)
  /-- Near a boundary point of the surface the heights extend to a coordinate of the fibres. -/
  exists_fibreCoordinate : ∀ b, I.IsBoundaryPoint b → ∃ C : FibreCoordinate I J p, b ∈ C.domain ∧
    ∀ c ∈ B.charts, ∀ y ∈ c.1.source, p y ∈ C.domain → |c.1 y 2| = |C.coord y|

omit [FiniteDimensional ℝ E'] in
/-- If there are no boundary points, every official interval bundle extends over the boundary. -/
theorem extendsOverBoundary [BoundarylessManifold J M] [BoundarylessManifold I F]
    (B : IntervalBundle o I p) : ExtendsOverBoundary B where
  isBoundaryPoint_proj y hy := absurd hy
    ((J.isInteriorPoint_iff_not_isBoundaryPoint y).1 BoundarylessManifold.isInteriorPoint)
  exists_fibreCoordinate b hb := absurd hb
    ((I.isInteriorPoint_iff_not_isBoundaryPoint b).1 BoundarylessManifold.isInteriorPoint)

/-- **An official interval bundle determines a fibre atlas** for given plane coordinates, which are
used over given open sets.  It exists exactly when the bundle extends over the boundary, and it is
unique by `SameHeights.agree`. -/
theorem exists_fibreAtlas (B : IntervalBundle o I p) (L : E ≃L[ℝ] ℝ × ℝ) {U : F → Set F}
    (hU : ∀ b, IsOpen (U b) ∧ b ∈ U b ∧ U b ⊆ (extChartAt I b).source) :
    (∃ A : Canon.FibreAtlas I J hM o.toOther p, A.model = L ∧ A.base = U ∧ SameHeights A B) ↔
      ExtendsOverBoundary B := by
  have := B.isManifold
  constructor
  · rintro ⟨A, -, -, h⟩
    refine ⟨fun y hy => ?_, fun b _ =>
      ⟨A.fibreCoordinate b, A.mem_base b, fun c hc y hy hb => ?_⟩⟩
    · rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hy ⊢
      exact fun h => hy (isInteriorPoint_of_proj A (A.mem_base _) h)
    · rw [h c hc y hy]
      exact (abs_height_eq A b hb).symm
  · intro h
    have hint : ∀ y, I.IsInteriorPoint (p y) → J.IsInteriorPoint y := fun y hy => by
      by_contra h1
      rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h1
      exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 (h.isBoundaryPoint_proj y h1) hy
    have hsrc : ∀ c ∈ B.charts, p ⁻¹' c.2.source ⊆ c.1.source := fun c hc y hy => by
      have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
      have hP := B.isProductChart' c hc
      rw [hP.source_eq]
      refine ⟨hint y ?_, hy⟩
      have h1 := hP.fibrePoint_mem_source hy h0
      have h2 := hP.proj_fibrePoint hy h0
      rw [hP.source_eq] at h1
      exact h2 ▸ B.isBundleOfIntervals.isInteriorPoint_proj _ h1.1
    have hp := B.isBundleOfIntervals.contMDiff
    have hC : ∀ x, ∃ C : FibreCoordinate I J p, x ∈ C.domain ∧
        ∀ c ∈ B.charts, ∀ y ∈ c.1.source, p y ∈ C.domain → |c.1 y 2| = |C.coord y| := fun x => by
      rcases I.isInteriorPoint_or_isBoundaryPoint x with hx | hx
      · obtain ⟨c, hc, hxc⟩ := B.exists_mem_source' x hx
        exact ⟨fibreCoordinate (B.isProductChart' c hc) (hsrc c hc), hxc, fun c' hc' y hy hyc =>
          B.abs_height_eq' c hc c' hc' y ⟨hsrc c hc hyc, hy⟩⟩
      · exact h.exists_fibreCoordinate x hx
    choose C hxC hCB using hC
    have hCC : ∀ x x' y, p y ∈ (C x).domain → p y ∈ (C x').domain →
        |(C x').coord y| = |(C x).coord y| := fun x x' y hx hx' => by
      refine tendsto_nhds_unique_of_frequently_eq
        ((C x').contMDiffAt_coord hp.continuous hx').continuousAt.abs
        ((C x).contMDiffAt_coord hp.continuous hx).continuousAt.abs ?_
      have h1 : ∃ᶠ w in 𝓝 y, w ∈ J.interior M := mem_closure_iff_frequently.1 (J.dense_interior y)
      have h2 : ∀ᶠ w in 𝓝 y, p w ∈ (C x).domain ∩ (C x').domain :=
        (((C x).isOpen_domain.inter (C x').isOpen_domain).preimage hp.continuous).mem_nhds
          ⟨hx, hx'⟩
      refine (h1.and_eventually h2).mono fun w hw => ?_
      obtain ⟨c, hc, hwc⟩ := exists_mem_source B hw.1
      rw [← hCB x' c hc w hwc hw.2.2, ← hCB x c hc w hwc hw.2.1]
    obtain ⟨A, hL, hA, habs⟩ := exists_of_coordinates (hM := hM) o.toOther hp hxC hCC L hU
    refine ⟨A, hL, hA, fun c hc y hy => ?_⟩
    rw [habs]
    exact hCB _ c hc y hy (hxC _)

namespace SameHeights

variable {A A' : Canon.FibreAtlas I J hM o.toOther p} {B : IntervalBundle o I p}

/-- **The heights in an official interval bundle** are those in its fibre atlas, with the sign of
the determinant of the change of plane coordinates. -/
theorem height_eq (h : SameHeights A B) [IsManifold I ∞ F]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) ×
      OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (hc : c ∈ B.charts) {y : M}
    (hy : y ∈ c.1.source) {b : F} (hb : p y ∈ A.base b) :
    c.1 y 2 = (SignType.sign (Diagram.planeDet
      (fderiv ℝ (c.2 ∘ (baseChart A b).symm) (baseChart A b (p y)) !₂[1, 0])
      (fderiv ℝ (c.2 ∘ (baseChart A b).symm) (baseChart A b (p y)) !₂[0, 1])) : ℝ) *
        A.height b y := by
  have hi := B.isProductChart' c hc
  have hy' : y ∈ (totalChart A b).source := by
    rw [hi.source_eq] at hy
    exact (mem_baseChart_source A b).2 ⟨B.isBundleOfIntervals.isInteriorPoint_proj y hy.1, hb⟩
  exact height_eq_sign_mul (isProductChart A b) hi
    (fun w hw => (h c hc w hw.2).trans (abs_height_eq A b hw.1.2).symm) hy' hy

/-- **The fibre atlas of an official interval bundle is unique**: two of them with the same plane
coordinates have the same heights and points over their common open sets. -/
theorem agree (h : SameHeights A B) (h' : SameHeights A' B) (hL : A'.model = A.model) {b x : F}
    (hx : x ∈ A.base b) (hx' : x ∈ A'.base b) :
    (∀ y, p y = x → A'.height b y = A.height b y) ∧
      ∀ v ∈ Ioo (-1 : ℝ) 1, A'.point b x v = A.point b x v := by
  have := B.isManifold
  have h1 : ∀ y, J.IsInteriorPoint y → |A'.height (p y) y| = |A.height (p y) y| := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := exists_mem_source B hy
    rw [← h c hc y hyc, h' c hc y hyc]
  exact ⟨fun y hy => FibreAtlas.height_eq h1 hL (hy.symm ▸ hx) (hy.symm ▸ hx'),
    fun v hv => point_eq h1 hL hx hx' hv⟩

end SameHeights

end OfOfficial

end Published3.Links.FibreAtlas
