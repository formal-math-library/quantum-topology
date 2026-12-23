/-
The tube of a handle slide drawn in space.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.KirbySlide.StraightSlide
import Canon.Lemmas.FurtherNotions.KirbyValue.Coupons
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut
import Canon.Lemmas.RibbonGraph.AxisGerm

/-!
# The tube of a handle slide drawn in space

A component slides over another one, which is the core of a tube.  Without the spheres of the cut
the tube is drawn in space, with the orientation of the picture.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.tube`: the tube.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.free`: its part off the spheres.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.drawn`: this part drawn in space.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The tube of a handle slide in the coordinates of the boxes along it: the depth, the place and
the parameter along the core.  The core has the place `3 / 4`, and the parallel along which the
other component runs after the slide has the place `1 / 4`. -/
def tube (q : ℝ × ℝ × ℝ) : V.region.Front :=
  S.piece (slideTube (q.2.2, 3 / 4 - q.2.1), q.1)

/-- The part of one turn along the tube off the spheres of the cut. -/
def free : Set (ℝ × ℝ × ℝ) :=
  {q | |q.1| < 1 ∧ |3 / 4 - q.2.1| < 1 ∧ q.2.2 ∈ Ioo 0 1 ∧ S.tube q ∉ V.region.pages {S.radius}}

/-- The tube drawn in space. -/
def drawn (q : ℝ × ℝ × ℝ) : Space :=
  invFunOn (V.region.point (S.tube 0)) (V.cut (cutRadius fun _ => S.radius)) (S.tube q)

variable {q : ℝ × ℝ × ℝ}

/-- The spheres of the slide are spheres of a cut. -/
theorem isCut : V.IsCut (cutRadius fun _ => S.radius) :=
  isCut_cutRadius fun _ _ => S.radius_mem

/-- The tube is a local diffeomorphism near its core. -/
theorem isLocalDiffeomorphAt_tube (h1 : |q.1| < 1) (h2 : |3 / 4 - q.2.1| < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ S.tube q := by
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.2.2, 3 / 4 - q.2.1, q.1)
  have hA : HasFDerivAt A (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) q :=
    hasFDerivAt_snd.snd.prodMk ((hasFDerivAt_snd.fst.const_sub _).prodMk hasFDerivAt_fst)
  exact (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => by fun_prop) hA (Involutive.bijective fun v => by simp)).comp (𝓡 3)
      V.region.Front ((S.isPiece.isTube boxVector.finrank_eq).isLocalDiffeomorphAt (A q) h2 h1)

/-- The front boundary without the spheres of the cut is drawn in space. -/
theorem image_cut_eq : V.region.point (S.tube 0) '' V.cut (cutRadius fun _ => S.radius) =
    (V.region.pages {S.radius})ᶜ :=
  image_cut S.radius_mem

variable {S}

/-- The part of the tube off the spheres is open. -/
theorem isOpen_free : IsOpen S.free := by
  have h0 : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h0' : IsOpen {q : ℝ × ℝ × ℝ | |3 / 4 - q.2.1| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h1 : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < 1 ∧ |3 / 4 - q.2.1| < 1 ∧ q.2.2 ∈ Ioo 0 1} :=
    h0.inter (h0'.inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
  have h2 : IsOpen (V.region.pages {S.radius})ᶜ := by
    rw [← S.image_cut_eq]
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt (V.cut _).isOpen fun p hp =>
      Region.isLocalDiffeomorphAt_point (cut_le_outside S.isCut hp)
  convert ContinuousOn.isOpen_inter_preimage (f := S.tube) (fun q hq =>
    (S.isLocalDiffeomorphAt_tube hq.1 hq.2.1).contMDiffAt.continuousAt.continuousWithinAt) h1 h2
    using 1
  ext q
  exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩

/-- The points of the tube off the spheres are drawn in space. -/
theorem mem_image_of_mem_free (hq : q ∈ S.free) :
    S.tube q ∈ V.region.point (S.tube 0) '' V.cut (cutRadius fun _ => S.radius) := by
  rw [image_cut_eq]
  exact hq.2.2.2

/-- The tube is drawn off the spheres of the cut. -/
theorem drawn_mem (hq : q ∈ S.free) : S.drawn q ∈ V.cut (cutRadius fun _ => S.radius) :=
  invFunOn_mem (mem_image_of_mem_free hq)

/-- The point that is drawn is the point of the tube. -/
theorem point_drawn (hq : q ∈ S.free) : V.region.point (S.tube 0) (S.drawn q) = S.tube q :=
  invFunOn_eq (mem_image_of_mem_free hq)

/-- The drawn point of the tube is a drawing of this point. -/
theorem drawn_mem_trace (hq : q ∈ S.free) : S.drawn q ∈ V.region.trace {S.tube q} :=
  (Region.mem_trace_iff_point (cut_le_outside S.isCut (drawn_mem hq))).2 (point_drawn hq)

/-- The only point of the region of the cut that draws a given point of the tube. -/
theorem eq_drawn {p : Space} (hp : p ∈ V.cut (cutRadius fun _ => S.radius))
    (h : p ∈ V.region.trace {S.tube q}) : p = S.drawn q := by
  have h1 : V.region.point (S.tube 0) p = S.tube q :=
    (Region.mem_trace_iff_point (cut_le_outside S.isCut hp)).1 h
  rw [drawn, ← h1]
  exact ((injOn_point_cut S.isCut).leftInvOn_invFunOn hp).symm

/-- The tube drawn in space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_drawn (hq : q ∈ S.free) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ S.drawn q := by
  refine (S.isLocalDiffeomorphAt_tube hq.1 hq.2.1).comp (𝓡 3) Space ?_
  rw [← point_drawn hq]
  exact Manifold.isLocalDiffeomorphAt_invFunOn (V.cut _).isOpen (injOn_point_cut S.isCut)
    (drawn_mem hq) (Region.isLocalDiffeomorphAt_point (cut_le_outside S.isCut (drawn_mem hq)))

/-- The tube drawn in space is smooth. -/
theorem contDiffOn_drawn : ContDiffOn ℝ ∞ S.drawn S.free := fun _ hq =>
  (isLocalDiffeomorphAt_drawn hq).contMDiffAt.contDiffAt.contDiffWithinAt

/-- The tube is drawn without double points. -/
theorem injOn_drawn : InjOn S.drawn S.free := fun q hq q' hq' e => by
  have h := (point_drawn hq).symm.trans ((congrArg _ e).trans (point_drawn hq'))
  obtain ⟨h1, k, h2⟩ := (S.isPiece.isTube boxVector.finrank_eq).exists_eq_add
    (q.2.2, 3 / 4 - q.2.1, q.1) (q'.2.2, 3 / 4 - q'.2.1, q'.1) hq.2.1 hq.1 hq'.2.1 hq'.1 h
  simp only [Prod.mk.injEq, sub_right_inj] at h1 h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := And.intro hq.2.2.1 hq'.2.2.1
  have h6 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
  have h7 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [h7, Int.cast_zero, add_zero] at h2
  exact Prod.ext h1.2.symm (Prod.ext h1.1.symm h2.symm)

/-! ### The orientation -/

/-- The coordinates of a handle slide and those of the boxes along its tube. -/
def slideCoord : (ℂ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun y := (y.2, y.1.re, y.1.im)
  invFun q := (⟨q.2.1, q.2.2⟩, q.1)
  map_add' _ _ := rfl
  map_smul' _ _ := by simp
  left_inv _ := rfl
  right_inv _ := rfl

/-- The determinant of a linear map, in the coordinates of the boxes along the tube. -/
theorem det_eq_det3 (L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : L.det = det3 (slideCoord (L (0, 1)))
    (slideCoord (L (1, 0))) (slideCoord (L (Complex.I, 0))) := by
  let c := slideCoord.toContinuousLinearEquiv
  have h := det3_eq_det ((c : (ℂ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (L.comp
    (c.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℂ × ℝ)))
  have h1 : L.det = LinearMap.det ((c : (ℂ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (L.comp
      (c.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℂ × ℝ)) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) :=
    (LinearMap.det_conj (L : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) slideCoord).symm
  rw [h1, ← h]
  rfl

/-- In the box of the slide the tube is drawn by an affine map. -/
theorem tube_eq {y : ℂ × ℝ} (h : |y.1.im| ≤ 1 / 4) (h1 : y.1.re ∈ Icc (-5 / 4 : ℝ) (7 / 4)) :
    S.tube (slideCoord y) = S.piece (⟨(y.1.re - 1 / 4) / 2, 11 / 5 * y.1.im⟩, y.2) := by
  show S.piece (slideTube (y.1.im, 3 / 4 - y.1.re), y.2) = _
  rw [slideTube_of_abs_le h (by linarith [h1.2]) (by linarith [h1.1])]
  congr 2
  refine Complex.ext ?_ ?_ <;> simp
  ring

/-- The tube is drawn with the orientation of the picture. -/
theorem det_drawn_pos (hq : q ∈ S.free) :
    0 < det3 (fderiv ℝ (toCube V.height ∘ S.drawn) q (1, 0, 0))
      (fderiv ℝ (toCube V.height ∘ S.drawn) q (0, 1, 0))
      (fderiv ℝ (toCube V.height ∘ S.drawn) q (0, 0, 1)) := by
  let v := (Module.finBasis ℝ (ℂ × ℝ)).orientation
  obtain ⟨o, ho⟩ := V.region.exists_orientation_boxVector (S.tube 0) v
  let c := slideCoord.toContinuousLinearEquiv
  let D : Set (ℂ × ℝ) := {y | |y.2| < 1 ∧ |3 / 4 - y.1.re| < 1}
  have hD : IsPreconnected D := by
    have h1 : Convex ℝ {y : ℂ × ℝ | y.2 ∈ Ioo (-1 : ℝ) 1} :=
      (convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℂ ℝ)
    have h2 : Convex ℝ {y : ℂ × ℝ | y.1.re ∈ Ioo (-1 / 4 : ℝ) (7 / 4)} :=
      (convex_Ioo _ _).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))
    convert (h1.inter h2).isPreconnected using 1
    ext y
    refine and_congr abs_lt (abs_lt.trans ⟨fun h => ?_, fun h => ?_⟩)
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hc : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ c y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => c.contDiff.contDiffAt) c.hasFDerivAt c.bijective
  have hloc : ∀ y ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (S.tube ∘ c) y := fun y hy =>
    (hc y).comp (𝓡 3) V.region.Front (S.isLocalDiffeomorphAt_tube (q := c y) hy.1 hy.2)
  have hd : ∀ p y, p + boxVector y ∈ V.region.outside → MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3)
      (fun y => V.region.point (S.tube 0) (p + boxVector y)) y := fun p y hy =>
    ((Region.contMDiffAt_point hy).mdifferentiableAt (by simp)).comp y
      (hasFDerivAt_add_boxVector p y).differentiableAt.mdifferentiableAt
  -- the orientation in the box
  have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o (S.tube ∘ c) 0 := by
    let A : (ℂ × ℝ) →L[ℝ] ℂ × ℝ := S.scale • ((((1 / 2 : ℝ) • Complex.ofRealCLM.comp
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) + (11 / 5 : ℝ) •
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight Complex.I).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ))
    have hA : ∀ y : ℂ × ℝ, A y =
        S.scale • ((⟨y.1.re / 2, 11 / 5 * y.1.im⟩, y.2) : ℂ × ℝ) := fun y => by
      refine congrArg (fun z : ℂ × ℝ => S.scale • z) (Prod.ext (Complex.ext ?_ ?_) rfl) <;> simp
      ring
    have hdet : 0 < (fderiv ℝ A 0).det := by
      rw [A.fderiv, det_eq_det3, hA, hA, hA]
      have := S.scale_pos
      simp [slideCoord, det3]
      positivity
    let p : Space := S.centre + S.scale • boxVector (⟨-1 / 8, 0⟩, 0)
    have hp : ∀ y : ℂ × ℝ, p + boxVector (A y) =
        S.centre + S.scale • boxVector (⟨(y.1.re - 1 / 4) / 2, 11 / 5 * y.1.im⟩, y.2) := fun y => by
      rw [hA, map_smul, add_assoc, ← smul_add, ← map_add]
      congr 3
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      ring
    have hev : ∀ᶠ y : ℂ × ℝ in 𝓝 0, V.region.point (S.tube 0) (p + boxVector (A y)) =
        (S.tube ∘ c) y ∧ p + boxVector (A y) ∈ V.region.outside := by
      have h1 : ∀ᶠ y : ℂ × ℝ in 𝓝 0, |y.1.re| < 1 / 10 ∧ |y.1.im| < 1 / 10 ∧ |y.2| < 1 := by
        refine (IsOpen.mem_nhds (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) ?_)
        · exact isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const
        · exact isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const
        · exact isOpen_lt continuous_snd.abs continuous_const
        · simp
      filter_upwards [h1] with y hy
      obtain ⟨h1, h2, h3⟩ := hy
      obtain ⟨h4, h5⟩ := abs_lt.1 h1
      have hB : ((⟨(y.1.re - 1 / 4) / 2, 11 / 5 * y.1.im⟩ : ℂ), y.2) ∈ slideBox := by
        refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, h3.le⟩
        · show _ ≤ (y.1.re - 1 / 4) / 2
          linarith
        · show (y.1.re - 1 / 4) / 2 ≤ _
          linarith
        · show |11 / 5 * y.1.im| ≤ _
          rw [abs_mul, abs_of_pos (by norm_num)]
          linarith
      have h6 := cut_le_outside S.isCut (S.mem_cut _ hB)
      rw [hp]
      refine ⟨((Region.mem_trace_iff_point h6).1 (S.mem_trace _ hB)).trans ?_, h6⟩
      exact (tube_eq (h2.le.trans (by norm_num)) ⟨by linarith, by linarith⟩).symm
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (hev.mono fun y hy => hy.1)
    refine Manifold.Orientation.PreservesAt.comp
      (f := A) (g := fun y => V.region.point (S.tube 0) (p + boxVector y))
      (ho p (A 0) hev.self_of_nhds.2)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos v hdet) (hd p _ hev.self_of_nhds.2)
      A.differentiableAt.mdifferentiableAt
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o (S.tube ∘ c) (c.symm q) :=
    h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hD hloc (by
      simp [D]; norm_num) ⟨hq.1, hq.2.1⟩
  let F : ℂ × ℝ → ℂ × ℝ := boxVector.symm ∘ S.drawn ∘ c
  have hdq := (isLocalDiffeomorphAt_drawn hq).contMDiffAt.contDiffAt.differentiableAt (by simp)
  let b := boxVector.toContinuousLinearEquiv
  have hF : HasFDerivAt F (((b.symm : Space →L[ℝ] ℂ × ℝ).comp (fderiv ℝ S.drawn q)).comp
      (c : (ℂ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) (c.symm q) := by
    refine HasFDerivAt.comp _ (g := b.symm ∘ S.drawn) ?_ c.hasFDerivAt
    rw [c.apply_symm_apply]
    exact b.symm.hasFDerivAt.comp q hdq.hasFDerivAt
  have h2 : 0 < (fderiv ℝ F (c.symm q)).det := by
    have hmem := cut_le_outside S.isCut (drawn_mem hq)
    have e1 : boxVector (F (c.symm q)) = S.drawn q := by
      show boxVector (boxVector.symm (S.drawn (c (c.symm q)))) = _
      rw [LinearEquiv.apply_symm_apply, c.apply_symm_apply]
    obtain ⟨B₀, hB, hBo⟩ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v) F (c.symm q) := by
      refine Manifold.Orientation.PreservesAt.of_comp_left
        (g := fun y => V.region.point (S.tube 0) (0 + boxVector y)) (ho 0 _ ?_)
        (h1.congr_of_eventuallyEq ?_) (hd 0 _ ?_) hF.differentiableAt.mdifferentiableAt
      · rwa [e1, zero_add]
      · have h3 : ∀ᶠ y in 𝓝 (c.symm q), c y ∈ S.free :=
          c.continuous.continuousAt.eventually (by
            rw [c.apply_symm_apply]
            exact isOpen_free.mem_nhds hq)
        filter_upwards [h3] with y hy
        refine Eq.trans (point_drawn hy).symm ?_
        show _ = V.region.point _ (0 + boxVector (boxVector.symm (S.drawn (c y))))
        rw [zero_add, LinearEquiv.apply_symm_apply]
      · rwa [e1, zero_add]
    let B : (ℂ × ℝ) ≃ₗ[ℝ] ℂ × ℝ := B₀
    have e2 : (B : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) = (fderiv ℝ F (c.symm q)).toLinearMap :=
      LinearMap.ext fun v => (hB v).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)
    show 0 < LinearMap.det (fderiv ℝ F (c.symm q)).toLinearMap
    rw [← e2]
    exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq v).1 hBo
  rw [hF.fderiv, det_eq_det3] at h2
  have h3 : ∀ w, fderiv ℝ (toCube V.height ∘ S.drawn) q w =
      fderiv ℝ (toCube V.height) (S.drawn q) (fderiv ℝ S.drawn q w) := fun w => by
    rw [fderiv_comp q ((contDiff_toCube V.height).differentiable (by simp) _) hdq]
    rfl
  simp only [h3, fderiv_toCube]
  have e2 : ∀ y, slideCoord ((((b.symm : Space →L[ℝ] ℂ × ℝ).comp (fderiv ℝ S.drawn q)).comp
      (c : (ℂ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) y) = (-fderiv ℝ S.drawn q (c y) 1,
        fderiv ℝ S.drawn q (c y) 0, fderiv ℝ S.drawn q (c y) 2) := fun _ => rfl
  rw [e2, e2, e2, show c (0, 1) = (1, 0, 0) from rfl, show c (1, 0) = (0, 1, 0) from rfl,
    show c (Complex.I, 0) = (0, 0, 1) by simp [c, slideCoord]] at h2
  have h4 := V.height_pos
  have h5 : 0 < 1 / (1 + S.drawn q 1 ^ 2) / Real.pi * (1 / (1 + S.drawn q 0 ^ 2) / Real.pi) /
      (V.height + 2) := by positivity
  refine (mul_pos h5 h2).trans_eq ?_
  simp only [det3]
  ring

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
