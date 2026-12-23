/-
Relative 2-handlebodies on the ball without 1-handles are the 2-handlebodies of framed links.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BallLink
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfBall
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoHandles

/-!
# Relative 2-handlebodies on the ball

The boundary connected sum of no handlebodies is the ball, so a relative 2-handlebody with `s = 0`
and `t = 0` is built on the ball.  Without 1-handles the half-space behind the slab is the closed
ball of dimension four without a point of its boundary, and the framed link in the slab is a framed
link in the 3-sphere without the pole.  So the total space is the 2-handlebody of this framed link
in the sense of `Kirby.IsTwoHandlebody`, without a point of its boundary.

## Main definitions

* `FurtherNotions.RelativeHandlebody.stretch h`: the slab of height `h` is stretched to the whole of
  space.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_ballMap`: the half-space behind the slab is the ball
  without the pole.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_isTwoHandlebody`: the total space is
  the 2-handlebody of the framed link.
-/

open Set Function Metric Module FoamCat TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The slab as space -/

/-- The slab of height `h` is stretched to the whole of space. -/
def stretch (h : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1, Real.tan (Real.pi * (p 2 / h - 1 / 2))]

/-- The whole of space is squeezed into the slab of height `h`. -/
def unstretch (h : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1, h * (Real.arctan (p 2) / Real.pi + 1 / 2)]

variable {h : ℝ}

/-- The squeezed points lie in the slab. -/
theorem unstretch_mem_slab (hh : 0 < h) (p : Space) : unstretch h p ∈ slab h := by
  have h1 := Real.neg_pi_div_two_lt_arctan (p 2)
  have h2 := Real.arctan_lt_pi_div_two (p 2)
  have h3 : -(1 / 2) < Real.arctan (p 2) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have h4 : Real.arctan (p 2) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  constructor
  · show 0 < h * (Real.arctan (p 2) / Real.pi + 1 / 2)
    exact mul_pos hh (by linarith)
  · show h * (Real.arctan (p 2) / Real.pi + 1 / 2) < h
    nlinarith

/-- A squeezed point is stretched back. -/
theorem stretch_unstretch (hh : 0 < h) (p : Space) : stretch h (unstretch h p) = p := by
  have h1 : Real.pi * (h * (Real.arctan (p 2) / Real.pi + 1 / 2) / h - 1 / 2) =
      Real.arctan (p 2) := by
    field_simp
    ring
  ext i
  fin_cases i
  · rfl
  · rfl
  · show Real.tan (Real.pi * (h * (Real.arctan (p 2) / Real.pi + 1 / 2) / h - 1 / 2)) = p 2
    rw [h1, Real.tan_arctan]

/-- The angle of a point of the slab. -/
theorem angle_mem {p : Space} (hp : p ∈ slab h) :
    Real.pi * (p 2 / h - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ : 0 < p 2 ∧ p 2 < h := hp
  have h3 : 0 < p 2 / h := div_pos h1 (h1.trans h2)
  have h4 : p 2 / h < 1 := (div_lt_one (h1.trans h2)).2 h2
  constructor <;> nlinarith [Real.pi_pos]

/-- A stretched point of the slab is squeezed back. -/
theorem unstretch_stretch {p : Space} (hp : p ∈ slab h) : unstretch h (stretch h p) = p := by
  have h0 : h ≠ 0 := ne_of_gt (lt_trans hp.1 hp.2)
  ext i
  fin_cases i
  · rfl
  · rfl
  · show h * (Real.arctan (Real.tan (Real.pi * (p 2 / h - 1 / 2))) / Real.pi + 1 / 2) = p 2
    rw [Real.arctan_tan (angle_mem hp).1 (angle_mem hp).2]
    field_simp
    ring

/-- Space is squeezed smoothly. -/
theorem contDiff_unstretch : ContDiff ℝ ∞ (unstretch h) := contDiff_piLp' 2 fun i => by
  have h1 (i : Fin 3) : ContDiff ℝ ∞ fun p : Space => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact contDiff_const.mul (((Real.contDiff_arctan.comp (h1 2)).div_const _).add contDiff_const)

/-- The slab is stretched smoothly. -/
theorem contDiffAt_stretch {p : Space} (hp : p ∈ slab h) : ContDiffAt ℝ ∞ (stretch h) p :=
    contDiffAt_piLp' 2 fun i => by
  have h1 (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : Space => p i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (angle_mem hp)).ne').comp p
      (contDiffAt_const.mul (((h1 2).div_const _).sub contDiffAt_const))

/-- Space is squeezed with its orientation. -/
theorem det_fderiv_unstretch_pos (hh : 0 < h) (p : Space) :
    0 < (fderiv ℝ (unstretch h) p).det := by
  have hD (i : Fin 3) (v : Space) :
      (fderiv ℝ (unstretch h) p v) i = fderiv ℝ (fun x => unstretch h x i) p v := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
      ((contDiff_unstretch (h := h)).differentiable (by simp) p).hasFDerivAt
    exact (DFunLike.congr_fun h1.fderiv v).symm
  have h0 (v : Space) : fderiv ℝ (fun x => unstretch h x 0) p v = v 0 :=
    DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv v
  have h1 (v : Space) : fderiv ℝ (fun x => unstretch h x 1) p v = v 1 :=
    DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).fderiv v
  obtain ⟨c, hc, h2⟩ : ∃ c > 0, ∀ v : Space, fderiv ℝ (fun x => unstretch h x 2) p v = c * v 2 := by
    have h3 := ((((Real.hasDerivAt_arctan (p 2)).div_const Real.pi).add_const (1 / 2)).const_mul
      h).comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    exact ⟨_, by positivity, fun v => DFunLike.congr_fun h3.fderiv v⟩
  refine lt_of_lt_of_eq ?_ (Manifold.Orientation.basisFun_det_apply_single
    (fderiv ℝ (unstretch h) p).toLinearMap)
  rw [Basis.det_apply, Matrix.det_fin_three]
  simpa [Basis.toMatrix_apply, hD, h0, h1, h2] using hc

/-- The half-space is squeezed behind the slab by a local diffeomorphism. -/
theorem isLocalDiffeomorph_thicken_unstretch (hh : 0 < h) :
    IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (thicken (unstretch h)) := fun x =>
  isLocalDiffeomorphAt_of_invOn (g := thicken (stretch h)) (V := {x | face x ∈ slab h}) isOpen_univ
    ((slab h).isOpen.preimage continuous_face)
    (fun _ _ => (contMDiffAt_of_ambient (contDiffAt_thickenAmbient contDiff_unstretch.contDiffAt)
      (.of_forall (val_thicken _))).contMDiffWithinAt)
    (fun _ hx => (contMDiffAt_of_ambient (contDiffAt_thickenAmbient (contDiffAt_stretch hx))
      (.of_forall (val_thicken _))).contMDiffWithinAt)
    (fun x _ => by
      show face (thicken _ x) ∈ slab h
      rw [face_thicken]
      exact unstretch_mem_slab hh _)
    (fun _ _ => mem_univ _)
    ⟨fun x _ => ext_face (by simp [stretch_unstretch hh]) (by simp),
      fun x hx => ext_face (by simp [unstretch_stretch hx]) (by simp)⟩ (mem_univ x)

/-- **Without 1-handles the 4-manifold behind the slab is the ball without a boundary point.** -/
theorem Region.exists_ballMap (R : Region) (hR : R.feet = ∅) (hh : 0 < h)
    (hc : R.carrier = slab h) :
    ∃ G : R.Body → UnitBall.Pt, IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ G ∧ Injective G ∧
      range G = {p | UnitBall.val p ≠ pole} ∧ R.bodyOrientation.Preserves UnitBall.orientation G ∧
      ∀ p : R.outside, G (R.frontFace (R.toFront p)) =
        UnitBall.retract (Knot.stereoInv (stretch h p)) := by
  have hm (x : EuclideanHalfSpace 4) : thicken (unstretch h) x ∈ R.back := by
    refine ⟨?_, by simp [hR]⟩
    show face (thicken (unstretch h) x) ∈ R.carrier
    rw [hc, face_thicken]
    exact unstretch_mem_slab hh _
  have hs (x : R.back) : face x.1 ∈ slab h := hc ▸ x.2.1
  have h1 := Manifold.isLocalDiffeomorph_codRestrict_opens
    (isLocalDiffeomorph_thicken_unstretch hh) R.back hm
  let Φ : EuclideanHalfSpace 4 → R.Body := fun x => R.toBody ⟨thicken (unstretch h) x, hm x⟩
  have hΦ : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ Φ := fun x =>
    (h1 x).comp _ _ (R.isLocalDiffeomorph_toBody _)
  have hinj : Injective Φ := fun x y e => by
    obtain e | ⟨φ, hφ, -⟩ := toBody_eq_toBody_iff.1 e
    · have e1 : thicken (stretch h) (thicken (unstretch h) x) =
        thicken (stretch h) (thicken (unstretch h) y) := congrArg _ e
      have e2 (x : EuclideanHalfSpace 4) : thicken (stretch h) (thicken (unstretch h) x) = x :=
        ext_face (by simp [stretch_unstretch hh]) (by simp)
      rwa [e2, e2] at e1
    · rw [hR] at hφ
      exact hφ.elim
  have hback (x : R.back) : Φ (thicken (stretch h) x) = R.toBody x :=
    congrArg R.toBody (Subtype.ext (ext_face (by simp [unstretch_stretch (hs x)]) (by simp)))
  have hsurj : Surjective Φ := fun y => by
    obtain ⟨x, rfl⟩ := R.surjective_toBody y
    exact ⟨_, hback x⟩
  have hpres : (Manifold.Orientation.ofModel (𝓡∂ 4)
      (-(Manifold.Orientation.euclidean 4).toFun 0)).Preserves R.bodyOrientation Φ := fun x => by
    have h2 : 0 < (fderiv ℝ (thickenAmbient (unstretch h)) x.1).det := by
      rw [det_fderiv_thickenAmbient (contDiff_unstretch.differentiable (by simp) _)]
      exact det_fderiv_unstretch_pos hh _
    refine (preserves_toBody _).comp (Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.restrictOpens_preserves _ R.back _)
      (preservesAt_of_ambient (contDiffAt_thickenAmbient contDiff_unstretch.contDiffAt)
        (.of_forall (val_thicken _)) h2 _) ?_ ((h1 x).mdifferentiableAt (by simp)))
      ((R.isLocalDiffeomorph_toBody _).mdifferentiableAt (by simp))
      ((h1 x).mdifferentiableAt (by simp))
    exact contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  let D := hΦ.diffeomorphOfBijective ⟨hinj, hsurj⟩
  refine ⟨toBall ∘ D.symm, fun x => (D.symm.isLocalDiffeomorph x).comp _ _
    (isLocalDiffeomorph_toBall _), ?_, ?_, ?_, fun p => ?_⟩
  · exact (LeftInverse.injective ofBall_toBall).comp D.symm.injective
  · refine (Surjective.range_comp (f := D.symm) D.symm.surjective toBall).trans ?_
    exact Subset.antisymm (range_subset_iff.2 toBall_ne_pole) fun p hp => ⟨_, toBall_ofBall hp⟩
  · intro x
    exact (preservesAt_toBall _).comp (Manifold.Orientation.Preserves.diffeomorph_symm hpres x)
      ((isLocalDiffeomorph_toBall _).mdifferentiableAt (by simp))
      ((D.symm.isLocalDiffeomorph x).mdifferentiableAt (by simp))
  · have h2 : D.symm (R.frontFace (R.toFront p)) = behind (stretch h p) 0 := by
      refine D.toEquiv.symm_apply_eq.2 ?_
      rw [frontFace_toFront, ← hback, thicken_behind_zero]
      rfl
    show toBall (D.symm _) = _
    rw [h2, toBall_behind_zero]

/-- **A relative 2-handlebody on the ball without 1-handles is the 2-handlebody of a framed link.**
Its total space is the 2-handlebody `Y` of a framed link `L` in the 3-sphere without a point of the
boundary.  The bands `S¹ × [-1, 1]` of a tube that gives the framing of `L` are the bands of the
half tubes, drawn in the slab: the slab is stretched to the whole of space, which is the sphere
without the pole. -/
theorem Handlebody.IsTotalSpace.exists_isTwoHandlebody {W : Handlebody 0 0} (hW : W.handles = ∅)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) 1 X] {oX : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
    {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hX : W.IsTotalSpace oX T f k) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) 1 Y) (oY : Manifold.Orientation (𝓡∂ 4) Y)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (S : Knot.Tube L.toLink) (g : X → Y) (y : Y),
      Kirby.IsTwoHandlebody L Y oY ∧
      (∀ i, (S.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      (∀ (i) (u : Circle) (r : ℝ) (p : W.region.outside),
        T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = W.region.frontFace (W.region.toFront p) →
          S i (Complex.arg u, r) = Knot.stereoInv (stretch W.height p)) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧ range g = {y}ᶜ ∧
      (𝓡∂ 4).IsBoundaryPoint y ∧ oX.Preserves oY g := by
  have hh : 0 < W.height := one_pos.trans_le W.one_le_height
  have hR : W.region.feet = ∅ := by
    show standardFeet 0 0 ∪ W.handles ∪ standardFeet 0 W.height = ∅
    simp [standardFeet, hW]
  obtain ⟨G, hG, hGi, hGr, hGo, hGf⟩ := W.region.exists_ballMap hR hh rfl
  have hT := hX.isHalfTubeFamily
  have hT' : IsHalfTubeFamily fun i => G ∘ T i :=
    ⟨fun i p => (hT.isLocalDiffeomorph i p).comp _ _ (hG _),
      fun i j p q e => hT.injective i j p q (hGi e)⟩
  obtain ⟨Y, _, _, _, _, _, oY, f', k', hY, hoY⟩ :=
    exists_isTwoHandleAttachment UnitBall.orientation hT'
  obtain ⟨L, S, hL, hS, hST⟩ := hY.exists_isTwoHandlebody hT' hoY
  have hoff (b) (hb : G b ∈ attachingCircles fun i => G ∘ T i) : b ∈ attachingCircles T := by
    obtain ⟨i, u, e⟩ := hb
    exact ⟨i, u, hGi e⟩
  obtain ⟨g, hg, hgi, hgf, hgk⟩ := hX.isTwoHandleAttachment.exists_map hT hY hG hGi (e := id)
    injective_id one_pos (fun i u w _ => rfl) hoff
  have hp : UnitBall.val (UnitBall.retract pole) = pole := UnitBall.coe_retract norm_pole.le
  have hpG : UnitBall.retract pole ∉ range G := by
    rw [hGr]
    exact fun h => h hp
  have hpT : UnitBall.retract pole ∉ attachingCircles fun i => G ∘ T i := fun ⟨i, u, e⟩ =>
    hpG ⟨_, e⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, oY, L, S, g, f' (UnitBall.retract pole),
    hL, hS, ?_, hg, hgi, ?_, ?_, ?_⟩
  · exact fun i u r p e =>
      injective_ballFace ((hST i u r).symm.trans ((congrArg G e).trans (hGf p)))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ e
      obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.isTwoHandleAttachment.exists_eq x
      · rw [hgf b hb] at e
        exact hpG ⟨b, hY.injOn (fun h => hb (hoff b h)) hpT e⟩
      · rw [hgk i 0 v (by simp)] at e
        exact hY.handle_zero_ne hpT _ _ e
    · intro hy
      obtain ⟨c, hc, rfl⟩ | ⟨i, v, rfl⟩ := hY.exists_eq y
      · have h1 : c ∈ range G := by
          rw [hGr]
          rintro h
          exact hy (congrArg f' (UnitBall.val_injective (h.trans hp.symm)))
        obtain ⟨b, rfl⟩ := h1
        exact ⟨f b, hgf b fun ⟨i, u, e⟩ => hc ⟨i, u, congrArg G e⟩⟩
      · exact ⟨_, hgk i 0 v (by simp)⟩
  · refine ((hY.isLocalDiffeomorphAt _ hpT).isBoundaryPoint_iff (by simp)).1 ?_
    rw [UnitBall.isBoundaryPoint_iff, hp, norm_pole]
  · exact hX.isTwoHandleAttachment.preserves hT hY hX.preservesAt hoY hG hGo hoff hg hgf

end FurtherNotions.RelativeHandlebody

end
