/-
The standard sphere with three holes glued to the flat torus with one hole.
-/
import Canon.Lemmas.Bordism.TorusPlug
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.FurtherTheory.SMoveTorus.Lines
import Canon.Lemmas.FurtherTheory.SMoveTorus.Shear
import Canon.Lemmas.FurtherTheory.SMoveTorus.StandardBody
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One

/-!
# The configuration of an S-move

The standard sphere with three holes, glued at its second and third circles by the straightened
band of the Riemann sphere, is the flat torus with one round hole and the line of the first
winding class.  The glued circle goes to the line `x = 1/2` and the segment between the glued
circles to the line `y = 1/2`.

## Main definitions

* `FurtherTheory.SMoveTorus.threeHoled`, `threeHoledStandard`: the sphere and its standard model.
* `FurtherTheory.SMoveTorus.oneHoled`: the torus.
* `FurtherTheory.SMoveTorus.gluing`: the gluing.
-/

open Set Function Metric Topology OnePoint AlgebraicTopology
open scoped Manifold ComplexConjugate
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The centred affine parametrisation of the cap of the `k`-th hole preserves orientation. -/
theorem isOrientationPreservingAt_cap (k : Fin 3) (z : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => 2 * (k : ℕ) + w / 2) z := by
  refine (BordismPresentation.GenusZero.isOrientationPreservingAt_affine
    (c := (2⁻¹ : ℂ)) (by norm_num) (2 * (k : ℕ)) z).congr (Filter.Eventually.of_forall fun w => ?_)
  ring

/-- The caps of the three holes are apart. -/
theorem disjoint_cap {i j : Fin 3} (hij : i ≠ j) {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (2 * (i : ℕ) + v / 2 : ℂ) ≠ 2 * (j : ℕ) + w / 2 := by
  intro h
  have h1 := congrArg Complex.re h
  have := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | (simp at h1; linarith)

/-- The sphere with holes about `0`, `2`, `4`. -/
abbrev threeHoled : ParametrizedSurface where
  toExtendedSurface := StereoSphere.extended
  index := Fin 3
  disc k w := StereoSphere.model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)
  continuousOn_disc _ := (StereoSphere.model.continuous.comp
    (OnePoint.continuous_coe.comp
      (continuous_const.add (continuous_id.div_const 2)))).continuousOn
  injOn_disc _ _ _ _ _ h := (div_left_inj' (two_ne_zero (α := ℂ))).1
    (add_right_injective _ (OnePoint.coe_injective (StereoSphere.model.injective h)))
  disjoint_disc _ _ hij := disjoint_left.2 fun _ ⟨_, hv, e⟩ ⟨_, hw, e'⟩ =>
    disjoint_cap hij (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hw)
      (OnePoint.coe_injective (StereoSphere.model.injective (e.trans e'.symm)))
  preserves_disc k z _ := (StereoSphere.preservesOrientationAt_model _).comp_right
    (g := fun w : ℂ => 2 * (k : ℕ) + w / 2) (isOrientationPreservingAt_cap k z)

/-- It is the standard sphere with three holes. -/
def threeHoledStandard : StandardSphere threeHoled 3 where
  order := _root_.Equiv.refl _
  model := StereoSphere.model
  preserves := StereoSphere.preservesOrientationAt_model
  disc_eq _ _ _ := rfl

/-- The round hole of the torus: the unit disc turned by a half turn and shrunk to radius
`1/10` about the origin. -/
def holeDisc (w : ℂ) : Manifold.FlatTorus 2 :=
  torusPoint (-(1 / 10 : ℝ) • w)

theorem continuous_holeDisc : Continuous holeDisc :=
  continuous_torusPoint.comp (continuous_const.mul continuous_id |>.congr fun w =>
    (Complex.real_smul (x := -(1 / 10 : ℝ)) (z := w)).symm)

theorem injOn_holeDisc : InjOn holeDisc (closedBall 0 1) := by
  intro v hv w hw h
  have key : ∀ u ∈ closedBall (0 : ℂ) 1, (-(1 / 10 : ℝ) • u) ∈ centredSquare := by
    intro u hu
    have hu' := mem_closedBall_zero_iff.1 hu
    have := abs_le.1 ((Complex.abs_re_le_norm u).trans hu')
    have := abs_le.1 ((Complex.abs_im_le_norm u).trans hu')
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  exact smul_right_injective ℂ (by norm_num : -(1 / 10 : ℝ) ≠ 0)
    (injOn_torusPoint (key v hv) (key w hw) h)

theorem preservesOrientationAt_holeDisc (z : ℂ) :
    Surface.PreservesOrientationAt flatTorus.orientation holeDisc z := by
  refine (preservesOrientationAt_torusPoint _).comp_right
    (g := fun w : ℂ => -(1 / 10 : ℝ) • w) ?_
  refine (BordismPresentation.GenusZero.isOrientationPreservingAt_affine
    (c := (-(1 / 10) : ℂ)) (by norm_num) 0 z).congr (Filter.Eventually.of_forall fun w => ?_)
  simp [Algebra.smul_def]

/-- The torus with the line of the first winding class and one round hole. -/
abbrev oneHoled : ParametrizedSurface where
  toExtendedSurface := ⟨flatTorus, ℝ ∙ windingClassOne ℝ,
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      isLagrangian_periodForm_span_singleton (windingClassOne_ne_zero ℝ)⟩⟩
  index := Unit
  disc _ := holeDisc
  continuousOn_disc _ := continuous_holeDisc.continuousOn
  injOn_disc _ := injOn_holeDisc
  disjoint_disc i j hij := absurd (Subsingleton.elim i j) hij
  preserves_disc _ z _ := preservesOrientationAt_holeDisc z

/-- The map of the sphere onto the torus. -/
def glueMap (p : StereoSphere.S2) : Manifold.FlatTorus 2 :=
  sphereTorus (StereoSphere.model.symm p)

theorem glueMap_model (x : OnePoint ℂ) : glueMap (StereoSphere.model x) = sphereTorus x :=
  congrArg sphereTorus (StereoSphere.model.symm_apply_apply x)

theorem mem_twoHoled_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (z : OnePoint ℂ) ∈ twoHoled := by
  have h2 := norm_sub_norm_le (2 : ℂ) z
  have h4 := norm_sub_norm_le (4 : ℂ) z
  rw [norm_sub_rev, Complex.norm_ofNat] at h2 h4
  exact coe_mem_twoHoled.2 ⟨by linarith, by linarith⟩

/-- Inside the first cap the map is the parametrisation of the hole. -/
theorem sphereTorus_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    sphereTorus (z : OnePoint ℂ) = holeDisc (2 * z) := by
  have h : ‖2 * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  rw [holeDisc, ← sphereTorus_half h]
  congr 2
  ring

/-- Only the point itself goes to the image of a point of the first cap. -/
theorem eq_of_sphereTorus_eq {x : OnePoint ℂ} {z : ℂ} (hx : x ∈ twoHoled) (hz : ‖z‖ ≤ 1 / 2)
    (h : sphereTorus x = sphereTorus (z : OnePoint ℂ)) : x = (z : OnePoint ℂ) := by
  rcases (sphereTorus_eq_iff hx (mem_twoHoled_of_norm_le hz)).1 h with h | h | h
  · exact h
  · obtain ⟨v, hv, -, e⟩ := h
    have h4 : ‖z - 4‖ = 1 / 2 := by
      rw [OnePoint.coe_injective e, norm_reflect_sub, hv]
    have := norm_sub_norm_le (4 : ℂ) z
    rw [norm_sub_rev, Complex.norm_ofNat, h4] at this
    linarith
  · obtain ⟨v, hv, e, -⟩ := h
    obtain rfl := OnePoint.coe_injective e
    have := norm_sub_norm_le (2 : ℂ) z
    rw [norm_sub_rev, Complex.norm_ofNat, hv] at this
    linarith

/-- A point of the sphere without two discs lies on the torus off the open hole exactly when it is
off the open first cap. -/
theorem sphereTorus_mem_body_iff {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    sphereTorus x ∈ oneHoled.body ↔ x ∉ (fun z : ℂ => (z : OnePoint ℂ)) '' ball 0 (1 / 2) := by
  refine not_congr ⟨fun h => ?_, ?_⟩
  · obtain ⟨_, w, hw, e⟩ := mem_iUnion.1 h
    rw [mem_ball_zero_iff] at hw
    have hh : ‖w / 2‖ < 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have he : holeDisc w = sphereTorus x := e
    exact ⟨w / 2, mem_ball_zero_iff.2 hh,
      (eq_of_sphereTorus_eq hx hh.le (he.symm.trans (sphereTorus_half hw.le).symm)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    refine mem_iUnion.2 ⟨(), 2 * z, ?_, (sphereTorus_of_norm_le hz.le).symm⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith

/-- The points of the surface of the sphere in the coordinate. -/
theorem model_mem_body {x : OnePoint ℂ} :
    StereoSphere.model x ∈ threeHoled.body ↔
      x ∈ twoHoled ∧ x ∉ (fun z : ℂ => (z : OnePoint ℂ)) '' ball 0 (1 / 2) :=
  model_mem_body_iff threeHoledStandard x

theorem image_body_glueMap : glueMap '' threeHoled.body = oneHoled.body := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
    obtain ⟨h1, h2⟩ := model_mem_body.1 hp
    rw [glueMap_model]
    exact (sphereTorus_mem_body_iff h1).2 h2
  · intro hq
    obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ q)
    exact ⟨_, model_mem_body.2 ⟨hx, (sphereTorus_mem_body_iff hx).1 hq⟩, glueMap_model x⟩

theorem glueMap_eq_iff {p : threeHoled.surface.carrier} (hp : p ∈ threeHoled.body)
    {p' : threeHoled.surface.carrier} (hp' : p' ∈ threeHoled.body) :
    glueMap p = glueMap p' ↔
      p = p' ∨ threeHoled.Seam 1 2 p p' ∨ threeHoled.Seam 1 2 p' p := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  obtain ⟨y, rfl⟩ := StereoSphere.model.surjective p'
  rw [glueMap_model, glueMap_model]
  refine (sphereTorus_eq_iff (model_mem_body.1 hp).1 (model_mem_body.1 hp').1).trans ?_
  exact or_congr StereoSphere.model.injective.eq_iff.symm
    (or_congr (seam_iff (P := threeHoledStandard)).symm (seam_iff (P := threeHoledStandard)).symm)

theorem continuousOn_glueMap : ContinuousOn glueMap threeHoled.body :=
  continuousOn_sphereTorus.comp StereoSphere.model.symm.continuous.continuousOn fun p hp =>
    (model_mem_body (x := StereoSphere.model.symm p)).1
      ((congrArg (· ∈ threeHoled.body) (StereoSphere.model.apply_symm_apply p)).mpr hp) |>.1

theorem glueMap_disc (w : ℂ) (hw : ‖w‖ ≤ 1) :
    glueMap (threeHoled.disc 0 w) = holeDisc w := by
  refine (glueMap_model _).trans ?_
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
  exact sphereTorus_half hw

/-! ### Orientation -/

/-- The finite points outside the closed glued discs. -/
def outside : Set ℂ :=
  {z | 1 / 2 < ‖z - 2‖ ∧ 1 / 2 < ‖z - 4‖}

theorem isOpen_outside : IsOpen outside :=
  (isOpen_lt (α := ℝ) continuous_const ((continuous_id.sub continuous_const).norm)).inter
    (isOpen_lt (α := ℝ) continuous_const ((continuous_id.sub continuous_const).norm))

theorem injOn_outside : InjOn (fun z : ℂ => sphereTorus (z : OnePoint ℂ)) outside := by
  intro z hz w hw h
  rcases (sphereTorus_eq_iff (coe_mem_twoHoled.2 ⟨hz.1.le, hz.2.le⟩)
    (coe_mem_twoHoled.2 ⟨hw.1.le, hw.2.le⟩)).1 h with h | h | h
  · exact OnePoint.coe_injective h
  · obtain ⟨v, hv, e, -⟩ := h
    exact absurd (OnePoint.coe_injective e ▸ hv) hz.1.ne'
  · obtain ⟨v, hv, e, -⟩ := h
    exact absurd (OnePoint.coe_injective e ▸ hv) hw.1.ne'

theorem continuousOn_outside : ContinuousOn (fun z : ℂ => sphereTorus (z : OnePoint ℂ)) outside :=
  continuousOn_sphereTorus.comp OnePoint.continuous_coe.continuousOn
    fun _ hz => coe_mem_twoHoled.2 ⟨hz.1.le, hz.2.le⟩

/-- Outside the glued discs the coordinate goes to the torus preserving orientation. -/
theorem preservesOrientationAt_sphereTorus {w : ℂ} (hw : w ∈ outside) :
    Surface.PreservesOrientationAt flatTorus.orientation
      (fun z : ℂ => sphereTorus (z : OnePoint ℂ)) w := by
  obtain ⟨h, hh1, hh⟩ : ∃ h : ℝ, 1 ≤ |h| ∧ (0 ≤ w.im ∧ w.im ≤ h ∨ w.im ≤ 0 ∧ h ≤ w.im) := by
    rcases le_total 0 w.im with h | h
    · exact ⟨w.im + 1, by rw [abs_of_nonneg (by linarith)]; linarith, Or.inl ⟨h, by linarith⟩⟩
    · exact ⟨w.im - 1, by rw [abs_of_nonpos (by linarith)]; linarith, Or.inr ⟨h, by linarith⟩⟩
  let K : Set ℂ := segment ℝ w ⟨w.re, h⟩ ∪ segment ℝ ⟨w.re, h⟩ ⟨0, h⟩ ∪ segment ℝ ⟨0, h⟩ 0
  have hK : IsPreconnected K :=
    (((convex_segment _ _).isPreconnected).union _ (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected).union (⟨0, h⟩ : ℂ)
      (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected
  have hKU : K ⊆ outside := by
    have far : ∀ z : ℂ, 1 / 2 < |z.re - 2| ∧ 1 / 2 < |z.re - 4| ∨ 1 / 2 < |z.im| →
        z ∈ outside := fun z hz => by
      rcases hz with ⟨a, b⟩ | a
      · exact ⟨a.trans_le (by simpa using Complex.abs_re_le_norm (z - 2)),
          b.trans_le (by simpa using Complex.abs_re_le_norm (z - 4))⟩
      · exact ⟨a.trans_le (by simpa using Complex.abs_im_le_norm (z - 2)),
          a.trans_le (by simpa using Complex.abs_im_le_norm (z - 4))⟩
    rintro z ((⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩) | ⟨a, b, ha, hb, hab, rfl⟩)
    · obtain rfl : a = 1 - b := by linarith
      have him : |w.im| ≤ |(1 - b) * w.im + b * h| := by
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (by nlinarith)]
          nlinarith
        · rw [abs_of_nonpos h1, abs_of_nonpos (by nlinarith)]
          nlinarith
      have key : ∀ c : ℝ, 1 / 2 < ‖w - c‖ →
          1 / 2 < ‖((1 - b) • w + b • (⟨w.re, h⟩ : ℂ)) - c‖ := fun c hc => by
        refine hc.trans_le ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
          Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, smul_eq_mul]
        rw [show (1 - b) * w.re + b * w.re - c = w.re - c by ring]
        have := sq_le_sq.2 him
        linarith
      exact ⟨by simpa using key 2 (by simpa using hw.1), by simpa using key 4 (by simpa using hw.2)⟩
    · refine far _ (Or.inr ?_)
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, ← add_mul, hab, one_mul]
      linarith
    · refine far _ (Or.inl ?_)
      simp
      norm_num
  refine BordismPresentation.preservesOrientationAt_of_isPreconnected (o := flatTorus.orientation)
    finrank_euclideanSpace_fin isOpen_outside continuousOn_outside injOn_outside hK hKU
    (Or.inr (right_mem_segment ℝ _ _)) ?_ (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
  refine Surface.PreservesOrientationAt.congr ((preservesOrientationAt_holeDisc _).comp_right
    (g := fun z : ℂ => 2 * z) ((BordismPresentation.GenusZero.isOrientationPreservingAt_affine
      (c := (2 : ℂ)) two_ne_zero 0 0).congr (Filter.Eventually.of_forall fun z => add_zero _))) ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  exact (sphereTorus_of_norm_le (mem_closedBall_zero_iff.1 hz)).symm

/-- The coordinate of a point of the sphere. -/
def coordinate (p : StereoSphere.S2) : ℂ :=
  (StereoSphere.model.symm p).elim 0 id

theorem coordinate_model (z : ℂ) : coordinate (StereoSphere.model (z : OnePoint ℂ)) = z := by
  simp [coordinate]

/-- Near a finite point outside the glued discs the gluing map preserves orientation. -/
theorem preserves_glueMap_finite {φ : ℂ → threeHoled.surface.carrier} {z u : ℂ}
    (hu : φ z = StereoSphere.model (u : OnePoint ℂ)) (hout : u ∈ outside) (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt threeHoled.surface.orientation φ z) :
    Surface.PreservesOrientationAt oneHoled.surface.orientation (glueMap ∘ φ) z := by
  have hopen : range (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) ∈ 𝓝 (φ z) :=
    (StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpen_range.mem_nhds
      ⟨u, hu.symm⟩
  have hev : φ =ᶠ[𝓝 z] fun v => StereoSphere.model (coordinate (φ v) : OnePoint ℂ) := by
    filter_upwards [hc.preimage_mem_nhds hopen] with v ⟨a, ha⟩
    rw [← ha, coordinate_model]
  have hg : ContinuousAt (fun v => coordinate (φ v)) z := by
    refine ContinuousAt.comp (g := coordinate) ?_ hc
    rw [hu]
    change ContinuousAt ((fun x : OnePoint ℂ => x.elim 0 id) ∘ StereoSphere.model.symm) _
    refine ContinuousAt.comp ?_ StereoSphere.model.symm.continuous.continuousAt
    rw [StereoSphere.model.symm_apply_apply]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have ho := TorusPlug.isOrientationPreservingAt_of_model hg
    (Surface.PreservesOrientationAt.congr
      (show Surface.PreservesOrientationAt StereoSphere.extended.surface.orientation φ z from h)
      hev)
  have he : coordinate (φ z) = u := by rw [hu, coordinate_model]
  refine ((preservesOrientationAt_sphereTorus (by rw [he]; exact hout)).comp_right
    (g := fun v => coordinate (φ v)) ho).congr ?_
  filter_upwards [hev] with v hv
  exact ((congrArg glueMap hv).trans (glueMap_model _)).symm

/-- The inverted coordinate about infinity. -/
def farChart (v : ℂ) : StereoSphere.S2 :=
  StereoSphere.invert (StereoSphere.model (v : OnePoint ℂ))

theorem farChart_zero : farChart 0 = StereoSphere.model ∞ :=
  StereoSphere.invert_model_zero

theorem farChart_of_ne_zero {v : ℂ} (hv : v ≠ 0) :
    farChart v = StereoSphere.model ((v⁻¹ : ℂ) : OnePoint ℂ) :=
  StereoSphere.invert_model hv

theorem preservesOrientationAt_farChart (v : ℂ) :
    Surface.PreservesOrientationAt threeHoled.surface.orientation farChart v :=
  (StereoSphere.preservesOrientationAt_model v).comp_homeomorph
    (StereoSphere.model.continuous.comp OnePoint.continuous_coe).continuousAt
    StereoSphere.preserves_invert

theorem continuous_farChart : Continuous farChart :=
  StereoSphere.invert.continuous.comp
    (StereoSphere.model.continuous.comp OnePoint.continuous_coe)

theorem inv_mem_outside {v : ℂ} (hv : v ≠ 0) (h : ‖v‖ < 1 / 8) : v⁻¹ ∈ outside := by
  have hn : 8 < ‖v⁻¹‖ := by
    rw [norm_inv]
    exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 hv) (by linarith)
  have h2 := norm_sub_norm_le v⁻¹ 2
  have h4 := norm_sub_norm_le v⁻¹ 4
  rw [Complex.norm_ofNat] at h2 h4
  exact ⟨by linarith, by linarith⟩

theorem farChart_mem {v : ℂ} (h : ‖v‖ < 1 / 8) :
    StereoSphere.model.symm (farChart v) ∈ twoHoled := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [farChart_zero, StereoSphere.model.symm_apply_apply]
    exact infty_mem_twoHoled
  · rw [farChart_of_ne_zero hv, StereoSphere.model.symm_apply_apply]
    obtain ⟨a, b⟩ := inv_mem_outside hv h
    exact coe_mem_twoHoled.2 ⟨a.le, b.le⟩

theorem injOn_glueMap_farChart : InjOn (glueMap ∘ farChart) (ball 0 (1 / 8)) := by
  intro v hv w hw h
  rw [mem_ball_zero_iff] at hv hw
  have hno : ∀ {a : ℂ}, ‖a‖ < 1 / 8 →
      ∀ y, ¬ IsReflected (StereoSphere.model.symm (farChart a)) y := by
    rintro a ha y ⟨u, hu, e, -⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [farChart_zero, StereoSphere.model.symm_apply_apply] at e
      exact OnePoint.infty_ne_coe u e
    · rw [farChart_of_ne_zero ha0, StereoSphere.model.symm_apply_apply] at e
      obtain rfl := OnePoint.coe_injective e
      exact (inv_mem_outside ha0 ha).1.ne' hu
  rcases (sphereTorus_eq_iff (farChart_mem hv) (farChart_mem hw)).1 h with h | h | h
  · exact OnePoint.coe_injective
      (StereoSphere.model.injective
        (StereoSphere.invert.injective (StereoSphere.model.symm.injective h)))
  · exact absurd h (hno hv _)
  · exact absurd h (hno hw _)

/-- Near infinity the gluing map preserves orientation. -/
theorem preserves_glueMap_infty {φ : ℂ → threeHoled.surface.carrier} {z : ℂ}
    (hu : φ z = StereoSphere.model ∞) (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt threeHoled.surface.orientation φ z) :
    Surface.PreservesOrientationAt oneHoled.surface.orientation (glueMap ∘ φ) z := by
  have hfar : Surface.PreservesOrientationAt oneHoled.surface.orientation
      (glueMap ∘ farChart) 0 := by
    refine BordismPresentation.preservesOrientationAt_of_isPreconnected (o := flatTorus.orientation)
      finrank_euclideanSpace_fin isOpen_ball (continuousOn_sphereTorus.comp
        (StereoSphere.model.symm.continuous.comp continuous_farChart).continuousOn
        fun v hv => farChart_mem (mem_ball_zero_iff.1 hv))
      injOn_glueMap_farChart (convex_ball _ _).isPreconnected subset_rfl
      (z := (1 / 16 : ℂ)) (by simp; norm_num) ?_ (mem_ball_self (by norm_num))
    exact preserves_glueMap_finite (farChart_of_ne_zero (by norm_num))
      (inv_mem_outside (by norm_num) (by norm_num)) continuous_farChart.continuousAt
      (preservesOrientationAt_farChart _)
  let ψ : ℂ → threeHoled.surface.carrier := StereoSphere.invert ∘ φ
  have hψz : ψ z = StereoSphere.model ((0 : ℂ) : OnePoint ℂ) := by
    exact (congrArg StereoSphere.invert hu).trans StereoSphere.invert_model_infty
  have hψc : ContinuousAt ψ z := StereoSphere.invert.continuous.continuousAt.comp hc
  have hopen : range (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) ∈ 𝓝 (ψ z) :=
    (StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpen_range.mem_nhds
      ⟨0, hψz.symm⟩
  have hev : ψ =ᶠ[𝓝 z] fun v => StereoSphere.model (coordinate (ψ v) : OnePoint ℂ) := by
    filter_upwards [hψc.preimage_mem_nhds hopen] with v ⟨a, ha⟩
    rw [← ha, coordinate_model]
  have hg : ContinuousAt (fun v => coordinate (ψ v)) z := by
    refine ContinuousAt.comp (g := coordinate) ?_ hψc
    rw [hψz]
    change ContinuousAt ((fun x : OnePoint ℂ => x.elim 0 id) ∘ StereoSphere.model.symm) _
    refine ContinuousAt.comp ?_ StereoSphere.model.symm.continuous.continuousAt
    rw [StereoSphere.model.symm_apply_apply]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have ho := TorusPlug.isOrientationPreservingAt_of_model hg
    ((show Surface.PreservesOrientationAt StereoSphere.extended.surface.orientation ψ z from
      h.comp_homeomorph hc StereoSphere.preserves_invert).congr hev)
  have he : coordinate (ψ z) = 0 := by rw [hψz, coordinate_model]
  refine ((he.symm ▸ hfar).comp_right (g := fun v => coordinate (ψ v)) ho).congr ?_
  filter_upwards [hev] with v hv
  change glueMap (StereoSphere.invert _) = glueMap (φ v)
  rw [← hv]
  exact congrArg glueMap (show StereoSphere.invert (StereoSphere.invert (φ v)) = φ v from by
    obtain ⟨x, hx⟩ := StereoSphere.model.surjective (φ v)
    rw [← hx]
    induction x using OnePoint.rec with
    | infty => rw [StereoSphere.invert_model_infty, StereoSphere.invert_model_zero]
    | coe a =>
      rcases eq_or_ne a 0 with rfl | ha
      · rw [StereoSphere.invert_model_zero, StereoSphere.invert_model_infty]
      · rw [StereoSphere.invert_model ha, StereoSphere.invert_model (inv_ne_zero ha), inv_inv])

theorem mem_outside_of_model_notMem {u : ℂ}
    (h : ∀ k : Fin 3, ∀ w : ℂ, ‖w‖ ≤ 1 → (2 * (k : ℕ) + w / 2 : ℂ) ≠ u) : u ∈ outside := by
  have key : ∀ k : Fin 3, 1 / 2 < ‖u - 2 * (k : ℕ)‖ := fun k => by
    by_contra hk
    refine h k (2 * (u - 2 * (k : ℕ))) ?_ (by ring)
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have h1 := key 1
  have h2 := key 2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem preserves_glueMap (φ : ℂ → threeHoled.surface.carrier) (z : ℂ)
    (hz : φ z ∈ threeHoled.openBody) (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt threeHoled.surface.orientation φ z) :
    Surface.PreservesOrientationAt oneHoled.surface.orientation (glueMap ∘ φ) z := by
  obtain ⟨x, hx⟩ := StereoSphere.model.surjective (φ z)
  induction x using OnePoint.rec with
  | infty => exact preserves_glueMap_infty hx.symm hc h
  | coe u =>
    exact preserves_glueMap_finite hx.symm (mem_outside_of_model_notMem fun k w hw e =>
      hz (mem_iUnion.2 ⟨k, w, mem_closedBall_zero_iff.2 hw,
        (congrArg (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) e).trans hx⟩)) hc h

/-! ### The collapse -/

/-- The two glued circles and the caps in them, in the coordinate. -/
def capPoints : Set (OnePoint ℂ) :=
  (fun z : ℂ => (z : OnePoint ℂ)) '' (closedBall 2 (1 / 2) ∪ closedBall 4 (1 / 2))

theorem model_mem_caps {x : OnePoint ℂ} :
    StereoSphere.model x ∈
        threeHoled.disc 1 '' closedBall 0 1 ∪ threeHoled.disc 2 '' closedBall 0 1 ↔
      x ∈ capPoints := by
  constructor
  · rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩) <;>
      obtain rfl := StereoSphere.model.injective e <;>
        rw [mem_closedBall_zero_iff] at hw
    · refine ⟨_, Or.inl ?_, rfl⟩
      norm_num
      linarith
    · refine ⟨_, Or.inr ?_, rfl⟩
      norm_num
      linarith
  · rintro ⟨z, hz | hz, rfl⟩ <;> rw [mem_closedBall, dist_eq_norm] at hz
    · refine Or.inl ⟨2 * (z - 2), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      · show StereoSphere.model _ = _
        congr 2
        norm_num
    · refine Or.inr ⟨2 * (z - 4), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      · show StereoSphere.model _ = _
        congr 2
        norm_num

theorem mem_capPoints_of_isReflected {x y : OnePoint ℂ} (h : IsReflected x y) :
    x ∈ capPoints ∧ y ∈ capPoints := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨⟨z, Or.inl (by rw [mem_closedBall, dist_eq_norm]; linarith), rfl⟩,
    ⟨_, Or.inr (by rw [mem_closedBall, dist_eq_norm, norm_reflect_sub]; linarith), rfl⟩⟩

/-- The caps have one image in the pinched sphere. -/
theorem pinch_model_eq {x y : OnePoint ℂ} (hx : x ∈ capPoints) (hy : y ∈ capPoints) :
    threeHoled.pinch 1 2 (StereoSphere.model x) = threeHoled.pinch 1 2 (StereoSphere.model y) :=
  Quot.sound (show threeHoled.CapRel 1 2 _ _ from ⟨model_mem_caps.2 hx, model_mem_caps.2 hy⟩)

/-- The map of the sphere without two discs onto the pinched sphere. -/
def pinchedSphere : C(twoHoled, threeHoled.Pinched 1 2) :=
  (threeHoled.pinch 1 2).comp
    ⟨fun x => StereoSphere.model x, StereoSphere.model.continuous.comp continuous_subtype_val⟩

theorem pinchedSphere_apply (x : twoHoled) :
    pinchedSphere x = threeHoled.pinch 1 2 (StereoSphere.model x) :=
  rfl

/-- The map of the sphere without two discs onto the torus. -/
def sphereTorusMap : C(twoHoled, Manifold.FlatTorus 2) :=
  ⟨fun x => sphereTorus x, continuousOn_sphereTorus.domRestrict⟩

theorem factorsThrough_pinchedSphere :
    Function.FactorsThrough pinchedSphere sphereTorusMap := by
  intro x y h
  rw [pinchedSphere_apply, pinchedSphere_apply]
  rcases (sphereTorus_eq_iff x.2 y.2).1 (show sphereTorus x = sphereTorus y from h) with h | h | h
  · rw [h]
  · exact pinch_model_eq (mem_capPoints_of_isReflected h).1 (mem_capPoints_of_isReflected h).2
  · exact pinch_model_eq (mem_capPoints_of_isReflected h).2 (mem_capPoints_of_isReflected h).1

theorem isQuotientMap_sphereTorusMap : IsQuotientMap sphereTorusMap :=
  have : CompactSpace twoHoled := isCompact_iff_compactSpace.1 isClosed_twoHoled.isCompact
  sphereTorusMap.continuous.isClosedMap.isQuotientMap sphereTorusMap.continuous fun q =>
    let ⟨x, hx, he⟩ := surjOn_sphereTorus (mem_univ q)
    ⟨⟨x, hx⟩, he⟩

theorem exists_collapse : ∃ c : C(Manifold.FlatTorus 2, threeHoled.Pinched 1 2),
    c.comp sphereTorusMap = pinchedSphere :=
  ⟨_, isQuotientMap_sphereTorusMap.lift_comp pinchedSphere factorsThrough_pinchedSphere⟩

/-- The map of the torus onto the pinched sphere. -/
def collapse : C(Manifold.FlatTorus 2, threeHoled.Pinched 1 2) :=
  exists_collapse.choose

theorem collapse_sphereTorus {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    collapse (sphereTorus x) = threeHoled.pinch 1 2 (StereoSphere.model x) := by
  have h := ContinuousMap.congr_fun exists_collapse.choose_spec ⟨x, hx⟩
  rw [ContinuousMap.comp_apply, pinchedSphere_apply] at h
  exact h

/-! ### The Lagrangian line -/

theorem mem_range_line_zero {q : Manifold.FlatTorus 2} :
    q ∈ coordinateLine 0 ↔ ∃ y : ℝ, proj (pt (1 / 2) y) = q := by
  constructor
  · intro hq
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q 1)
    refine ⟨y, funext fun i => ?_⟩
    fin_cases i
    · exact (show q 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) from hq).symm
    · exact hy
  · rintro ⟨y, rfl⟩
    rfl

open Classical in
/-- The first coordinate on the coordinate plane of the sphere, with the value `1/2` on the caps. -/
def planeFirstCoordinate (x : OnePoint ℂ) : AddCircle (1 : ℝ) :=
  if x ∈ twoHoled then sphereTorus x 0 else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

/-- The first coordinate of the torus on the sphere, with the value `1/2` on the caps. -/
def firstCoordinate (p : StereoSphere.S2) : AddCircle (1 : ℝ) :=
  planeFirstCoordinate (StereoSphere.model.symm p)

theorem firstCoordinate_model (x : OnePoint ℂ) :
    firstCoordinate (StereoSphere.model x) = planeFirstCoordinate x :=
  congrArg planeFirstCoordinate (StereoSphere.model.symm_apply_apply x)

theorem sphereTorus_circle {z : ℂ} (hz : ‖z - 2‖ = 1 / 2) :
    sphereTorus (z : OnePoint ℂ) 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨y, hy⟩ := image_circle.subset
    (mem_image_of_mem sphereTorus (mem_image_of_mem (fun v : ℂ => (v : OnePoint ℂ))
      (show z ∈ sphere (2 : ℂ) (1 / 2) by rwa [mem_sphere, dist_eq_norm])))
  rw [← hy]
  rfl

theorem firstCoordinate_cap {x : OnePoint ℂ} (hx : x ∈ capPoints) :
    firstCoordinate (StereoSphere.model x) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [firstCoordinate_model, planeFirstCoordinate]
  split_ifs with h
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨a, b⟩ := coe_mem_twoHoled.1 h
    rcases hz with hz | hz <;> rw [mem_closedBall, dist_eq_norm] at hz
    · exact sphereTorus_circle (le_antisymm hz a)
    · have hz' : ‖(6 - conj z) - 2‖ = 1 / 2 := by
        rw [← le_antisymm hz b, ← Complex.norm_conj (z - 4), ← norm_neg]
        congr 1
        simp only [map_sub, map_ofNat]
        ring
      have e : sphereTorus ((6 - conj z : ℂ) : OnePoint ℂ) = sphereTorus (z : OnePoint ℂ) :=
        (sphereTorus_eq_iff (mem_twoHoled_of_isReflected ⟨_, hz', rfl, rfl⟩).1 h).2
          (Or.inr (Or.inl ⟨_, hz', rfl, by simp [map_sub, map_ofNat]⟩))
      rw [← e]
      exact sphereTorus_circle hz'
  · rfl

theorem continuous_firstCoordinate : Continuous firstCoordinate := by
  suffices h : Continuous planeFirstCoordinate from h.comp StereoSphere.model.symm.continuous
  have h1 : ContinuousOn planeFirstCoordinate twoHoled :=
    ((continuous_apply (0 : Fin 2)).comp_continuousOn continuousOn_sphereTorus).congr
      fun x hx => if_pos hx
  have h2 : ContinuousOn planeFirstCoordinate capPoints :=
    continuousOn_const.congr fun x hx => (firstCoordinate_model x).symm.trans
      (firstCoordinate_cap hx)
  have hc : IsClosed capPoints :=
    (((isCompact_closedBall (2 : ℂ) _).union (isCompact_closedBall (4 : ℂ) _)).image
      OnePoint.continuous_coe).isClosed
  have hu : twoHoled ∪ capPoints = univ := eq_univ_of_forall fun x => by
    by_cases h : x ∈ twoHoled
    · exact Or.inl h
    · exact Or.inr (image_mono (union_subset_union ball_subset_closedBall ball_subset_closedBall)
        (notMem_compl_iff.1 h))
  have h := h1.union_of_isClosed h2 isClosed_twoHoled hc
  rwa [hu, continuousOn_univ] at h

/-- The first coordinate on the pinched sphere. -/
def pinchedCoordinate : C(threeHoled.Pinched 1 2, AddCircle (1 : ℝ)) :=
  ⟨Quot.lift firstCoordinate fun p p' h => by
    obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
    obtain ⟨y, rfl⟩ := StereoSphere.model.surjective p'
    rw [firstCoordinate_cap (model_mem_caps.1 h.1), firstCoordinate_cap (model_mem_caps.1 h.2)],
    continuous_quot_lift _ continuous_firstCoordinate⟩

/-- The section of the first coordinate at height `1/2`. -/
def horizontalCircle : C(AddCircle (1 : ℝ), Manifold.FlatTorus 2) :=
  ⟨fun a => coordPoint a ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
    continuous_coordPoint continuous_id continuous_const⟩

theorem horizontal_comp_collapse :
    (horizontalCircle.comp pinchedCoordinate).comp collapse = toLine 1 := by
  refine ContinuousMap.ext fun q => ?_
  obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ q)
  refine (congrArg (horizontalCircle.comp pinchedCoordinate) (collapse_sphereTorus hx)).trans ?_
  show coordPoint (firstCoordinate (StereoSphere.model x)) _ = Function.update (sphereTorus x) 1 _
  rw [firstCoordinate_model, planeFirstCoordinate, if_pos hx]
  funext i
  fin_cases i
  · exact (Function.update_of_ne (a' := (1 : Fin 2)) (a := (0 : Fin 2))
      (f := fun j => sphereTorus x j) (by decide) _).symm
  · exact (Function.update_self (1 : Fin 2) _ fun j => sphereTorus x j).symm

theorem map_toLine_windingClassOne :
    singularCohomologyB.map ℝ ℝ 1 (toLine 1) (windingClassOne ℝ) = windingClassOne ℝ := by
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 (homotopic_toLine 1)]
  refine eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_
  · rw [periodOne_map_matrixContinuousMap]
    simp [forgetMatrix]
  · rw [periodTwo_map_matrixContinuousMap]
    simp [forgetMatrix, periodTwo_windingClassOne]

theorem range_map_collapse :
    LinearMap.range (singularCohomologyB.map ℝ ℝ 1 collapse) = ℝ ∙ windingClassOne ℝ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [← classesVanishingOn_line_zero, classesVanishingOn, LinearMap.mem_ker,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    let p₀ := threeHoled.pinch 1 2 (StereoSphere.model ((2 : ℂ) : OnePoint ℂ))
    have h : collapse.comp (subsetIncl (coordinateLine (0 : Fin 2))) =
        ContinuousMap.const _ p₀ := by
      refine ContinuousMap.ext fun ⟨q, hq⟩ => ?_
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ :=
        image_circle.symm.subset (mem_range_line_zero.1 hq)
      rw [mem_sphere, dist_eq_norm] at hz
      refine (collapse_sphereTorus (mem_twoHoled_of_isReflected ⟨z, hz, rfl, rfl⟩).1).trans ?_
      exact pinch_model_eq ⟨z, Or.inl (by rw [mem_closedBall, dist_eq_norm]; linarith), rfl⟩
        ⟨2, Or.inl (mem_closedBall_self (by norm_num)), rfl⟩
    rw [h, singularCohomologyB.map_const ℝ ℝ one_ne_zero]
    rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨singularCohomologyB.map ℝ ℝ 1 (horizontalCircle.comp pinchedCoordinate)
      (windingClassOne ℝ), ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, horizontal_comp_collapse]
    exact map_toLine_windingClassOne

/-- **The gluing**: the circles `1` and `2` of the sphere with three holes glue to the torus with
one hole. -/
def gluing :
    Gluing threeHoled (threeHoledStandard.order 1) (threeHoledStandard.order 2) oneHoled where
  ne := by decide
  keep _ := 0
  injective_keep _ _ _ := rfl
  range_keep := by
    ext k
    simp only [threeHoledStandard, _root_.Equiv.refl_apply, mem_range, exists_const, mem_compl_iff,
      mem_insert_iff, mem_singleton_iff]
    revert k
    decide
  toFun := glueMap
  continuousOn_toFun := continuousOn_glueMap
  image_body := image_body_glueMap
  toFun_eq_iff _ hp _ hp' := glueMap_eq_iff hp hp'
  toFun_disc _ w hw := glueMap_disc w (mem_sphere_zero_iff_norm.1 hw).le
  preserves := preserves_glueMap
  collapse := collapse
  collapse_toFun p hp := by
    obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
    rw [glueMap_model]
    exact collapse_sphereTorus (model_mem_body.1 hp).1
  collapse_disc _ z hz := by
    rw [mem_closedBall_zero_iff] at hz
    have hz2 : ‖z / 2‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have h := collapse_sphereTorus (mem_twoHoled_of_norm_le hz2)
    rw [sphereTorus_of_norm_le hz2, mul_div_cancel₀ z two_ne_zero] at h
    refine h.trans ?_
    show _ = threeHoled.pinch 1 2 (StereoSphere.model _)
    simp
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℝ threeHoled.surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    rw [show (threeHoled.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (threeHoled.pinch (threeHoledStandard.order 1) (threeHoledStandard.order 2)))) = ⊤ from
      eq_top_iff.2 fun b _ => by
        rw [Submodule.mem_comap, Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 _ b) 0]
        exact Submodule.zero_mem _, Submodule.map_top]
    exact range_map_collapse.symm

theorem gluing_toFun_model (x : OnePoint ℂ) :
    gluing.toFun (threeHoledStandard.model x) = sphereTorus x :=
  glueMap_model x

/-- The glued circle goes to the line `x = 1/2`. -/
theorem seam_image :
    gluing.toFun '' (threeHoled.disc (threeHoledStandard.order 1) '' sphere 0 1) =
      coordinateLine 0 := by
  have h : coordinateLine (0 : Fin 2) = range fun y : ℝ => proj (pt (1 / 2) y) :=
    ext fun q => mem_range_line_zero
  rw [h, ← image_circle, image_image, image_image]
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨2 + w / 2, ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_div,
        mem_sphere_zero_iff_norm.1 hw, Complex.norm_ofNat]
    · refine (gluing_toFun_model _).symm.trans ?_
      show gluing.toFun _ = gluing.toFun (StereoSphere.model _)
      congr 3
      simp [threeHoledStandard]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere, dist_eq_norm] at hz
    refine ⟨2 * (z - 2), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, hz, Complex.norm_ofNat]
      norm_num
    · refine Eq.trans ?_ (gluing_toFun_model _)
      show gluing.toFun (StereoSphere.model _) = gluing.toFun _
      congr 3
      simp [threeHoledStandard]

/-- The segment between the glued circles goes to the line `y = 1/2`. -/
theorem segment_image :
    gluing.toFun '' (threeHoledStandard.model ''
        ((fun z : ℂ => (z : OnePoint ℂ)) '' segment ℝ (5 / 2) (7 / 2))) = coordinateLine 1 := by
  rw [image_image]
  refine ((image_congr fun x _ => gluing_toFun_model x).trans
    BordismPresentation.ModularFunctor.image_segment).trans ?_
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hq
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q 0)
    refine ⟨x, funext fun i => ?_⟩
    fin_cases i
    · exact hx
    · exact (show q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) from hq).symm

end FurtherTheory.SMoveTorus

end
