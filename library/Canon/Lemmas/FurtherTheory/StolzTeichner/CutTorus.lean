import Canon.Lemmas.FurtherTheory.StolzTeichner.AxisCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.MovedCharts
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Super Euclidean tori cut into annuli

Two parallel circles cut the tori into two annuli, from which they are glued as bordisms.

## Main definitions

* `FurtherTheory.SuperTorus.cutCollar`: the tori as a collar whose core consists of the two circles.
* `FurtherTheory.SuperTorus.firstAnnulus`, `secondAnnulus`: the annuli as bordisms.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SuperTorus

open CSManifold

section Side

open Real

/-- The sine of an angle of the torus, which tells the two sides of the circles apart. -/
def side (y : AddCircle (1 : ℝ)) : ℝ := (AddCircle.toCircle y : ℂ).im

theorem side_coe (y : ℝ) : side y = sin (2 * π * y) := by
  rw [side, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem continuous_side : Continuous side :=
  Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)

theorem side_eq_zero_iff {j : ℤ} {y : ℝ} (h : |y - j / 2| < 1 / 2) :
    side y = 0 ↔ y = j / 2 := by
  rw [side_coe, sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hy : y = n / 2 := by
      have := pi_ne_zero
      field_simp at hn ⊢
      linarith
    rw [hy, ← sub_div, abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos, ← Int.cast_sub,
      ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h
    rw [hy, h]
  · rintro rfl
    exact ⟨j, by ring⟩

theorem mem_closure_side {y : AddCircle (1 : ℝ)} (h : side y = 0) :
    y ∈ closure {y | 0 < side y} ∩ closure {y | side y < 0} := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hc : Continuous fun r : ℝ => (r : AddCircle (1 : ℝ)) := AddCircle.continuous_mk' 1
  have h₁ : t ∈ closure (Ioo t (t + 1 / 2)) := by
    rw [closure_Ioo (by norm_num)]
    exact left_mem_Icc.2 (by norm_num)
  have h₂ : t ∈ closure (Ioo (t - 1 / 2) t) := by
    rw [closure_Ioo (by norm_num)]
    exact right_mem_Icc.2 (by norm_num)
  have hs : ∀ r, side ↑(t + r) = cos (2 * π * t) * sin (2 * π * r) := fun r => by
    have h' := (side_coe t).symm.trans h
    rw [side_coe, mul_add, sin_add, h', zero_mul, zero_add]
  have h₃ : ∀ r ∈ Ioo t (t + 1 / 2), 0 < sin (2 * π * (r - t)) := fun r hr =>
    sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos (sub_pos.2 hr.1)) (by nlinarith [hr.2, pi_pos])
  have h₄ : ∀ r ∈ Ioo (t - 1 / 2) t, sin (2 * π * (r - t)) < 0 := fun r hr =>
    sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg two_pi_pos (sub_neg.2 hr.2))
      (by nlinarith [hr.1, pi_pos])
  have hr : ∀ r : ℝ, side r = cos (2 * π * t) * sin (2 * π * (r - t)) := fun r => by
    rw [← hs, add_sub_cancel]
  rcases sin_eq_zero_iff_cos_eq.1 ((side_coe t).symm.trans h) with e | e
  · rw [e] at hr
    exact ⟨map_mem_closure hc h₁ fun r hr' => by simpa [hr] using h₃ r hr',
      map_mem_closure hc h₂ fun r hr' => by simpa [hr] using h₄ r hr'⟩
  · rw [e] at hr
    exact ⟨map_mem_closure hc h₂ fun r hr' => by simpa [hr] using h₄ r hr',
      map_mem_closure hc h₁ fun r hr' => by simpa [hr] using h₃ r hr'⟩

end Side

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {τ : EuclideanSpace ℝ (Fin p) → ℂ}
  (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 < (τ s).im) (s : ℤˣ × ℤˣ)

/-- The translation by `-jτ/2`. -/
def halfPoint (j : ℤ) : PlanePoint (superDomain p q V) ⊤ :=
  smoothPoint q (τ := fun v => -(j / 2) * τ v) (contDiffOn_const.mul hτ)

/-- The coordinate `z - jτ/2` on a small open set, as a chart of the tori. -/
def axisChart (j : ℤ) {U : Opens (wholePlane q V).space} (hU : (covering hτ h0 s).IsSmall U) :
    PlaneChart (family (q := q) hτ h0 s).total :=
  ((covering hτ h0 s).planeChart (smallChart U) hU).moved (family hτ h0 s).proj
    (halfPoint hτ j).translation

theorem hasValue_axisChart (j : ℤ) {U : Opens (wholePlane q V).space}
    (hU : (covering hτ h0 s).IsSmall U) {x : (wholePlane q V).space} (hx : x ∈ U) :
    (family (q := q) hτ h0 s).total.HasValue (axisChart hτ h0 s j hU).coords.z
      ((covering hτ h0 s).proj x) ((coords hτ h0 x).2.1 + ((coords hτ h0 x).2.2 - j / 2 : ℝ) *
        τ (coords hτ h0 x).1) := by
  let v : V := (coords hτ h0 x).1
  have hv : (family (q := q) hτ h0 s).proj ((covering hτ h0 s).proj x) = v :=
    proj_apply hτ h0 s _
  have hx' : (covering (q := q) hτ h0 s).proj x ∈ (covering hτ h0 s).image U := ⟨x, hx, rfl⟩
  have h₁ : (superDomain p q V).HasValue (halfPoint hτ j).translation.shift.z
      ((family (q := q) hτ h0 s).proj ((covering hτ h0 s).proj x)) (-(j / 2) * τ v) := by
    rw [hv]
    exact hasValue_ofSmooth (U := ⊤) _ v trivial
  have h₂ := (superDomain p q V).hasValue_algebraMap (U := ⊤)
    (x := (family (q := q) hτ h0 s).proj ((covering hτ h0 s).proj x)) trivial 1
  have h₃ := ((covering hτ h0 s).hasValue_fromSmall hU hx).2
    ((hasValue_zCoord (q := q) x).restrict (le_top : U ≤ ⊤) hx)
  have key := (PlaneIsometry.sends_iff.2 rfl : (halfPoint (q := q) hτ j).translation.Sends
    (family hτ h0 s).proj (fun _ _ => trivial)
      ((covering hτ h0 s).planeChart (smallChart U) hU).coords
        (axisChart hτ h0 s j hU).coords).hasValue hx' h₁ (by rw [map_one] at h₂; exact h₂) h₃
  have e : (realCoords (τ v) (splitPlane p x.1).2).1 + (realCoords (τ v) (splitPlane p x.1).2).2 *
      τ v = (splitPlane p x.1).2 := realCoords_spec _ _ (im_ne_zero h0 v.2)
  rw [one_pow, one_mul, ← e] at key
  refine (iff_of_eq (congrArg (HasValue _ _ _) ?_)).mp key
  change _ = ((realCoords (τ v) (splitPlane p x.1).2).1 : ℂ) +
    ((realCoords (τ v) (splitPlane p x.1).2).2 - j / 2 : ℝ) * τ v
  push_cast
  ring

theorem side_proj_eq_zero_iff {j : ℤ} {U : Opens (wholePlane q V).space}
    (hU : (covering hτ h0 s).IsSmall U) {x : (wholePlane q V).space} (hx : x ∈ U)
    (h : |(coords hτ h0 x).2.2 - j / 2| < 1 / 2) :
    side ((covering hτ h0 s).proj x).2.2 = 0 ↔ ∃ r : ℝ, (family (q := q) hτ h0 s).total.HasValue
      (axisChart hτ h0 s j hU).coords.z ((covering hτ h0 s).proj x) r := by
  have hv := hasValue_axisChart hτ h0 s j hU hx
  refine (side_eq_zero_iff h).trans ⟨fun e => ⟨(coords hτ h0 x).2.1, ?_⟩, fun ⟨r, hr⟩ => ?_⟩
  · rwa [e, sub_self, Complex.ofReal_zero, zero_mul, add_zero] at hv
  · have hx' : (covering (q := q) hτ h0 s).proj x ∈ (covering hτ h0 s).image U := ⟨x, hx, rfl⟩
    have e := congrArg Complex.im (hr.unique hx' hv)
    rw [Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add,
      zero_eq_mul] at e
    exact sub_eq_zero.1 (e.resolve_right (im_ne_zero h0 (coords hτ h0 x).1.2))

theorem onGlobal_act_sub (k : ℤ × ℤ) : (act hτ s k).onGlobal ((standardPoint q (wholeOpens V)).z -
    (standardPoint q (wholeOpens V)).zbar) =
      (wholeProj q V).onGlobal ((latticePoint hτ k).z - (latticePoint hτ k).zbar) +
        ((standardPoint q (wholeOpens V)).z - (standardPoint q (wholeOpens V)).zbar) := by
  have h := standardPoint_comp_planeMap (.id (superDomain p q V)) (latticePoint hτ k) (sign s k)
  refine (map_sub (act hτ s k).onGlobal.toAlgHom _ _).trans ((congrArg₂ (· - ·)
    (congrArg PlanePoint.z h) (congrArg PlanePoint.zbar h)).trans ?_)
  have hθ : (wholeProj q V).onGlobal (latticePoint hτ k).θ = 0 := map_zero _
  change (wholeProj q V).onGlobal (latticePoint hτ k).z + _ -
    ((wholeProj q V).onGlobal (latticePoint hτ k).zbar + _ +
      (wholeProj q V).onGlobal (latticePoint hτ k).θ * _) = _
  rw [hθ, zero_mul, add_zero, map_sub]
  abel

theorem halfPoint_sub {j j' : ℤ} {k : ℤ × ℤ} (h : j' = 2 * k.2 + j) :
    (halfPoint (q := q) hτ j').z - (halfPoint hτ j').zbar +
      ((latticePoint hτ k).z - (latticePoint hτ k).zbar) =
        (halfPoint hτ j).z - (halfPoint hτ j).zbar := by
  refine Subtype.ext (funext fun v => ?_)
  let f := algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))
  change f _ - f _ + (f _ - f _) = f _ - f _
  rw [← map_sub, ← map_sub, ← map_sub, ← map_add, h]
  refine congrArg f ?_
  simp [map_ofNat]
  ring

theorem exists_axisChart_sub {j j' : ℤ} {U U' : Opens (wholePlane q V).space}
    (hU : (covering hτ h0 s).IsSmall U) (hU' : (covering hτ h0 s).IsSmall U') {k : ℤ × ℤ}
    (hk : j' = 2 * k.2 + j) {x : (wholePlane q V).space} (hx : x ∈ U) (hx' : act hτ s k x ∈ U') :
    let C := axisChart hτ h0 s j hU
    let C' := axisChart hτ h0 s j' hU'
    ∃ (W : Opens (family (q := q) hτ h0 s).total.space) (h : W ≤ C.domain) (h' : W ≤ C'.domain),
      (covering hτ h0 s).proj x ∈ W ∧
        (family hτ h0 s).total.restrict h' (C'.coords.z - C'.coords.zbar) =
          (family hτ h0 s).total.restrict h (C.coords.z - C.coords.zbar) := by
  let P := wholePlane q V
  let c := covering (q := q) hτ h0 s
  let W := U ⊓ Opens.comap (act hτ s k).toContinuousMap U'
  have hW : c.IsSmall W := hU.mono inf_le_left
  have hφ := (c.toQuotient_comp_act (.ofAdd k)).symm
  refine ⟨c.image W, c.image_mono inf_le_left, c.image_le_comap c (F := .id _) hφ inf_le_right,
    ⟨x, ⟨hx, hx'⟩, rfl⟩, (c.smallEquiv hW).injective ?_⟩
  let E := c.smallEquiv hW
  let δ := (standardPoint q (wholeOpens V)).z - (standardPoint q (wholeOpens V)).zbar
  have hp : ∀ b, E (c.quotient.restrict le_top ((family (q := q) hτ h0 s).proj.onGlobal b)) =
      P.restrict le_top ((wholeProj q V).onGlobal b) := fun b =>
    ((c.fromSmall_eq_iff hW).1 (c.fromSmall_onGlobal hW _)).symm.trans
      (congrArg _ (onGlobal_onGlobal_proj hτ h0 s b))
  have key : ∀ (j : ℤ) {U : Opens P.space} (hU : c.IsSmall U) (h : c.image W ≤ c.image U) {δ'},
      E (c.quotient.restrict h (c.fromSmall hU (P.restrict le_top δ))) = P.restrict le_top δ' →
        E (c.quotient.restrict h ((axisChart hτ h0 s j hU).coords.z -
          (axisChart hτ h0 s j hU).coords.zbar)) = P.restrict le_top
            ((wholeProj q V).onGlobal ((halfPoint hτ j).z - (halfPoint hτ j).zbar) + δ') := by
    intro j U hU h δ' e
    refine (congrArg (fun b => E (c.quotient.restrict h b)) (PlaneChart.moved_sub
      (family hτ h0 s).proj (c.planeChart (smallChart U) hU) (a := halfPoint hτ j) rfl)).trans ?_
    refine (congrArg E (map_add _ _ _)).trans ((map_add E _ _).trans
      ((congrArg₂ (· + ·) ?_ ?_).trans (map_add _ _ _).symm))
    · exact (congrArg E (c.quotient.restrict_restrict _ _ _)).trans (hp _)
    · exact (congrArg (fun b => E (c.quotient.restrict h b)) ((congrArg (c.fromSmall hU)
        (map_sub _ _ _)).trans (map_sub _ _ _)).symm).trans e
  refine (key j' hU' _ ((c.smallEquiv_pullback_fromSmall c (F := .id _) hφ hU' hW inf_le_right _
    _).trans ((act hτ s k).restrict_pullback_global _ δ))).trans (Eq.trans ?_ (key j hU _
      ((congrArg E (c.restrict_fromSmall hU inf_le_left _)).trans
        ((E.apply_symm_apply _).trans (P.restrict_restrict _ _ _)))).symm)
  rw [onGlobal_act_sub, ← add_assoc, ← map_add, halfPoint_sub hτ hk]

/-- The charts of the tori in which `z` is real on the circles. -/
def cutAtlas : Set (PlaneChart (family (q := q) hτ h0 s).total) :=
  {C | ∃ (j : ℤ) (U : Opens (wholePlane q V).space) (hU : (covering hτ h0 s).IsSmall U),
    (∀ x ∈ U, |(coords hτ h0 x).2.2 - j / 2| < 1 / 2) ∧ axisChart hτ h0 s j hU = C}

theorem exists_cutAtlas (y : Points V) : ∃ C ∈ cutAtlas (q := q) hτ h0 s, y ∈ C.domain := by
  obtain ⟨x, rfl⟩ := (covering (q := q) hτ h0 s).surjective_proj y
  obtain ⟨U, hx, hU⟩ := (covering (q := q) hτ h0 s).exists_small x
  let j := round (2 * (coords hτ h0 x).2.2)
  have hc : Continuous fun x : joinOpens (wholeOpens V) => |(coords hτ h0 x).2.2 - j / 2| :=
    ((coords hτ h0).continuous.snd.snd.sub continuous_const).abs
  let W : Opens (wholePlane q V).space := ⟨_, isOpen_lt hc (continuous_const (y := 1 / 2))⟩
  refine ⟨_, ⟨j, U ⊓ W, Covering.IsSmall.mono hU inf_le_left, fun x hx => hx.2, rfl⟩, x, ⟨hx, ?_⟩,
    rfl⟩
  have h := abs_sub_round (2 * (coords hτ h0 x).2.2)
  have e : (coords hτ h0 x).2.2 - j / 2 = (2 * (coords hτ h0 x).2.2 - j) / 2 := by ring
  change |(coords hτ h0 x).2.2 - j / 2| < 1 / 2
  rw [e, abs_div, abs_two]
  linarith

theorem isOpenEmbedding_cutAtlas :
    ∀ C ∈ cutAtlas (q := q) hτ h0 s, C.IsOpenEmbedding (family hτ h0 s).proj := by
  rintro _ ⟨j, U, hU, -, rfl⟩
  exact ((family hτ h0 s).isOpenEmbedding _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩).moved _

theorem isometricAt_cutAtlas : ∀ C ∈ (family (q := q) hτ h0 s).atlas, ∀ C' ∈ cutAtlas hτ h0 s,
    ∀ y ∈ C.domain, y ∈ C'.domain → PlaneChart.IsometricAt (family hτ h0 s).proj C C' y := by
  rintro C hC _ ⟨j, U, hU, -, rfl⟩ y hy hy'
  exact ((family hτ h0 s).isometricAt C hC _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩ y hy hy').trans
    (PlaneChart.isometricAt_moved _ _ hy')

/-- The tori with the charts in which `z` is real on the circles. -/
def cutFamily : EuclideanFamily (superDomain p q V) :=
  (family hτ h0 s).withAtlas (cutAtlas hτ h0 s) (isOpenEmbedding_cutAtlas hτ h0 s)
    (exists_cutAtlas hτ h0 s) (isometricAt_cutAtlas hτ h0 s)

/-- The circles through `0` and through `τ/2` are an axis. -/
theorem isAxis_circles :
    (cutFamily (q := q) hτ h0 s).IsAxis {y : Points V | side y.2.2 = 0} where
  mem_iff := by
    rintro _ ⟨j, U, hU, hj, rfl⟩ y - hy
    refine ⟨_, hy, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact side_proj_eq_zero_iff hτ h0 s hU hx (hj x hx)
  exists_mul := by
    rintro _ ⟨j, U, hU, hj, rfl⟩ _ ⟨j', U', hU', hj', rfl⟩ _ hy ⟨x, hx, rfl⟩ hx'
    obtain ⟨k, hk⟩ := (covering hτ h0 s).proj_mem_image_iff.1 hx'
    have h₁ := (side_eq_zero_iff (hj x hx)).1 hy
    have h₂ := (side_eq_zero_iff (hj' _ hk)).1
      ((congrArg (fun y : Points V => side y.2.2) ((covering hτ h0 s).proj_act k x)).trans hy)
    have h₃ := congrArg (fun y : V × (ℝ × ℝ) => y.2.2) (coords_act (q := q) hτ h0 s k.toAdd x)
    have h₄ : (j' / 2 : ℝ) = k.toAdd.2 + j / 2 := h₂.symm.trans (h₃.trans (congrArg _ h₁))
    have h₅ : j' = 2 * k.toAdd.2 + j := by
      field_simp at h₄
      exact_mod_cast h₄
    obtain ⟨W, h, h', hxW, e⟩ := exists_axisChart_sub hτ h0 s hU hU' h₅ hx hk
    exact ⟨W, h, h', 1, hxW, e.trans (one_mul _).symm⟩

/-- The tori as a collar whose core consists of the circles through `0` and through `τ/2`. -/
def cutCollar : Collar (superDomain p q V) :=
  .ofAxis (cutFamily hτ h0 s) (isAxis_circles hτ h0 s)
    ((isProperMap_proj hτ h0 s).comp (IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_eq (continuous_side.comp continuous_snd.snd) continuous_const)).isProperMap)
    ⟨{y : Points V | 0 < side y.2.2},
      isOpen_lt continuous_const (continuous_side.comp continuous_snd.snd)⟩
    ⟨{y : Points V | side y.2.2 < 0},
      isOpen_lt (continuous_side.comp continuous_snd.snd) continuous_const⟩
    (disjoint_left.2 fun (y : Points V) (h : 0 < side y.2.2) h' =>
      lt_asymm (b := side y.2.2) h h')
    (ext fun (y : Points V) =>
      (not_congr eq_comm).trans (lt_or_lt_iff_ne (a := 0) (b := side y.2.2)).symm)
    fun (y : Points V) hy => by
      have hc : Continuous fun t : AddCircle (1 : ℝ) => ((y.1, (y.2.1, t)) : Points V) := by
        fun_prop
      have h := mem_closure_side hy
      exact ⟨map_mem_closure hc h.1 fun _ ht => ht, map_mem_closure hc h.2 fun _ ht => ht⟩

/-- The identity as an isometry from the collar to the tori. -/
def ofCutCollar : EuclideanFamily.Isometry (.id _) (cutCollar (q := q) hτ h0 s).toEuclideanFamily
    (family hτ h0 s) :=
  (family hτ h0 s).ofWithAtlas (cutAtlas hτ h0 s) (isOpenEmbedding_cutAtlas hτ h0 s)
    (exists_cutAtlas hτ h0 s) (isometricAt_cutAtlas hτ h0 s)

theorem isHomeomorph_ofCutCollar : IsHomeomorph (ofCutCollar (q := q) hτ h0 s).map :=
  IsHomeomorph.id (X := Points V)

/-- The first annulus, as a bordism from the empty collar to the two circles. -/
def firstAnnulus : Bordism (emptyCollar (superDomain p q V)) (cutCollar hτ h0 s) :=
  cutFirst (ofCutCollar hτ h0 s) (isHomeomorph_ofCutCollar hτ h0 s) (isProperMap_proj hτ h0 s)

/-- The second annulus, as a bordism from the two circles to the empty collar. -/
def secondAnnulus : Bordism (cutCollar hτ h0 s) (emptyCollar (superDomain p q V)) :=
  cutSecond (ofCutCollar hτ h0 s) (isHomeomorph_ofCutCollar hτ h0 s) (isProperMap_proj hτ h0 s)

/-- The tori are glued from the two annuli. -/
theorem exists_isGluing_torus : ∃ g₁ g₂, Bordism.IsGluing (B₁ := firstAnnulus (q := q) hτ h0 s)
    (B₂ := secondAnnulus hτ h0 s) (B := torus hτ h0 s) g₁ g₂ :=
  ⟨_, _, isGluing_cut _ _ _⟩

end FurtherTheory.SuperTorus

end
