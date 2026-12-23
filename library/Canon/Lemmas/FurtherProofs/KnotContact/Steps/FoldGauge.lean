/-
The linearised equation of the strip at a fold in the frame of the lines.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldScalar
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldStrip
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldTangent

/-!
# The linearised equation at a fold

A strip over the lens at a fold of the chords of a knot runs in a family of lines.  The frame of the
lines changes its linearised equation into scalar ones, and the boundary condition into conditions
on the three coordinates.  At the ends this frame is bounded with all derivatives.

## Main definitions

* `KnotContact.LineFamily.gauge`: the frame of the lines in the complex frame.
* `KnotContact.LineFamily.IsOverLens`: maps over the lens.
* `KnotContact.LineFamily.lensField`: fields with given coordinates.

## Main results

* `KnotContact.LineFamily.IsFold.exists_isOverLens`: discs over the lens.
* `KnotContact.LineFamily.IsFold.dbarOperator_lensField`: the equation.
* `KnotContact.LineFamily.IsFold.lensField_mem_range_iff`: the boundary condition.
* `KnotContact.LineFamily.IsFold.lensField_mem_discSections`: the conditions at the ends.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

/-- A linear map of a decaying function. -/
theorem IsExpDecaying.clm_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {σ : ℝ} {f : ℂ → E} (h : IsExpDecaying σ f)
    (hf : ContDiffOn ℝ ∞ f endStrip) (A : E →L[ℝ] E') : IsExpDecaying σ fun w => A (f w) :=
  isExpDecaying_of_comp h hf isOpen_univ (mem_univ _) (Φ := fun q => A q.2) (R := 0)
    (A.contDiff.comp contDiff_snd).contDiffOn (by simp) fun _ _ _ => ⟨mem_univ _, rfl⟩

/-- The radial field of a disc tends to the radial vector. -/
theorem IsDisc.isExpDecaying_radialField {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    {c : LinkChord K p} {U' : Fin k → ℂ → Phase} (hJ : IsCylindrical J)
    (hu : IsDisc L J x u (c.cylinder false) U') :
    IsExpDecaying 1 fun w => (linkTarget K p J).radialField x u (Complex.exp w) - c.radial J := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp 0 (σ := 1) one_ne_zero
  refine ((hT.isInvariantFrame (isInvariant_linkTarget hJ)).isExpDecaying_velocity
    (c.isCylinderMap false) (.inl rfl) hus hu.asymptotic_top 0 1 (isExpDecaying_zero 1)
      contDiffOn_const).congr (R := R) fun w hw hr => ?_
  have h1 := hR w hw hr.le
  rw [Complex.ofReal_zero, zero_add] at h1 ⊢
  rw [← c.inverse_complexFrame_cylinder hJ false w.im, FramedTarget.radialField,
    FramedTarget.field, if_pos h1]
  simp [linkTarget]

namespace LineFamily

variable (F : LineFamily) (T : FramedTarget) {r b : ℝ} {ζ : ℂ × ℂ} {y t : ℝ}

/-- The frame of the lines in the complex frame of the target. -/
def gauge (q : (ℂ × ℂ) × ℝ) : Vec →L[ℝ] Vec :=
  (T.frame (F.point q.1 q.2 1)).inverse.comp (F.frame q.1 q.2 1)

variable {F T}

namespace IsContact

variable (hF : F.IsContact r b)
include hF

theorem point_snd_ne_zero (hζ : ζ ∈ ball 0 r) (y : ℝ) (ht : 0 < t) : (F.point ζ y t).2 ≠ 0 :=
  smul_ne_zero ht.ne' (hF.direction_ne_zero hζ)

theorem contDiffOn_frame : ContDiffOn ℝ ∞ (fun q : (ℂ × ℂ) × ℝ => F.frame q.1 q.2 1)
    (ball 0 r ×ˢ univ) := by
  refine contDiffOn_clm_apply.2 fun η => ?_
  have h1 : ContDiffOn ℝ ∞ F.base (ball 0 r) := hF.contDiffOn.fst
  have h2 : ContDiffOn ℝ ∞ F.direction (ball 0 r) := hF.contDiffOn.snd
  have hm : MapsTo (Prod.fst : (ℂ × ℂ) × ℝ → ℂ × ℂ) (ball 0 r ×ˢ univ) (ball 0 r) :=
    fun q hq => hq.1
  have h3 := ((h1.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (η 0, η 1)))).comp contDiffOn_fst hm
  have h4 := ((h2.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (η 0, η 1)))).comp contDiffOn_fst hm
  have h5 := h2.comp contDiffOn_fst hm
  have h6 : ContDiffOn ℝ ∞ (fun q : (ℂ × ℂ) × ℝ => F.slopeForm q.1 (η 0, η 1)) (ball 0 r ×ˢ univ) :=
    fun q hq => (((hF.contDiffAt_slopeForm hq.1).clm_apply contDiffAt_const).comp q
      contDiffAt_fst).contDiffWithinAt
  exact ((((h3.add (contDiffOn_snd.smul h4)).add (h6.smul h5)).prodMk (h4.const_smul (1 : ℝ))).add
    ((contDiffOn_const.prodMk (h5.const_smul (1 : ℝ))).const_smul (η 2).re)).add
      ((h5.prodMk contDiffOn_const).const_smul (η 2).im)

variable (hT : T.IsComplex)
include hT

theorem contDiffOn_gauge : ContDiffOn ℝ ∞ (F.gauge T) (ball 0 r ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : (ℂ × ℂ) × ℝ => F.point q.1 q.2 1) (ball 0 r ×ˢ univ) := by
    have h2 : ContDiffOn ℝ ∞ (fun q : (ℂ × ℂ) × ℝ => (F.base q.1, F.direction q.1))
      (ball 0 r ×ˢ univ) := hF.contDiffOn.comp contDiffOn_fst fun q hq => hq.1
    exact (h2.fst.add (contDiffOn_snd.smul h2.snd)).prodMk (h2.snd.const_smul (1 : ℝ))
  exact (hT.contDiffOn_inverse h1 fun q hq => hF.point_snd_ne_zero hq.1 q.2 one_pos).clm_comp
    hF.contDiffOn_frame

theorem isInvertible_gauge (hζ : ζ ∈ ball 0 r) : (F.gauge T (ζ, y)).IsInvertible :=
  (hT.isInvertible (hF.point_snd_ne_zero hζ y one_pos)).inverse.comp
    (isInvertible_of_bijective (hF.bijective_frame hζ y one_pos))

theorem contDiffOn_inverse_gauge :
    ContDiffOn ℝ ∞ (fun q => (F.gauge T q).inverse) (ball 0 r ×ˢ univ) := fun q hq =>
  ((hF.isInvertible_gauge hT hq.1 (y := q.2)).contDiffAt_map_inverse (n := ∞)).comp_contDiffWithinAt
    q (hF.contDiffOn_gauge hT q hq)

/-- The frame is complex linear. -/
theorem gauge_smul (hJ : IsCylindrical T.acs) (hs : F.IsSplit T.acs r b) (hζ : ζ ∈ ball 0 r)
    (hy : y ∈ Ioo (-r) (b + r)) (c : ℂ) (η : Vec) :
    F.gauge T (ζ, y) (c • η) = c • F.gauge T (ζ, y) η := by
  have h1 : F.gauge T (ζ, y) (Complex.I • η) = Complex.I • F.gauge T (ζ, y) η := by
    rw [gauge, ContinuousLinearMap.comp_apply, ← hF.map_frame hJ hs hζ hy one_pos,
      hT.inverse_acs (hF.point_snd_ne_zero hζ y one_pos), ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  conv_rhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  simp only [Complex.coe_smul, map_add, map_smul, h1]

theorem inverse_frame (hi : T.IsInvariant) (hζ : ζ ∈ ball 0 r) (ht : 0 < t) (η : Vec) :
    (T.frame (F.point ζ y t)).inverse (F.frame ζ y t η) = F.gauge T (ζ, y) η := by
  rw [← mul_one t, frame_scale, point_scale, hT.inverse_scaleFibre hi ht
    (hF.point_snd_ne_zero hζ y one_pos)]
  rfl

end IsContact

/-- The map `u` of the half plane goes over the lens, at the positions and heights given by `G`. -/
structure IsOverLens (F : LineFamily) (r b ϱ a : ℝ) (u : ℂ → Phase) (G : ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G endStrip
  im_mem : ∀ w ∈ endStrip, (G w).im ∈ Ioo (-r) (b + r)
  eq_chart : ∀ w ∈ endStrip, u (Complex.exp w) = F.chart ((lensMap ϱ a w, 0), G w)

variable {L : Set Phase} {ϱ a ε : ℝ} {h : ℝ → ℝ} {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase}
  {G : ℂ → ℂ}

theorem IsOverLens.eq_chart_halfLog (hG : F.IsOverLens r b ϱ a u G) {z : ℂ}
    (hz : z ∈ puncturedHalf fun _ : Fin 1 => 0) :
    u z = F.chart ((lensMap ϱ a (halfLog z), 0), G (halfLog z)) := by
  rw [← hG.eq_chart _ (halfLog_mem_endStrip hz.1), exp_halfLog hz.1 (by simpa using hz.2 0)]

/-- **The coordinates of a disc over the lens.** -/
theorem IsFold.exists_isOverLens (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) (hJ : IsCylindrical J)
    (hs : F.IsSplit J r b) {U : ℂ → Phase} {U' : Fin 1 → ℂ → Phase}
    (hu : IsDisc L J (fun _ : Fin 1 => 0) u U U')
    (hur : ∀ z ∈ upperHalf, z ≠ 0 → ∃ z' ∈ Ioo (-r) (b + r), ∃ t : ℝ, 0 < t ∧
      u z = F.point (lensMap ϱ a (Complex.log z), 0) z' t) : ∃ G, F.IsOverLens r b ϱ a u G := by
  have hm {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) := hF.lensMap_mem_ball ha (log_mem_endStrip hz)
  obtain ⟨p, hps, hp, -⟩ := hF.toIsContact.exists_coordinates_of_isDisc hJ hs hu fun z hz hz0 => by
    obtain ⟨z', hz', t, ht, h1⟩ := hur z hz (by simpa using hz0)
    exact ⟨_, hm hz (by simpa using hz0), z', hz', t, ht, h1⟩
  refine ⟨fun w => (p w).2, hps.snd, fun w hw => (hp w hw).2.1, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp w hw
  obtain ⟨z', hz', t, ht, h4⟩ := hur _ (mapsTo_exp_upperHalf hw) (Complex.exp_ne_zero w)
  rw [Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2] at h4
  rw [Complex.ofReal_zero, zero_add, h4] at h3
  have h5 := hF.toIsContact.injOn_chart ⟨h1, h2⟩
    (x₂ := ((lensMap ϱ a w, 0), Real.log t + z' * Complex.I))
    ⟨hF.lensMap_mem_ball ha hw, by simpa using hz'⟩ (h3.trans (by simp [chart, Real.exp_log ht]))
  rw [h4, ← h3]
  exact congrArg F.chart (Prod.ext (show (p w).1 = _ by rw [h5]) rfl)

/-- Functions of the line and the position are smooth. -/
theorem IsFold.contDiffOn_comp (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a)
    (hG : F.IsOverLens r b ϱ a u G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : (ℂ × ℂ) × ℝ → E} (hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 r ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w => Ψ ((lensMap ϱ a w, 0), (G w).im)) endStrip :=
  hΨ.comp (((contDiffOn_lensMap ha (hF.lt.trans hF.lt_radius)).prodMk contDiffOn_const).prodMk
    (Complex.imCLM.contDiff.comp_contDiffOn hG.contDiffOn)) fun _ hw =>
      ⟨hF.lensMap_mem_ball ha hw, mem_univ _⟩

/-- **Functions of the line and the position** are bounded with all derivatives at the ends. -/
theorem IsFold.isEndBounded_comp (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a)
    (hG : F.IsOverLens r b ϱ a u G) {σ κ : ℝ} (hσ : σ = 1 ∨ σ = -1) {U : ℂ → Phase}
    (hU : IsCylinderMap U κ) (hu : IsAsymptoticToCylinder u 0 σ U) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : (ℂ × ℂ) × ℝ → E}
    (hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 r ×ˢ univ)) :
    IsEndBounded σ fun w => Ψ ((lensMap ϱ a w, 0), (G w).im) := by
  have haϱ := hF.lt.trans hF.lt_radius
  have hls := contDiffOn_lensMap ha haϱ
  have hUs : ContDiff ℝ ∞ fun w => (U w).1 := contDiff_fst.comp hU.1
  have hus : ContDiffOn ℝ ∞ (fun w => u (Complex.exp w)) endStrip :=
    (hF.toIsContact.contDiffOn_chart.comp ((hls.prodMk contDiffOn_const).prodMk hG.contDiffOn)
      fun w hw => ⟨hF.lensMap_mem_ball ha hw, mem_univ _⟩).congr hG.eq_chart
  -- the line and the point tend to those of the cylinder
  set g : ℂ → ℂ × Space := fun w => (lensMap ϱ a w - (σ * a : ℝ), (u (Complex.exp w)).1 - (U w).1)
  have hgs : ContDiffOn ℝ ∞ g endStrip :=
    (hls.sub contDiffOn_const).prodMk (hus.fst.sub hUs.contDiffOn)
  have hg : IsExpDecaying σ g := by
    obtain ⟨-, -, -, -, -, h1, h2⟩ := lensMap_spec ha haϱ
    obtain ⟨c, -, h3⟩ := hu
    refine isExpDecaying_prodMk ?_ ?_ (hls.sub contDiffOn_const) (hus.fst.sub hUs.contDiffOn)
    · rcases hσ with rfl | rfl
      · simpa using h1
      · simpa using h2
    · have h4 : ContDiffOn ℝ ∞ (fun w => ‖(U w).2‖⁻¹ • ((u (Complex.exp w)).2 - c • (U w).2))
          endStrip :=
        ((hU.1.snd.norm ℝ hU.2.1).inv fun w => norm_ne_zero_iff.2 (hU.2.1 w)).contDiffOn.smul
          (hus.snd.sub (hU.1.snd.const_smul c).contDiffOn)
      simp only [Complex.ofReal_zero, zero_add] at h3
      exact h3.clm_comp ((hus.fst.sub hUs.contDiffOn).prodMk h4) (.fst ℝ Space Space)
  let Q : ℝ × ℂ × Space → (ℂ × ℂ) × ℝ := fun q => (((σ * a : ℝ) + q.2.1, 0),
    ⟪F.direction ((σ * a : ℝ) + q.2.1, 0), (U (q.1 * Complex.I)).1 + q.2.2 -
      F.base ((σ * a : ℝ) + q.2.1, 0)⟫)
  let Ω : Set (ℝ × ℂ × Space) := {q | (((σ * a : ℝ) + q.2.1, 0) : ℂ × ℂ) ∈ ball 0 r}
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℂ × Space => (((σ * a : ℝ) + q.2.1, 0) : ℂ × ℂ) := by fun_prop
  have hΩ : IsOpen Ω := isOpen_ball.preimage hl.continuous
  have hQ : ContDiffOn ℝ ∞ Q Ω := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × Space => (F.base ((σ * a : ℝ) + q.2.1, 0),
      F.direction ((σ * a : ℝ) + q.2.1, 0))) Ω := hF.contDiffOn.comp hl.contDiffOn fun q hq => hq
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × Space => (U (q.1 * Complex.I)).1 + q.2.2 :=
      (hUs.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).add
        contDiff_snd.snd
    exact hl.contDiffOn.prodMk (h1.snd.inner ℝ (h2.contDiffOn.sub h1.fst))
  have h0 (θ : ℝ) : (θ, (0 : ℂ × Space)) ∈ Ω := by
    have h1 : |σ * a| < r := by
      rcases hσ with rfl | rfl <;> simpa [abs_of_pos ha] using hF.lt
    simpa [Ω] using h1
  have h1 (w : ℂ) (hw : w ∈ endStrip) : Q (w.im, g w) = ((lensMap ϱ a w, 0), (G w).im) := by
    have h2 : (U (w.im * Complex.I)).1 = (U w).1 := by
      rw [hU.eq_scaleFibre w]
      rfl
    have hb := hF.lensMap_mem_ball ha hw
    have h3 : (u (Complex.exp w)).1 = F.base (lensMap ϱ a w, 0) + (G w).im • F.direction
        (lensMap ϱ a w, 0) := congrArg Prod.fst (hG.eq_chart w hw)
    simp only [Q, g, h2, add_sub_cancel, h3, add_sub_cancel_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hF.norm_direction _ hb, one_pow, mul_one]
  have h2 : IsExpDecaying σ fun w => Ψ (Q (w.im, g w)) - Ψ (Q (w.im, 0)) :=
    hg.comp_sub (R := 0) hσ (hgs.mono fun w hw => hw.1) hΩ (G := fun q => Ψ (Q q))
      (hΨ.comp hQ fun q hq => ⟨hq, mem_univ _⟩) fun θ _ => h0 θ
  refine (h2.congr (R := 0) fun w hw _ => ?_).isEndBounded_of_sub hσ (T := fun θ => Ψ (Q (θ, 0)))
    ((hΨ.comp hQ fun q hq => ⟨hq, mem_univ _⟩).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun θ _ => h0 θ) (R := 0) ((hF.contDiffOn_comp ha hG hΨ).mono inter_subset_left)
  rw [h1 w hw]

variable (F T ϱ a G) in
open Classical in
/-- The field along a disc over the lens that has the coordinates `η` in the frame of the lines. -/
def lensField (η : ℂ → Vec) (z : ℂ) : Vec :=
  if z ∈ puncturedHalf (fun _ : Fin 1 => 0) then
    F.gauge T ((lensMap ϱ a (halfLog z), 0), (G (halfLog z)).im) (η z)
  else 0

/-- In the coordinate of the strip. -/
theorem lensField_exp {η : ℂ → Vec} {w : ℂ} (hw : w ∈ endStrip) :
    F.lensField T ϱ a G η (Complex.exp w) =
      F.gauge T ((lensMap ϱ a w, 0), (G w).im) (η (Complex.exp w)) := by
  rw [lensField, if_pos ⟨mapsTo_exp_upperHalf hw, fun _ => by simp⟩, halfLog_exp hw.1 hw.2]

/-- **The linearised equation in the frame of the lines.** -/
theorem IsFold.dbarOperator_lensField (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) (hT : T.IsComplex)
    (hi : T.IsInvariant) (hJ : IsCylindrical T.acs) (hs : F.IsSplit T.acs r b)
    (hG : F.IsOverLens r b ϱ a u G) {U : ℂ → Phase} {U' : Fin 1 → ℂ → Phase}
    (hu : IsDisc L T.acs (fun _ : Fin 1 => 0) u U U') {η : ℂ → Vec} {z : ℂ}
    (hz : z ∈ puncturedHalf fun _ : Fin 1 => 0) (hη : DifferentiableWithinAt ℝ η upperHalf z) :
    dbarOperator (fun _ : Fin 1 => 0) (T.potential u) (F.lensField T ϱ a G η) z =
      F.gauge T ((lensMap ϱ a (halfLog z), 0), (G (halfLog z)).im)
        (fderivWithin ℝ η upperHalf z 1 + Complex.I • fderivWithin ℝ η upperHalf z Complex.I -
          Pi.single 2 (F.density (lensMap ϱ a (halfLog z)).re *
            conj (deriv (lensMap ϱ a) (halfLog z) * z⁻¹) * η z 0)) := by
  have hz0 : z ≠ 0 := by simpa using hz.2 0
  have hF' := hF.toIsContact
  have hw := halfLog_mem_endStrip hz.1
  have hb := hF.lensMap_mem_ball ha hw
  have hl := hasDerivAt_halfLog hz.1 hz0
  have hZ := ((lensMap_relations ha (hF.lt.trans hF.lt_radius)
    hw).1.differentiableAt.hasDerivAt.comp z hl).hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt
      (s := upperHalf)
  have hg : DifferentiableWithinAt ℝ (fun z => G (halfLog z)) upperHalf z :=
    ((hG.contDiffOn _ hw).differentiableWithinAt (by simp)).comp z
      (hl.hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt
        fun z hz => halfLog_mem_endStrip hz
  have hu' : ∀ z ∈ puncturedHalf (fun _ : Fin 1 => (0 : ℝ)),
      u z = F.chart ((lensMap ϱ a (halfLog z), 0), G (halfLog z)) := fun z => hG.eq_chart_halfLog
  have hn := puncturedHalf_mem_nhdsWithin hz
  have hue : u =ᶠ[𝓝[upperHalf] z] fun z => F.chart ((lensMap ϱ a (halfLog z), 0), G (halfLog z)) :=
    mem_of_superset hn hu'
  have hS := uniqueDiffOn_upperHalf z hz.1
  have hol := hu.holomorphic z hz
  rw [hue.fderivWithin_eq (hu' z hz), hu' z hz] at hol
  have key := hF'.linearised_frame hJ hs hS hZ.differentiableWithinAt hg hb (hG.im_mem _ hw) hol hη
  set V : ℂ → Phase := fun z => F.frame (lensMap ϱ a (halfLog z), 0) (G (halfLog z)).im
    (Real.exp (G (halfLog z)).re) (η z) with hV
  have hVf : F.lensField T ϱ a G η = T.field (fun _ : Fin 1 => 0) u V := by
    ext1 z
    by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => (0 : ℝ)
    · rw [lensField, if_pos hz, FramedTarget.field, if_pos hz, hu' z hz, hV]
      exact (hF'.inverse_frame hT hi (hF.lensMap_mem_ball ha (halfLog_mem_endStrip hz.1))
        (Real.exp_pos _) _).symm
    · rw [lensField, if_neg hz, FramedTarget.field, if_neg hz]
  have hVd : DifferentiableWithinAt ℝ V upperHalf z := by
    have h0 : DifferentiableAt ℝ (fun q : (ℂ × ℂ) × ℝ => F.frame q.1 q.2 1)
        ((lensMap ϱ a (halfLog z), 0), (G (halfLog z)).im) :=
      (hF'.contDiffOn_frame.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨hb, mem_univ _⟩)).differentiableAt (by simp)
    have h1 : DifferentiableWithinAt ℝ (fun z => F.frame (lensMap ϱ a (halfLog z), 0)
        (G (halfLog z)).im 1 (η z)) upperHalf z :=
      (h0.comp_differentiableWithinAt (f := fun z => ((lensMap ϱ a (halfLog z), 0),
        (G (halfLog z)).im)) z ((hZ.differentiableWithinAt.prodMk
          (differentiableWithinAt_const _)).prodMk
            (Complex.imCLM.differentiableAt.comp_differentiableWithinAt z hg))).clm_apply hη
    refine (h1.fst.prodMk ((Complex.reCLM.differentiableAt.comp_differentiableWithinAt z
      hg).exp.smul h1.snd)).congr (fun z _ => ?_) ?_ <;>
    · rw [hV]
      dsimp only
      rw [← mul_one (Real.exp _), frame_scale]
      rfl
  rw [hVf, hT.dbarOperator_field hz (((hu.contDiffOn z hz).differentiableWithinAt
    (by simp)).mono_of_mem_nhdsWithin hn) (hu.fibre_ne_zero z hz) hVd,
    hue.fderivWithin_eq (hu' z hz), hu' z hz]
  refine (congrArg _ key).trans ((hF'.inverse_frame hT hi hb (Real.exp_pos _) _).trans ?_)
  rw [hZ.fderivWithin hS]
  simp

/-- The coordinates of the vectors of a boundary space. -/
theorem IsContact.gauge_mem_range_iff (hF : F.IsContact r b) (hT : T.IsComplex) (hi : T.IsInvariant)
    (hζ : ζ ∈ ball 0 r) (ht : 0 < t) {N : (Fin 3 → ℝ) →L[ℝ] Phase} {d d' : ℂ}
    (hN : range N = range fun e : Fin 3 → ℝ => F.frame ζ y t ![e 0 * d, e 1 * d', e 2]) {c c' : ℝ}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (η : Vec) :
    F.gauge T (ζ, y) η ∈ range ((T.frame (F.point ζ y t)).inverse.comp N) ↔
      (∃ k : ℝ, η 0 = k * (c * d)) ∧ (∃ k : ℝ, η 1 = k * (c' * d')) ∧ ∃ k : ℝ, η 2 = k := by
  have hinv := hT.isInvertible (hF.point_snd_ne_zero hζ y ht)
  have h1 : F.gauge T (ζ, y) η ∈ range ((T.frame (F.point ζ y t)).inverse.comp N) ↔
      F.frame ζ y t η ∈ range N := by
    rw [← hF.inverse_frame hT hi hζ ht]
    refine exists_congr fun e => hinv.inverse.injective.eq_iff
  rw [h1, hN]
  constructor
  · rintro ⟨e, he⟩
    rw [← (hF.bijective_frame hζ y ht).injective he]
    have h2 := Complex.ofReal_ne_zero.2 hc
    have h3 := Complex.ofReal_ne_zero.2 hc'
    refine ⟨⟨e 0 / c, ?_⟩, ⟨e 1 / c', ?_⟩, e 2, rfl⟩
    · simp
      field_simp
    · simp
      field_simp
  · rintro ⟨⟨k₀, h0⟩, ⟨k₁, h1⟩, k₂, h2⟩
    refine ⟨![k₀ * c, k₁ * c', k₂], congrArg _ ?_⟩
    ext i
    fin_cases i
    · simp [h0, mul_assoc]
    · simp [h1, mul_assoc]
    · simp [h2]

section Link

variable {K : SpaceKnot} {p : Space} (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h)
  (ha : 0 < a) (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J) (hs : F.IsSplit J r b)
  (hG : F.IsOverLens r b ϱ a u G) {U : ℂ → Phase} {U' : Fin 1 → ℂ → Phase}
  (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u U U')

include hF ha hJ hG

include hp hu in
/-- **The boundary condition in the frame of the lines.** -/
theorem IsFold.lensField_mem_range_iff {η : ℂ → Vec} {s : ℝ} (hs0 : s ≠ 0) :
    F.lensField (linkTarget K p J) ϱ a G η s ∈ range ((linkTarget K p J).boundaryFrame u s) ↔
      (∃ k : ℝ, η s 0 = k * deriv (lensMap ϱ a) (halfLog s)) ∧
        (∃ k : ℝ, η s 1 = k * Complex.exp ((1 / 2 - ε / 4 : ℝ) * halfLog s)) ∧
          ∃ k : ℝ, η s 2 = k := by
  have haϱ := hF.lt.trans hF.lt_radius
  have hz : (s : ℂ) ∈ puncturedHalf fun _ : Fin 1 => (0 : ℝ) :=
    ⟨by simp, fun _ h => hs0 (Complex.ofReal_injective h)⟩
  have hw := halfLog_mem_endStrip hz.1
  have hue := hG.eq_chart_halfLog hz
  have hm := (hF.mem_iff _ (hF.lensMap_mem_ball ha hw) _ (hG.im_mem _ hw) _ (Real.exp_pos _)).1
    (by have := hu.boundary s fun _ => hs0; rwa [hue] at this)
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hi : (linkTarget K p J).IsInvariant := isInvariant_linkTarget hJ
  rw [lensField, if_pos hz]
  set w := halfLog s with hwd
  have hb := hF.lensMap_mem_ball ha hw
  obtain ⟨c, c', d, d', hc, hc', hd, hd', hr⟩ : ∃ (c c' : ℝ) (d d' : ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      deriv (lensMap ϱ a) w = c * d ∧ Complex.exp ((1 / 2 - ε / 4 : ℝ) * w) = c' * d' ∧
        range (linkFrame K p (F.point (lensMap ϱ a w, 0) (G w).im (Real.exp (G w).re))) =
          range fun e : Fin 3 → ℝ => F.frame (lensMap ϱ a w, 0) (G w).im (Real.exp (G w).re)
            ![e 0 * d, e 1 * d', e 2] := by
    obtain ⟨-, hbox, hlow, hup, -⟩ := lensMap_spec ha haϱ
    obtain ⟨hx, -, -⟩ := hbox w hw
    have hdl := (lensMap_relations ha haϱ hw).1.deriv
    have hκ : 0 < Real.arcsin (a / ϱ) / Real.pi := div_pos (arcsin_mem_Ioo ha haϱ).1 Real.pi_pos
    set κ := Real.arcsin (a / ϱ) / Real.pi
    set x := (lensMap ϱ a w).re with hxd
    have hx2 : x ^ 2 < a ^ 2 := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    have hpos : 0 < arcHeight ϱ a x := sub_pos.2 (Real.sqrt_lt_sqrt (by nlinarith) (by linarith))
    rcases lt_or_gt_of_ne hs0 with hs1 | hs1
    · have h1 : w = Real.log (-s) + Real.pi * Complex.I := by
        have h2 : (s : ℂ) = Complex.exp (Real.log (-s) + Real.pi * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
            Real.exp_log (by linarith)]
          simp
        rw [hwd, h2, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
      have h2' : (lensMap ϱ a w).im = arcHeight ϱ a x := by rw [hxd, h1, hup]
      have h2 : lensMap ϱ a w = x + arcHeight ϱ a x * Complex.I :=
        Complex.ext (by simp [hxd]) (by simp [h2'])
      have h3 : (G w).im = h x := by
        rcases hm with hm | hm
        · exact absurd (hm.1.symm.trans h2') hpos.ne
        · simpa using hm.2.2
      have hxϱ : x ∈ Ioo (-ϱ) ϱ := abs_lt.1 (hx.trans haϱ)
      have hS := Real.sqrt_pos.2 (sq_sub_sq_pos hxϱ)
      have hS2 := Real.sq_sqrt (sq_sub_sq_pos hxϱ).le
      have hq2 := Real.sq_sqrt (sq_sub_sq_pos (x := a) ⟨by linarith, haϱ⟩).le
      refine ⟨κ / (2 * a) * (2 * arcHeight ϱ a x * √(ϱ ^ 2 - x ^ 2)),
        Real.exp ((1 / 2 - ε / 4) * Real.log (-s)) * (ε * (√2 / 2)),
        1 + deriv (arcHeight ϱ a) x * Complex.I, 1 + ε * Complex.I,
        (mul_pos (div_pos hκ (by positivity)) (by positivity)).ne', ?_, ?_, ?_, ?_⟩
      · refine mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero ?_ (by positivity))
        exact fun h => by simpa [h] using hF.abs_eq_one
      · rw [hdl, h2, (hasDerivAt_arcHeight a hxϱ).deriv]
        have hS2' : (√(ϱ ^ 2 - x ^ 2) : ℂ) ^ 2 = ϱ ^ 2 - x ^ 2 := by exact_mod_cast hS2
        have hq2' : (√(ϱ ^ 2 - a ^ 2) : ℂ) ^ 2 = ϱ ^ 2 - a ^ 2 := by exact_mod_cast hq2
        have hS' : (√(ϱ ^ 2 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
        simp only [arcHeight]
        push_cast
        generalize (√(ϱ ^ 2 - x ^ 2) : ℂ) = S at hS2' hS' ⊢
        generalize (√(ϱ ^ 2 - a ^ 2) : ℂ) = q at hq2' ⊢
        rw [mul_assoc (κ / (2 * a) : ℂ)]
        congr 1
        field_simp
        linear_combination hq2' - hS2' - (S - q) ^ 2 * Complex.I_sq
      · have h4 : Complex.exp ((1 / 2 - ε / 4 : ℝ) * (Real.pi * Complex.I)) =
            ε * (√2 / 2) * (1 + ε * Complex.I) := by
          have h5 (θ : ℝ) : Complex.exp (θ * Complex.I) =
              (Real.cos θ : ℝ) + (Real.sin θ : ℝ) * Complex.I := by
            rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
          rw [← mul_assoc, ← Complex.ofReal_mul, h5]
          rcases (abs_eq one_pos.le).1 hF.abs_eq_one with rfl | rfl
          · rw [show (1 / 2 - 1 / 4) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four,
              Real.sin_pi_div_four]
            push_cast
            ring
          · rw [show (1 / 2 - -1 / 4) * Real.pi = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
              Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
            push_cast
            ring
        rw [h1, mul_add, Complex.exp_add, h4]
        push_cast
        ring
      · have h4 := hF.range_linkFrame_upper hp (x := x) (by rwa [h2] at hb) (Real.exp_pos (G w).re)
        rw [h2, h3]
        exact h4
    · have h1 : w = (Real.log s : ℝ) := by
        have h2 : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
          rw [← Complex.ofReal_exp, Real.exp_log hs1]
        rw [hwd, h2, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
      have h2 : lensMap ϱ a w = x := Complex.ext rfl (by rw [h1, hlow, Complex.ofReal_im])
      have h3 : (G w).im = 0 := by
        rcases hm with hm | hm
        · exact hm.2.2
        · have h3 : (lensMap ϱ a w).im = arcHeight ϱ a x := hm.1
          rw [h2, Complex.ofReal_im] at h3
          exact absurd h3 hpos.ne
      refine ⟨κ / (2 * a) * (a ^ 2 - x ^ 2), Real.exp ((1 / 2 - ε / 4) * Real.log s), 1, 1,
        (mul_pos (div_pos hκ (by positivity)) (by linarith)).ne', (Real.exp_pos _).ne', ?_, ?_, ?_⟩
      · rw [hdl, h2]
        push_cast
        ring
      · rw [h1]
        push_cast
        ring_nf
      · rw [h2] at hb ⊢
        rw [h3]
        exact hF.range_linkFrame_lower hp hb (Real.exp_pos _)
  rw [hd, hd', ← hF.toIsContact.gauge_mem_range_iff hT hi hb (Real.exp_pos _) hr hc hc',
    FramedTarget.boundaryFrame, hue]
  rfl

theorem IsFold.contDiffOn_lensField {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf fun _ : Fin 1 => 0)) :
    ContDiffOn ℝ ∞ (F.lensField (linkTarget K p J) ϱ a G η) (puncturedHalf fun _ : Fin 1 => 0) := by
  have h1 : ContDiffOn ℝ ∞ halfLog (puncturedHalf fun _ : Fin 1 => 0) := fun z hz =>
    (LongAxisCapping.contDiffAt_halfLog hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  exact (((hF.contDiffOn_comp ha hG (hF.toIsContact.contDiffOn_gauge
    (isComplex_linkTarget hJ))).comp h1 fun z hz => halfLog_mem_endStrip hz.1).clm_apply hη).congr
      fun z hz => if_pos hz

/-- The direction of the symplectisation. -/
theorem IsFold.lensField_single {z : ℂ} :
    F.lensField (linkTarget K p J) ϱ a G (fun _ => Pi.single 2 1) z =
      (linkTarget K p J).radialField (fun _ : Fin 1 => 0) u z := by
  by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => (0 : ℝ)
  · have hw := halfLog_mem_endStrip hz.1
    rw [lensField, if_pos hz, FramedTarget.radialField, FramedTarget.field, if_pos hz,
      hG.eq_chart_halfLog hz, ← hF.toIsContact.inverse_frame (isComplex_linkTarget hJ)
        (isInvariant_linkTarget hJ) (hF.lensMap_mem_ball ha hw) (Real.exp_pos (G (halfLog z)).re)]
    refine congrArg _ ?_
    rw [frame_apply]
    simp [lift, slope, chart, point, Prod.mk_zero_zero]
  · rw [lensField, if_neg hz, FramedTarget.radialField, FramedTarget.field, if_neg hz]

include hp in
/-- **Sections in the frame of the lines.** -/
theorem IsFold.lensField_mem_discSections {x y : LinkChord K p}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false) {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf fun _ : Fin 1 => 0))
    (h0 : ∀ s : ℝ, s ≠ 0 → (∃ k : ℝ, η s 0 = k * deriv (lensMap ϱ a) (halfLog s)) ∧
      (∃ k : ℝ, η s 1 = k * Complex.exp ((1 / 2 - ε / 4 : ℝ) * halfLog s)) ∧ ∃ k : ℝ, η s 2 = k)
    (hbot : IsExpDecaying (-1) fun w => η (Complex.exp w)) {ρ : ℝ}
    (htop : IsExpDecaying 1 fun w => η (Complex.exp w) - ρ • (Pi.single 2 1 : Vec)) :
    F.lensField (linkTarget K p J) ϱ a G η ∈ discSections (fun _ : Fin 1 => 0)
      ((linkTarget K p J).boundaryFrame u) (x.radial J) := by
  have hexp : MapsTo Complex.exp endStrip (puncturedHalf fun _ : Fin 1 => (0 : ℝ)) :=
    puncturedHalf_zero ▸ mapsTo_exp_sdiff
  have hηs : ContDiffOn ℝ ∞ (fun w => η (Complex.exp w)) endStrip :=
    hη.comp Complex.contDiff_exp.contDiffOn hexp
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hg := hF.toIsContact.contDiffOn_gauge hT
  refine ⟨fun z hz => if_neg hz, hF.contDiffOn_lensField ha hJ hG hη, fun s hs => ?_, fun i => ?_,
    ρ, ?_⟩
  · have hs0 : s ≠ 0 := hs 0
    exact (hF.lensField_mem_range_iff ha hp hJ hG hu hs0).2 (h0 s hs0)
  · refine ((hF.isEndBounded_comp ha hG (.inr rfl) (y.isCylinderMap false)
      (by simpa using hu.asymptotic 0) hg).clm_apply (.inr rfl) hbot (R := 0)
        (hηs.mono inter_subset_left)).congr (R := 0) fun w hw _ => ?_
    rw [Complex.ofReal_zero, zero_add, lensField_exp hw]
  · have h1 := (hF.isEndBounded_comp ha hG (.inl rfl) (x.isCylinderMap false) hu.asymptotic_top
      hg).clm_apply (.inl rfl) htop (R := 0) ((hηs.sub contDiffOn_const).mono inter_subset_left)
    have h2 : ContDiffOn ℝ ∞ (fun w => (linkTarget K p J).radialField (fun _ : Fin 1 => 0) u
        (Complex.exp w) - x.radial J) endStrip :=
      ((IsDisc.contDiffOn_radialField (T := linkTarget K p J) hu hT).comp
        Complex.contDiff_exp.contDiffOn hexp).sub contDiffOn_const
    have h3 := (hF.contDiffOn_comp ha hG hg).clm_apply (hηs.sub (contDiffOn_const
      (c := ρ • (Pi.single 2 1 : Vec))))
    refine (h1.add (R := 0) (R' := 0) ((hu.isExpDecaying_radialField hJ).const_smul (R := 0)
      (h2.mono fun w hw => hw.1) ρ) (h3.mono fun w hw => hw.1) ((h2.const_smul ρ).mono
        fun w hw => hw.1)).congr (R := 0) fun w hw _ => ?_
    rw [lensField_exp hw, Pi.add_apply, Pi.smul_apply, ← hF.lensField_single ha hJ hG,
      lensField_exp hw, map_sub, map_smul, smul_sub]
    abel

end Link

end LineFamily

end KnotContact

end
