/-
Lemmas only: the plane picture of the region of a wave and a band sum that goes round.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The region of a band sum and a wave in the plane

In the coordinates of the radius less five and the angle, the lens of a wave below the inner
circle opens through the part left out of that circle into a strip, and the strip into the collar
of the outer circle above the wave there.  The three pieces are open, the first two are discs, the
third is an annulus, and each of the two overlaps is a disc: the union is connected and has Euler
characteristic zero.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.waveLens`, `waveStrip`, `waveCollar`: the pieces, and
  `waveRegion`, their union.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eulerCharacteristic_waveRegion`: the union is an annulus up
  to the Euler characteristic.
-/

open Set Function Topology Metric AlgebraicTopology FloerAnalysis.MorseCount
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The sine of `a` more than the angle of `z`, read off the coordinates. -/
def sinShift (a : ℝ) (z : ℂ) : ℝ :=
  (Real.sin a * z.re + Real.cos a * z.im) / ‖z‖

theorem sinShift_eq (a : ℝ) {z : ℂ} (hz : z ≠ 0) : sinShift a z = Real.sin (a + z.arg) := by
  rw [sinShift, Real.sin_add, Complex.cos_arg hz, Complex.sin_arg]
  ring

theorem continuousOn_sinShift (a : ℝ) : ContinuousOn (sinShift a) {0}ᶜ :=
  ContinuousOn.div (by fun_prop) continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz

theorem sinShift_smul (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    sinShift a (c • z) = sinShift a z := by
  rw [sinShift, sinShift, norm_smul, Real.norm_eq_abs, abs_of_pos hc, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, smul_eq_mul,
    show Real.sin a * (c * z.re) + Real.cos a * (c * z.im) =
      c * (Real.sin a * z.re + Real.cos a * z.im) by ring, mul_div_mul_left _ _ hc.ne']

/-- The coordinates of the plane: the angle and the radius less five. -/
def ringCoord (z : ℂ) : ℝ × ℝ := (z.arg, ‖z‖ - 5)

/-- The point with the coordinates `q`. -/
def ringPoint (q : ℝ × ℝ) : ℂ := ((5 + q.2 : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I)

theorem continuous_ringPoint : Continuous ringPoint := by
  unfold ringPoint
  fun_prop

theorem ringPoint_ringCoord (z : ℂ) : ringPoint (ringCoord z) = z := by
  simp [ringPoint, ringCoord]

theorem norm_ringPoint {q : ℝ × ℝ} (h : 0 < 5 + q.2) : ‖ringPoint q‖ = 5 + q.2 := by
  rw [ringPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h]

theorem ringCoord_ringPoint {q : ℝ × ℝ} (h : 0 < 5 + q.2) (hq : q.1 ∈ Ioc (-π) π) :
    ringCoord (ringPoint q) = q := by
  refine Prod.ext ?_ (by simp [ringCoord, norm_ringPoint h])
  show (ringPoint q).arg = q.1
  rw [ringPoint, Complex.arg_real_mul _ h, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨hq.1, by linarith [hq.2]⟩

/-- The part of the plane with coordinates in `U`. -/
def ringSet (U : Set (ℝ × ℝ)) : Set ℂ := Complex.slitPlane ∩ ringCoord ⁻¹' U

theorem isOpen_ringSet {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (ringSet U) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hz => ((Complex.continuousAt_arg hz).prodMk (by fun_prop)).continuousWithinAt)
    Complex.isOpen_slitPlane hU

theorem ringSet_inter (U V : Set (ℝ × ℝ)) : ringSet (U ∩ V) = ringSet U ∩ ringSet V := by
  rw [ringSet, ringSet, ringSet, preimage_inter, inter_inter_distrib_left]

/-- A set of coordinates within one turn is homeomorphic to its part of the plane. -/
def ringHomeo {U : Set (ℝ × ℝ)} (hU : U ⊆ Ioo (-π) π ×ˢ Ioi (-5)) : U ≃ₜ ringSet U where
  toFun q := ⟨ringPoint q, by
    have h := hU q.2
    have h0 : (0 : ℝ) < 5 + (q : ℝ × ℝ).2 := by linarith [h.2.out]
    have e := ringCoord_ringPoint h0 (Ioo_subset_Ioc_self h.1)
    refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, norm_pos_iff.1 (norm_ringPoint h0 ▸ h0)⟩,
      show ringCoord (ringPoint q) ∈ U from e.symm ▸ q.2⟩
    rw [show (ringPoint q).arg = (q : ℝ × ℝ).1 from congrArg Prod.fst e]
    exact h.1.2.ne⟩
  invFun z := ⟨ringCoord z, z.2.2⟩
  left_inv q := Subtype.ext (ringCoord_ringPoint (by linarith [(hU q.2).2.out])
    (Ioo_subset_Ioc_self (hU q.2).1))
  right_inv z := Subtype.ext (ringPoint_ringCoord z)
  continuous_toFun := (continuous_ringPoint.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_iff_continuousAt.2 fun z =>
    ((Complex.continuousAt_arg z.2.1).comp continuous_subtype_val.continuousAt).prodMk
      ((continuous_norm.comp continuous_subtype_val).sub
        continuous_const).continuousAt).subtype_mk _

/-- The part between two graphs over an interval. -/
def betweenGraphs (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo a b ∧ f q.1 < q.2 ∧ q.2 < g q.1}

theorem isOpen_betweenGraphs {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (betweenGraphs a b f g) :=
  (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt (hf.comp continuous_fst) continuous_snd)
    |>.inter (isOpen_lt continuous_snd (hg.comp continuous_fst)))

/-- A space homeomorphic to the part between two graphs is connected and has the homology of a
point. -/
theorem disc_of_homeomorph {X : Type} [TopologicalSpace X] {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a < b) (hlt : ∀ t ∈ Ioo a b, f t < g t)
    (e : betweenGraphs a b f g ≃ₜ X) :
    PreconnectedSpace X ∧ IsHomologyFinite X 1 ∧ eulerCharacteristic X = 1 := by
  have hd : ∀ q ∈ betweenGraphs a b f g, 0 < g q.1 - f q.1 := fun q hq => sub_pos.2 (hlt _ hq.1)
  let e' : betweenGraphs a b f g ≃ₜ ↥(Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    { toFun := fun q => ⟨((q : ℝ × ℝ).1,
        ((q : ℝ × ℝ).2 - f (q : ℝ × ℝ).1) / (g (q : ℝ × ℝ).1 - f (q : ℝ × ℝ).1)), q.2.1,
          div_pos (sub_pos.2 q.2.2.1) (hd _ q.2), (div_lt_one (hd _ q.2)).2 (by linarith [q.2.2.2])⟩
      invFun := fun u => ⟨((u : ℝ × ℝ).1,
        f (u : ℝ × ℝ).1 + (u : ℝ × ℝ).2 * (g (u : ℝ × ℝ).1 - f (u : ℝ × ℝ).1)), u.2.1,
          by simp only; nlinarith [hlt _ u.2.1, u.2.2.1],
          by simp only; nlinarith [hlt _ u.2.1, u.2.2.2]⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (by
        simp only
        rw [div_mul_cancel₀ _ (hd _ q.2).ne']
        ring))
      right_inv := fun u => Subtype.ext (Prod.ext rfl (by
        simp only
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 (hlt _ u.2.1)).ne']))
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun q => (hd _ q.2).ne')) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (by fun_prop)) _ }
  have hconv : Convex ℝ (Ioo a b ×ˢ Ioo (0 : ℝ) 1) := (convex_Ioo a b).prod (convex_Ioo 0 1)
  have := hconv.contractibleSpace ((nonempty_Ioo.2 hab).prod (nonempty_Ioo.2 one_pos))
  have : PreconnectedSpace ↥(Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 hconv.isPreconnected
  let E := e'.symm.trans e
  exact ⟨E.surjective.denseRange.preconnectedSpace E.continuous,
    (euler_contractible _).1.of_homeomorph E,
    (eulerCharacteristic_eq_of_homeomorph E.symm).trans (euler_contractible _).2⟩

/-- The part between two graphs within one turn is a disc of the plane. -/
theorem disc_ringSet {U : Set (ℝ × ℝ)} {a b : ℝ} {f g : ℝ → ℝ}
    (hU : U ⊆ Ioo (-π) π ×ˢ Ioi (-5)) (hf : Continuous f) (hg : Continuous g) (hab : a < b)
    (hlt : ∀ t ∈ Ioo a b, f t < g t) (e : betweenGraphs a b f g ≃ₜ U) :
    IsPreconnected (ringSet U) ∧ IsHomologyFinite (ringSet U) 1 ∧
      eulerCharacteristic (ringSet U) = 1 := by
  obtain ⟨h, h'⟩ := disc_of_homeomorph hf hg hab hlt (e.trans (ringHomeo hU))
  exact ⟨isPreconnected_iff_preconnectedSpace.2 h, h'⟩

variable (τ u₀ w₀ η : ℝ) (w : ℝ → ℝ)

/-- The lens below the inner circle, in coordinates. -/
def waveLens : Set (ℝ × ℝ) :=
  betweenGraphs (π - u₀) (2 * π - u₀) (fun t => τ * Real.sin (u₀ + t)) fun _ => 0

/-- The strip of width `w` above the wave, in coordinates. -/
def waveStrip : Set (ℝ × ℝ) :=
  {q | |q.1| < w q.2 ∧ τ * Real.sin (u₀ + q.1) < q.2 ∧ q.2 < 1 - τ}

/-- The collar of the outer circle, above the wave there. -/
def waveCollar : Set ℂ :=
  {z | 6 - η < ‖z‖ ∧ ‖z‖ < 6 ∧ τ * sinShift (π - w₀) z < 6 - ‖z‖}

/-- The region. -/
def waveRegion : Set ℂ :=
  ringSet (waveLens τ u₀) ∪ ringSet (waveStrip τ u₀ w) ∪ waveCollar τ w₀ η

variable {τ u₀ w₀ η w} {ε : ℝ}

/-- The collar is open. -/
theorem isOpen_waveCollar (hη : η < 6) : IsOpen (waveCollar τ w₀ η) := by
  have h : IsOpen {z : ℂ | 6 - η < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hc : ContinuousOn (fun z : ℂ => (‖z‖, τ * sinShift (π - w₀) z)) {z | 6 - η < ‖z‖} :=
    continuous_norm.continuousOn.prodMk (((continuousOn_sinShift _).mono fun z (hz : _ < ‖z‖) =>
      show z ≠ 0 from norm_pos_iff.1 (by linarith)).const_smul τ)
  convert hc.isOpen_inter_preimage h
    ((isOpen_Iio.preimage continuous_fst).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst)))
    (t := Prod.fst ⁻¹' Iio 6 ∩ {p : ℝ × ℝ | p.2 < 6 - p.1}) using 1
  rfl

/-- The collar is an annulus. -/
theorem euler_waveCollar (hτ : 0 < τ) (hτη : τ < η) (hη : η < 1) :
    IsPreconnected (waveCollar τ w₀ η) ∧ IsHomologyFinite (waveCollar τ w₀ η) 3 ∧
      eulerCharacteristic (waveCollar τ w₀ η) = 0 := by
  set T := {z : ℂ | ‖z‖ ∈ Ioo (6 - η) 6}
  set σ : ℂ → ℝ := fun z => max 0 (τ * sinShift (π - w₀) z) with hσ
  have hσc : ∀ {c : ℝ}, 0 < c → ∀ z, σ (c • z) = σ z := fun hc z => by
    rw [hσ]; simp only [sinShift_smul _ hc]
  have hσlt : ∀ z : ℂ, z ≠ 0 → σ z < η := fun z hz => by
    refine max_lt (hτ.trans hτη) ((mul_le_of_le_one_right hτ.le ?_).trans_lt hτη)
    rw [sinShift_eq _ hz]
    exact Real.sin_le_one _
  have hcont : ContinuousOn σ {0}ᶜ :=
    continuousOn_const.sup (continuousOn_const.mul (continuousOn_sinShift _))
  have hne : ∀ {z : ℂ}, 6 - η < ‖z‖ → z ≠ 0 := fun h => norm_pos_iff.1 (by linarith)
  have hmem : ∀ z, z ∈ waveCollar τ w₀ η ↔ 6 - η < ‖z‖ ∧ σ z < 6 - ‖z‖ := fun z => by
    rw [hσ, waveCollar]
    simp only [mem_ofPred_eq, max_lt_iff, sub_pos]
  -- stretch the radius
  set F : ℂ → ℂ := fun z => ((6 - (6 - ‖z‖ - σ z) * η / (η - σ z)) / ‖z‖) • z with hF
  set F' : ℂ → ℂ := fun z => ((6 - (σ z + (6 - ‖z‖) * (η - σ z) / η)) / ‖z‖) • z with hF'
  have hFn : ∀ z ∈ waveCollar τ w₀ η,
      ‖F z‖ = 6 - (6 - ‖z‖ - σ z) * η / (η - σ z) ∧ ‖F z‖ ∈ Ioo (6 - η) 6 ∧ σ (F z) = σ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    have hd : 0 < η - σ z := sub_pos.2 (hσlt z (hne h1))
    have hr : 0 < ‖z‖ := norm_pos_iff.2 (hne h1)
    have hη0 : 0 < η := hτ.trans hτη
    have hb : (6 - ‖z‖ - σ z) * η / (η - σ z) < η := by
      rw [div_lt_iff₀ hd]; nlinarith
    have hb' : 0 < (6 - ‖z‖ - σ z) * η / (η - σ z) :=
      div_pos (mul_pos (by linarith) hη0) hd
    have hn : ‖F z‖ = 6 - (6 - ‖z‖ - σ z) * η / (η - σ z) := by
      rw [hF, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hr.ne',
        abs_of_pos (by linarith)]
    exact ⟨hn, hn ▸ ⟨by linarith, by linarith⟩, hσc (div_pos (by linarith) hr) z⟩
  have hF'n : ∀ z ∈ T, ‖F' z‖ = 6 - (σ z + (6 - ‖z‖) * (η - σ z) / η) ∧
      F' z ∈ waveCollar τ w₀ η ∧ σ (F' z) = σ z := by
    rintro z ⟨h1, h2⟩
    have hd : 0 < η - σ z := sub_pos.2 (hσlt z (hne h1))
    have hη0 : 0 < η := hτ.trans hτη
    have hr : 0 < ‖z‖ := norm_pos_iff.2 (hne h1)
    have h0 : 0 ≤ σ z := le_max_left _ _
    have hb : (6 - ‖z‖) * (η - σ z) / η < η - σ z := by
      rw [div_lt_iff₀ hη0]; nlinarith
    have hb' : 0 < (6 - ‖z‖) * (η - σ z) / η := div_pos (mul_pos (by linarith) hd) hη0
    have hn : ‖F' z‖ = 6 - (σ z + (6 - ‖z‖) * (η - σ z) / η) := by
      rw [hF', norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hr.ne',
        abs_of_pos (by linarith)]
    have hs : σ (F' z) = σ z := hσc (div_pos (by linarith) hr) z
    exact ⟨hn, (hmem _).2 ⟨by linarith, by rw [hn, hs]; linarith⟩, hs⟩
  let e : waveCollar τ w₀ η ≃ₜ T :=
    { toFun := fun z => ⟨F z, (hFn z z.2).2.1⟩
      invFun := fun z => ⟨F' z, (hF'n z z.2).2.1⟩
      left_inv := fun z => Subtype.ext (by
        obtain ⟨hn, hT, hs⟩ := hFn z z.2
        have hz : (z : ℂ) ≠ 0 := hne z.2.1
        have hd : η - σ z ≠ 0 := (sub_pos.2 (hσlt _ hz)).ne'
        have hη0 : η ≠ 0 := (hτ.trans hτη).ne'
        have hF0 : ‖F z‖ ≠ 0 := by linarith [hT.1]
        show F' (F z) = z
        have key : 6 - (σ (z : ℂ) + (6 - ‖F z‖) * (η - σ z) / η) = ‖(z : ℂ)‖ := by
          rw [hn]; field_simp; ring
        rw [hF']
        simp only [hs, key]
        rw [hF] at hF0 hn ⊢
        simp only at hF0 hn ⊢
        rw [smul_smul, hn, div_mul_div_cancel₀ (hn ▸ hF0),
          div_self (norm_ne_zero_iff.2 hz), one_smul])
      right_inv := fun z => Subtype.ext (by
        obtain ⟨hn, hT, hs⟩ := hF'n z z.2
        have hz : (z : ℂ) ≠ 0 := hne z.2.1
        have hd : η - σ z ≠ 0 := (sub_pos.2 (hσlt _ hz)).ne'
        have hη0 : η ≠ 0 := (hτ.trans hτη).ne'
        have hF0 : ‖F' z‖ ≠ 0 := by linarith [hT.1]
        show F (F' z) = z
        have key : 6 - (6 - ‖F' z‖ - σ (z : ℂ)) * η / (η - σ z) = ‖(z : ℂ)‖ := by
          rw [hn]; field_simp; ring
        rw [hF]
        simp only [hs, key]
        rw [hF'] at hF0 hn ⊢
        simp only at hF0 hn ⊢
        rw [smul_smul, hn, div_mul_div_cancel₀ (hn ▸ hF0),
          div_self (norm_ne_zero_iff.2 hz), one_smul])
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous fun z : waveCollar τ w₀ η => σ z :=
          hcont.comp_continuous continuous_subtype_val fun z => hne z.2.1
        exact ((continuous_const.sub ((((continuous_const.sub (by fun_prop)).sub hs).mul
          continuous_const).div (continuous_const.sub hs) fun z =>
            (sub_pos.2 (hσlt _ (hne z.2.1))).ne')).div (by fun_prop) fun z =>
              norm_ne_zero_iff.2 (hne z.2.1)).smul continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous fun z : T => σ z :=
          hcont.comp_continuous continuous_subtype_val fun z => hne z.2.1
        exact ((continuous_const.sub (hs.add (((continuous_const.sub (by fun_prop)).mul
          (continuous_const.sub hs)).div_const η))).div (by fun_prop) fun z =>
              norm_ne_zero_iff.2 (hne z.2.1)).smul continuous_subtype_val }
  obtain ⟨hfin, heul⟩ := euler_annulus (J := Ioo (6 - η) 6) isOpen_Ioo ordConnected_Ioo
    (fun r hr => show (0 : ℝ) < r by linarith [hr.1]) (x₁ := 6 - η / 2)
    ⟨by linarith [hτ.trans hτη], by linarith [hτ.trans hτη]⟩
  have hpre : IsPreconnected T := by
    have h : T = ringPoint '' (univ ×ˢ Ioo (1 - η) 1) := by
      refine Subset.antisymm (fun z hz => ⟨ringCoord z, ⟨mem_univ _, ?_, ?_⟩,
        ringPoint_ringCoord z⟩) ?_
      · show 1 - η < ‖z‖ - 5; linarith [hz.1]
      · show ‖z‖ - 5 < 1; linarith [hz.2]
      · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
        show ‖ringPoint q‖ ∈ Ioo (6 - η) 6
        rw [norm_ringPoint (by linarith [hq.1])]
        exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    rw [h]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ continuous_ringPoint.continuousOn
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hpre
  exact ⟨isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous),
    hfin.of_homeomorph e.symm, (eulerCharacteristic_eq_of_homeomorph e).trans heul⟩

section Region

variable (hu : π < u₀ - ε ∧ u₀ + ε < 2 * π) (hε : 0 < ε) (hw : Continuous w)
  (hwε : ∀ y, 0 < w y ∧ w y ≤ ε) (hw0 : ∀ y ≤ 0, w y = ε) (hw1 : ∀ y, 1 - η ≤ y → w y = ε)
  (hτ : 0 < τ) (hτη : τ < η) (hη : η < 1 / 3)

omit hw hwε hw0 hw1 hη hτη in
include hu hτ in
/-- Over the width the wave is below the inner circle. -/
theorem mul_sin_neg {x : ℝ} (hx : |x| ≤ ε) : τ * Real.sin (u₀ + x) < 0 := by
  have h := abs_le.1 hx
  have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := u₀ + x - 2 * π) (by linarith) (by linarith)
  rw [Real.sin_sub_two_pi] at hneg
  exact mul_neg_of_pos_of_neg hτ hneg

include hw in
/-- The strip is open. -/
theorem isOpen_waveStrip : IsOpen (waveStrip τ u₀ w) :=
  (isOpen_lt continuous_fst.abs (hw.comp continuous_snd)).inter
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

include hu hw0 hw1 hτ hτη hη in
/-- The overlaps of the pieces. -/
theorem waveRegion_overlaps :
    waveLens τ u₀ ∩ waveStrip τ u₀ w =
        betweenGraphs (-ε) ε (fun t => τ * Real.sin (u₀ + t)) (fun _ => 0) ∧
      waveStrip τ u₀ w ∩ {q | 1 - η < q.2} = betweenGraphs (-ε) ε (fun _ => 1 - η)
        (fun _ => 1 - τ) ∧
      ringSet (waveLens τ u₀) ∩ waveCollar τ w₀ η = ∅ ∧
      ringSet (waveStrip τ u₀ w) ∩ waveCollar τ w₀ η =
        ringSet (waveStrip τ u₀ w ∩ {q | 1 - η < q.2}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [waveLens, waveStrip, betweenGraphs, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨⟨_, h2, h3⟩, h4, _⟩ => ⟨abs_lt.1 (hw0 y h3.le ▸ h4), h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, h2, h3⟩,
        hw0 y h3.le ▸ abs_lt.2 h1, h2, by linarith⟩⟩
  · ext ⟨x, y⟩
    simp only [waveStrip, betweenGraphs, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨abs_lt.1 (hw1 y h4.le ▸ h1), h4, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨hw1 y h2.le ▸ abs_lt.2 h1, ?_, h3⟩, h2⟩⟩
    linarith [mul_sin_neg hu hτ (x := x) (abs_le.2 ⟨by linarith, by linarith⟩)]
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨⟨-, -, -, h⟩, h', -⟩
    have : ‖z‖ - 5 < 0 := h
    linarith
  · ext z
    constructor
    · rintro ⟨⟨hs, h⟩, h1, -, -⟩
      exact ⟨hs, h, show 1 - η < ‖z‖ - 5 by linarith⟩
    · rintro ⟨hs, h, hy⟩
      have h1 : 1 - η < ‖z‖ - 5 := hy
      have h3 : ‖z‖ - 5 < 1 - τ := h.2.2
      refine ⟨⟨hs, h⟩, by linarith, by linarith, ?_⟩
      rw [sinShift_eq _ (Complex.slitPlane_ne_zero hs)]
      nlinarith [Real.sin_le_one (π - w₀ + z.arg)]

include hu hε hw hwε hw0 hw1 hτ hτη hη

/-- **The region is open and connected and its Euler characteristic is zero.** -/
theorem eulerCharacteristic_waveRegion :
    IsOpen (waveRegion τ u₀ w₀ η w) ∧ IsPreconnected (waveRegion τ u₀ w₀ η w) ∧
      eulerCharacteristic (waveRegion τ u₀ w₀ η w) = 0 := by
  have hπ := Real.pi_pos
  have hεπ : ε < π := by linarith [hu.1, hu.2]
  have hsin : Continuous fun t => τ * Real.sin (u₀ + t) := by fun_prop
  obtain ⟨hLP, hPC, hLC, hPC'⟩ := waveRegion_overlaps (w₀ := w₀) hu hw0 hw1 hτ hτη hη
  have hlow : ∀ t, -5 < τ * Real.sin (u₀ + t) := fun t => by
    nlinarith [Real.neg_one_le_sin (u₀ + t)]
  have hL : waveLens τ u₀ ⊆ Ioo (-π) π ×ˢ Ioi (-5) := fun q hq =>
    ⟨⟨by linarith [hq.1.1, hu.2], by linarith [hq.1.2, hu.1]⟩, (hlow _).trans hq.2.1⟩
  have hP : waveStrip τ u₀ w ⊆ Ioo (-π) π ×ˢ Ioi (-5) := fun q hq =>
    ⟨abs_lt.1 ((hq.1.trans_le (hwε _).2).trans hεπ), (hlow _).trans hq.2.1⟩
  obtain ⟨cL, fL, eL⟩ := disc_ringSet hL hsin continuous_const (by linarith)
    (fun t ht => by
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := u₀ + t - 2 * π) (by linarith [ht.2])
        (by linarith [ht.1])
      rw [Real.sin_sub_two_pi] at hneg
      exact mul_neg_of_pos_of_neg hτ hneg) (Homeomorph.refl _)
  have hneg' : ∀ t ∈ Ioo (-ε) ε, τ * Real.sin (u₀ + t) < 0 := fun t ht =>
    mul_sin_neg hu hτ (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨cI, fI, eI⟩ := disc_ringSet (U := waveLens τ u₀ ∩ waveStrip τ u₀ w)
    (inter_subset_left.trans hL) hsin continuous_const (by linarith : -ε < ε) hneg'
    (Homeomorph.setCongr hLP.symm)
  obtain ⟨-, fJ, eJ⟩ := disc_ringSet (U := waveStrip τ u₀ w ∩ {q | 1 - η < q.2})
    (inter_subset_left.trans hP) continuous_const continuous_const (by linarith : -ε < ε)
    (fun _ _ => by linarith) (Homeomorph.setCongr hPC.symm)
  -- the strip is the image of a part between two graphs
  have hto : ∀ q : ℝ × ℝ, q ∈ betweenGraphs (-1) 1 (fun X => τ * Real.sin (u₀ + ε * X))
      (fun _ => 1 - τ) → (q.1 * w q.2, q.2) ∈ waveStrip τ u₀ w := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy, hy'⟩
    have hab : |x * w y| < w y := by
      rw [abs_mul, abs_of_pos (hwε y).1]
      exact mul_lt_of_lt_one_left (hwε y).1 (abs_lt.2 ⟨hx1, hx2⟩)
    refine ⟨hab, ?_, hy'⟩
    rcases le_or_gt y 0 with h | h
    · simp only at hy ⊢
      rwa [hw0 y h, mul_comm x ε]
    · exact (mul_sin_neg hu hτ (hab.le.trans (hwε y).2)).trans h
  have hinv : ∀ q : ℝ × ℝ, q ∈ waveStrip τ u₀ w → (q.1 / w q.2, q.2) ∈ betweenGraphs (-1) 1
      (fun X => τ * Real.sin (u₀ + ε * X)) (fun _ => 1 - τ) := by
    rintro ⟨x, y⟩ ⟨hx, hy, hy'⟩
    have hxy : |x / w y| < 1 := by
      rw [abs_div, abs_of_pos (hwε y).1, div_lt_one (hwε y).1]
      exact hx
    refine ⟨abs_lt.1 hxy, ?_, hy'⟩
    simp only at hy ⊢
    rcases le_or_gt y 0 with h | h
    · rwa [hw0 y h, mul_div_cancel₀ _ hε.ne']
    · refine (mul_sin_neg hu hτ ?_).trans h
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hxy.le
  let eP : betweenGraphs (-1) 1 (fun X => τ * Real.sin (u₀ + ε * X)) (fun _ => 1 - τ) ≃ₜ
      waveStrip τ u₀ w :=
    { toFun := fun q => ⟨((q : ℝ × ℝ).1 * w (q : ℝ × ℝ).2, (q : ℝ × ℝ).2), hto _ q.2⟩
      invFun := fun q => ⟨((q : ℝ × ℝ).1 / w (q : ℝ × ℝ).2, (q : ℝ × ℝ).2), hinv _ q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (mul_div_cancel_right₀ _ (hwε _).1.ne') rfl)
      right_inv := fun q => Subtype.ext (Prod.ext (div_mul_cancel₀ _ (hwε _).1.ne') rfl)
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (by fun_prop)) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk (Continuous.div (by fun_prop)
        (by fun_prop) fun q => (hwε _).1.ne') (by fun_prop)) _ }
  obtain ⟨cP, fP, eP'⟩ := disc_ringSet hP (by fun_prop) continuous_const (by norm_num)
    (fun X hX => by
      have := mul_sin_neg hu hτ (x := ε * X) (by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨hX.1.le, hX.2.le⟩))
      linarith) eP
  obtain ⟨cA, fA, eA⟩ := euler_waveCollar (w₀ := w₀) hτ hτη (by linarith)
  have oL : IsOpen (ringSet (waveLens τ u₀)) :=
    isOpen_ringSet (isOpen_betweenGraphs hsin continuous_const)
  have oP := isOpen_ringSet (isOpen_waveStrip (τ := τ) (u₀ := u₀) hw)
  have oA := isOpen_waveCollar (τ := τ) (w₀ := w₀) (η := η) (by linarith)
  rw [ringSet_inter] at fI eI cI
  obtain ⟨f1, e1⟩ := IsHomologyFinite.union_of_isOpen oL oP fL fP fI
  have hint : (ringSet (waveLens τ u₀) ∪ ringSet (waveStrip τ u₀ w)) ∩ waveCollar τ w₀ η =
      ringSet (waveStrip τ u₀ w ∩ {q | 1 - η < q.2}) := by
    rw [union_inter_distrib_right, hLC, empty_union, hPC']
  obtain ⟨-, e2⟩ := IsHomologyFinite.union_of_isOpen (oL.union oP) oA
    (f1.mono (by norm_num : 2 ≤ 3)) fA (hint.symm ▸ fJ.mono (by norm_num : 1 ≤ 3))
  have h1 : ((0 : ℝ), τ * Real.sin u₀ / 2) ∈ waveLens τ u₀ ∩ waveStrip τ u₀ w := by
    have := hneg' 0 ⟨by linarith, hε⟩
    rw [add_zero] at this
    rw [hLP]
    exact ⟨⟨by linarith, hε⟩, by simp only [add_zero]; linarith, by simp only; linarith⟩
  have h2 : ((0 : ℝ), 1 - (η + τ) / 2) ∈ waveStrip τ u₀ w ∩ {q | 1 - η < q.2} := by
    rw [hPC]
    exact ⟨⟨by linarith, hε⟩, by simp only; linarith, by simp only; linarith⟩
  obtain ⟨z₁, hz₁, hz₁'⟩ : (ringSet (waveLens τ u₀) ∩ ringSet (waveStrip τ u₀ w)).Nonempty :=
    ⟨ringHomeo (inter_subset_left.trans hL) ⟨_, h1⟩, ringSet_inter _ _ ▸
      (ringHomeo (inter_subset_left.trans hL) ⟨_, h1⟩).2⟩
  obtain ⟨z₂, hz₂, hz₂'⟩ : (ringSet (waveStrip τ u₀ w) ∩ waveCollar τ w₀ η).Nonempty :=
    hPC'.symm ▸ ⟨_, (ringHomeo (inter_subset_left.trans hP) ⟨_, h2⟩).2⟩
  refine ⟨(oL.union oP).union oA,
    (cL.union z₁ hz₁ hz₁' cP).union z₂ (.inr hz₂) hz₂' cA, ?_⟩
  rw [waveRegion, e2, e1, eL, eP', eI, eA, hint, eJ]
  norm_num

end Region

end FloerTheory.BorderedUniqueness.Lower

end
