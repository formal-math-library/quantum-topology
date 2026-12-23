/-
The reading of a shell has the standard value.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellStages
import Canon.Lemmas.Lasagna.GlTwo.Reading.Standard

/-!
# The value of a shell

The straightened view through the stretched frame of a shell sees, for large stretches, the inner
link within a cap and the surface within a narrow cone over the place, where it is the last stage
of the readings that start from the reading of the shell.  So that reading has the standard value.

## Main results

* `IsShellOver.sphereValue_reading`: the value of the reading of a shell is the standard value.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

open IsShellOver (surfaceBound)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2}

namespace ShellWidths

variable {h : IsShellOver E r S} (W : ShellWidths h)

include W

/-- The view vanishes only at the place. -/
theorem viewVec_ne_zero_of_ne {z : R3 × ℝ} (hz : z ≠ ((0 : R3), centreHeight)) :
    viewVec r W.radius z ≠ 0 := by
  intro e
  rw [viewVec, map_eq_zero_iff _ spaceTime.symm.injective, Prod.mk_eq_zero] at e
  obtain ⟨e1, e2⟩ := e
  have hx : z.1 = 0 :=
    Knot.mirrorMap.map_eq_zero_iff.1 ((smul_eq_zero.1 e1).resolve_left
      (viewSide_pos h.radius_pos z).ne')
  rcases lt_trichotomy z.2 centreHeight with hlt | heq | hgt
  · have hτ : pressTime z.2 < -1 := pressTime_centreHeight ▸
      strictMonoOn_pressTime (hlt.trans centreHeight_neg) centreHeight_neg hlt
    have hm : 0 < modelDown z :=
      div_pos (by rw [hx, norm_zero]; nlinarith) (zero_lt_one.trans_le (one_le_modelDenom z))
    have hk : 0 < -(centreRate / (2 * r)) * (z.2 - centreHeight) :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos centreRate_pos (by linarith [h.radius_pos])))
        (sub_neg.2 hlt)
    obtain ⟨h0, h1⟩ := viewWeight_mem (ρ := W.radius) z
    refine (ne_of_gt ?_) e2
    rw [viewDown]
    rcases h1.eq_or_lt with e | hw
    · rw [e, sub_self, zero_mul, zero_add, one_mul]
      exact div_pos hm h.radius_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hw) hk)
        (mul_nonneg h0 (div_nonneg hm.le h.radius_pos.le))
  · exact hz (Prod.ext hx heq)
  · have := W.viewDown_axis hgt
    rw [show z = ((0 : R3), z.2) from Prod.ext hx rfl] at e2
    exact this.ne e2

variable {Λ : ℝ} (hΛ : 0 < Λ)

/-- Near the place the directions are seen as the points of space of the view. -/
theorem coneDir_upPoint (p : ℝ) {z : R3 × ℝ} (ht : centreHeight < z.2)
    (hn : 4 * ‖z - ((0 : R3), centreHeight)‖ ≤ W.radius) :
    (h.stretchedFrame hΛ).coneDir () p
        (upPoint (Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z))) =
      similarity 0 Λ hΛ (skyPoint (viewSpot r W.radius z)) := by
  set F := h.stretchedFrame hΛ
  show F.sphereCoord () p (dirDiffeo (F.coneLinear () p) _) = _
  rw [h.sphereCoord_stretchedFrame hΛ]
  congr 1
  have hδ : 0 < z.2 - centreHeight := sub_pos.2 ht
  set v := spaceTime.symm (z - ((0 : R3), centreHeight))
  have hv : v ≠ 0 := fun e => hδ.ne' (congrArg Prod.snd (spaceTime.symm.map_eq_zero_iff.1 e))
  have hup : (upPoint (Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z)) : E4) =
      ‖v‖⁻¹ • v := by
    rw [show v = spaceTime.symm (z.1, z.2 - centreHeight) by
        simp only [v]; congr 1; exact Prod.ext (sub_zero z.1) rfl,
      inv_norm_smul_spaceTime_symm z.1 hδ, slopeFrom, sub_zero]
  have hw : viewWeight W.radius z = 0 := viewWeight_of_le W.radius_pos hn
  have hL : F.coneLinear () p v = viewVec r W.radius z := by
    show (F.coneLinear () p : E4 →L[ℝ] E4) v = _
    rw [F.coneLinear_coe, ← F.linearPart_chartMap, W.linearPart_eq hΛ, linearPart_viewChart,
      viewVec, viewSide, viewDown, hw]
    congr 1
    simp
  refine Subtype.ext ?_
  rw [show ((dirDiffeo (F.coneLinear () p) (upPoint _) : S3) : E4) =
    ‖F.coneLinear () p (upPoint (Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z)) : E4)‖⁻¹ •
      F.coneLinear () p (upPoint (Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z)) : E4)
        from rfl,
    hup, map_smul, hL, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv, smul_smul,
    ← inv_norm_smul_viewVec (W.view_of_near ht hn).1]
  congr 1
  have := norm_ne_zero_iff.2 hv
  field_simp

end ShellWidths

namespace BendBounds

variable {h : IsShellOver E r S} {W : ShellWidths h} (G : BendBounds W) {Λ : ℝ} (hΛ : 0 < Λ)
  (hL : G.IsLarge Λ)

include hL

/-- Points of the surface are seen near `0` and so within the cones. -/
theorem norm_le_of_view {z : R3 × ℝ} (hd : viewDown r W.radius z < 0)
    (hb : ‖Λ • viewSpot r W.radius z‖ ≤ surfaceBound S) (hΛ : 0 < Λ) :
    ‖z.1‖ ≤ G.slope * min (z.2 - centreHeight) 1 := by
  have ht := (of_viewDown_neg h.radius_pos W.radius_pos W.radius_le_one' hd).1
  rw [norm_smul, Real.norm_of_nonneg hΛ.le] at hb
  have h1 : ‖viewSpot r W.radius z‖ ≤ 1 / 2 := le_of_mul_le_mul_left (hb.trans hL.half) hΛ
  have h2 : ‖viewSpot r W.radius z‖ ≤ G.slope / G.back :=
    le_of_mul_le_mul_left (hb.trans hL.view) hΛ
  refine (G.back_le' z hd h1).trans (mul_le_mul_of_nonneg_right ?_
    (le_min (sub_pos.2 ht).le zero_le_one))
  rw [mul_comm]
  exact (le_div_iff₀ G.back_pos').1 h2

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m) (Tw : Unit → Twist ℝ)
  (hfit : ∀ i p, (Tw i).Fits p ((h.stretchedFrame hΛ).coneDir i p ⁻¹' K.carrier))
  (hpole : ∀ p, (h.stretchedFrame hΛ).view.output p Pole.pole ∉ T.carrier)
  (U : ∀ i, Untwisting (Tw i) fun u => (h.stretchedFrame hΛ).coneDir i u ⁻¹' K.carrier)

/-- **The untwisted reading of the stretched frame has the value of the second stage.** -/
theorem sphereValue_untwisted_eq :
    ((W.setup hΛ Tw).untwisted hfit hpole U).sphereValue B Bp 1 e =
      (G.maps hΛ hL).reading.sphereValue B Bp 1 e := by
  set X := W.setup hΛ Tw
  set Ψ' := X.untwisted hfit hpole U
  set Φ := G.maps hΛ hL
  have hs1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hoff : ∀ z, z ≠ ((0 : R3), centreHeight) → ConeSetup.IsOff (h.stretchedFrame hΛ) (1, z) :=
    fun z hz i => by
    rw [h.place_stretchedFrame hΛ]
    exact hz
  have hval : ∀ z : R3 × ℝ, z ≠ ((0 : R3), centreHeight) → ∀ ξ : S3,
      ‖viewVec r W.radius z‖⁻¹ • viewVec r W.radius z = (ξ : E4) →
      Ψ'.toFun (1, z) = ((1 - W.viewTime z) * r + W.viewTime z) • (similarity 0 Λ hΛ ξ : E4) :=
    fun z hz ξ hξ => by
      rw [W.weight_viewTime, ← W.plainMap_eq hΛ Tw 1 z (W.viewVec_ne_zero_of_ne hz) hξ]
      exact X.untwisted_toFun hfit hpole U (q := ((1 : ℝ), z)) le_rfl (hoff z hz)
  have hspot : ∀ z, Φ.spot (1, z) = Λ • viewSpot r W.radius z ∧ Φ.time (1, z) = W.viewTime z :=
    fun z => by
      constructor
      · show Λ • W.bendPlace (Real.smoothTransition 1, z) = _
        rw [hs1, ShellWidths.bendPlace, ShellWidths.bendFactor, sub_self, zero_mul, zero_add,
          one_mul]
        rfl
      · show W.bendTime G.rise (Real.smoothTransition 1, z) = _
        rw [hs1, ShellWidths.bendTime, sub_self, zero_mul, zero_add, one_mul]
  have hmap : ∀ z, viewDown r W.radius z < 0 → Ψ'.toFun (1, z) = Φ.toFun (1, z) := fun z hd => by
    have ht := (of_viewDown_neg h.radius_pos W.radius_pos W.radius_le_one' hd).1
    rw [hval z (ShellWidths.ne_place_of_lt ht) _ (inv_norm_smul_viewVec hd),
      similarity_zero_skyPoint]
    show shellSpot r (Λ • viewSpot r W.radius z, W.viewTime z) =
      shellSpot r (Φ.spot (1, z), Φ.time (1, z))
    exact congrArg (shellSpot r) (Prod.ext (hspot z).1.symm (hspot z).2.symm)
  have hdown : ∀ z, (1, z) ∈ Φ.dom → viewDown r W.radius z < 0 := fun z hz => G.down' z hz.1 hz.2
  refine Reading.sphereValue_congr (Ψ := Φ.reading) (Ψ' := Ψ') B Bp ?_ ?_ ?_ ?_ ?_ e
  · exact fun _ => (h.place_stretchedFrame hΛ 1).symm
  · intro z
    constructor
    · rintro ⟨hz, hm⟩
      refine ⟨(X.mem_untwisted_iff hfit hpole U (1, z)).2
        (hoff z (ShellWidths.ne_place_of_lt hz.1)), ?_⟩
      rw [hmap z (hdown z hz)]
      exact hm
    · rintro ⟨hz, hm⟩
      have hne : z ≠ ((0 : R3), centreHeight) := by
        have := (X.mem_untwisted_iff hfit hpole U (1, z)).1 hz ()
        rwa [h.place_stretchedFrame hΛ] at this
      have hn : 0 < ‖viewVec r W.radius z‖ := norm_pos_iff.2 (W.viewVec_ne_zero_of_ne hne)
      set ξ : S3 := ⟨‖viewVec r W.radius z‖⁻¹ • viewVec r W.radius z, mem_sphere_zero_iff_norm.2
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
      have hm' := hval z hne ξ rfl ▸ hm
      rw [h.carrier_eq] at hm'
      obtain ⟨⟨Y, τ⟩, hY, eY⟩ := hm'
      have hw : (1 - τ) * r + τ = (1 - W.viewTime z) * r + W.viewTime z := by
        have := congrArg (fun v => ‖v‖) eY
        simpa [norm_smul, norm_eq_of_mem_sphere, abs_of_pos (h.weight_pos hY.2),
          abs_of_pos (h.weight_pos (W.viewTime_mem z))] using this
      have hYS : ‖Y‖ ≤ surfaceBound S := IsShellOver.norm_le_of_carrier hY.2 hY.1
      have eξ : similarity 0 Λ hΛ ξ = similarity 0 Λ hΛ (skyPoint (Λ⁻¹ • Y)) := by
        rw [similarity_zero_skyPoint, smul_inv_smul₀ hΛ.ne']
        simp only [hw] at eY
        exact Subtype.ext (smul_right_injective E4 (h.weight_pos (W.viewTime_mem z)).ne' eY.symm)
      have hY1 : ‖Λ⁻¹ • Y‖ < 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hΛ.le, inv_mul_lt_iff₀ hΛ, mul_one]
        exact hYS.trans_lt hL.bound_lt
      obtain ⟨hd, eX⟩ := viewDown_neg_of_eq (W.viewVec_ne_zero_of_ne hne) hY1
        (congrArg (fun x : S3 => (x : E4)) ((similarity 0 Λ hΛ).injective eξ))
      have ht := (of_viewDown_neg h.radius_pos W.radius_pos W.radius_le_one' hd).1
      have hcone := G.norm_le_of_view hL hd
        (by rw [eX, smul_inv_smul₀ hΛ.ne']; exact hYS) hΛ
      have hz' : (1, z) ∈ Φ.dom := Φ.mem_dom' (1, z) ht hcone
      refine ⟨hz', ?_⟩
      show Φ.toFun (1, z) ∈ _
      rw [← hmap z hd]
      exact hm
  · intro z hz _
    filter_upwards [(Φ.isOpen_dom'.preimage (Continuous.prodMk_right (1 : ℝ))).mem_nhds hz]
      with w hw
    exact hmap w (hdown w hw)
  · intro i
    have hb := (U i).bound_pos 1
    have hk := centreRate_pos
    -- the round points near the place
    have hz : ∀ y : R3, ∃ z : R3 × ℝ, centreHeight < z.2 ∧
        4 * ‖z - ((0 : R3), centreHeight)‖ ≤ W.radius ∧ 8 * (z.2 - centreHeight) ≤ -centreHeight ∧
        min (z.2 - centreHeight) 1 = z.2 - centreHeight ∧
        Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z) = y ∧
        z.1 = (z.2 - centreHeight) • Knot.mirrorMap y := fun y => by
      set a := min (min 1 (-centreHeight / 8)) (W.radius / (4 * (1 + ‖y‖)))
      have ha : 0 < a := lt_min (lt_min one_pos (by linarith [centreHeight_neg]))
        (div_pos W.radius_pos (by positivity))
      have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have ha2 : a ≤ -centreHeight / 8 := (min_le_left _ _).trans (min_le_right _ _)
      have ha3 : a * (4 * (1 + ‖y‖)) ≤ W.radius :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      refine ⟨(a • Knot.mirrorMap y, centreHeight + a), by linarith, ?_, by linarith,
        by simpa using ha1, ?_, by simp⟩
      · rw [Prod.mk_sub_mk, sub_zero, add_sub_cancel_left, Prod.norm_def, norm_smul, norm_mirrorMap,
          Real.norm_of_nonneg ha.le]
        rcases max_choice (a * ‖y‖) a with e | e <;> rw [e] <;> nlinarith [norm_nonneg y]
      · rw [slopeFrom, sub_zero, add_sub_cancel_left, inv_smul_smul₀ ha.ne']
        simp only [Knot.mirrorMap_apply]
        ext j
        fin_cases j <;> simp
    have heval : ∀ y : R3, ‖y‖ ≤ (U i).bound 1 → ∀ z : R3 × ℝ, centreHeight < z.2 →
        4 * ‖z - ((0 : R3), centreHeight)‖ ≤ W.radius →
        Knot.mirrorMap (slopeFrom ((0 : R3), centreHeight) z) = y →
        Ψ'.input i 1 (Knot.stereoInv y) = similarity 0 Λ hΛ (skyPoint (viewSpot r W.radius z)) :=
      fun y hy z ht hn ey => by
        show (h.stretchedFrame hΛ).coneDir i 1
          (((U i).path 1 1).symm (upLift _ hb (Knot.stereoInv y))) = _
        rw [upLift_stereoInv hb hy]
        have hp : ((U i).path 1 1).symm (upPoint y) = upPoint y := by
          conv_lhs => rw [← (U i).path_of_one_le' 1 1 (upPoint y) le_rfl]
          exact Diffeomorph.symm_apply_apply _ _
        rw [hp, ← ey]
        exact W.coneDir_upPoint hΛ 1 ht hn
    refine AgreeRound.of_ball (o := 0) (lt_min hb hk) (fun y hy => ?_) fun x hx => ?_
    · rw [sub_zero, lt_min_iff] at hy
      obtain ⟨z, ht, hn, h8, -, ey, e1⟩ := hz y
      rw [heval y hy.1.le z ht hn ey]
      have hbend : W.bendPlace (1, z) = viewSpot r W.radius z := by
        rw [ShellWidths.bendPlace, ShellWidths.bendFactor, sub_self, zero_mul, zero_add, one_mul]
        rfl
      have hsky : Knot.stereoInv y = skyPoint (Knot.mirrorMap y) := by
        rw [skyPoint]
        congr 1
        simp only [Knot.mirrorMap_apply]
        ext j
        fin_cases j <;> simp
      have hS : (centreRate * (z.2 - centreHeight))⁻¹ • z.1 = centreRate⁻¹ • Knot.mirrorMap y := by
        rw [e1, mul_inv, mul_smul, inv_smul_smul₀ (sub_pos.2 ht).ne']
      show similarity 0 (Λ / (1 + √2)) (div_pos hΛ (by positivity)) (radialBlend 1
        (similarity 0 centreRate⁻¹ (inv_pos.2 hk) (Knot.stereoInv y))) = _
      rw [hsky, similarity_zero_skyPoint, radialBlend_spec.2.2.2.1, similarity_zero_skyPoint,
        radialBlend_spec.2.2.2.2.2.1 1 _ (by
          rw [norm_smul, norm_inv, norm_mirrorMap, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk,
            mul_one]
          exact hy.2.le), similarity_zero_skyPoint, ← hbend, W.bendPlace_of_near ht hn h8, hS,
        hs1, div_eq_mul_inv]
      simp only [smul_smul, mul_assoc]
    · obtain ⟨y, hy, ey⟩ := (U i).upward' 1 _ hx
      replace ey : (U i).path 1 1 (((U i).path 1 1).symm (upLift ((U i).bound 1) hb x)) =
          upPoint y := ey
      rw [Diffeomorph.apply_symm_apply, ← upLift_stereoInv hb hy.le] at ey
      obtain rfl := (upLift _ hb).injective ey
      obtain ⟨z, ht, hn, -, hmin, ey', e1⟩ := hz y
      have hK : Ψ'.input i 1 (Knot.stereoInv y) ∈ K.carrier := hx
      rw [heval y hy.le z ht hn ey', similarity_zero_skyPoint] at hK
      have hcone :=
        G.norm_le_of_view hL (W.view_of_near ht hn).1 (h.norm_le_of_skyPoint_inner hK) hΛ
      rw [e1, hmin, norm_smul, norm_mirrorMap, Real.norm_of_nonneg (sub_pos.2 ht).le,
        mul_comm G.slope] at hcone
      refine ⟨y, ?_, rfl⟩
      rw [sub_zero]
      exact lt_min hy (lt_of_le_of_lt (le_of_mul_le_mul_left hcone (sub_pos.2 ht))
        (by linarith [G.slope_rate', G.slope_pos']))
  · have : Ψ'.output 1 = Φ.output 1 := by
      refine Diffeomorph.ext fun x => (h.output_stretchedFrame hΛ 1 x).trans ?_
      exact congrArg (fun g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 => g x)
        (similarity_congr rfl (by rw [topFactor, hs1]; ring))
    show AgreeRound (Φ.output 1) (Ψ'.output 1) (Ψ'.output 1 ⁻¹' T.carrier)
    rw [this]
    exact .refl_preimage_carrier (Φ.output 1) T

end BendBounds

namespace IsShellOver

variable (h : IsShellOver E r S) {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A)

include h

/-- The outer link is in space. -/
theorem pole_notMem : Pole.pole ∉ T.carrier := fun hT => by
  have hm := (E.crosses_standard'.1.symm.subset ⟨_, hT, rfl⟩).1
  rw [h.carrier_eq] at hm
  obtain ⟨⟨X, u⟩, hX, e⟩ := hm
  change ((1 - u) * r + u) • (skyPoint X : E4) = (Pole.pole : E4) at e
  have hw : (1 - u) * r + u = 1 := by
    have := congrArg (fun v => ‖v‖) e
    simpa [norm_smul, norm_eq_of_mem_sphere, abs_of_pos (h.weight_pos hX.2)] using this
  rw [hw, one_smul] at e
  exact Knot.stereoInv_ne_spherePole (Knot.mirrorMap X)
    ((Subtype.ext e).trans spherePole_eq_pole.symm)

/-- **The reading of a shell has the standard value.** -/
theorem sphereValue_reading (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (p : P) {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m) :
    (h.reading P).sphereValue B Bp p e = standardValue E B Bp e := by
  obtain ⟨W⟩ := h.exists_shellWidths
  obtain ⟨G⟩ := W.exists_bendBounds
  obtain ⟨Λ, hΛ, hL⟩ := G.exists_isLarge
  obtain ⟨δ, hδ, hδ1, hcap⟩ := h.exists_cap hΛ hL.bound_lt
  obtain ⟨Tw, hfit, ⟨U⟩⟩ := exists_untwisting hδ hδ1 (C := fun u =>
    (h.stretchedFrame hΛ).coneDir () u ⁻¹' K.carrier) hcap
  have hpole : ∀ u, (h.stretchedFrame hΛ).view.output u Pole.pole ∉ T.carrier := fun u => by
    rw [h.output_stretchedFrame hΛ, similarity_pole]
    exact h.pole_notMem
  have hP : (h.reading P).sphereValue B Bp p e = (h.reading ℝ).sphereValue B Bp 0 e :=
    Reading.sphereValue_congr (Ψ := h.reading ℝ) (Ψ' := h.reading P) (p := (0 : ℝ)) (p' := p) B Bp
      (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ _ => Eventually.of_forall fun _ => rfl)
      (fun _ => .refl_preimage_carrier (Diffeomorph.refl (𝓡 3) S3 ∞) K)
      (.refl_preimage_carrier (Diffeomorph.refl (𝓡 3) S3 ∞) T) e
  rw [hP, ← G.sphereValue_maps hΛ hL B Bp e,
    ← G.sphereValue_untwisted_eq hΛ hL B Bp e (fun _ => Tw) (fun _ => hfit) hpole (fun _ => U),
    Reading.sphereValue_eq _ B Bp 1 0 e, ConeSetup.sphereValue_untwisted,
    BallFrame.sphereValue_toReading]
  exact frameValue_frameOf E B Bp e _ _ 0 (hpole 0)

end IsShellOver

end Lasagna.GlTwo

end
