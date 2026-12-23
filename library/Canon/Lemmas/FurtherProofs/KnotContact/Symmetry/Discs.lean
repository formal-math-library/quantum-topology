/-
The action of an isometry between knots on almost complex structures, chords and discs.
-/
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Conjugate

/-!
# Isometries between knots act on discs

An isometry between two knots keeps the contact planes and the Reeb flow, and carries the cone over
one conormal torus to the other one.  So it carries cylindrical structures to cylindrical
structures, chords to chords of the same degree, and discs to discs.

## Main definitions

* `KnotContact.KnotIsometry.symm`: the inverse isometry.
* `KnotContact.KnotIsometry.disc`: the action on discs.

## Main results

* `KnotContact.KnotIsometry.isAdmissible_carry`, `KnotContact.KnotIsometry.degree_chord`.
* `KnotContact.KnotIsometry.isSame_disc_iff`, `KnotContact.KnotIsometry.surjective_disc`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

namespace KnotIsometry

variable {K K' : SpaceKnot} (σ : KnotIsometry K K') {J : Phase → Phase →L[ℝ] Phase}

/-- The slope is `1` or `-1`. -/
theorem slope_mul_slope : (σ.slope : ℝ) * σ.slope = 1 := by
  rw [← Units.val_mul, σ.slope_mul_self, Units.val_one]

/-- The inverse isometry. -/
def symm : KnotIsometry K' K where
  map := σ.map.symm
  sign := σ.sign
  sign_mul_self := σ.sign_mul_self
  map_cross v w := by
    have h := σ.map_cross (σ.map.symm v) (σ.map.symm w)
    rw [σ.map.apply_symm_apply, σ.map.apply_symm_apply] at h
    have h' := congrArg (fun x => σ.sign • σ.map.symm x) h
    simp only [Units.smul_def, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul] at h'
    rw [← Units.val_mul, σ.sign_mul_self, Units.val_one, one_smul] at h'
    exact h'.symm
  slope := σ.slope
  slope_mul_self := σ.slope_mul_self
  shift := -(σ.slope * σ.shift)
  map_knot t := by
    rw [LinearIsometryEquiv.symm_apply_eq, σ.map_knot, mul_add, ← mul_assoc, mul_neg, ← mul_assoc,
      σ.slope_mul_slope, one_mul, one_mul, neg_add_cancel_right]

/-- The action on points and covectors. -/
theorem lift_apply (x : Phase) : σ.lift x = (σ.map x.1, σ.map x.2) :=
  rfl

/-- The action of the inverse isometry. -/
theorem symm_lift : σ.symm.lift = σ.lift.symm :=
  rfl

/-- The action on almost complex structures, applied to an image. -/
theorem carry_lift (x v : Phase) : σ.carry J (σ.lift x) (σ.lift v) = σ.lift (J x v) := by
  simp [carry]

/-- The inverse isometry undoes the action on almost complex structures. -/
theorem carry_symm_carry : σ.symm.carry (σ.carry J) = J := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  simp [carry, symm_lift]

/-- The zero section is kept. -/
theorem lift_snd_ne_zero {x : Phase} : (σ.lift x).2 ≠ 0 ↔ x.2 ≠ 0 :=
  σ.map.toLinearEquiv.map_ne_zero_iff

/-- The contact planes are kept. -/
theorem lift_mem_contactSpace {x v : Phase} :
    σ.lift v ∈ contactSpace (σ.lift x) ↔ v ∈ contactSpace x := by
  simp [contactSpace, lift_apply]

/-- The symplectic form is kept. -/
theorem liouvillePairing_lift (v w : Phase) :
    liouvillePairing (σ.lift v) (σ.lift w) = liouvillePairing v w := by
  simp [liouvillePairing, lift_apply]

/-- **Cylindrical structures** are carried to cylindrical structures. -/
theorem isCylindrical_carry (hJ : IsCylindrical J) : IsCylindrical (σ.carry J) where
  contDiffOn :=
    contDiffOn_const.clm_comp ((hJ.contDiffOn.comp σ.lift.symm.contDiff.contDiffOn fun x hx => by
      have h := σ.symm.lift_snd_ne_zero (x := x)
      exact h.2 hx).clm_comp contDiffOn_const)
  apply_apply x hx v := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    obtain ⟨v, rfl⟩ := σ.lift.surjective v
    rw [carry_lift, carry_lift, hJ.apply_apply x (σ.lift_snd_ne_zero.1 hx), map_neg]
  apply_radial x hx := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    have h : ((0, (σ.lift x).2) : Phase) = σ.lift (0, x.2) := by simp [lift_apply]
    rw [h, carry_lift, hJ.apply_radial x (σ.lift_snd_ne_zero.1 hx)]
    simp [lift_apply]
  mapsTo_contact x hx v hv := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    obtain ⟨v, rfl⟩ := σ.lift.surjective v
    rw [carry_lift, lift_mem_contactSpace]
    exact hJ.mapsTo_contact x (σ.lift_snd_ne_zero.1 hx) v (σ.lift_mem_contactSpace.1 hv)
  pairing_pos x hx v hv hv0 := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    obtain ⟨v, rfl⟩ := σ.lift.surjective v
    rw [carry_lift, liouvillePairing_lift]
    exact hJ.pairing_pos x (σ.lift_snd_ne_zero.1 hx) v (σ.lift_mem_contactSpace.1 hv)
      (σ.lift.map_ne_zero_iff.1 hv0)
  pairing_map x hx v hv w hw := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    obtain ⟨v, rfl⟩ := σ.lift.surjective v
    obtain ⟨w, rfl⟩ := σ.lift.surjective w
    rw [carry_lift, carry_lift, liouvillePairing_lift, liouvillePairing_lift]
    exact hJ.pairing_map x (σ.lift_snd_ne_zero.1 hx) v (σ.lift_mem_contactSpace.1 hv) w
      (σ.lift_mem_contactSpace.1 hw)
  apply_scale x c hx hc v := by
    obtain ⟨x, rfl⟩ := σ.lift.surjective x
    obtain ⟨v, rfl⟩ := σ.lift.surjective v
    have h (y : Phase) : ((σ.lift y).1, c • (σ.lift y).2) = σ.lift (y.1, c • y.2) := by
      simp [lift_apply]
    rw [h, h, carry_lift, carry_lift, h, hJ.apply_scale x c (σ.lift_snd_ne_zero.1 hx) hc]

/-- Structures that are standard far away are carried to such structures. -/
theorem isAdmissible_carry (hJ : IsAdmissible J) : IsAdmissible (σ.carry J) := by
  obtain ⟨h, R, hR⟩ := hJ
  refine ⟨σ.isCylindrical_carry h, R, fun x hx hn v => ?_⟩
  obtain ⟨x, rfl⟩ := σ.lift.surjective x
  obtain ⟨v, rfl⟩ := σ.lift.surjective v
  rw [carry_lift, hR x (σ.lift_snd_ne_zero.1 hx) (hn.trans_eq (σ.map.norm_map _))]
  simp [lift_apply]

/-- The first two derivatives of the knot at the image of a point. -/
theorem deriv_parameter_map {q : Space} (hq : ∃ s, K 0 s = q) :
    deriv (K' 0) (parameter K' (σ.map q)) = (σ.slope : ℝ) • σ.map (deriv (K 0) (parameter K q)) ∧
      deriv (deriv (K' 0)) (parameter K' (σ.map q)) =
        σ.map (deriv (deriv (K 0)) (parameter K q)) := by
  obtain ⟨s, rfl⟩ := hq
  rw [σ.map_knot, (deriv_parameter K' _).1, (deriv_parameter K' _).2, (deriv_parameter K _).1,
    (deriv_parameter K _).2]
  refine ⟨?_, ?_⟩
  · rw [σ.map_deriv, smul_smul, σ.slope_mul_slope, one_smul]
  · have h : (fun t => σ.map (deriv (K 0) t)) =
        fun t => (σ.slope : ℝ) • deriv (K' 0) (σ.slope * t + σ.shift) := funext σ.map_deriv
    have h1 : deriv (fun t => σ.map (deriv (K 0) t)) s = σ.map (deriv (deriv (K 0)) s) :=
      congrArg (fun L : ℝ →L[ℝ] Space => L 1) σ.map.toContinuousLinearEquiv.comp_fderiv
    have h2 := deriv_comp_mul_left (σ.slope : ℝ) (fun t => deriv (K' 0) (t + σ.shift)) s
    rw [← h1, h, deriv_fun_const_smul_field, h2, deriv_comp_add_const, smul_smul, σ.slope_mul_slope,
      one_smul]

/-- The Hessian of a chord is that of its image. -/
theorem hessian_chord (c : ReebChord K) : (σ.chord c).hessian = c.hessian := by
  obtain ⟨s, hs, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  obtain ⟨h1, h2⟩ := σ.deriv_parameter_map (q := c.start.1) ⟨s, hs⟩
  obtain ⟨h3, h4⟩ := σ.deriv_parameter_map (q := c.finish.1) ⟨t, ht⟩
  have hs' : (σ.chord c).start.1 = σ.map c.start.1 := rfl
  have ht' : (σ.chord c).finish.1 = σ.map c.finish.1 := by
    simp [ReebChord.finish, chord, reebFlow, lift_apply]
  have e (a : ℝ) : (σ.slope : ℝ) * (σ.slope * a) = a := by
    rw [← mul_assoc, σ.slope_mul_slope, one_mul]
  simp only [ReebChord.hessian, hs', ht', h1, h2, h3, h4, real_inner_smul_left,
    real_inner_smul_right, ← map_sub, LinearIsometryEquiv.inner_map_map, e]

/-- **Degrees of chords** are kept. -/
theorem degree_chord (c : ReebChord K) : (σ.chord c).degree = c.degree := by
  rw [ReebChord.degree, hessian_chord]
  rfl

/-- The action on chords is bijective. -/
theorem bijective_chord : Function.Bijective σ.chord := by
  refine ⟨fun c d h => ?_, fun c => ⟨σ.symm.chord c, ReebChord.ext ?_ rfl⟩⟩
  · obtain ⟨h1, h2⟩ := (ReebChord.ext_iff ..).1 h
    exact ReebChord.ext (σ.lift.injective h1) h2
  · exact σ.lift.apply_symm_apply c.start

/-- The derivative of the image of a map. -/
theorem fderivWithin_lift (u : ℂ → Phase) {z : ℂ} (hz : z ∈ upperHalf) (v : ℂ) :
    fderivWithin ℝ (fun w => σ.lift (u w)) upperHalf z v =
      σ.lift (fderivWithin ℝ u upperHalf z v) :=
  congrArg (fun L : ℂ →L[ℝ] Phase => L v)
    (σ.lift.comp_fderivWithin (f := u) (uniqueDiffOn_upperHalf z hz))

/-- The cone over the conormal torus is kept. -/
theorem lift_mem_conormalCone {x : Phase} (hx : x ∈ conormalCone K) :
    σ.lift x ∈ conormalCone K' := by
  obtain ⟨h0, s, h1, h2⟩ := hx
  refine ⟨σ.lift_snd_ne_zero.2 h0, σ.slope * s + σ.shift, ?_, ?_⟩
  · rw [← σ.map_knot, h1]
    rfl
  · have h := σ.map.inner_map_map x.2 (deriv (K 0) s)
    rw [h2, map_deriv, real_inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left σ.slope.ne_zero

/-- The image of a map is asymptotic to the image of the chord. -/
theorem isAsymptoticTo_lift {u : ℂ → Phase} {x τ : ℝ} {c : ReebChord K}
    (h : IsAsymptoticTo u x τ c) : IsAsymptoticTo (fun z => σ.lift (u z)) x τ (σ.chord c) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  convert h.equiv_comp σ.lift using 2 with w
  simp [chordCylinder, chord, lift_apply]

/-- The action on discs. -/
def disc (D : ConeDisc K J) : ConeDisc K' (σ.carry J) where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  toFun z := σ.lift (D.toFun z)
  positive := σ.chord D.positive
  negative i := σ.chord (D.negative i)
  contDiffOn := σ.lift.contDiff.comp_contDiffOn D.contDiffOn
  fibre_ne_zero z hz := σ.lift_snd_ne_zero.2 (D.fibre_ne_zero z hz)
  holomorphic z hz := by
    rw [σ.fderivWithin_lift _ hz.1, σ.fderivWithin_lift _ hz.1, carry_lift, ← map_add,
      D.holomorphic z hz, map_zero]
  boundary s hs := σ.lift_mem_conormalCone (D.boundary s hs)
  asymptotic_positive := σ.isAsymptoticTo_lift D.asymptotic_positive
  asymptotic_negative i := σ.isAsymptoticTo_lift (D.asymptotic_negative i)
  cylindrical := σ.isCylindrical_carry D.cylindrical

/-- The images of two discs are the same exactly when the discs are. -/
theorem isSame_disc_iff {D D' : ConeDisc K J} :
    (σ.disc D).IsSame (σ.disc D') ↔ D.IsSame D' := by
  have h (c : ℝ) (x y : Phase) :
      σ.lift x = ((σ.lift y).1, c • (σ.lift y).2) ↔ x = (y.1, c • y.2) := by
    rw [← σ.lift.injective.eq_iff (a := x)]
    simp [lift_apply]
  have hc := σ.bijective_chord.injective
  simp only [ConeDisc.IsSame, disc, hc.eq_iff, h]

/-- **Every disc for the image of a structure** is the image of a disc. -/
theorem surjective_disc : Function.Surjective (σ.disc (J := J)) := by
  intro D'
  refine ⟨{ σ.symm.disc D' with
    holomorphic := by simpa only [carry_symm_carry] using (σ.symm.disc D').holomorphic
    cylindrical := σ.carry_symm_carry (J := J) ▸ (σ.symm.disc D').cylindrical }, ?_⟩
  have h (c : ReebChord K') : σ.chord (σ.symm.chord c) = c :=
    ReebChord.ext (σ.lift.apply_symm_apply c.start) rfl
  cases D'
  simp [disc, h, symm_lift]

end KnotIsometry

end KnotContact

end
