/-
The velocities of a disc along motions of its punctures, compared with the variations at the
punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images

/-!
# Velocities along motions of the punctures

Gluing moves the punctures of a disc by diffeomorphisms of the half plane.  The added unknowns of
its linearised equation are the velocities of the disc along these motions, which the equation sees
away from the ends alone.  Up to admitted sections they are multiples of the variations at the
punctures.

## Main definitions

* `KnotContact.FramedTarget.HasEndSpeeds T x u r κ`: near its ends a map moves along a cylinder.

## Main results

* `KnotContact.IsDisc.dbarOperator_ofFields`, `KnotContact.IsDisc.dbarOperator_ofFields_mem`: the
  linearised equation of the velocity along a motion.
* `KnotContact.FramedTarget.HasEndSpeeds.shift_mem`,
  `KnotContact.FramedTarget.HasEndSpeeds.dilation_mem`,
  `KnotContact.FramedTarget.HasEndSpeeds.top_mem`: comparison with the variations at the punctures.
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Gluing (Motion bump endField slope slopeOf)

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u : ℂ → Phase} {r : Vec}

/-- Near its ends the map `u` moves along a cylinder: the velocities of the dilations about an end
are the multiples by `κ` of those of the scalings of covectors, and at infinity these tend to `r`.
The boundary condition admits translations and scalings. -/
structure FramedTarget.HasEndSpeeds (T : FramedTarget) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)
    (r : Vec) (κ : Option (Fin k) → ℝ) : Prop where
  ne_zero : ∀ e, κ e ≠ 0
  decay : ∀ i, IsExpDecaying (-1) fun w =>
    T.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x i)) (x i + Complex.exp w) -
      κ (some i) • T.radialField x u (x i + Complex.exp w)
  isEndBounded : ∀ i, IsEndBounded (-1) fun w => T.radialField x u (x i + Complex.exp w)
  decay_top : IsExpDecaying 1 fun w => T.scalingField x u (Complex.exp w) - κ none • r
  deriv_mem : ∀ s : ℝ, (∀ i, s ≠ x i) → fderivWithin ℝ u upperHalf s 1 ∈ range (T.boundary (u s))
  radial_mem : ∀ s : ℝ, (∀ i, s ≠ x i) → ((0 : Space), (u s).2) ∈ range (T.boundary (u s))

section Motion

variable {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ} {A : Finset ℝ}

/-- Where the cutoff of a motion is not one, its fields are holomorphic. -/
theorem Gluing.Motion.IsMotion.part_ofFields [DecidableEq U] (h : (Motion.ofFields X χ).IsMotion A)
    (hX : ∀ j, Differentiable ℝ (X j)) (j : U) {z : ℂ} (hz : z ∈ upperHalf) :
    Complex.I * ((Motion.ofFields X χ).part z (Pi.single j 1)).1 -
        ((Motion.ofFields X χ).part z (Pi.single j 1)).2 =
      Complex.I * fderiv ℝ (X j) z 1 - fderiv ℝ (X j) z Complex.I := by
  set a := fderiv ℝ (X j) z 1 with ha
  set b := fderiv ℝ (X j) z Complex.I with hb
  have hpart (t : ℝ) (w : ℂ) : (Motion.ofFields X χ).part w (Pi.single j t) =
      t • χ w • (fderiv ℝ (X j) w 1, fderiv ℝ (X j) w Complex.I) := by
    simp [Motion.ofFields, Pi.single_apply, ite_smul]
  obtain ⟨K, hK, -, hK0⟩ := h.support
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h.continuous_part.continuousOn
  obtain ⟨t, ht, htC, htb⟩ : ∃ t > 0, t * |C| ≤ 1 / 4 ∧ t * ‖b‖ ≤ 1 / 4 := by
    have h1 : 0 < |C| + ‖b‖ + 1 := by positivity
    refine ⟨(4 * (|C| + ‖b‖ + 1))⁻¹, by positivity, ?_, ?_⟩ <;>
      rw [inv_mul_le_iff₀ (by positivity)] <;> linarith [abs_nonneg C, norm_nonneg b]
  have hsmall : (Motion.ofFields X χ).IsSmall (Pi.single j t) := fun w => by
    by_cases hw : w ∈ K
    · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans htC
      rw [Pi.norm_single, Real.norm_of_nonneg ht.le, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hC w hw).trans (le_abs_self C)) ht.le
    · rw [hK0 w hw]
      norm_num
  have hne {b' : ℂ} (hb' : ‖(t : ℂ) * b'‖ ≤ 1 / 4) : Complex.I + t * b' ≠ 0 := fun h0 => by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [Complex.norm_I, norm_neg] at h1
    linarith
  have h1 : fderivWithin ℝ ((Motion.ofFields X χ).map (Pi.single j t)) upperHalf z =
      .id ℝ ℂ + t • fderiv ℝ (X j) z := by
    have h2 : (Motion.ofFields X χ).map (Pi.single j t) = fun w => w + t • X j w := by
      ext1 w
      simp only [Motion.ofFields, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [h2]
    have h3 := (hasFDerivAt_id z).add ((hX j z).hasFDerivAt.const_smul t)
    exact h3.hasFDerivWithinAt.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
  have h2 := h.slope_eq _ hsmall z hz
  have h3 := (norm_snd_le _).trans (hsmall z)
  rw [hpart] at h2 h3
  rw [slope, slopeOf, h1, neg_inj] at h2
  rw [hpart]
  simp only [one_smul, Prod.smul_mk, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul] at h2 h3 ⊢
  rw [div_eq_div_iff (hne (by simpa [abs_of_pos ht] using htb)) (hne h3)] at h2
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') ?_
  linear_combination -h2

variable {L : Set Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}

/-- **The linearised equation of the velocity along a motion** of the punctures. -/
theorem IsDisc.dbarOperator_ofFields [DecidableEq U] (hu : IsDisc L T.acs x u top ends)
    (hT : T.IsComplex) (h : (Motion.ofFields X χ).IsMotion A) (hX : ∀ j, Differentiable ℝ (X j))
    (j : U) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    dbarOperator x (T.potential u)
        (T.field x u fun w => fderivWithin ℝ u upperHalf w (X j w)) z =
      -((Complex.I * ((Motion.ofFields X χ).part z (Pi.single j 1)).1 -
        ((Motion.ofFields X χ).part z (Pi.single j 1)).2) •
          (T.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I)) := by
  rw [hu.dbarOperator_fderivWithin hT hz (hX j z).hasFDerivAt.hasFDerivWithinAt,
    h.part_ofFields hX j hz.1, ← neg_smul, neg_sub]

/-- The velocity along a smooth field is smooth. -/
theorem IsDisc.contDiffOn_field_fderivWithin (hu : IsDisc L T.acs x u top ends)
    (hT : T.IsComplex) {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) : ContDiffOn ℝ ∞
      (T.field x u fun w => fderivWithin ℝ u upperHalf w (c w)) (puncturedHalf x) :=
  hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero
    ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply hc.contDiffOn)

/-- The linearised equation of the velocity along a motion is an admitted right-hand side. -/
theorem IsDisc.dbarOperator_ofFields_mem (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (h : (Motion.ofFields X χ).IsMotion (Finset.univ.image x)) (hX : ∀ j, ContDiff ℝ ∞ (X j))
    (j : U) : dbarOperator x (T.potential u)
      (T.field x u fun w => fderivWithin ℝ u upperHalf w (X j w)) ∈ discTargets x := by
  classical
  obtain ⟨K, hK, hKx, hK0⟩ := h.support
  have h0 {z : ℂ} (hzK : z ∉ K) (hz : z ∈ puncturedHalf x) : dbarOperator x (T.potential u)
      (T.field x u fun w => fderivWithin ℝ u upperHalf w (X j w)) z = 0 := by
    rw [hu.dbarOperator_ofFields hT h (fun j => (hX j).differentiable (by simp)) j hz, hK0 z hzK]
    simp
  refine mem_discTargets_of_eq_zero (fun z hz => if_neg hz) (contDiffOn_dbarOperator
    (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero)
    (hu.contDiffOn_field_fderivWithin hT (hX j))) (fun i => ?_) ?_
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
      (hKx (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))] with z hz using h0 hz
  · filter_upwards [Bornology.isBounded_def.1 hK.isBounded] with z hz using h0 hz

end Motion

variable {L : Set Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
  {κ : Option (Fin k) → ℝ} {ρ R : ℝ}

/-- The cutoffs at the punctures near these. -/
theorem Gluing.eventually_bump_eq (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|)
    (i j : Fin k) : ∀ᶠ z in 𝓝 (x j : ℂ), bump (x i) ρ z = if i = j then 1 else 0 := by
  filter_upwards [Metric.ball_mem_nhds (x j : ℂ) hρ] with z hz
  have hz := (mem_ball_iff_norm.1 hz).le
  split_ifs with h
  · exact bump_eq_one hρ (h ▸ hz)
  · exact bump_eq_zero hρ (le_norm_sub_of_ne hx (by linarith) h)

/-- The cutoffs vanish far out. -/
theorem Gluing.eventually_bump_eq_zero (hρ : 0 < ρ) (a : ℝ) :
    ∀ᶠ z in cobounded ℂ, bump a ρ z = 0 := by
  refine hasBasis_cobounded_norm.eventually_iff.2 ⟨|a| + 2 * ρ, trivial, fun z hz => ?_⟩
  have h1 := norm_sub_norm_le z (a : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  exact bump_eq_zero hρ (by linarith [mem_ofPred_eq ▸ hz])

namespace FramedTarget

open Gluing (eventually_bump_eq eventually_bump_eq_zero)

/-- The variations at the punctures as cut off velocities. -/
theorem endVariation_eq (i : Fin k) (l : Fin 2) :
    T.endVariation x u (finProdFinEquiv (i, l)) = T.field x u fun z =>
      bump (x i) (cutoffRadius x) z •
        if l = 0 then (0, (u z).2) else fderivWithin ℝ u upperHalf z 1 := by
  have h1 : (finProdFinEquiv (i, l)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, l))
  have h2 : (finProdFinEquiv (i, l)).modNat = l :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, l))
  ext1 z
  rw [endVariation, h1, h2]
  simp only [Fin.val_eq_zero_iff, field, radialField, translationField, bump]
  split_ifs <;> simp only [map_smul, smul_zero]

theorem field_sub_smul (V W : ℂ → Phase) (c : ℝ) :
    T.field x u V - c • T.field x u W = T.field x u fun z => V z - c • W z := by
  ext1 z
  simp only [Pi.sub_apply, Pi.smul_apply, field]
  split_ifs <;> simp

/-- Velocities that are tangent to the boundary, decay at the finite punctures and tend to a
multiple of `r` are admitted sections. -/
theorem field_mem_sections (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) {V : ℂ → Phase}
    (hV : ContDiffOn ℝ ∞ V (puncturedHalf x))
    (hb : ∀ s : ℝ, (∀ i, s ≠ x i) → V s ∈ range (T.boundary (u s)))
    (h1 : ∀ i, IsExpDecaying (-1) fun w => T.field x u V (x i + Complex.exp w)) {a : ℝ}
    (h2 : IsExpDecaying 1 fun w => T.field x u V (Complex.exp w) - a • r) :
    T.field x u V ∈ (T.problem x u r).sections := by
  refine ⟨fun z hz => if_neg hz, hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero hV,
    fun s hs => ?_, h1, a, h2⟩
  obtain ⟨e, he⟩ := hb s hs
  have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  exact ⟨e, (congrArg (T.frame (u s)).inverse he).trans (if_pos hs').symm⟩

theorem four_mul_cutoffRadius_lt (hx : Function.Injective x) (i j : Fin k) (h : i ≠ j) :
    4 * cutoffRadius x < |x i - x j| := by
  linarith [cutoffRadius_le (x := x) h, cutoffRadius_pos hx]

/-- Velocities that vanish near a puncture. -/
theorem isExpDecaying_field_of_eq_zero {V : ℂ → Phase} {a : ℝ} (h : ∀ᶠ z in 𝓝 (a : ℂ), V z = 0) :
    IsExpDecaying (-1) fun w => T.field x u V (a + Complex.exp w) := by
  obtain ⟨R, hR⟩ := exists_forall_exp h
  exact (isExpDecaying_zero _).congr (R := R) fun w _ hw => by simp [field, hR w hw]

/-- Velocities that vanish far out. -/
theorem isExpDecaying_field_top_of_eq_zero {V : ℂ → Phase} (h : ∀ᶠ z in cobounded ℂ, V z = 0) :
    IsExpDecaying 1 fun w => T.field x u V (Complex.exp w) - (0 : ℝ) • r := by
  obtain ⟨R, hR⟩ := exists_forall_exp_top h
  exact (isExpDecaying_zero _).congr (R := R) fun w _ hw => by simp [field, hR w hw]

namespace HasEndSpeeds

variable (h : T.HasEndSpeeds x u r κ)

include h

/-- Velocities along real vectors are tangent to the boundary. -/
theorem fderivWithin_mem {s : ℝ} (hs : ∀ i, s ≠ x i) {c : ℂ} (hc : c.im = 0) :
    fderivWithin ℝ u upperHalf s c ∈ (T.boundary (u s)).range := by
  have h1 : c = c.re • (1 : ℂ) := Complex.ext (by simp) (by simp [hc])
  rw [h1, map_smul]
  exact Submodule.smul_mem _ _ (h.deriv_mem s hs)

/-- Up to an admitted section the velocity of the disc along the motion of a puncture is a multiple
of the variation that moves it. -/
theorem shift_mem (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (i : Fin k) :
    T.field x u (fun z => fderivWithin ℝ u upperHalf z (endField x ρ (i, 0) z)) -
      ρ • T.endVariation x u (finProdFinEquiv (i, 1)) ∈ (T.problem x u r).sections := by
  have hc := cutoffRadius_pos hu.strictMono.injective
  have hd := contDiffOn_fderivWithin hu.contDiffOn
  rw [endVariation_eq, field_sub_smul]
  simp only [one_ne_zero, if_false]
  have hV : ContDiffOn ℝ ∞ (fun z => bump (x i) (cutoffRadius x) z •
      fderivWithin ℝ u upperHalf z 1) (puncturedHalf x) :=
    (Gluing.contDiff_bump hc).contDiffOn.smul (hd.clm_apply contDiffOn_const)
  refine field_mem_sections hu hT ((hd.clm_apply (Gluing.contDiff_endField hρ _).contDiffOn).sub
    (hV.const_smul ρ)) (fun s hs => ?_) (fun j => ?_) (a := 0) ?_
  · exact Submodule.sub_mem (T.boundary (u s)).range
      (h.fderivWithin_mem hs (Gluing.im_endField _ s))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h.deriv_mem s hs)))
  · refine isExpDecaying_field_of_eq_zero ?_
    filter_upwards [eventually_bump_eq hρ hx i j, eventually_bump_eq hc
      (four_mul_cutoffRadius_lt hu.strictMono.injective) i j] with z h1 h2
    have h3 : (ρ : ℂ) = ρ • (1 : ℂ) := by simp
    rw [endField, if_pos rfl, h1, h2, h3, smul_comm, map_smul, map_smul, sub_self]
  · refine isExpDecaying_field_top_of_eq_zero ?_
    filter_upwards [eventually_bump_eq_zero hρ (x i), eventually_bump_eq_zero hc (x i)]
      with z h1 h2
    simp [endField, h1, h2]

/-- Up to an admitted section the velocity of the disc along a dilation about a puncture is a
multiple of the variation that scales the covectors there. -/
theorem dilation_mem (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (i : Fin k) :
    T.field x u (fun z => fderivWithin ℝ u upperHalf z (endField x ρ (i, 1) z)) -
      κ (some i) • T.endVariation x u (finProdFinEquiv (i, 0)) ∈ (T.problem x u r).sections := by
  have hc := cutoffRadius_pos hu.strictMono.injective
  have hd := contDiffOn_fderivWithin hu.contDiffOn
  rw [endVariation_eq, field_sub_smul]
  simp only [if_true]
  have hV : ContDiffOn ℝ ∞ (fun z => bump (x i) (cutoffRadius x) z • ((0 : Space), (u z).2))
      (puncturedHalf x) :=
    (Gluing.contDiff_bump hc).contDiffOn.smul (contDiffOn_const.prodMk hu.contDiffOn.snd)
  refine field_mem_sections hu hT ((hd.clm_apply (Gluing.contDiff_endField hρ _).contDiffOn).sub
    (hV.const_smul _)) (fun s hs => ?_) (fun j => ?_) (a := 0) ?_
  · exact Submodule.sub_mem (T.boundary (u s)).range
      (h.fderivWithin_mem hs (Gluing.im_endField _ s))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h.radial_mem s hs)))
  · have h0 := (eventually_bump_eq hρ hx i j).and (eventually_bump_eq hc
      (four_mul_cutoffRadius_lt hu.strictMono.injective) i j)
    by_cases hij : i = j
    · subst hij
      obtain ⟨M, hM⟩ := exists_forall_exp h0
      refine (h.decay i).congr (R := M) fun w _ hw => ?_
      obtain ⟨h1, h2⟩ := hM w hw
      rw [radialField, ← Pi.smul_apply, ← Pi.sub_apply, field_sub_smul]
      simp only [field, endField, h1, h2, if_true, one_smul, if_neg (one_ne_zero (α := Fin 2))]
    · refine isExpDecaying_field_of_eq_zero (h0.mono fun z hz => ?_)
      simp [endField, hz.1, hz.2, hij]
  · refine isExpDecaying_field_top_of_eq_zero ?_
    filter_upwards [eventually_bump_eq_zero hρ (x i), eventually_bump_eq_zero hc (x i)]
      with z h1 h2
    simp [endField, h1, h2]

/-- The velocity of the disc along a dilation near infinity is an admitted section, which tends to a
multiple of the radial vector. -/
theorem top_mem (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hR : 0 < R)
    (hx : ∀ i, |x i| < R) :
    T.field x u (fun z => fderivWithin ℝ u upperHalf z ((1 - bump 0 R z) • z)) ∈
        (T.problem x u r).sections ∧
      IsExpDecaying 1 fun w => T.field x u (fun z =>
        fderivWithin ℝ u upperHalf z ((1 - bump 0 R z) • z)) (Complex.exp w) - κ none • r := by
  have h1 : IsExpDecaying 1 fun w => T.field x u (fun z =>
      fderivWithin ℝ u upperHalf z ((1 - bump 0 R z) • z)) (Complex.exp w) - κ none • r := by
    obtain ⟨M, hM⟩ := exists_forall_exp_top (eventually_bump_eq_zero hR 0)
    refine h.decay_top.congr (R := M) fun w _ hw => ?_
    have h1 : bump 0 R (Complex.exp w) = 0 := by simpa using hM w hw
    simp only [field, scalingField, h1, sub_zero, one_smul]
  refine ⟨field_mem_sections hu hT ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply
    ((contDiff_const.sub (Gluing.contDiff_bump hR)).smul contDiff_id).contDiffOn)
    (fun s hs => h.fderivWithin_mem hs (by simp)) (fun j => ?_) h1, h1⟩
  refine isExpDecaying_field_of_eq_zero ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(x j : ℂ)‖ < R by simpa using hx j)] with z (hz : ‖z‖ < R)
  rw [Gluing.bump_eq_one hR (by simpa using hz.le), sub_self, zero_smul, map_zero]

end HasEndSpeeds

end FramedTarget

end KnotContact

end
