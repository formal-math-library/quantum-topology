/-
The change of frame of a gauged problem as an isomorphism of weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ZeroTerm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierEquiv

/-!
# The change of frame of a gauged problem

The change of frame that makes a boundary condition real, its inverse and the terms of order zero
are bounded with all derivatives at the ends.  So they are bounded at the scale, and the change of
frame is an isomorphism of the weighted spaces of the half plane.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.exists_norm_potential_le`,
  `KnotContact.DiscProblem.IsGaugedBy.exists_norm_gaugePotential_le`: the terms of order zero.
* `KnotContact.DiscProblem.IsGaugedBy.exists_equiv`: the isomorphism.
-/

open MeasureTheory Set
open scoped ContDiff
open ScaledHalfPlane (IsWeight area scale jet realBoundary IsMarking)
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {X : Finset ℂ}

/-- The half plane without the marked points is that without the punctures. -/
private theorem DiscProblem.IsMarkedBy.half_eq (hX : P.IsMarkedBy X) :
    upperHalf \ X = puncturedHalf P.puncture := by
  ext z
  refine ⟨fun ⟨hz, hzX⟩ => ⟨hz, fun i hi => hzX ?_⟩, fun ⟨hz, hx⟩ => ⟨hz, fun hzX => ?_⟩⟩
  · exact hi ▸ (hX.2 _).2 ⟨i, rfl⟩
  · have h0 : z.im = 0 := le_antisymm (hX.1.2 z hzX) hz
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [h0])
    obtain ⟨i, hi⟩ := (hX.2 z.re).1 (hz'.symm ▸ hzX)
    exact hx i (by rw [← hz', hi])

/-- At the ends the scale is at most twice the exponential. -/
theorem DiscProblem.IsMarkedBy.exists_scale_le (hX : P.IsMarkedBy X) (e : Option (Fin P.arity)) :
    ∃ R, ∀ w : ℂ, R ≤ endSign e * w.re →
      scale X (endPoint P.puncture e w) ≤ 2 * ‖Complex.exp w‖ := by
  cases e with
  | none =>
    obtain ⟨a, ha⟩ := hX.1.1
    refine ⟨‖a‖, fun w hw => ?_⟩
    rw [endSign, Option.elim_none, one_mul] at hw
    have h1 : ‖a‖ < ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]
    rw [endPoint_none]
    refine (ScaledHalfPlane.scale_le ha fun h => h1.ne (by rw [h])).trans ?_
    linarith [norm_sub_le (Complex.exp w) a]
  | some i =>
    refine ⟨0, fun w _ => ?_⟩
    refine (ScaledHalfPlane.scale_le (a := P.puncture i) ((hX.2 _).2 ⟨i, rfl⟩) fun h => ?_).trans ?_
    · rw [endPoint, Option.elim_some, add_eq_left] at h
      exact Complex.exp_ne_zero w h
    · rw [endPoint, Option.elim_some, add_sub_cancel_left]
      linarith [norm_nonneg (Complex.exp w)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Maps that are bounded at the ends in strip coordinates are bounded at the scale. -/
theorem DiscProblem.IsMarkedBy.exists_scale_mul_le (hX : P.IsMarkedBy X) {f : ℂ → F}
    (hf : ContinuousOn f (upperHalf \ X))
    (h : ∀ e, ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ endSign e * w.re →
      ‖Complex.exp w‖ * ‖f (endPoint P.puncture e w)‖ ≤ C) :
    ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖f z‖ ≤ C := by
  have hs (z : ℂ) (hz : z ∈ upperHalf \ X) : ‖scale X z • f z‖ = scale X z * ‖f z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le]
  obtain ⟨C, hC⟩ := exists_norm_le_of_ends (x := P.puncture) (f := fun z => scale X z • f z)
    (hX.half_eq ▸ (ScaledHalfPlane.continuousOn_scale hX.1).smul hf) fun e => by
      obtain ⟨C, R, hC⟩ := h e
      obtain ⟨R', hR'⟩ := hX.exists_scale_le e
      obtain ⟨R'', hR''⟩ := exists_mapsTo_endPoint P.puncture e
      refine ⟨2 * C, max (max R R') (R'' + 1), fun w hw hN => ?_⟩
      have h1 := hR' w ((le_max_right _ _).trans (le_of_max_le_left hN))
      have h2 := hC w hw ((le_max_left _ _).trans (le_of_max_le_left hN))
      have h3 : endPoint P.puncture e w ∈ upperHalf \ X := hX.half_eq ▸ hR'' ⟨hw, by
        show R'' < endSign e * w.re
        linarith [le_of_max_le_right hN]⟩
      rw [hs _ h3]
      calc scale X (endPoint P.puncture e w) * ‖f (endPoint P.puncture e w)‖
          ≤ 2 * ‖Complex.exp w‖ * ‖f (endPoint P.puncture e w)‖ := by gcongr
        _ ≤ 2 * C := by linarith
  exact ⟨C, fun z hz => hs z hz ▸ hC z (hX.half_eq ▸ hz)⟩

/-- Maps that are bounded at the ends with all derivatives are bounded at the scale. -/
theorem DiscProblem.IsMarkedBy.exists_norm_fderiv_le (hX : P.IsMarkedBy X) {u : ℂ → F}
    (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (h : ∀ e, IsEndBounded (endSign e) fun w => u (endPoint P.puncture e w)) :
    ∃ C, ∀ z ∈ upperHalf \ X, ‖u z‖ ≤ C ∧ scale X z * ‖fderivWithin ℝ u upperHalf z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_ends (x := P.puncture) (hX.half_eq ▸ hu.continuousOn)
    fun e => by
      obtain ⟨R, hR⟩ := h e
      obtain ⟨C, -, hC⟩ := hR.exists_norm_le
      exact ⟨C, R + 1, fun w hw hN => hC () w ⟨hw, by show R < _; linarith⟩⟩
  have hd := ScaledHalfPlane.continuousOn_fderivWithin hu
  obtain ⟨C', hC'⟩ := hX.exists_scale_mul_le hd fun e => by
    obtain ⟨R, hR⟩ := h e
    obtain ⟨C, hC0, hC⟩ := hR.exists_norm_fderivWithin_le (by simp) (uniqueDiffOn_stripTail _ _)
    obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint P.puncture e
    refine ⟨C, max R R' + 1, fun w hw hN => ?_⟩
    have hw1 : w ∈ stripTail (endSign e) R :=
      ⟨hw, by show R < _; linarith [le_max_left R R']⟩
    have hw2 : endPoint P.puncture e w ∈ upperHalf \ X := hX.half_eq ▸ hR'
      ⟨hw, by show R' < _; linarith [le_max_right R R']⟩
    have h1 := hC () w hw1
    rw [stripTail, fderivWithin_inter ((isOpen_endSide _ _).mem_nhds hw1.2)] at h1
    have h2 := fderivWithin_comp_exp (x := e.elim 0 P.puncture) hw
      (((hR.1 () w hw1).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((isOpen_endSide _ _).mem_nhds hw1.2))).differentiableWithinAt (by simp))
    have h3 : 0 < ‖Complex.exp w‖ := norm_pos_iff.2 (Complex.exp_ne_zero w)
    rw [← le_div_iff₀' h3]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
    have h4 := h2 ((Complex.exp w)⁻¹ * ζ)
    rw [mul_inv_cancel_left₀ (Complex.exp_ne_zero w)] at h4
    change ‖fderivWithin ℝ u upperHalf ((e.elim 0 P.puncture : ℝ) + Complex.exp w) ζ‖ ≤ _
    rw [← h4]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans_eq ?_
    rw [norm_mul, norm_inv]
    ring
  exact ⟨max C C', fun z hz => ⟨(hC z (hX.half_eq ▸ hz)).trans (le_max_left _ _),
    (hC' z hz).trans (le_max_right _ _)⟩⟩

theorem contDiff_endPoint {k : ℕ} (x : Fin k → ℝ) (e : Option (Fin k)) :
    ContDiff ℝ ∞ (endPoint x e) :=
  contDiff_const.add Complex.contDiff_exp

/-- The inverse of a complex linear map as a real linear one. -/
theorem restrictScalars_inverse {A : Vec →L[ℂ] Vec} (hA : Function.Bijective A) :
    (∃ e : Vec ≃L[ℂ] Vec, (e : Vec →L[ℂ] Vec) = A) ∧ (A.restrictScalars ℝ).IsInvertible ∧
      (A.restrictScalars ℝ).inverse = A.inverse.restrictScalars ℝ := by
  obtain ⟨e, rfl⟩ : ∃ e : Vec ≃L[ℂ] Vec, (e : Vec →L[ℂ] Vec) = A :=
    ⟨(LinearEquiv.ofBijective (A : Vec →ₗ[ℂ] Vec) hA).toContinuousLinearEquiv, rfl⟩
  have h : (e : Vec →L[ℂ] Vec).restrictScalars ℝ = (e.restrictScalars ℝ : Vec →L[ℝ] Vec) := rfl
  refine ⟨⟨e, rfl⟩, ⟨e.restrictScalars ℝ, rfl⟩, ?_⟩
  rw [h, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  rfl

namespace DiscProblem.IsGaugedBy

variable (h : P.IsGaugedBy Φ T)
include h

theorem exists_limit (e : Option (Fin P.arity)) :
    ∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
        IsExpDecaying (endSign e) fun w => Φ (endPoint P.puncture e w) - G w.im := by
  cases e with
  | none => simpa only [endPoint_none, endSign, Option.elim_none] using h.limit_top
  | some i => exact h.limit i

theorem isExpDecaying_term (e : Option (Fin P.arity)) :
    IsExpDecaying (endSign e) fun w => (starRingEnd ℂ) (Complex.exp w) •
      gaugePotential Φ P.potential (endPoint P.puncture e w) - T e w.im := by
  cases e with
  | none => simpa only [endPoint_none, endSign, Option.elim_none] using h.term_top
  | some i => exact h.term i

/-- At the ends the frame is bounded with all derivatives. -/
theorem isEndBounded_frame (e : Option (Fin P.arity)) :
    IsEndBounded (endSign e) fun w => (Φ (endPoint P.puncture e w)).restrictScalars ℝ := by
  obtain ⟨G, hG, -, hG'⟩ := h.exists_limit e
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
  exact (hG'.isEndBounded_of_sub (endSign_eq e) hG
    (h.contDiffOn.comp (contDiff_endPoint _ _).contDiffOn hR)).clm_comp
      (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ)

/-- At the ends the inverse of the frame is bounded with all derivatives. -/
theorem isEndBounded_inverse (e : Option (Fin P.arity)) : IsEndBounded (endSign e) fun w =>
    ((Φ (endPoint P.puncture e w)).restrictScalars ℝ).inverse := by
  obtain ⟨G, hG, hGb, hG'⟩ := h.exists_limit e
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
  refine (h.isEndBounded_frame e).inverse (T := fun θ => (G θ).restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).continuous.comp_continuousOn
      hG.continuousOn) (fun θ hθ => (restrictScalars_inverse (hGb θ hθ)).2.1) (fun ε hε => ?_)
    fun w hw => (restrictScalars_inverse (h.bijective _ (hR hw))).2.1
  obtain ⟨N, hN⟩ := hG'.exists_norm_lt hε
  exact ⟨N, fun w hw hwN => by
    rw [← ContinuousLinearMap.restrictScalars_sub, ContinuousLinearMap.norm_restrictScalars]
    exact (hN w hw hwN).le⟩

theorem contDiffOn_frame :
    ContDiffOn ℝ ∞ (fun z => (Φ z).restrictScalars ℝ) (puncturedHalf P.puncture) :=
  (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn h.contDiffOn

theorem contDiffOn_inverse :
    ContDiffOn ℝ ∞ (fun z => ((Φ z).restrictScalars ℝ).inverse) (puncturedHalf P.puncture) :=
  fun z hz => by
    obtain ⟨e, he⟩ := (restrictScalars_inverse (h.bijective z hz)).2.1
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (Vec →L[ℝ] Vec) → Vec →L[ℝ] Vec)
        ((Φ z).restrictScalars ℝ) := he ▸ contDiffAt_map_inverse e
    exact h1.comp_contDiffWithinAt z (h.contDiffOn_frame z hz)

theorem contDiffOn_gaugePotential (hX : P.IsMarkedBy X) :
    ContDiffOn ℝ ∞ (gaugePotential Φ P.potential) (upperHalf \ X) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => (Φ z).restrictScalars ℝ) (upperHalf \ X) :=
    hX.half_eq ▸ h.contDiffOn_frame
  have h2 : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf)
      (upperHalf \ X) :=
    (h1.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf.inter
      X.finite_toSet.isClosed.isOpen_compl) (by simp)).congr fun z hz => fderivWithin_congr_set
        (nhdsWithin_eq_iff_eventuallyEq.1 (ScaledHalfPlane.nhdsWithin_sdiff hz.2).symm)
  have h3 : ContDiffOn ℝ ∞ (fun z => ((Φ z).restrictScalars ℝ).inverse) (upperHalf \ X) :=
    hX.half_eq ▸ h.contDiffOn_inverse
  have h4 : ContDiffOn ℝ ∞ P.potential (upperHalf \ X) := hX.half_eq ▸ h.contDiffOn_potential
  refine (h3.clm_comp (((h2.clm_apply (contDiffOn_const (c := 1))).add
    ((h2.clm_apply (contDiffOn_const (c := Complex.I))).const_smul Complex.I)).add
      (h4.clm_comp h1))).congr
      fun z hz => ?_
  rw [gaugePotential, (restrictScalars_inverse (h.bijective z (hX.half_eq ▸ hz))).2.2]

/-- The term of order zero in the frame is bounded at the scale. -/
theorem exists_norm_gaugePotential_le (hX : P.IsMarkedBy X) :
    ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖gaugePotential Φ P.potential z‖ ≤ C :=
  hX.exists_scale_mul_le (h.contDiffOn_gaugePotential hX).continuousOn fun e => by
    obtain ⟨N, hN⟩ := (h.isExpDecaying_term e).exists_norm_lt one_pos
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.contDiffOn_term e).continuousOn
    refine ⟨1 + C, N, fun w hw hwN => ?_⟩
    have h1 := hN w hw hwN
    have h2 := hC w.im hw
    have h3 := norm_le_norm_sub_add ((starRingEnd ℂ) (Complex.exp w) •
      gaugePotential Φ P.potential (endPoint P.puncture e w)) (T e w.im)
    rw [norm_smul, RCLike.norm_conj] at h3
    linarith

/-- The frame is bounded at the scale with its first derivatives. -/
theorem exists_norm_frame_le (hX : P.IsMarkedBy X) :
    ∃ C, ∀ z ∈ upperHalf \ X, ‖(Φ z).restrictScalars ℝ‖ ≤ C ∧
      scale X z * ‖fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf z‖ ≤ C :=
  hX.exists_norm_fderiv_le (hX.half_eq ▸ h.contDiffOn_frame) h.isEndBounded_frame

/-- The inverse of the frame is bounded at the scale with its first derivatives. -/
theorem exists_norm_inverse_le (hX : P.IsMarkedBy X) :
    ∃ C, ∀ z ∈ upperHalf \ X, ‖((Φ z).restrictScalars ℝ).inverse‖ ≤ C ∧
      scale X z * ‖fderivWithin ℝ (fun z => ((Φ z).restrictScalars ℝ).inverse) upperHalf z‖ ≤ C :=
  hX.exists_norm_fderiv_le (hX.half_eq ▸ h.contDiffOn_inverse) h.isEndBounded_inverse

theorem frame_inverse {z : ℂ} (hz : z ∈ puncturedHalf P.puncture) (v : Vec) :
    Φ z (((Φ z).restrictScalars ℝ).inverse v) = v ∧
      ((Φ z).restrictScalars ℝ).inverse (Φ z v) = v := by
  obtain ⟨⟨e, he⟩, -, h1⟩ := restrictScalars_inverse (h.bijective z hz)
  rw [h1, ← he, ContinuousLinearMap.inverse_equiv]
  exact ⟨e.apply_symm_apply v, e.symm_apply_apply v⟩

/-- The term of order zero in the frame `Φ`. -/
theorem map_gaugePotential {z : ℂ} (hz : z ∈ puncturedHalf P.puncture) (v : Vec) :
    Φ z (gaugePotential Φ P.potential z v) =
      fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf z 1 v +
        Complex.I • fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf z Complex.I v +
          P.potential z (Φ z v) := by
  refine Eq.trans ?_ (h.frame_inverse hz _).1
  rw [(restrictScalars_inverse (h.bijective z hz)).2.2]
  rfl

/-- The term of order zero is bounded at the scale. -/
theorem exists_norm_potential_le (hX : P.IsMarkedBy X) :
    ∃ C, ∀ z ∈ upperHalf \ X, scale X z * ‖P.potential z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_norm_frame_le hX
  obtain ⟨C', hC'⟩ := h.exists_norm_inverse_le hX
  obtain ⟨C'', hC''⟩ := h.exists_norm_gaugePotential_le hX
  refine ⟨(C * C'' + 2 * C) * C', fun z hz => ?_⟩
  have hs := ScaledHalfPlane.scale_pos hX.1.1 hz.2
  have hz' : z ∈ puncturedHalf P.puncture := hX.half_eq ▸ hz
  set A := (Φ z).restrictScalars ℝ
  set D := fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf z
  set B := gaugePotential Φ P.potential z
  have h1 : P.potential z = (A.comp B - D 1 - Complex.I • D Complex.I).comp A.inverse := by
    ext1 v
    have h2 := h.map_gaugePotential hz' (A.inverse v)
    rw [(h.frame_inverse hz' v).1] at h2
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply]
    change _ = Φ z (B (A.inverse v)) - _ - _
    rw [h2]
    abel
  have h4 : ‖D 1‖ ≤ ‖D‖ := by simpa using D.le_opNorm 1
  have h5 : ‖Complex.I • D Complex.I‖ ≤ ‖D‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    simpa using D.le_opNorm Complex.I
  have h6 : ‖A.comp B - D 1 - Complex.I • D Complex.I‖ ≤ ‖A‖ * ‖B‖ + 2 * ‖D‖ := by
    have h7 := A.opNorm_comp_le B
    linarith [norm_sub_le (A.comp B - D 1) (Complex.I • D Complex.I), norm_sub_le (A.comp B) (D 1)]
  have h8 := hC z hz
  have h9 := hC' z hz
  have h0 : 0 ≤ C := (norm_nonneg _).trans h8.1
  have hB : scale X z * ‖B‖ ≤ C'' := hC'' z hz
  rw [h1]
  calc scale X z * ‖(A.comp B - D 1 - Complex.I • D Complex.I).comp A.inverse‖
      ≤ scale X z * ((‖A‖ * ‖B‖ + 2 * ‖D‖) * ‖A.inverse‖) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = (‖A‖ * (scale X z * ‖B‖) + 2 * (scale X z * ‖D‖)) * ‖A.inverse‖ := by ring
    _ ≤ (C * C'' + 2 * C) * C' := by
        have h10 : 0 ≤ C'' := (mul_nonneg hs.le (norm_nonneg _)).trans hB
        gcongr
        exacts [h8.1, h8.2, h9.1]

variable {C : ℝ} {w : ℂ → ℝ}

/-- The frame multiplies sections. -/
theorem exists_isMultiplier (hX : P.IsMarkedBy X) (hw : IsWeight X C w) : ∃ c,
    ScaledHalfPlane.IsMultiplier X w (realBoundary 3) X w (fun s => (P.frame s).range) c
      (fun z => (Φ z).restrictScalars ℝ) ∧
    ScaledHalfPlane.IsMultiplier X w (fun s => (P.frame s).range) X w (realBoundary 3) c
      (fun z => ((Φ z).restrictScalars ℝ).inverse) := by
  obtain ⟨C₁, hC₁⟩ := h.exists_norm_frame_le hX
  obtain ⟨C₂, hC₂⟩ := h.exists_norm_inverse_le hX
  have hu : (upperHalf \ (X ∪ X : Finset ℂ) : Set ℂ) = upperHalf \ X := by rw [Finset.union_self]
  have hc1 : 1 ≤ max 1 (max C₁ C₂) := le_max_left _ _
  have hc2 : C₁ ≤ max 1 (max C₁ C₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hc3 : C₂ ≤ max 1 (max C₁ C₂) := (le_max_right _ _).trans (le_max_right _ _)
  have hle {a c : ℝ} {z : ℂ} (hz : z ∈ upperHalf \ X) (ha : a ≤ c) : w z * a ≤ c * w z := by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left ha (hw.pos z hz).le
  have hcomp {z : ℂ} (hz : z ∈ upperHalf \ X) : scale X z ≤ max 1 (max C₁ C₂) * scale X z :=
    le_mul_of_one_le_left (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le hc1
  have hs {s : ℝ} (hs : (s : ℂ) ∉ X) :
      (∀ i, s ≠ P.puncture i) ∧ (s : ℂ) ∈ puncturedHalf P.puncture :=
    ⟨fun i hi => hs ((hX.2 s).2 ⟨i, hi⟩), hX.half_eq ▸ ⟨by simp [upperHalf], hs⟩⟩
  refine ⟨max 1 (max C₁ C₂), ⟨hc1, hX.half_eq ▸ h.contDiffOn_frame, fun s hsX x hx => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    ⟨hc1, hX.half_eq ▸ h.contDiffOn_inverse, fun s hsX x hx => ?_, fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_⟩⟩
  · change Φ s x ∈ range (P.frame s)
    rw [h.range_frame s (hs hsX).1]
    exact ⟨x, hx, rfl⟩
  · rw [hu] at hz
    exact hle hz ((hC₁ z hz).1.trans hc2)
  · rw [hu] at hz
    exact hle hz ((hC₁ z hz).2.trans hc2)
  · rw [hu] at hz
    exact .inr ⟨hcomp hz, hcomp hz⟩
  · have h1 := h.range_frame s (hs hsX).1
    obtain ⟨y, hy, rfl⟩ : x ∈ Φ s '' CR.realSubspace 3 := h1 ▸ hx
    rw [(h.frame_inverse (hs hsX).2 y).2]
    exact hy
  · rw [hu] at hz
    exact hle hz ((hC₂ z hz).1.trans hc3)
  · rw [hu] at hz
    exact hle hz ((hC₂ z hz).2.trans hc3)
  · rw [hu] at hz
    exact .inr ⟨hcomp hz, hcomp hz⟩

/-- The change of frame is an isomorphism of function spaces, for every weight. -/
theorem exists_equiv (hX : P.IsMarkedBy X) (hw : IsWeight X C w) : let F s := (P.frame s).range
    ∃ (M : ScaledHalfPlane.sections X w (realBoundary 3) ≃L[ℝ] ScaledHalfPlane.sections X w F)
      (N : Lp Vec 4 (area X w) ≃L[ℝ] Lp Vec 4 (area X w)),
      (∀ ξ, (fun z => ((M ξ).1 z).1) =ᵐ[area X w] fun z => Φ z (ξ.1 z).1) ∧
      (∀ f, (N f : ℂ → _) =ᵐ[area X w] fun z => Φ z (f z)) ∧
      ∀ ξ, ScaledHalfPlane.operator X w F P.potential (M ξ) =
        N (ScaledHalfPlane.operator X w (realBoundary 3) (gaugePotential Φ P.potential) ξ) := by
  intro F
  obtain ⟨c, hm, hm'⟩ := h.exists_isMultiplier hX hw
  obtain ⟨C₁, hC₁⟩ := h.exists_norm_potential_le hX
  obtain ⟨C₂, hC₂⟩ := h.exists_norm_gaugePotential_le hX
  obtain ⟨M, N, hM, hN, hMN⟩ := ScaledHalfPlane.exists_multiplierEquiv hX.1 hw hm hm' fun z hz =>
    ⟨ContinuousLinearMap.ext fun v => (h.frame_inverse (hX.half_eq ▸ hz) v).2,
      ContinuousLinearMap.ext fun v => (h.frame_inverse (hX.half_eq ▸ hz) v).1⟩
  exact ⟨M, N, hM, hN, hMN _ _ (ScaledHalfPlane.isBoundedField_symbol hX.1
    (h.contDiffOn_gaugePotential hX).continuousOn hC₂) (ScaledHalfPlane.isBoundedField_symbol hX.1
      (hX.half_eq ▸ h.contDiffOn_potential.continuousOn) hC₁) fun z hz v =>
        ⟨map_smul (Φ z) _ _, (h.map_gaugePotential (hX.half_eq ▸ hz) v).symm⟩⟩

end DiscProblem.IsGaugedBy

end KnotContact

end
