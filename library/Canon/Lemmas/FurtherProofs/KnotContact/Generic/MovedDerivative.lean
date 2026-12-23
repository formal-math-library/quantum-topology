/-
The derivative of the universal equation as the linearised equation of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.MovedTests
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.TransferFactor

/-!
# The derivative of the universal equation at a disc

A zero of the universal equation gives a holomorphic disc, after a motion of the domain.  The
derivative of the equation along a test and a change of the motion is the linearised equation of the
disc at a test and a motion, up to a field of isomorphisms.

## Main result

* `KnotContact.exists_isTest_hasDerivAt`: the derivative.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (IsFamily punctured)
open Gluing (MarkedDisc)
open ScaledHalfPlane (IsTest)

variable {𝒯 : Set Compactness.Target} {L : Set Phase} {N : Phase → Phase}
  {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase} {t : Parameters} {k : ℕ}
  {E E' : MarkedDisc k 0} {C C' : ℝ} {v η : ℂ → Vec} {q : Fin k × Fin 2 ⊕ Unit → ℝ}

/-- **The universal equation and the linearised one.**  At a zero of the universal equation that is
a disc after a motion, the derivative of the equation along a test and a change of the motion is the
linearised equation of the disc at a test with motions, up to an isomorphism. -/
theorem exists_isTest_hasDerivAt (h : IsVariedFamily J W μ) (ht : ‖t‖ < 1) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hE : E.target ∈ 𝒯) (hE' : E'.target ∈ 𝒯) (hs : E.IsSpread)
    (hs' : E'.IsSpread) (hu : IsBoundedMap L E.marks C E.map)
    (hu' : IsBoundedMap L E'.marks C' E'.map)
    (hJ' : EqOn E'.target.acs (vary J (W + combine μ t)) punctured)
    (hol : ∀ z ∈ upperHalf \ E'.marks, fderivWithin ℝ E'.map upperHalf z 1 +
      E'.target.acs (E'.map z) (fderivWithin ℝ E'.map upperHalf z Complex.I) = 0)
    (hv : ContDiffOn ℝ ∞ v (upperHalf \ E.marks))
    (hc : ∀ z ∈ upperHalf \ E.marks,
      (E.map z + complexFrame E.target.acs (E.map z) (v z)).2 ≠ 0 ∧
        (fderiv ℝ (nearby N E.target.acs (E.map z)) (v z)).IsInvertible)
    (hq : ‖q‖ < 1) (hqs : E.closedPiece.motion.IsSmall q)
    (hp : ∀ i, E.closedPiece.motion.map q (E.point i) = E'.point i)
    (hvu : ∀ z ∈ upperHalf \ E.marks,
      nearby N E.target.acs (E.map z) (v z) = E'.map (E.closedPiece.motion.map q z))
    (hη : IsTest E.marks (fun s => boundarySpace N E.target.acs (E.map s)) η)
    (hb : ∀ s : ℝ, (s : ℂ) ∉ E.marks → ∀ᶠ ε in 𝓝 (0 : ℝ),
      nearby N E.target.acs (E.map s) (v s + ε • η s) ∈ L) (s : Fin k × Fin 2 ⊕ Unit → ℝ)
    (w : ℂ → ℝ) :
    ∃ (g : ℂ → Vec) (y : Fin k × Fin 2 ⊕ Unit → ℝ),
      IsTest E'.marks (fun s => boundarySpace N E'.target.acs (E'.map s)) g ∧
      ∀ z : ℂ, 0 < z.im → ∀ r : ℝ,
        let φ := E.closedPiece.motion.map q
        let b := fderiv ℝ φ z Complex.I
        HasDerivAt (fun ε : ℝ => variedEquation N E.target.acs J (W + combine μ t) (E.map z)
            (r • fderiv ℝ E.map z 1) (r • fderiv ℝ E.map z Complex.I)
            (Gluing.slope (E.closedPiece.motion.map (q + ε • s)) z) (v z + ε • η z)
            (r • fderiv ℝ v z 1 + ε • r • fderiv ℝ η z 1)
            (r • fderiv ℝ v z Complex.I + ε • r • fderiv ℝ η z Complex.I))
          (r • transferFactor N E.target.acs E'.target.acs (W + combine μ t) (E.map z) (v z)
            (((Gluing.slope φ z).im * (b.im + b.re * Complex.I)) •
              (fderiv ℝ g (φ z) 1 + Complex.I • fderiv ℝ g (φ z) Complex.I +
                linearTerm N E'.target.acs E'.map (φ z) (g (φ z)) +
                ∑ j, y j • (E'.closedPiece.operator N w).vector j (φ z)))) 0 := by
  have hJ₀ := h𝒯.contDiffOn_acs _ hE
  have hJ₁ := h𝒯.contDiffOn_acs _ hE'
  obtain ⟨ψ', hψ'⟩ := hs.isMotion.exists_inverse
  obtain ⟨hψs, hψm, hψφ, hφψ, hψr⟩ := hψ' q hqs
  set ψ := ψ' q
  have hφs := Gluing.MarkedDisc.contDiff_closedPiece_map hs q
  have hφm := (hs.isMotion.bijOn q hqs).mapsTo
  have hφi {z : ℂ} (hz : 0 < z.im) := hs.isMotion.im_map_pos hqs hz
  obtain ⟨y, K', hK', hKX', hYy⟩ := Gluing.MarkedDisc.exists_field_eq hs hs' hq hψφ hp s
  have hφr := Gluing.MarkedDisc.im_closedPiece_map (D := E) q
  set u := E.map
  set u' := E'.map
  set J₀ := E.target.acs
  set J₁ := E'.target.acs
  set m := E.closedPiece.motion
  set φ := m.map q
  -- the marked points
  have hφX {z : ℂ} (hz : z ∈ upperHalf \ (E.marks : Set ℂ)) :
      φ z ∈ upperHalf \ (E'.marks : Set ℂ) :=
    ⟨hφm hz.1, Gluing.MarkedDisc.notMem_marks (hφm hz.1) fun i hi => hz.2 (by
      rw [← hψφ z hz.1, hi, ← hp, hψφ _ (Complex.ofReal_im _).ge]
      exact Gluing.MarkedDisc.point_mem_marks i)⟩
  have hψX : MapsTo ψ (upperHalf \ E'.marks) (upperHalf \ E.marks) := fun z hz =>
    ⟨hψm hz.1, Gluing.MarkedDisc.notMem_marks (hψm hz.1) fun i hi => hz.2 (by
      rw [← hφψ z hz.1, hi, hp]
      exact Gluing.MarkedDisc.point_mem_marks i)⟩
  -- the field along the disc
  set Z : ℂ → Phase := fun z => fderiv ℝ (nearby N J₀ (u z)) (v z) (η z) with hZdef
  have hZ : ContDiffOn ℝ ∞ Z (upperHalf \ E.marks) := contDiffOn_fderiv_nearby hN.contDiffOn hJ₀
    hu.contDiffOn hv (hη.contDiffOn.mono sdiff_subset) hu.fibre_ne_zero fun z hz => (hc z hz).1
  obtain ⟨K, hK, hKX, hη0⟩ := hη.support
  have hη0' (z : ℂ) (hz : z ∈ upperHalf) (hzK : z ∉ φ '' K) : (Z ∘ ψ) z = 0 := by
    have h1 : η (ψ z) = 0 := hη0 _ (hψm hz) fun h1 => hzK ⟨_, h1, hφψ z hz⟩
    rw [Function.comp_apply, hZdef]
    simp only [h1, map_zero]
  have hZb (x : ℝ) (hx : (x : ℂ) ∉ E'.marks) : fderiv ℝ N (u' x) ((Z ∘ ψ) x) = 0 := by
    have hxH : (x : ℂ) ∈ upperHalf := (Complex.ofReal_im x).ge
    have h1 : (((ψ x).re : ℝ) : ℂ) = ψ x := Complex.ext (by simp) (by simp [hψr])
    have h2 := hψX ⟨hxH, hx⟩
    have h3 := hvu _ h2
    rw [hφψ _ hxH] at h3
    have h4 := hb (ψ x).re (by rw [h1]; exact h2.2)
    rw [h1] at h4
    have h5 := hN.fderiv_fderiv_nearby hJ₀ (hu.fibre_ne_zero _ h2) (hc _ h2).1
      (h3 ▸ hu'.fibre_ne_zero _ ⟨hxH, hx⟩) h4
    rwa [h3] at h5
  have hYs : ContDiffOn ℝ ∞ (fun w => m.map s (ψ w) - ψ w) upperHalf :=
    ((Gluing.MarkedDisc.contDiff_closedPiece_map hs s).comp_contDiffOn hψs).sub hψs
  have hYr (x : ℝ) : (m.map s (ψ x) - ψ x).im = 0 := by
    have h1 : ψ x = ((ψ x).re : ℝ) := Complex.ext (by simp) (by simp [hψr])
    rw [h1, Complex.sub_im, Gluing.MarkedDisc.im_closedPiece_map]
    simp
  obtain ⟨g, hg, hgD⟩ := exists_isTest_of_field h𝒯 hE' hN hs' hu' hol
    (hZ.comp (hψs.mono sdiff_subset) hψX) (hK.image hφs.continuous)
    (image_subset_iff.2 fun z hz => hφX (hKX hz)) hη0' hZb hYs hYr hK' hKX' hYy w
  refine ⟨g, y, hg, fun z hz r => ?_⟩
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzX : z ∈ upperHalf \ E.marks := ScaledHalfPlane.subset_diff_of_pos E.isMarking subset_rfl hz
  have hzn : upperHalf \ (E.marks : Set ℂ) ∈ 𝓝 z := mem_of_superset (hHo.mem_nhds hz)
    (ScaledHalfPlane.subset_diff_of_pos E.isMarking subset_rfl)
  have hz'X := hφX hzX
  have hz'n : upperHalf \ (E'.marks : Set ℂ) ∈ 𝓝 (φ z) := mem_of_superset (hHo.mem_nhds (hφi hz))
    (ScaledHalfPlane.subset_diff_of_pos E'.isMarking subset_rfl)
  have hy : nearby N J₀ (u z) (v z) = u' (φ z) := hvu z hzX
  have h0 := hu'.fibre_ne_zero _ hz'X
  have hφd := hφs.differentiable (by simp) z
  -- the derivatives at `z` in terms of those at `φ z`
  have hZd : DifferentiableAt ℝ (Z ∘ ψ) (φ z) :=
    ((hZ.comp (hψs.mono sdiff_subset) hψX).contDiffAt hz'n).differentiableAt (by simp)
  have hu'd : DifferentiableAt ℝ u' (φ z) :=
    (hu'.contDiffOn.contDiffAt hz'n).differentiableAt (by simp)
  have hYd : DifferentiableAt ℝ (fun w => m.map s (ψ w) - ψ w) (φ z) :=
    ((hYs.mono sdiff_subset).contDiffAt hz'n).differentiableAt (by simp)
  have e1 : fderiv ℝ Z z = (fderiv ℝ (Z ∘ ψ) (φ z)).comp (fderiv ℝ φ z) := by
    rw [← fderiv_comp z hZd hφd]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hzn] with w hw
    rw [Function.comp_apply, Function.comp_apply, hψφ w hw.1]
  have e2 : fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z =
      (fderiv ℝ u' (φ z)).comp (fderiv ℝ φ z) := by
    rw [← fderiv_comp z hu'd hφd]
    exact EventuallyEq.fderiv_eq (by filter_upwards [hzn] with w hw using hvu w hw)
  have e3 : fderiv ℝ (fun w => m.map s w - w) z =
      (fderiv ℝ (fun w => m.map s (ψ w) - ψ w) (φ z)).comp (fderiv ℝ φ z) := by
    rw [← fderiv_comp z hYd hφd]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hzn] with w hw
    rw [Function.comp_apply, hψφ w hw.1]
  obtain ⟨hτ, hb0⟩ := hasDerivAt_slope hs hqs s hzX.1
  have hq0 : q + (0 : ℝ) • s = q := by rw [zero_smul, add_zero]
  have hJJ := h𝒯.apply_apply _ hE' _ h0
  have hτ0 : fderiv ℝ φ z 1 + Gluing.slope φ z * fderiv ℝ φ z Complex.I = 0 := by
    rw [Gluing.slope, hφd.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hzX.1), neg_mul,
      div_mul_cancel₀ _ hb0, add_neg_cancel]
  have hT : fderiv ℝ u' (φ z) 1 + J₁ (u' (φ z)) (fderiv ℝ u' (φ z) Complex.I) = 0 := by
    have h1 := hol _ hz'X
    rwa [fderivWithin_of_mem_nhds (mem_of_superset hz'n sdiff_subset)] at h1
  have hWc : ContinuousAt (W + combine μ t) (u' (φ z)) :=
    (h.contDiffOn_base.continuousOn.add (h.contDiffOn_combine t).continuousOn).continuousAt
      (isOpen_fibre_ne_zero.mem_nhds h0)
  have key := hasDerivAt_variedEquation_of_turn (J := J) (W := W + combine μ t) hN.contDiffOn hJ₀
    ((hu.contDiffOn.contDiffAt hzn).differentiableAt (by simp))
    ((hv.contDiffAt hzn).differentiableAt (by simp))
    (((hη.contDiffOn.mono sdiff_subset).contDiffAt hzn).differentiableAt (by simp))
    (hu.fibre_ne_zero z hzX) (hc z hzX).1 (hy ▸ h0) (hc z hzX).2 (J' := J₁) (by
      rw [hy]
      exact (hJ₁.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h0)).differentiableAt (by simp))
    (hy ▸ hWc) (fun y hy => hJ' hy) (h.isContraction t ht) hτ (by
      rw [hq0, e2, hy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        turn_apply_of_holomorphic hJJ hT, ← map_add, hτ0, map_zero]) r
  refine key.congr_deriv ?_
  rw [transferFactor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [hy, hq0]
  congr 3
  rw [complexFrame_smul hJJ, hgD _ (hφi hz), Function.comp_apply, hψφ z hzX.1]
  change fderiv ℝ Z z 1 + turn J₁ (u' (φ z)) (Gluing.slope φ z) (fderiv ℝ Z z Complex.I) +
    (Gluing.slope φ z).im • fderiv ℝ J₁ (u' (φ z)) (Z z)
      (fderiv ℝ (fun w => nearby N J₀ (u w) (v w)) z Complex.I) + _ = _
  rw [e1, e2, e3]
  refine linearised_comp hJJ (fun a => ?_) hT hτ0 (div_mul_cancel₀ _ hb0)
  have hJd := ((hJ₁.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h0)).differentiableAt
    (by simp)).hasFDerivAt
  have h1 := (hJd.clm_apply (hJd.clm_apply (hasFDerivAt_const a _))).unique
    ((hasFDerivAt_const (-a) (u' (φ z))).congr_of_eventuallyEq (by
      filter_upwards [isOpen_fibre_ne_zero.mem_nhds h0] with x hx
      exact h𝒯.apply_apply _ hE' x hx a))
  simpa [add_comm] using congrArg (fun A : Phase →L[ℝ] Phase => A (Z z)) h1

end KnotContact

end
