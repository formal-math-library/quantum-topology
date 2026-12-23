/-
A capping operator of a short axis that its symmetries keep.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.AxisFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.KeptOperators
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.SplitOperator

/-!
# The capping operator of a short axis

A chord of degree one on a line through the origin, between points with opposite tangents, has a
capping operator that splits into three coordinates, framed by one value of the coordinate of the
covector and by two values of that of the normal.  A symmetry that fixes the chord acts on the three
coordinates by signs, so it keeps the operator and reverses none or two of the equations.

## Main result

* `KnotContact.exists_framedCapping_of_axis`.
-/

open Set Filter Topology SingularInstanton
open scoped RealInnerProductSpace ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

/-- **The capping operator of a short axis.** Let a chord of degree one lie on a line through the
origin and join points with opposite tangents, and let the structure be that of the quadric near
the chord.  Then the chord has a capping operator that every symmetry which fixes it keeps. -/
theorem exists_framedCapping_of_axis {K : SpaceKnot} {c : ReebChord K} (hdeg : c.degree = 1)
    (hline : ∃ a : ℝ, c.start.1 = a • c.start.2)
    (hT : ∃ b > 0, deriv (K 0) (parameter K c.finish.1) =
      -((b : ℝ) • deriv (K 0) (parameter K c.start.1)))
    {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) {r : ℝ} (h0 : ‖c.start.1‖ < r)
    (h1 : ‖c.finish.1‖ < r)
    (hJq : ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ < r → J x = quadricStructure (fun _ => 1) x) :
    ∃ C : FramedCapping J c, ∀ σ : KnotSymmetry K, σ.chord c = c → σ.Keeps C.toEndOperator := by
  obtain ⟨a, ha⟩ := hline
  obtain ⟨b, hb, hw⟩ := hT
  have hn := norm_chord_covector c
  have hp0 := chord_covector_ne_zero c
  have hp1 : c.finish.2 ≠ 0 := hp0
  have hfin : c.finish.1 = (a + c.length) • c.finish.2 := by
    change c.start.1 + c.length • c.start.2 = (a + c.length) • c.start.2
    rw [ha, add_smul]
  have hJ0 : J c.start = flowStructure c.start := by
    rw [hJq _ hp0 h0, quadricStructure_eq_flowStructure hp0 (foot_eq_zero hp0 ha)]
  have hJ1 : J c.finish = flowStructure c.finish := by
    rw [hJq _ hp1 h1, quadricStructure_eq_flowStructure hp1 (foot_eq_zero hp1 hfin)]
  obtain ⟨T, hT⟩ : ∃ T, T = ‖deriv (K 0) (parameter K c.start.1)‖⁻¹ •
    deriv (K 0) (parameter K c.start.1) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := exists_realFrame (linearIndependent_axisFrame hT).2.2
  obtain ⟨γ, κ, g0, g1, g2, k0, k1, k2, k3, k4, hs, hf⟩ :=
    exists_turns_of_axis hdeg ha hb hw hJ0 hJ1 hT hR
  have hγ (i : Fin 3) : γ i ≠ 0 := by
    fin_cases i
    · exact g0
    · exact fun e => g1 (by simpa using congrArg Complex.im e)
    · exact fun e => by simpa using (show γ 2 = 0 from e).symm.trans g2
  have hrad : radialVector J c = R ![0, 0, γ 2] := by
    have h := inverse_complexFrame_line hJ0 hn ha 0 (inner_zero_right _) 1
    rw [zero_add, one_smul] at h
    rw [radialVector, h, g2]
    funext i
    simp [hR, Fin.sum_univ_three]
  have key : ∃ Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ,
      Border.IsFraming (⟨0, c.degree + 2, Fin.elim0, fun ξ i => Q i ξ, 0⟩ :
          Border (ℂ → Vec) (ℂ → Vec))
        (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (splitPotential R κ))
        (discSections (Fin.elim0 : Fin 0 → ℝ) (splitFrame R γ κ) (radialVector J c))
        (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)) ∧
      ∀ σ : KnotSymmetry K, σ.chord c = c → ∃ e : Fin (c.degree + 2) → ℤˣ, ∏ i, e i = 1 ∧
        ∀ i ξ, Q i (fun z => σ.coordinates.symm (ξ z)) = (e i : ℤ) * Q i ξ := by
    rw [hdeg, hrad]
    refine ⟨splitForm R, isFraming_split (isLineFramed_zero g0 k0 k1) (isLineFramed_two g1 k2 k3)
      (by rw [k4, g2]; exact isLineFramed_one (by simp)), fun σ hσ => ?_⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ((u : ℤ) : ℝ) = σ.frameSign 1 := by
      rcases mul_self_eq_one_iff.1 (σ.frameSign_mul_self 1) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    refine ⟨![1, u, u], by simp [Fin.prod_univ_three], fun i ξ => ?_⟩
    simp only [splitForm, KnotIsometry.symm_coordinates_realFrame hR (σ.map_axisFrame hσ hT),
      Complex.im_ofReal_mul]
    fin_cases i
    · simp [KnotIsometry.frameSign]
    · simp [hu]
    · simp [hu]
  obtain ⟨Q, hQ, hsym⟩ := key
  refine ⟨FurtherNotions.ConormalCaps.framedCapping (splitFrame R γ κ) (splitPotential R κ) Q
    contDiff_splitFrame (linearIndependent_splitFrame hγ) contDiffOn_splitPotential hJ
    ⟨3, fun s hs3 => ?_, fun s hs3 => ?_, fun z hz hr v => ?_⟩ hQ, fun σ hσ => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [splitFrame_apply, hs, cutLog_im_pos (by linarith)]
    simp
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [splitFrame_apply, hf, cutLog_im_neg (by linarith)]
  · rw [linearPotential_line ha h0 h1 hJq ⟨by simpa using Complex.arg_nonneg_iff.2 hz,
      by simpa using Complex.arg_le_pi z⟩]
    simp [splitPotential, windingPotential_far _ hz hr]
    rfl
  obtain ⟨e, he, hforms⟩ := hsym σ hσ
  refine ⟨e, he, Prod.ext ?_ (Prod.ext ?_ (congrArg (Sigma.mk _) (funext₂ hforms)))⟩
  · funext s
    refine ContinuousLinearMap.ext fun v => ?_
    change σ.coordinates (splitFrame R γ κ s (σ.frameSigns v)) = splitFrame R γ κ s v
    rw [splitFrame_apply, splitFrame_apply,
      KnotIsometry.coordinates_realFrame hR (σ.map_axisFrame hσ hT)]
    refine congrArg R (funext fun i => ?_)
    have h1 := congrArg Complex.ofReal (σ.frameSign_mul_self i)
    rw [Complex.ofReal_mul, Complex.ofReal_one] at h1
    rw [show σ.frameSigns v i = v i * σ.frameSign i from rfl, Complex.ofReal_mul]
    linear_combination (v i * (γ i * Complex.exp ((cutLog s).im * κ i))) * h1
  · funext z
    refine ContinuousLinearMap.ext fun v => ?_
    change σ.coordinates (R fun i =>
      windingPotential (κ i).im z * R.symm (σ.coordinates.symm v) i) =
        R fun i => windingPotential (κ i).im z * R.symm v i
    rw [KnotIsometry.coordinates_realFrame hR (σ.map_axisFrame hσ hT)]
    refine congrArg R (funext fun i => ?_)
    have h1 := congrArg Complex.ofReal (σ.frameSign_mul_self i)
    rw [Complex.ofReal_mul, Complex.ofReal_one] at h1
    rw [KnotIsometry.symm_coordinates_realFrame hR (σ.map_axisFrame hσ hT)]
    linear_combination (windingPotential (κ i).im z * R.symm v i) * h1

end KnotContact

end
