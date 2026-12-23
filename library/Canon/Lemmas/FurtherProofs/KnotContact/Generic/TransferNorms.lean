/-
Norms at a zero of the universal equation and at its disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.MovedDerivative
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoCriterion

/-!
# Norms at a zero of the universal equation

The derivative of the universal equation at a zero is computed at each point, on test maps.  It
bounds the linearised equation of the disc of the zero.

## Main results

* `KnotContact.IsUniversalMap.fderiv_ae_eq`: the derivative at each point.
* `KnotContact.IsVariedFamily.exists_norm_le_transfer`: the bound.
* `KnotContact.memLp_transfer`, `KnotContact.memLp_vector`: right-hand sides in `L⁴`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane

/-- Test maps are dense among the sections. -/
theorem exists_isTest_norm_sub_lt {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ}
    {F : ℝ → Submodule ℝ (Fin d → ℂ)} (ξ : sections X w F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ξ' : sections X w F) (η : ℂ → Fin d → ℂ), IsTest X F η ∧ ξ'.1 =ᵐ[area X w] jet X η ∧
      ‖ξ' - ξ‖ < ε := by
  obtain ⟨b, hb, hbε⟩ := Metric.mem_closure_iff.1 ξ.2 ε hε
  obtain ⟨η, hη, hbη⟩ := exists_isTest_of_mem_span hb
  refine ⟨⟨b, Submodule.le_topologicalClosure _ hb⟩, η, hη, hbη, ?_⟩
  rwa [norm_sub_rev, ← dist_eq_norm]

end ScaledHalfPlane

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone punctured)
open Gluing (MarkedDisc Motion endWeight)
open ScaledHalfPlane (IsTest IsWeight area jet operator scale sections)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J J' W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {k : ℕ} {C δ ρ : ℝ}

/-- The derivative of the universal equation is that at each point. -/
theorem IsUniversalMap.fderiv_ae_eq {U : Type*} [Fintype U] {X : Finset ℂ} {w : ℂ → ℝ}
    {F : ℝ → Submodule ℝ Vec} {u : ℂ → Phase} {m : Motion U}
    {Φ : (sections X w F × (U → ℝ)) × Parameters → Lp Vec 4 (area X w)}
    (hΦ : IsUniversalMap N J' J W μ X w F u m ρ Φ) {t : Parameters} {ξ ξ' : sections X w F}
    {q : U → ℝ} (hξq : ‖(ξ, q)‖ < ρ) {v η : ℂ → Vec} (hξ : ξ.1 =ᵐ[area X w] jet X v)
    (hξ' : ξ'.1 =ᵐ[area X w] jet X η) (s : U → ℝ) {g : ℂ → Vec}
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt (fun r : ℝ => variedEquation N J' J (W + combine μ t) (u z)
      (scale X z • fderiv ℝ u z 1) (scale X z • fderiv ℝ u z Complex.I)
      (Gluing.slope (m.map (q + r • s)) z) (v z + r • η z)
      (scale X z • fderiv ℝ v z 1 + r • scale X z • fderiv ℝ η z 1)
      (scale X z • fderiv ℝ v z Complex.I + r • scale X z • fderiv ℝ η z Complex.I)) (g z) 0) :
    fderiv ℝ Φ ((ξ, q), t) ((ξ', s), 0) =ᵐ[area X w] g := by
  have hd : DifferentiableAt ℝ Φ ((ξ, q), t) := (hΦ.contDiffOn.contDiffAt
    ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hξq, mem_univ t⟩)).differentiableAt
      (by simp)
  have h1 : HasDerivAt (fun r : ℝ => (((ξ, q), t) : (sections X w F × (U → ℝ)) × Parameters) +
      r • ((ξ', s), 0)) ((ξ', s), 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (((ξ', s), 0) : (sections X w F × (U → ℝ)) × Parameters)).const_add ((ξ, q), t)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  refine ae_eq_of_hasDerivAt h2 (g := fun r z => variedEquation N J' J (W + combine μ t) (u z)
      (scale X z • fderiv ℝ u z 1) (scale X z • fderiv ℝ u z Complex.I)
      (Gluing.slope (m.map (q + r • s)) z) (v z + r • η z)
      (scale X z • fderiv ℝ v z 1 + r • scale X z • fderiv ℝ η z 1)
      (scale X z • fderiv ℝ v z Complex.I + r • scale X z • fderiv ℝ η z Complex.I)) ?_ ?_
  · have h3 : ∀ᶠ r : ℝ in 𝓝 0, ‖(ξ + r • ξ', q + r • s)‖ < ρ := by
      have h4 : Continuous fun r : ℝ => ‖(ξ + r • ξ', q + r • s)‖ := by fun_prop
      exact h4.continuousAt.eventually_lt_const (by simpa using hξq)
    filter_upwards [h3] with r hr
    have h4 : ((ξ, q), t) + r • (((ξ', s), 0) : (sections X w F × (U → ℝ)) × Parameters) =
        ((ξ + r • ξ', q + r • s), t) := by simp
    rw [Function.comp_apply, h4]
    filter_upwards [hΦ.ae_eq (ξ + r • ξ') (q + r • s) t hr, hξ, hξ',
      ScaledHalfPlane.ae_pos_area X w, Lp.coeFn_add ξ.1 (r • ξ'.1), Lp.coeFn_smul r ξ'.1]
      with z h5 h6 h7 hz h8 h9
    have h10 : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hz) fun y (hy : 0 < y.im) => hy.le
    have h11 : (ξ + r • ξ').1 z = jet X v z + r • jet X η z := by
      rw [← h6, ← h7]
      exact h8.trans (congrArg (ξ.1 z + ·) h9)
    rw [h5, h11]
    simp only [jet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      fderivWithin_of_mem_nhds h10]
  · filter_upwards [ScaledHalfPlane.ae_pos_area X w] with z hz using hg z hz

/-- The factor of a motion near the identity is not small. -/
theorem le_norm_slope_mul {φ : ℂ → ℂ} {z : ℂ}
    (hφ : ∀ z w, ‖φ z - φ w - (z - w)‖ ≤ 1 / 2 * ‖z - w‖) (hd : DifferentiableAt ℝ φ z)
    (hs : ‖Gluing.slope φ z - Complex.I‖ ≤ 1 / 2) :
    1 / 4 ≤ ‖((Gluing.slope φ z).im : ℂ) *
      ((fderiv ℝ φ z Complex.I).im + (fderiv ℝ φ z Complex.I).re * Complex.I)‖ := by
  set b := fderiv ℝ φ z Complex.I
  have h1 : ((b.im : ℂ) + b.re * Complex.I) = Complex.I * (starRingEnd ℂ) b :=
    Complex.ext (by simp) (by simp)
  have h2 : ‖b - Complex.I‖ ≤ 1 / 2 := by
    have h3 := (hd.hasFDerivAt.sub (hasFDerivAt_id z)).le_of_lip' (C := 1 / 2) (by norm_num)
      (.of_forall fun w => by
        have h4 := hφ w z
        rwa [sub_sub_sub_comm] at h4)
    simpa using ContinuousLinearMap.le_of_opNorm_le _ h3 Complex.I
  have h3 : 1 / 2 ≤ ‖b‖ := by
    have h4 := norm_sub_norm_le Complex.I b
    rw [Complex.norm_I, norm_sub_rev] at h4
    linarith
  have h4 : 1 / 2 ≤ |(Gluing.slope φ z).im| := by
    have h5 := (Complex.abs_im_le_norm _).trans hs
    rw [Complex.sub_im, Complex.I_im] at h5
    exact (by linarith [neg_le_of_abs_le h5] : 1 / 2 ≤ (Gluing.slope φ z).im).trans (le_abs_self _)
  rw [norm_mul, h1, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_eq_abs]
  nlinarith

/-- The linearised equation of a disc is bounded by the derivative of the universal equation. -/
theorem IsVariedFamily.exists_norm_le_transfer (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    {t : Parameters} (ht : ‖t‖ < 1) {E E' : MarkedDisc k 0} (hE' : E'.target ∈ 𝒯)
    (hJ' : EqOn E'.target.acs (vary J (W + combine μ t)) punctured)
    (hu' : IsBoundedMap L E'.marks C E'.map) {φ : ℂ → ℂ} (hd : Differentiable ℝ φ)
    (hm : MapsTo φ upperHalf upperHalf)
    (hφ : ∀ z w, ‖φ z - φ w - (z - w)‖ ≤ 1 / 2 * ‖z - w‖)
    (hs : ∀ z ∈ upperHalf, ‖Gluing.slope φ z - Complex.I‖ ≤ 1 / 2)
    (hp : ∀ i, φ (E.point i) = E'.point i) {v : ℂ → Vec}
    (hvu : ∀ z ∈ upperHalf \ E.marks,
      nearby N E.target.acs (E.map z) (v z) = E'.map (φ z)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hc : ∀ z ∈ upperHalf \ E.marks,
      (fderiv ℝ (nearby N E.target.acs (E.map z)) (v z)).IsInvertible ∧ ∀ b : Vec,
        ‖(fderiv ℝ (nearby N E.target.acs (E.map z)) (v z) b).1‖ +
          ‖(nearby N E.target.acs (E.map z) (v z)).2‖⁻¹ *
            ‖(fderiv ℝ (nearby N E.target.acs (E.map z)) (v z) b).2‖ ≤ C₀ * ‖b‖) :
    ∃ M ≥ 0, ∀ z ∈ upperHalf \ E.marks, ∀ a : Vec, ‖scale E'.marks (φ z) • a‖ ≤
      M * ‖scale E.marks z • transferFactor N E.target.acs E'.target.acs (W + combine μ t) (E.map z)
        (v z) ((((Gluing.slope φ z).im : ℂ) * ((fderiv ℝ φ z Complex.I).im +
          (fderiv ℝ φ z Complex.I).re * Complex.I)) • a)‖ := by
  obtain ⟨K, hK, hKs⟩ := Gluing.MarkedDisc.exists_scale_le hφ hm hp
  obtain ⟨M, hM, hMy⟩ := h.exists_norm_le_factor ht h𝒯 hE' hJ' C
  refine ⟨K * (4 * (M * C₀)), by positivity, fun z hz a => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hKs z hz
  set c := ((Gluing.slope φ z).im : ℂ) * ((fderiv ℝ φ z Complex.I).im +
    (fderiv ℝ φ z Complex.I).re * Complex.I) with hcdef
  have hc4 : 1 / 4 ≤ ‖c‖ := le_norm_slope_mul hφ (hd z) (hs z hz.1)
  have h3 := norm_le_transferFactor (J₁ := E'.target.acs) (W := W + combine μ t) hM
    (by rw [hvu z hz]; exact hMy _ (hu'.fibre_ne_zero _ ⟨hm hz.1, h1⟩)
          (hu'.norm_le _ ⟨hm hz.1, h1⟩)) (hc z hz).2 (hc z hz).1 (c • a)
  rw [norm_smul] at h3
  have hs0 := (ScaledHalfPlane.scale_pos E.isMarking.1 hz.2).le
  have hs1 := (ScaledHalfPlane.scale_pos E'.isMarking.1 h1).le
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
  set B := ‖transferFactor N E.target.acs E'.target.acs (W + combine μ t) (E.map z) (v z) (c • a)‖
  have h4 : ‖a‖ ≤ 4 * (M * C₀ * B) := by nlinarith [norm_nonneg a]
  calc scale E'.marks (φ z) * ‖a‖ ≤ K * scale E.marks z * (4 * (M * C₀ * B)) :=
        mul_le_mul h2 h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Smooth maps with compact support in the open half plane, after a motion and with a factor, lie
in `L⁴`. -/
theorem memLp_transfer {E : MarkedDisc k 0} (hE : E.IsSpread) {w : ℂ → ℝ}
    (hw : IsWeight E.marks C w) {q : Fin k × Fin 2 ⊕ Unit → ℝ}
    (hq : E.closedPiece.motion.IsSmall q) {R : ℂ → Vec →L[ℝ] Vec}
    (hR : ContinuousOn R (upperHalf \ E.marks)) {f : ℂ → Vec}
    (hf : f ∈ ScaledHalfPlane.openTests Vec) :
    let φ := E.closedPiece.motion.map q
    MemLp (fun z => scale E.marks z • R z ((((Gluing.slope φ z).im : ℂ) *
      ((fderiv ℝ φ z Complex.I).im + (fderiv ℝ φ z Complex.I).re * Complex.I)) • f (φ z))) 4
        (area E.marks w) := by
  intro φ
  obtain ⟨hfs, K, hKi, hK, hK0⟩ := hf
  obtain ⟨ψ', hψ'⟩ := hE.isMotion.exists_inverse
  obtain ⟨hψs, hψm, hψφ, hφψ, -⟩ := hψ' q hq
  have hX := E.isMarking
  have hφs : ContDiff ℝ ∞ φ := Gluing.MarkedDisc.contDiff_closedPiece_map hE q
  have hdφ (a : ℂ) : Continuous fun z => fderiv ℝ φ z a :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsl : ContinuousOn (Gluing.slope φ) upperHalf := by
    refine ((hdφ 1).continuousOn.div (hdφ Complex.I).continuousOn fun z hz =>
      (hasDerivAt_slope hE hq 0 hz).2).neg.congr fun z hz => ?_
    rw [Gluing.slope, ((hφs.differentiable (by simp)) z).fderivWithin
      (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)]
    rfl
  have hKH : K ⊆ upperHalf := fun z hz => (ScaledHalfPlane.subset_diff_of_pos hX hKi hz).1
  have hψi (z : ℂ) (hz : z ∈ K) : ψ' q z ∈ {z : ℂ | 0 < z.im} := by
    have hz0 : 0 < z.im := hKi hz
    have h2 : 0 ≤ (ψ' q z).im := hψm hz0.le
    refine h2.lt_of_ne' fun h0 => hz0.ne' ?_
    have h1 : ψ' q z = ((ψ' q z).re : ℝ) := Complex.ext (by simp) (by simp [h0])
    rw [← hφψ z hz0.le, h1, Gluing.MarkedDisc.im_closedPiece_map]
  have hc : ContinuousOn (fun z => ((Gluing.slope φ z).im : ℂ) *
      ((fderiv ℝ φ z Complex.I).im + (fderiv ℝ φ z Complex.I).re * Complex.I))
        (upperHalf \ E.marks) :=
    (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn
      (hsl.mono sdiff_subset))).mul (((Complex.continuous_ofReal.comp (Complex.continuous_im.comp
        (hdφ Complex.I))).add ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp
          (hdφ Complex.I))).mul continuous_const)).continuousOn)
  have hfφ : Continuous fun z => f (φ z) := hfs.continuous.comp hφs.continuous
  refine ScaledHalfPlane.memLp_area_of_isCompact hX hw
    ((ScaledHalfPlane.continuousOn_scale hX).smul (hR.clm_apply (hc.smul hfφ.continuousOn)))
    (hK.image_of_continuousOn (hψs.continuousOn.mono hKH))
    (image_subset_iff.2 fun z hz => ScaledHalfPlane.subset_diff_of_pos hX subset_rfl (hψi z hz))
    fun z hz hzK => ?_
  have h1 : f (φ z) = 0 := hK0 _ fun h => hzK ⟨φ z, h, hψφ z hz.1⟩
  rw [h1, smul_zero, map_zero, smul_zero]

/-- The added right-hand sides of the linearised equation of a disc lie in `L⁴`. -/
theorem memLp_vector (h𝒯 : IsFamily 𝒯) {D : MarkedDisc k 0} (hT : D.target ∈ 𝒯) (hD : D.IsSpread)
    (hu : IsBoundedMap L D.marks C D.map) {w : ℂ → ℝ} {M : ℝ} (hw : IsWeight D.marks M w)
    (N : Phase → Phase) (j : Fin k × Fin 2 ⊕ Unit) :
    MemLp (fun z => scale D.marks z • (D.closedPiece.operator N w).vector j z) 4
      (area D.marks w) := by
  obtain ⟨K, hK, hKp, hK0⟩ := hD.isMotion.support
  have hX := D.isMarking
  have hH : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
  have hP : ContinuousOn (fun z => (complexFrame D.target.acs (D.map z)).inverse)
      (upperHalf \ D.marks) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun z => complexFrame D.target.acs (D.map z))
      ((isInvertible_complexFrame h𝒯 hT (hu.fibre_ne_zero z hz)).contDiffAt_map_inverse
        (n := 0)).continuousAt
      ((contDiffAt_complexFrame (h𝒯.contDiffOn_acs _ hT)
        (hu.fibre_ne_zero z hz)).continuousAt.comp_continuousWithinAt
          (hu.contDiffOn.continuousOn z hz))
  have hm : Continuous fun z => D.closedPiece.motion.part z (Pi.single j 1) :=
    hD.isMotion.continuous_part.clm_apply continuous_const
  refine ScaledHalfPlane.memLp_area_of_isCompact hX hw ((ScaledHalfPlane.continuousOn_scale hX).smul
    (ContinuousOn.smul ((continuous_const.mul hm.fst).sub hm.snd).continuousOn
      (hP.clm_apply ((ScaledHalfPlane.continuousOn_fderivWithin hu.contDiffOn).clm_apply
        continuousOn_const)))) (hK.inter_right hH) (fun z hz => ⟨hz.2, ?_⟩) fun z hz hzK => ?_
  · refine Gluing.MarkedDisc.notMem_marks hz.2 fun i hi => ?_
    exact hKp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hi ▸ hz.1)
  · have h1 : D.closedPiece.motion.part z = 0 := hK0 z fun h => hzK ⟨h, hz.1⟩
    change scale D.marks z • ((Complex.I * (D.closedPiece.motion.part z (Pi.single j 1)).1 -
      (D.closedPiece.motion.part z (Pi.single j 1)).2) • _) = (0 : Vec)
    simp [h1]

end KnotContact

end
