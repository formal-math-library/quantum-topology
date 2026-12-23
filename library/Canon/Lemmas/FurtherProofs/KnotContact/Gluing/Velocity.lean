/-
Velocities of holomorphic maps near a holomorphic map solve the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearEdge
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.WeakFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.EndField

/-!
# Velocities of curves near a curve

Along a holomorphic map the pairs of a section and of a motion that give holomorphic maps are a
differentiable family, with the values of the added equations as parameters.  So a path of pairs has
a velocity at zero as soon as these values have one, and the velocity solves the linearised
equation.

## Main results

* `KnotContact.Gluing.exists_velocity`: velocities of paths of pairs.
* `KnotContact.Gluing.contDiff_part_endMotion`, `KnotContact.Gluing.contDiff_part_discMotion`: the
  motions of the punctures are smooth.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone)
open FloerAnalysis
open ScaledHalfPlane (IsMarking IsWeight area jet scale sections operator)

section Motions

variable {U : Type*} [Fintype U]

/-- The part of the motions along smooth fields is smooth. -/
theorem contDiff_part_ofFields {X : U → ℂ → ℂ} (hX : ∀ j, ContDiff ℝ ∞ (X j)) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (Motion.ofFields X χ).part := by
  refine ContDiff.sum fun j _ => contDiff_const.smulRight (hχ.smul ?_)
  have h := (hX j).fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const)

/-- The motions of points are smooth. -/
theorem contDiff_part_endMotion {k : ℕ} {x : Fin k → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (endMotion x ρ).part :=
  contDiff_part_ofFields (contDiff_endField hρ)
    (contDiff_const.sub (ContDiff.sum fun _ _ => contDiff_bump (half_pos hρ)))

/-- The motions of points, with dilations near infinity, are smooth. -/
theorem contDiff_part_discMotion {k : ℕ} {x : Fin k → ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    ContDiff ℝ ∞ (discMotion x ρ R).part := by
  refine contDiff_part_ofFields (Sum.rec (contDiff_endField hρ) fun _ => ?_)
    ((contDiff_bump (by positivity)).sub (ContDiff.sum fun _ _ => contDiff_bump (half_pos hρ)))
  exact (contDiff_const.sub (contDiff_bump hR)).smul contDiff_id

end Motions

variable {U : Type*} [Fintype U] {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}
  {X : Finset ℂ} {w : ℂ → ℝ} {u : ℂ → Phase} {m : Motion U}

omit [Fintype U] in
/-- Pairs that give holomorphic maps are weak solutions. -/
theorem IsNearby.exists_weak {ρ : ℝ} {v : ℂ → Vec} {q : U → ℝ} (h : IsNearby N J X w u m ρ v q)
    (hX : IsMarking X) {Z : Finset ℝ} (hm : m.IsMotion Z) (hρ : ρ ≤ 1 / 4)
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hu : ContDiffOn ℝ ∞ u (upperHalf \ X)) (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hρu : ∀ z ∈ upperHalf \ X, ∀ ζ : Vec, ‖ζ‖ ≤ ρ → (u z + complexFrame J (u z) ζ).2 ≠ 0 ∧
      (fderiv ℝ (nearby N J (u z)) ζ).IsInvertible) :
    ∃ ξ : sections X w fun s => boundarySpace N J (u s), (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v ∧
      pairEquation N J X w u m (ξ, q) =ᵐ[area X w] 0 := by
  obtain ⟨ξ, hξ⟩ := ScaledHalfPlane.exists_section hX h.contDiffOn h.boundary h.memLp
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hξ, ScaledHalfPlane.ae_mem_area X w] with z h1 hz
  obtain ⟨h2, h3⟩ := hρu z hz (v z) (h.norm_le z hz)
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
      (hg : ContDiffOn ℝ ∞ g (upperHalf \ X)) : DifferentiableWithinAt ℝ g upperHalf z :=
    (ScaledHalfPlane.contDiffWithinAt_of_sdiff hg hz).differentiableWithinAt (by simp)
  have h4 := (equation_nearby hN hJ hz.1 (hd hu) (hd h.contDiffOn) (h0 z hz) h2 h3
    (slope (m.map q) z)).symm.trans (h.equation z hz)
  rw [hm.slope_eq q (fun y => (h.norm_part_le y).trans hρ) z hz.1] at h4
  have h5 := congrArg (scale X z • ·) ((map_eq_zero_iff _ h3.injective).1 h4)
  simp only [smul_add, smul_zero] at h5
  rw [pairEquation, h1, lowTerm_smul]
  simpa [jet] using h5

variable {𝒯 : Set Target} {L : Set Phase} {T : Target}

/-- The velocity at zero of a path of weak solutions solves the linearised equation. -/
theorem operator_eq_of_hasDerivAt [DecidableEq U] {Q : Type*} (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (hT : T ∈ 𝒯) {n : ℕ} {κ C : ℝ} (hκ : 0 < κ)
    {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} (hadm : (linearised N T.acs X w u m f).IsAdmissible n C)
    (hu : IsBoundedMap L X C u) (hκw : ∀ z ∈ upperHalf \ X, κ ≤ w z) (hm : Continuous m.part)
    (hmC : ∀ z, ‖m.part z‖ ≤ C)
    (hmL : ∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w) ≤ ENNReal.ofReal C)
    (hdef : defect N T.acs X u =ᵐ[area X w] 0)
    {x : ℝ → (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ)}
    {x' : (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ)} (hx : HasDerivAt x x' 0)
    (hx0 : x 0 = 0) (h : ∀ᶠ t in 𝓝 0, pairEquation N T.acs X w u m (x t) =ᵐ[area X w] 0) :
    (operator X w (fun s => boundarySpace N T.acs (u s)) (linearTerm N T.acs u) x'.1 : ℂ → _)
      =ᵐ[area X w] fun z =>
        scale X z • -∑ j, x'.2 j • (linearised N T.acs X w u m f).vector j z := by
  have hX : IsMarking X := hadm.isMarking
  have hw : IsWeight X C w := hadm.isWeight
  have hC : 0 ≤ C := (norm_nonneg _).trans (hmC 0)
  obtain ⟨C₀, hC₀⟩ := exists_isTwist
  obtain ⟨_, -, _, hcoef⟩ := hN.exists_coefficients h𝒯 hL (max C C₀) (ℂ × ℂ)
  obtain ⟨_, hJ⟩ := ScaledHalfPlane.exists_jets 3 n C hκ
  obtain ⟨_, -, hframe⟩ := exists_complexFrame_bound h𝒯 C
  obtain ⟨c, -, -, hc⟩ := hcoef T hT X w u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) hX
    ⟨hw.contDiffOn, hw.pos, fun z hz => (hw.slope z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.pos z hz).le)⟩
    ⟨hu.contDiffOn, hu.fibre_ne_zero, fun z hz => (hu.norm_le z hz).trans (le_max_left _ _),
      fun z hz => (hu.gradient_le z hz).trans (le_max_left _ _), hu.boundary⟩
    ⟨(hC₀ X).contDiffOn, fun z hz q hq => ((hC₀ X).norm_le z hz q hq).trans (le_max_right _ _),
      fun z hz q hq => ((hC₀ X).norm_fderiv_le z hz q hq).trans (le_max_right _ _),
      fun z hz q hq => ((hC₀ X).norm_fderiv_fderiv_le z hz q hq).trans (le_max_right _ _)⟩
    (by
      simp only [smul_zero, slopeOf_zero]
      exact (memLp_congr_ae hdef).2 MemLp.zero)
  obtain ⟨A, -, hA⟩ := hJ X w hX hadm.card_le hw hκw fun s => boundarySpace N T.acs (u s)
  obtain ⟨P, -, hP⟩ := exists_parts hC hm hmL
  have hS : 0 ≤ 2 * C := by positivity
  have hPb : ∀ q, ∀ᵐ z ∂area X w, ‖P q z‖ ≤ 2 * C * ‖q‖ := fun q => by
    filter_upwards [hP q] with z hz
    rw [hz, norm_smul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((m.part z).le_of_opNorm_le (hmC z) q) two_pos.le
  set B := addUnknowns A P (2 * C) hS hPb
  have hval0 : ∀ᵐ z ∂area X w, ‖B.val 0 z‖ ≤ 0 := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (Vec × ℂ × ℂ) 4 (area X w)] with z hz
    rw [hz, Pi.zero_apply, norm_zero]
  have h0 : c.InBall B 0 := hval0.mono fun z hz =>
    mem_closedBall_zero_iff.2 (hz.trans c.radius_pos.le)
  have h1 := (hasStrictFDerivAt_op B c c.radius_pos hval0 h0).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hx hx0.symm
  have h2 : ∀ᶠ t in 𝓝 0, c.op B (x t) = 0 := by
    have h3 : ∀ᶠ t in 𝓝 0, B.supConst * ‖x t‖ < c.radius := by
      refine (hx.continuousAt.norm.const_mul _).eventually_lt continuousAt_const ?_
      rw [hx0, norm_zero, mul_zero]
      exact c.radius_pos
    filter_upwards [h, h3] with t h3 h4
    have h5 : c.InBall B (x t) := (B.ae_norm_val_le (x t)).mono fun z hz =>
      mem_closedBall_zero_iff.2 (hz.trans h4.le)
    refine Lp.ext ?_
    filter_upwards [coeFn_op hc hA hP h5, Lp.coeFn_zero (Vec × ℂ × ℂ) 4 (area X w), h3]
      with z h6 h7 h8
    rw [h6, h7, h8]
    rfl
  have h3 : c.deriv B h0 x' = 0 :=
    h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Lp (Vec × ℂ × ℂ) 4 (area X w))).congr_of_eventuallyEq
      h2)
  have h4 := coeFn_deriv f hc hA hP hX hN.contDiffOn (fun z hz => ⟨hu.fibre_ne_zero z hz,
    h𝒯.apply_apply T hT _ (hu.fibre_ne_zero z hz),
      (hframe T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1⟩)
    (ScaledHalfPlane.isBoundedField_symbol hX hadm.continuousOn_term hadm.norm_term_le) h0 x'
  rw [h3, map_zero] at h4
  filter_upwards [h4, Lp.coeFn_zero Vec 4 (area X w)] with z h5 h6
  rw [smul_neg]
  exact eq_neg_of_add_eq_zero_left (h5.symm.trans h6)

/-- The right-hand sides of the motions are smooth. -/
theorem contDiffOn_vector [DecidableEq U] {Q : Type*} {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯) {C : ℝ} (hu : IsBoundedMap L X C u)
    (hm : ContDiff ℝ ∞ m.part) (j : U) :
    ContDiffOn ℝ ∞ ((linearised N T.acs X w u m f).vector j) (upperHalf \ X) := by
  obtain ⟨_, -, hframe⟩ := exists_complexFrame_bound h𝒯 C
  have h1 := (hm.clm_apply (contDiff_const (c := Pi.single j 1))).contDiffOn (s := upperHalf \ X)
  have h2 : ContDiffOn ℝ ∞ (fderivWithin ℝ u upperHalf) (upperHalf \ X) := fun z hz =>
    ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz).fderivWithin_right
      ScaledHalfPlane.uniqueDiffOn_upperHalf (by simp) hz.1).mono sdiff_subset
  exact ((contDiffOn_const.mul h1.fst).sub h1.snd).smul ((contDiffOn_inverse_frame
    (h𝒯.contDiffOn_acs T hT) hu.contDiffOn hu.fibre_ne_zero fun z hz =>
      (hframe T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1).clm_apply
        (h2.clm_apply contDiffOn_const))

/-- **Velocities of curves near a curve** solve the linearised equation, as soon as the added
equations have a velocity. -/
theorem exists_velocity {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q] (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (C M : ℝ) :
    ∃ ρ > 0, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (Z : Finset ℝ) (w : ℂ → ℝ) (u : ℂ → Phase) (m : Motion U)
      (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (linearised N T.acs X w u m f).IsAdmissible n C →
      (linearised N T.acs X w u m f).IsInvertible M →
      IsBoundedMap L X C u → (∀ z ∈ upperHalf \ X, κ ≤ w z) →
      m.IsMotion Z → ContDiff ℝ ∞ m.part → (∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) → (∀ z, ‖m.part z‖ ≤ C) →
      (∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w) ≤ ENNReal.ofReal C) →
      (∀ z ∈ upperHalf \ X, defect N T.acs X u z = 0) →
      ∀ (v : ℝ → ℂ → Vec) (q : ℝ → U → ℝ) (y : Q → ℝ),
      (∀ᶠ t in 𝓝 0, IsNearby N T.acs X w u m ρ (v t) (q t)) →
      (∀ i, ((f i).sum fun z ℓ => ℓ (v 0 z)) = 0) →
      HasDerivAt (fun t i => (f i).sum fun z ℓ => ℓ (v t z)) y 0 →
      ∃ (ξ : ℂ → Vec) (p : U → ℝ), ContDiffOn ℝ ∞ ξ (upperHalf \ X) ∧
        (∀ s : ℝ, (s : ℂ) ∉ X → ξ s ∈ boundarySpace N T.acs (u s)) ∧
        MemLp (jet X ξ) 4 (area X w) ∧
        (∀ z ∈ upperHalf \ X, fderivWithin ℝ ξ upperHalf z 1 +
          Complex.I • fderivWithin ℝ ξ upperHalf z Complex.I + linearTerm N T.acs u z (ξ z) +
            ∑ j, p j • (linearised N T.acs X w u m f).vector j z = 0) ∧
        HasDerivAt q p 0 ∧ ∀ z : ℂ, 0 < z.im → HasDerivAt (fun t => v t z) (ξ z) 0 := by
  obtain ⟨ρ₀, hρ₀, _, -, hchart⟩ := hN.exists_chart h𝒯 hL C
  obtain ⟨ρ, hρ, hρr, s, hs, K, -, -, hfam⟩ := exists_weak_family (U := U) (Q := Q) h𝒯 hL hN n hκ
    C M 0 (lt_min hρ₀ (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨ρ, hρ, fun T hT X Z w u m f hadm hinv hu hκw hm hms _ hmC hmL hdef v q y hv hv0 hy => ?_⟩
  have hX : IsMarking X := hadm.isMarking
  have hw : IsWeight X C w := hadm.isWeight
  have hdef' : defect N T.acs X u =ᵐ[area X w] 0 :=
    (ScaledHalfPlane.ae_mem_area X w).mono fun z hz => hdef z hz
  have hdef0 : eLpNorm (defect N T.acs X u) 4 (area X w) = 0 := by
    rw [eLpNorm_congr_ae hdef', eLpNorm_zero]
  obtain ⟨η, hη, hηy⟩ := hfam T hT X w u m f hadm hinv hu hκw hm.continuous_part hmC hmL
    (hdef0.trans_le zero_le)
  have hη0 : η 0 = 0 := by
    have h := (hηy 0 (by simpa using hs.le)).2.2.2 0 (by simp) (hdef0.trans_le zero_le)
    rwa [mul_zero, norm_le_zero_iff] at h
  -- the values of the added equations
  set Y : ℝ → Q → ℝ := fun t i => (f i).sum fun z ℓ => ℓ (v t z) with hY
  have hY0 : Y 0 = 0 := funext hv0
  have hYs : ∀ᶠ t in 𝓝 0, ‖Y t‖ < s := by
    refine hy.continuousAt.norm.eventually_lt continuousAt_const ?_
    rwa [hY0, norm_zero]
  -- the path in the space of sections
  have hx : HasDerivAt (fun t => η (Y t)) (fderiv ℝ η 0 y) 0 :=
    ((hη.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hy hY0.symm
  have hpath : ∀ᶠ t in 𝓝 0, ((η (Y t)).1.1 : ℂ → _) =ᵐ[area X w] jet X (v t) ∧ (η (Y t)).2 = q t ∧
      ContinuousOn (v t) (upperHalf \ X) := by
    filter_upwards [hv, hYs] with t ht hts
    obtain ⟨ξ, h1, h2⟩ := ht.exists_weak hX hm (hρr.trans (min_le_right _ _)) hN.contDiffOn
      (h𝒯.contDiffOn_acs T hT) hu.contDiffOn hu.fibre_ne_zero fun z hz ζ hζ =>
        have h := (hchart T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1 ζ
          (hζ.trans (hρr.trans (min_le_left _ _)))
        ⟨h.1, h.2.2⟩
    have h3 := (hηy (Y t) hts.le).2.2.1 (ξ, q t) (v t) ht.contDiffOn.continuousOn
      (h1.fun_comp Prod.fst) ht.norm_le ht.norm_part_le h2 fun _ => rfl
    rw [← h3]
    exact ⟨h1, rfl, ht.contDiffOn.continuousOn⟩
  have hlin := operator_eq_of_hasDerivAt h𝒯 hL hN hT hκ hadm hu hκw hm.continuous_part hmC hmL hdef'
    hx (by rw [hY0, hη0]) (hYs.mono fun t ht => (hηy (Y t) ht.le).1)
  set x' := fderiv ℝ η 0 y
  obtain ⟨ξ, h1, h2, h3, h4⟩ := hN.exists_smooth_solution h𝒯 hT hL hX hw hu
    (ContDiffOn.sum fun j _ => (contDiffOn_vector h𝒯 hT hu hms j).const_smul (x'.2 j)).neg hlin
  refine ⟨ξ, x'.2, h1, h2, (memLp_congr_ae h3).1 (Lp.memLp _), fun z hz => ?_, ?_, fun z hz => ?_⟩
  · rw [h4 z hz, neg_add_cancel]
  · exact ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hx).congr_of_eventuallyEq (hpath.mono fun t ht => ht.2.1.symm)
  · obtain ⟨_, -, hev⟩ := ScaledHalfPlane.exists_evaluation 3 n C
    obtain ⟨E, -, hE⟩ := hev X w hX hadm.card_le hw (fun s => boundarySpace N T.acs (u s)) z
      (ScaledHalfPlane.subset_diff_of_pos hX subset_rfl hz)
    rw [← hE x'.1 ξ h1.continuousOn (h3.fun_comp Prod.fst)]
    exact (E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) hx)).congr_of_eventuallyEq (hpath.mono fun t ht =>
        (hE _ (v t) ht.2.2 (ht.1.fun_comp Prod.fst)).symm)

end KnotContact.Gluing
