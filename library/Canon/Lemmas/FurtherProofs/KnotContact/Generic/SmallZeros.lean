/-
Holomorphic maps near a given one are small zeros of the universal equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Twist
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Pairs
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BoundedBelow

/-!
# Near curves are small zeros of the universal equation

A curve near a given map, for an almost complex structure near that of the map, is a section along
the map, up to a small motion of the punctures.  The section solves the universal equation.  Its
values are small; as the linearised equation has Fredholm type and is small on the section, relative
to its norm, the norm is small, too.

## Main results

* `KnotContact.IsVariedFamily.variedEquation_eq_zero`: the equation of a curve after a motion.
* `KnotContact.IsUniversalMap.exists_zero`: near curves are small zeros.
-/

open MeasureTheory Metric Set Filter Topology Bornology Asymptotics
open scoped ContDiff ENNReal

noncomputable section

/-- A function in `L^p` that is bounded by multiples of two others. -/
theorem MeasureTheory.Lp.norm_le_mul_add_mul {α E F G : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : Lp E p ν} {g : Lp F p ν} {h : Lp G p ν} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ a * ‖g x‖ + b * ‖h x‖) : ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ := by
  have hg := (Lp.memLp g).norm
  have hh := (Lp.memLp h).norm
  have h1 : ‖f‖ ≤ ‖a • hg.toLp + b • hh.toLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hf, Lp.coeFn_add (a • hg.toLp) (b • hh.toLp), Lp.coeFn_smul a hg.toLp,
      Lp.coeFn_smul b hh.toLp, hg.coeFn_toLp, hh.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
    exact h1.trans (le_abs_self _)
  have h2 : ‖hg.toLp‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have h3 : ‖hh.toLp‖ = ‖h‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  refine h1.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, norm_smul, h2, h3, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist punctured)
open Gluing (Motion endWeight jetDist)
open ScaledHalfPlane (IsMarking IsWeight area scale jet operator sections)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {T : Target} {X : Finset ℂ} {C δ : ℝ}
  {u : ℂ → Phase} {U : Type*} {m : Motion U} {Z : Finset ℝ} {t₀ : Parameters}

/-- Small parameters give slopes near that of the identity. -/
theorem Gluing.Motion.IsMotion.exists_norm_slope_sub_le [Fintype U] (hm : m.IsMotion Z) {κ : ℝ}
    (hκ : 0 < κ) : ∃ η > 0, ∀ q : U → ℝ, ‖q‖ ≤ η → m.IsSmall q ∧
      ∀ z ∈ upperHalf, ‖Gluing.slope (m.map q) z - Complex.I‖ ≤ κ := by
  obtain ⟨K, hK, -, hK0⟩ := hm.support
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hm.continuous_part.continuousOn
  have hpart (z : ℂ) : ‖m.part z‖ ≤ |c| := by
    by_cases hz : z ∈ K
    · exact (hc z hz).trans (le_abs_self c)
    · rw [hK0 z hz, norm_zero]
      exact abs_nonneg c
  obtain ⟨r, hr, hs⟩ := Metric.continuousAt_iff.1 Gluing.hasFDerivAt_slopeOf.continuousAt κ hκ
  have hc1 : 0 < |c| + 1 := by positivity
  refine ⟨min (r / 2) (1 / 4) / (|c| + 1), by positivity, fun q hq => ?_⟩
  have h1 (z : ℂ) : ‖m.part z q‖ ≤ min (r / 2) (1 / 4) := by
    refine ((m.part z).le_of_opNorm_le (hpart z) q).trans ?_
    rw [le_div_iff₀ hc1] at hq
    nlinarith [norm_nonneg q]
  have h2 : m.IsSmall q := fun z => (h1 z).trans (min_le_right _ _)
  refine ⟨h2, fun z hz => ?_⟩
  have h3 := hs (x := m.part z q) (by
    rw [dist_zero_right]
    exact ((h1 z).trans (min_le_left _ _)).trans_lt (half_lt_self hr))
  rw [hm.slope_eq q h2 z hz, ← Gluing.slopeOf_zero, ← dist_eq_norm]
  exact h3.le

/-- A curve for a varied structure, after a motion, solves the varied equation. -/
theorem IsVariedFamily.variedEquation_eq_zero (h : IsVariedFamily J W μ) {t : Parameters}
    (ht : ‖t‖ < 1) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0})
    (hX : IsMarking X) (hm : m.IsMotion Z) {q : U → ℝ} (hq : m.IsSmall q) {u' : ℂ → Phase}
    {v : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u (upperHalf \ X)) (hv : ContDiffOn ℝ ∞ v (upperHalf \ X))
    (hu' : IsCurve (vary J (W + combine μ t)) L upperHalf
      {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u')
    (heq : ∀ z ∈ upperHalf \ X, nearby N T.acs (u z) (v z) = u' (m.map q z)) {z : ℂ}
    (hz : z ∈ upperHalf \ X) (h0 : (u z).2 ≠ 0)
    (h1 : (u z + complexFrame T.acs (u z) (v z)).2 ≠ 0) (r : ℝ) :
    variedEquation N T.acs J (W + combine μ t) (u z) (r • fderivWithin ℝ u upperHalf z 1)
      (r • fderivWithin ℝ u upperHalf z Complex.I) (Gluing.slope (m.map q) z) (v z)
      (r • fderivWithin ℝ v upperHalf z 1) (r • fderivWithin ℝ v upperHalf z Complex.I) = 0 := by
  obtain ⟨ψ, hψ⟩ := hm.exists_inverse
  obtain ⟨hψs, hψm, hψφ, hφψ, hψr⟩ := hψ q hq
  have hφm := (hm.bijOn q hq).mapsTo
  have hnear : ∀ {Y : Finset ℂ} {y : ℂ}, y ∈ upperHalf \ Y → upperHalf \ (Y : Set ℂ) ∈
      𝓝[upperHalf] y := fun hy => ScaledHalfPlane.nhdsWithin_sdiff hy.2 ▸ self_mem_nhdsWithin
  have hud := (ScaledHalfPlane.contDiffWithinAt_of_sdiff hu hz).differentiableWithinAt (by simp)
  have hvd := (ScaledHalfPlane.contDiffWithinAt_of_sdiff hv hz).differentiableWithinAt (by simp)
  set w : ℂ → Phase := fun y => nearby N T.acs (u y) (v y) with hw
  have hwd : HasFDerivWithinAt w _ upperHalf z :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2)
      (f := fun y => (u y, v y)) z ((contDiffAt_nearby hN hT h0 h1).differentiableAt
        (by simp)).hasFDerivAt (hud.hasFDerivWithinAt.prodMk hvd.hasFDerivWithinAt)
  have hwv (ζ : ℂ) : fderivWithin ℝ w upperHalf z ζ = nearbyVelocity N T.acs (u z)
      (fderivWithin ℝ u upperHalf z ζ) (v z) (fderivWithin ℝ v upperHalf z ζ) := by
    rw [hwd.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz.1)]
    exact fderiv_nearby_apply hN hT h0 h1 _ _
  have hzD : m.map q z ∈ {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} ∩ upperHalf :=
    ⟨fun a ha hza => hz.2 ((hm.bijOn q hq).injOn hz.1 (Complex.ofReal_im a).ge hza ▸ ha), hφm hz.1⟩
  have hpu : (w z).2 ≠ 0 := by
    have h2 := hu'.mapsTo hzD
    rwa [← heq z hz] at h2
  have hcon := h.isContraction t ht _ hpu
  have hhol := (holomorphic_comp_iff (J := vary J (W + combine μ t)) (w := w) hz.1
    ((hm.contDiffOn q hq).differentiableOn (by simp) z hz.1)
    (hψs.differentiableOn (by simp) _ hzD.2)
    (eventually_of_mem self_mem_nhdsWithin fun y hy => ⟨hφm hy, hψφ y hy⟩)
    (eventually_of_mem self_mem_nhdsWithin fun y hy => hψm hy) hwd.differentiableWithinAt
    ((h.isCylindrical.isCompatible hpu).isTamed_uncayley hcon).apply_apply
    (hm.fderivWithin_add_slope_mul hq hz.1)).2 ?_
  · set A := fderivWithin ℝ w upperHalf z 1 +
      (Gluing.slope (m.map q) z).re • fderivWithin ℝ w upperHalf z Complex.I
    set B := (Gluing.slope (m.map q) z).im • fderivWithin ℝ w upperHalf z Complex.I
    have h2 : A + vary J (W + combine μ t) (w z) B = 0 := by
      rw [← hhol]
      simp only [A, B, turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
        add_assoc]
    have h3 : A + J (w z) B - (W + combine μ t) (w z) (A - J (w z) B) = 0 :=
      sub_eq_zero.2 ((hcon.add_uncayley_eq_zero_iff A B).1 h2)
    have h4 (ζ : ℂ) : nearbyVelocity N T.acs (u z) (r • fderivWithin ℝ u upperHalf z ζ) (v z)
        (r • fderivWithin ℝ v upperHalf z ζ) = r • fderivWithin ℝ w upperHalf z ζ := by
      rw [hwv, nearbyVelocity, nearbyVelocity, map_smul, map_smul, smul_add]
    have h5 : r • fderivWithin ℝ w upperHalf z 1 + (Gluing.slope (m.map q) z).re •
        r • fderivWithin ℝ w upperHalf z Complex.I = r • A := by
      rw [smul_comm, ← smul_add]
    have h6 : (Gluing.slope (m.map q) z).im • r • fderivWithin ℝ w upperHalf z Complex.I = r • B :=
      smul_comm _ _ _
    simp only [variedEquation, h4, h5, h6]
    change (fderiv ℝ (nearby N T.acs (u z)) (v z)).inverse (r • A + J (w z) (r • B) -
      (W + combine μ t) (w z) (r • A - J (w z) (r • B))) = 0
    clear_value A B
    rw [map_smul, ← smul_add, ← smul_sub, map_smul, ← smul_sub, h3, smul_zero, map_zero]
  · have hψe : (fun y => w (ψ q y)) =ᶠ[𝓝[upperHalf] m.map q z] u' := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hu'.isOpen.mem_nhds hzD.1)]
        with y hy hyD
      refine (heq _ ⟨hψm hy, fun hyX => ?_⟩).trans (by rw [hφψ y hy])
      have h2 : (((ψ q y).re : ℝ) : ℂ) = ψ q y :=
        Complex.ext rfl (le_antisymm (hψm hy) (hX.2 _ hyX))
      exact hyD (ψ q y).re (h2.symm ▸ hyX) (by rw [h2, hφψ y hy])
    rw [hψe.fderivWithin_eq (hψe.self_of_nhdsWithin hzD.2), hw]
    simp only [heq z hz]
    exact hu'.holomorphic _ hzD

/-- The linearised equation of a near curve, at a point. -/
theorem IsVariedFamily.exists_norm_symbol_le (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (hT : T ∈ 𝒯) (hX : IsMarking X)
    (hu : IsBoundedMap L X C u) (hm : m.IsMotion Z) (ht₀ : ‖t₀‖ < 1)
    (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) :
    ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : Parameters) (q : U → ℝ) (u' : ℂ → Phase) (v : ℂ → Vec),
      ‖t‖ < 1 → ‖t - t₀‖ ≤ 1 → m.IsSmall q → ContDiffOn ℝ ∞ v (upperHalf \ X) →
      IsCurve (vary J (W + combine μ t)) L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' →
      (∀ z ∈ upperHalf \ X, nearby N T.acs (u z) (v z) = u' (m.map q z)) →
      ∀ z ∈ upperHalf \ X, ‖v z‖ < r → ‖Gluing.slope (m.map q) z - Complex.I‖ ≤ 1 →
        variedEquation N T.acs J (W + combine μ t) (u z)
          (scale X z • fderivWithin ℝ u upperHalf z 1)
          (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (Gluing.slope (m.map q) z)
          (jet X v z).1 (jet X v z).2.1 (jet X v z).2.2 = 0 ∧
        ‖ScaledHalfPlane.symbol X (linearTerm N T.acs u) z (jet X v z)‖ ≤
          M * (‖variedEquation N T.acs J (W + combine μ t) (u z)
            (scale X z • fderivWithin ℝ u upperHalf z 1)
            (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (Gluing.slope (m.map q) z) 0 0 0‖ +
              (‖Gluing.slope (m.map q) z - Complex.I‖ + ‖v z‖ + ‖t - t₀‖) * (3 * ‖jet X v z‖)) := by
  have hR : 1 < max C 1 + 2 := by linarith [le_max_right C 1]
  have hCR : C < max C 1 + 2 := by linarith [le_max_left C 1]
  obtain ⟨r₁, hr₁, M, hM, h1⟩ := h.exists_norm_linearised_le h𝒯 hL hN hR
  obtain ⟨r₂, hr₂, K, -, hchart⟩ := hN.exists_chart h𝒯 hL C
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, M, hM, fun t q u' v ht htt hq hv hu' heq z hz hvz hs => ?_⟩
  have hJ' := h𝒯.contDiffOn_acs T hT
  have h0 := hu.fibre_ne_zero z hz
  have hvr := ((hchart T hT (u z) h0 (hu.norm_le z hz)).1 (v z) (hvz.le.trans (min_le_right _ _))).1
  have h2 := h.variedEquation_eq_zero ht hN.contDiffOn hJ' hX hm hq hu.contDiffOn hv hu' heq hz h0
    hvr (scale X z)
  refine ⟨h2, ?_⟩
  have hτ : ‖Gluing.slope (m.map q) z‖ < max C 1 + 2 := by
    have h3 := norm_le_norm_sub_add (Gluing.slope (m.map q) z) Complex.I
    rw [Complex.norm_I] at h3
    linarith [le_max_right C 1]
  have h3 := h1 T hT t₀ t ht₀ htt hTt _ _ _ _ _ _ _ (hu.mem_pointDomain hz hCR
    (b := (Gluing.slope (m.map q) z, v z)) ⟨mem_ball_zero_iff.2 hτ,
      mem_ball_zero_iff.2 (hvz.trans_le (min_le_left _ _))⟩) (by
        rw [map_smul, ← smul_add, hol z hz, smul_zero]) h2
  have h4 : fderiv ℝ (lowTerm N T.acs (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
      (scale X z • fderivWithin ℝ u upperHalf z Complex.I) Complex.I) 0 =
        scale X z • linearTerm N T.acs u z := by
    refine Eq.trans (b := fderiv ℝ (scale X z • lowTerm N T.acs (u z)
      (fderivWithin ℝ u upperHalf z 1) (fderivWithin ℝ u upperHalf z Complex.I) Complex.I) 0)
        (congrArg (fderiv ℝ · 0) (funext fun v => lowTerm_smul _ _ _ _ _ _)) ?_
    rw [fderiv_const_smul_field]
    rfl
  rw [h4] at h3
  refine (le_of_eq (congrArg norm (ScaledHalfPlane.symbol_apply _ _ _ _))).trans (h3.trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by positivity))) hM
  have h5 : ‖v z‖ ≤ ‖jet X v z‖ := norm_fst_le (jet X v z)
  have h6 := norm_snd_le (jet X v z)
  have h7 := (norm_fst_le (jet X v z).2).trans h6
  have h8 := (norm_snd_le (jet X v z).2).trans h6
  simp only [jet] at h5 h7 h8 ⊢
  linarith

/-- The given map solves the universal equation. -/
theorem IsUniversalMap.apply_zero [Fintype U] (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (hT : T ∈ 𝒯)
    (hu : IsBoundedMap L X C u) (hm : m.IsMotion Z) (ht₀ : ‖t₀‖ < 1)
    (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) {ρ : ℝ} {w : ℂ → ℝ}
    {F : ℝ → Submodule ℝ Vec} {Φ : (sections X w F × (U → ℝ)) × Parameters → Lp Vec 4 (area X w)}
    (hΦ : IsUniversalMap N T.acs J W μ X w F u m ρ Φ) : Φ ((0, 0), t₀) = 0 := by
  obtain ⟨r₂, hr₂, K, -, hchart⟩ := hN.exists_chart h𝒯 hL C
  refine Lp.ext ?_
  filter_upwards [hΦ.ae_eq 0 0 t₀ (by simpa using hΦ.pos), Lp.coeFn_zero Vec 4 (area X w),
    Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X w), ScaledHalfPlane.ae_mem_area X w]
      with z h1 h2 h3 hz
  have h0 := hu.fibre_ne_zero z hz
  have hs : Gluing.slope (m.map 0) z = Complex.I := by
    rw [hm.slope_eq 0 (fun z => by simp) z hz.1, map_zero, Gluing.slopeOf_zero]
  rw [h1, h2, Submodule.coe_zero, h3, hs, variedEquation_eq]
  have h4 := ((hchart T hT (u z) h0 (hu.norm_le z hz)).1 0 (by simpa using hr₂.le)).2.2
  have h5 := variedTerms_vary (J' := T.acs) (J := J) (W := W + combine μ t₀)
    (X := scale X z • fderivWithin ℝ u upperHalf z 1)
    (Y := scale X z • fderivWithin ℝ u upperHalf z Complex.I) (τ := Complex.I) h4
    (by rw [nearby_zero]; exact hTt h0) (by rw [nearby_zero]; exact h.isContraction t₀ ht₀ _ h0)
  have h6 : lowTerm N T.acs (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
      (scale X z • fderivWithin ℝ u upperHalf z Complex.I) Complex.I 0 = 0 := by
    rw [lowTerm_smul, lowTerm_zero hN.contDiffOn h0]
    have h7 : fderivWithin ℝ u upperHalf z 1 +
        turn T.acs (u z) Complex.I (fderivWithin ℝ u upperHalf z Complex.I) = 0 := by
      rw [← hol z hz]
      simp [turn]
    rw [h7, map_zero, smul_zero]
  have h7 := congrArg Prod.snd h5
  simp only [h6, map_zero] at h7
  simp [h7]

/-- **Near curves are small zeros** of the universal equation. -/
theorem IsUniversalMap.exists_zero [Fintype U] (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (hT : T ∈ 𝒯) (hX : IsMarking X)
    (hu : IsBoundedMap L X C u) (hm : m.IsMotion Z) (ht₀ : ‖t₀‖ < 1)
    (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) {ρ : ℝ}
    {Φ : (sections X (endWeight X δ δ) (fun s => boundarySpace N T.acs (u s)) × (U → ℝ)) ×
      Parameters → Lp Vec 4 (area X (endWeight X δ δ))}
    (hΦ : IsUniversalMap N T.acs J W μ X (endWeight X δ δ) (fun s => boundarySpace N T.acs (u s)) u
      m ρ Φ)
    (hfred : (operator X (endWeight X δ δ) (fun s => boundarySpace N T.acs (u s))
      (linearTerm N T.acs u)).IsFredholm) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (t : Parameters) (q : U → ℝ) (u' : ℂ → Phase), ‖t - t₀‖ ≤ η → ‖q‖ ≤ η →
      IsCurve (vary J (W + combine μ t)) L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' →
      (∀ z ∈ upperHalf \ X, relDist (u' (m.map q z)) (u z) ≤ η) →
      (∀ a : ℝ, (a : ℂ) ∈ X → ∃ γ > δ,
        (fun z => jetDist ‖z - a‖ u (fun y => u' (m.map q y)) z) =O[𝓝[upperHalf \ X] (a : ℂ)]
          fun z => ‖z - a‖ ^ γ) →
      (∃ γ > δ, (fun z => jetDist ‖z‖ u (fun y => u' (m.map q y)) z) =O[cobounded ℂ ⊓ 𝓟 upperHalf]
        fun z => ‖z‖ ^ (-γ)) →
      ∃ (v : ℂ → Vec) (ξ : sections X (endWeight X δ δ) fun s => boundarySpace N T.acs (u s)),
        ContDiffOn ℝ ∞ v (upperHalf \ X) ∧ ξ.1 =ᵐ[area X (endWeight X δ δ)] jet X v ∧
        (∀ z ∈ upperHalf \ X, nearby N T.acs (u z) (v z) = u' (m.map q z)) ∧
        ‖(ξ, q)‖ < ε ∧ Φ ((ξ, q), t) = 0 := by
  obtain ⟨Cw, hw⟩ := Gluing.isWeight_endWeight hX δ δ
  obtain ⟨r, hr, M, hM, hsym⟩ := h.exists_norm_symbol_le h𝒯 hL hN hT hX hu hm ht₀ hTt hol
  obtain ⟨ρ₁, hρ₁, M₁, hM₁, hnear⟩ := hN.exists_nearby_eq h𝒯 hL C
  obtain ⟨ρ₂, hρ₂, hmem⟩ := hN.exists_memLp_jet h𝒯 hL C
  obtain ⟨c, hc, hbelow⟩ := ScaledHalfPlane.exists_norm_le_of_isFredholm hX hw hfred
  obtain ⟨B, hB⟩ := hN.exists_norm_linearTerm_le h𝒯 C
  have hbd := ScaledHalfPlane.isBoundedField_symbol (w := endWeight X δ δ) hX (hB T hT X u hX hu).1
    (hB T hT X u hX hu).2
  have hε0 : 0 < min ε ρ := lt_min hε hΦ.pos
  set ε' := min ε ρ
  have hk : 0 < (c + 1) * (M + 1) := by positivity
  set k := (c + 1) * (M + 1)
  obtain ⟨η₁, hη₁, hslope⟩ := hm.exists_norm_slope_sub_le (κ := min 1 (1 / (36 * k)))
    (by positivity)
  have hcont : ContinuousAt (fun a : (U → ℝ) × Parameters => Φ ((0, a.1), a.2)) (0, t₀) :=
    ContinuousAt.comp (g := Φ) (f := fun a : (U → ℝ) × Parameters => ((0, a.1), a.2))
      (hΦ.contDiffOn.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self hΦ.pos, mem_univ _⟩)) (by fun_prop)
  obtain ⟨η₂, hη₂, hΦη⟩ := Metric.continuousAt_iff.1 hcont (ε' / (8 * k)) (by positivity)
  have hev {a : ℝ} (ha : 0 < a) : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < a :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
  obtain ⟨b, ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, ⟨hb5, hb6⟩, ⟨hb7, hb8⟩, hb9, hb10⟩, hb0⟩ :=
    ((((hev hη₁).and (hev hη₂)).and (((hev hρ₁).and (hev hr)).and (((hev hρ₂).and
      (hev one_pos)).and (((hev (by positivity : 0 < 1 / (36 * k))).and
        (hev (by positivity : 0 < ε' / (8 * k)))).and ((hev (sub_pos.2 ht₀)).and (hev hε0)))))).and
          self_mem_nhdsWithin).exists
  have hb0 : 0 < b := hb0
  have hM1 : 0 < M₁ + 1 := by positivity
  have hηb : b / (M₁ + 1) ≤ b := div_le_self hb0.le (le_add_of_nonneg_left hM₁)
  refine ⟨b / (M₁ + 1), by positivity, fun t q u' ht hq hu' hd ha htop => ?_⟩
  replace ht := ht.trans hηb
  replace hq := hq.trans hηb
  have ht1 : ‖t‖ < 1 := by linarith [norm_le_norm_sub_add t t₀]
  obtain ⟨hqs, hs⟩ := hslope q (hq.trans hb1.le)
  -- the section
  have hφD : MapsTo (m.map q) (upperHalf \ X)
      ({z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} ∩ upperHalf) := fun z hz =>
    ⟨fun a ha hza => hz.2 ((hm.bijOn q hqs).injOn hz.1 (Complex.ofReal_im a).ge hza ▸ ha),
      (hm.bijOn q hqs).mapsTo hz.1⟩
  obtain ⟨v, hv, hvb, hv'⟩ := hnear T hT X u (fun z => u' (m.map q z)) hu
    (hu'.contDiffOn.comp ((hm.contDiffOn q hqs).mono sdiff_subset) hφD)
    (fun s hs => hu'.boundary ⟨(hφD ⟨(Complex.ofReal_im s).ge, hs⟩).1, by
      rw [upperHalf, Complex.frontier_setOfPred_le_im]
      exact hm.im_eq_zero q hqs s⟩) fun z hz => (hd z hz).trans (hηb.trans hb3.le)
  have hvn : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ b := fun z hz => by
    refine (hv' z hz).1.trans ((mul_le_mul_of_nonneg_left (hd z hz) hM₁).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ hM1]
    nlinarith
  have hjet : ∀ r, ∀ z ∈ upperHalf \ X, jetDist r u (fun y => u' (m.map q y)) z =
      jetDist r u (fun y => nearby N T.acs (u y) (v y)) z := fun r z hz =>
    Gluing.jetDist_congr hz.1 (eventually_of_mem (ScaledHalfPlane.nhdsWithin_sdiff hz.2 ▸
      self_mem_nhdsWithin) fun y hy => (hv' y hy).2.symm) .rfl
  have hLp : MemLp (jet X v) 4 (area X (endWeight X δ δ)) := by
    refine hmem T hT X δ δ u v hX hu hv (fun z hz => (hvn z hz).trans_lt hb5) (fun a haX => ?_) ?_
    · obtain ⟨γ, hγ, h⟩ := ha a haX
      exact ⟨γ, hγ, h.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => hjet _ z hz) .rfl⟩
    · obtain ⟨γ, hγ, h⟩ := htop
      refine ⟨γ, by linarith, h.congr' ?_ .rfl⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _),
        mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded)] with z hz hzX
      exact hjet _ z ⟨hz, hzX⟩
  obtain ⟨ξ, hξ⟩ := ScaledHalfPlane.exists_section hX hv hvb hLp
  have hz0 := hsym t q u' v ht1 (ht.trans hb6.le) hqs hv hu' fun z hz => (hv' z hz).2
  have hκ (z : ℂ) (hz : z ∈ upperHalf) := le_min_iff.1 (hs z hz)
  -- its norm
  have hΦ₀ : ‖Φ ((0, q), t)‖ ≤ ε' / (8 * k) := by
    have h1 := hΦη (x := (q, t)) (by
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (hq.trans_lt hb2) (ht.trans_lt hb2))
    rw [hΦ.apply_zero h h𝒯 hL hN hT hu hm ht₀ hTt hol, dist_zero_right] at h1
    exact h1.le
  have hq' : ‖((0, q) : sections X (endWeight X δ δ) (fun s => boundarySpace N T.acs (u s)) ×
      (U → ℝ))‖ < ρ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg q)]
    exact (hq.trans_lt hb10).trans_le (min_le_right _ _)
  have hop := Lp.norm_le_mul_add_mul (f := operator X (endWeight X δ δ)
    (fun s => boundarySpace N T.acs (u s)) (linearTerm N T.acs u) ξ) (g := Φ ((0, q), t)) (h := ξ.1)
    hM (b := M * (1 / (4 * k))) (by positivity) (by
      filter_upwards [ScaledHalfPlane.coeFn_operator hbd ξ, hξ, hΦ.ae_eq 0 q t hq',
        Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X (endWeight X δ δ)),
        ScaledHalfPlane.ae_mem_area X (endWeight X δ δ)] with z h1 h2 h3 h4 hz
      rw [h1, h2, h3, Submodule.coe_zero, h4]
      refine ((hz0 z hz ((hvn z hz).trans_lt hb4) (hκ z hz.1).1).2).trans ?_
      rw [mul_add, mul_assoc M (1 / (4 * k))]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM)
      have h5 : 1 / (4 * k) = (1 / (36 * k) + 1 / (36 * k) + 1 / (36 * k)) * 3 := by
        field_simp
        norm_num
      rw [h5, mul_assoc]
      refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add (hκ z hz.1).2
        ((hvn z hz).trans hb7.le)) (ht.trans hb7.le)) (by positivity))
  have hξn := hbelow ξ v b hv.continuousOn (hξ.mono fun z hz => congrArg Prod.fst hz) hb0.le hvn
  have hξε : ‖ξ‖ < ε' := by
    have h1 : c * M ≤ k := mul_le_mul (by linarith) (by linarith) hM (by positivity)
    have h2 : c ≤ k := by nlinarith
    have h3 : c * M * ‖Φ ((0, q), t)‖ ≤ ε' / 8 :=
      (mul_le_mul h1 hΦ₀ (norm_nonneg _) hk.le).trans_eq (by field_simp)
    have h4 : c * b ≤ ε' / 8 := (mul_le_mul h2 hb8.le hb0.le hk.le).trans_eq (by field_simp)
    have h5 : c * M * (1 / (4 * k)) * ‖ξ‖ ≤ 1 / 4 * ‖ξ‖ :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
        (by field_simp)) (norm_nonneg _)
    have h6 : ‖ξ‖ ≤ c * (M * ‖Φ ((0, q), t)‖ + M * (1 / (4 * k)) * ‖ξ‖ + b) :=
      hξn.trans (mul_le_mul_of_nonneg_left (add_le_add hop le_rfl) hc)
    linarith [norm_nonneg ξ]
  have hξq : ‖(ξ, q)‖ < ε' := max_lt hξε (hq.trans_lt hb10)
  refine ⟨v, ξ, hv, hξ, fun z hz => (hv' z hz).2, hξq.trans_le (min_le_left _ _), Lp.ext ?_⟩
  filter_upwards [hξ, hΦ.ae_eq ξ q t (hξq.trans_le (min_le_right _ _)),
    Lp.coeFn_zero Vec 4 (area X (endWeight X δ δ)),
    ScaledHalfPlane.ae_mem_area X (endWeight X δ δ)] with z h1 h2 h3 hz
  rw [h2, h1, h3]
  exact (hz0 z hz ((hvn z hz).trans_lt hb4) (hκ z hz.1).1).1

end KnotContact
end
