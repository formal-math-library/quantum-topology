/-
The deformation operator of a connection with small curvature on torus ends is bounded below on
functions with support far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Potential
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndBound
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds.Shells
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive.Basic

/-!
# Lower bounds far out

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_integral_le`: smooth forms.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} {g g' : G}
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {m L R : ℝ}

/-- The formal adjoint of the deformation operator on a smooth form. -/
def deformationAdjointAt (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (w : M → FormSpace) (x : M) : FormSpace :=
  ∑ k, -ContinuousLinearMap.adjoint (deformationSymbol k) (frameDeriv e k w x) +
    (ContinuousLinearMap.adjoint (deformationPotential he A x) -
      ∑ k, frameDivergence he k x • ContinuousLinearMap.adjoint (deformationSymbol k)) (w x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M] in
/-- The times of a compact set of late points. -/
theorem exists_times {K : Set M} (hK : IsCompact K) (hτ : Continuous τ) (hKR : K ⊆ {x | R < τ x}) :
    ∃ t₀ t₁, R < t₀ ∧ t₀ ≤ t₁ ∧ ∀ x ∈ K, τ x ∈ Ioo t₀ t₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨R + 1, R + 1, by linarith, le_rfl, fun x hx => hx.elim⟩
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hτ.continuousOn
    obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hτ.continuousOn
    have h1 : R < τ a := hKR ha
    have h2 : τ a ≤ τ b := hmin hb
    refine ⟨(R + τ a) / 2, τ b + 1, by linarith, by linarith, fun x hx => ⟨?_, ?_⟩⟩
    · have h3 : τ a ≤ τ x := hmin hx
      linarith
    · have h3 : τ x ≤ τ b := hmax hx
      linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The values of the operators are continuous. -/
theorem continuous_deformationAt {w : M → FormSpace} (hA : ∀ i, Continuous (A i))
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    Continuous (deformationAt he A w) ∧ Continuous (deformationAdjointAt he A w) := by
  have hd (k : Fin 4) : Continuous (frameDeriv e k w) :=
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hw).continuous
  have hP := continuous_deformationPotential he hA
  refine ⟨(continuous_finsetSum _ fun k _ => (deformationSymbol k).continuous.comp (hd k)).add
    (hP.clm_apply hw.continuous), (continuous_finsetSum _ fun k _ =>
      ((ContinuousLinearMap.adjoint (deformationSymbol k)).continuous.comp (hd k)).neg).add
    (((ContinuousLinearMap.adjoint.continuous.comp hP).sub (continuous_finsetSum _ fun k _ =>
      (continuous_frameDivergence he k).smul continuous_const)).clm_apply hw.continuous)⟩

/-- The adjoint symbol commutes with linear maps of the coefficients. -/
theorem adjoint_deformationSymbol_mapForm (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (k : Fin 4) (p : FormSpace) :
    (-ContinuousLinearMap.adjoint (deformationSymbol k)) (mapForm T p) =
      mapForm T ((-ContinuousLinearMap.adjoint (deformationSymbol k)) p) := by
  obtain ⟨p, rfl⟩ := isDiracSymbol_deformationSymbol.surjective k p
  rw [_root_.neg_apply, _root_.neg_apply, ← deformationSymbol_mapForm,
    isDiracSymbol_deformationSymbol.adjoint_apply_apply,
    isDiracSymbol_deformationSymbol.adjoint_apply_apply, map_neg]

/-- **The lower bound** for smooth forms with compact support far out, with constants which do not
depend on the connection. -/
theorem IsEndSystem.exists_integral_le [Finite κ] (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hgg : q g * q g' = -(q g' * q g)) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A → ∀ R, 0 ≤ R →
      (∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ m) → ∀ w : M → FormSpace,
        ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → IsCarried (twistForm q) imaginaryForms w →
        HasCompactSupport w → tsupport w ⊆ {x | R < τ x} →
        ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤ C * ∫ x, ‖deformationAt he A w x‖ ^ 2 ∂frameVolume e ∧
          ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤
            C * ∫ x, ‖deformationAdjointAt he A w x‖ ^ 2 ∂frameVolume e := by
  cases nonempty_fintype κ
  set s : κ → Fin 2 → Space 4 := fun k => ![(Φ k).step g, (Φ k).step g'] with hs
  set L := ∑ k, ∑ i, ∑ j, |s k i j| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hLk (k : κ) (i : Fin 2) : ∑ j, |s k i j| ≤ L :=
    (Finset.single_le_sum (f := fun i => ∑ j, |s k i j|) (fun i _ => Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun k => ∑ i, ∑ j, |s k i j|) (fun k _ => Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k))
  refine ⟨(512 * (L ^ 2 + 1))⁻¹, 8 * L ^ 2, by positivity, by positivity,
    fun A hA R hR hm w hw hwt hwc hws => ?_⟩
  have hLm : 512 * (L * (L * (512 * (L ^ 2 + 1))⁻¹)) ≤ 1 := by
    have h1 : 512 * (L ^ 2 + 1) * (512 * (L ^ 2 + 1))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have h2 : 0 < (512 * (L ^ 2 + 1))⁻¹ := by positivity
    linarith
  obtain ⟨t₀, t₁, h0, h01, hK⟩ := exists_times hwc h.contMDiff.continuous hws
  obtain ⟨hD, hD'⟩ := continuous_deformationAt (he := he) (fun i => (hA i).1.continuous) hw
  have hz {x : M} (hx : x ∉ tsupport w) :
      w x = 0 ∧ deformationAt he A w x = 0 ∧ deformationAdjointAt he A w x = 0 := by
    have h1 := image_eq_zero_of_notMem_tsupport hx
    have h2 (k : Fin 4) := frameDeriv_eq_zero_of_notMem_tsupport e k hx
    simp [deformationAt, deformationAdjointAt, h1, h2]
  have hout (k : κ) (t : ℝ) (x : Fin 3 → ℝ) (ht : 0 < t) (ht' : t ∉ Ioo t₀ t₁) :
      (Φ k).toFun (t, x) ∉ tsupport w := fun hx => ht' (by
    have h1 := hK _ hx
    rwa [h.height k t x ht] at h1)
  have hsum {f : M → FormSpace} (hf : Continuous f) (hf0 : ∀ x ∉ tsupport w, f x = 0) :
      ∫ x, ‖f x‖ ^ 2 ∂frameVolume e = ∑ k, ∫ x in (Φ k).region, ‖f x‖ ^ 2 ∂frameVolume e := by
    have hf2 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
    have := isLocallyFiniteMeasure_frameVolume he
    refine (h.integral_eq_sum he (hf2.integrable_of_hasCompactSupport (HasCompactSupport.intro hwc
      fun x hx => by simp [hf0 x hx])) fun x hx => ?_).trans (Finset.sum_congr rfl fun k _ =>
        ((Φ k).setIntegral_region he hf2.aestronglyMeasurable).symm)
    simp [hf0 x fun hx' => not_lt.2 hx (hR.trans_lt (hws hx'))]
  have hmk (k : κ) (t : ℝ) (x : Fin 3 → ℝ) (htR : R < t) (i j : Fin 4) :
      ‖curvature he A i j ((Φ k).toFun (t, x))‖ ≤ (512 * (L ^ 2 + 1))⁻¹ :=
    hm _ (by rwa [h.height k t x (hR.trans_lt htR)]) i j
  have hO (k : κ) (y : Space 4) : (Φ k).turnAt y ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 ((Φ k).turn_mem _)).1
  rw [hsum hw.continuous fun x hx => (hz hx).1, hsum hD fun x hx => (hz hx).2.1,
    hsum hD' fun x hx => (hz hx).2.2, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · exact (Φ k).setIntegral_region_le isDiracSymbol_deformationSymbol
      deformationSymbol_mapForm ht hA hgg hR (hmk k) (hLk k) hLm
      ((Φ k).isTwistedSection_pullForm he ht hw hwt (fun x hx => hR.trans_lt hx) g g')
      hw.continuous hD (fun y _ => norm_formTurn (hO k y) _) (fun y hy => by
        rw [(Φ k).covDirac_pullForm (fun i => (hA i).1) hw hy]
        exact norm_formTurn_valueTurn ((Φ k).turn_mem _) _) h0 h01
      fun t x ht ht' => ⟨(hz (hout k t x ht ht')).1, (hz (hout k t x ht ht')).2.1⟩
  · exact (Φ k).setIntegral_region_le isDiracSymbol_deformationSymbol.adjoint
      adjoint_deformationSymbol_mapForm ht hA hgg hR (hmk k) (hLk k) hLm
      ((Φ k).isTwistedSection_pullValue he ht hw hwt (fun x hx => hR.trans_lt hx) g g')
      hw.continuous hD' (fun y _ => norm_formTurn_valueTurn ((Φ k).turn_mem _) _) (fun y hy => by
        rw [(Φ k).covDirac_pullValue (fun i => (hA i).1) hw hy]
        exact norm_formTurn (hO k y) _) h0 h01
      fun t x ht ht' => ⟨(hz (hout k t x ht ht')).1, (hz (hout k t x ht ht')).2.2⟩

end FurtherProofs.PropertyP
