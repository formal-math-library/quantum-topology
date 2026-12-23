/-
Approximate solutions near a connection have transforms in the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SmoothTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# Approximate solutions near a connection

Let the constants of the estimates at the connection `A` be at most `K`, and let `A` nearly solve
the perturbed equation of anti-self-duality.  Connections which also nearly solve it and are within
a distance which depends on `K` only are carried by gauge transformations to the sum of `A` and a
small smooth form in the slice through `A`.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliceBound F A K`: the constants at `A` are at
  most `K`.
* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound P A K`: so is that of the perturbation.
* `FurtherProofs.InstantonKnot.sliceRadius K η`: the distance.
* `FurtherProofs.InstantonKnot.quarticRadius K η`: the distance in `L⁴` between `A` and the weak
  transforms among which the nearest one is in the slice.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliceBound.exists_of_isWeakTransform`: the form
  in the slice, for terms which nearly correspond to each other under gauge transformations.  It is
  at most as far away as a given weak transform.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliceBound.exists_isGaugeEquivalent`: the form
  for a connection near `A`.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isSliceBound`: bounded connections with a gap.
* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound.exists_isGaugeEquivalent`: the form in
  the slice, for a perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace IsExhaustion formBracket memLp_half_formBracket_self
  norm_le_sum_norm norm_lie_le selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The constant of the elliptic estimate at connections with constants at most `K`. -/
def ellipticBound (K : ℝ≥0) : ℝ≥0 := 1 + 48 * K

/-- The distance within which approximate solutions are transforms of forms in the slice with norm
at most `η`. -/
def sliceRadius (K η : ℝ≥0) : ℝ≥0 := min 1 η / (96 * ellipticBound K ^ 6)

/-- The distance in `L⁴` within which the nearest weak transform is in the slice. -/
def quarticRadius (K η : ℝ≥0) : ℝ≥0 := 24 * ellipticBound K ^ 4 * sliceRadius K η

theorem one_le_ellipticBound (K : ℝ≥0) : 1 ≤ ellipticBound K := le_self_add

theorem sliceRadius_pos (K : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) : 0 < sliceRadius K η :=
  div_pos (lt_min one_pos hη)
    (mul_pos (by norm_num) (pow_pos (one_pos.trans_le (one_le_ellipticBound K)) 6))

theorem sliceRadius_le_quarticRadius (K η : ℝ≥0) : sliceRadius K η ≤ quarticRadius K η :=
  le_mul_of_one_le_left' (one_le_mul (by norm_num) (one_le_pow₀ (one_le_ellipticBound K)))

/-- The arithmetic of the radii. -/
private theorem quarticRadius_bounds (K : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    K * ellipticBound K * (2 * sliceRadius K η + (K + 6 * K * K + 1) * sliceRadius K η +
        2 * quarticRadius K η ^ 2 + 2 * 0 * quarticRadius K η) < quarticRadius K η ∧
      2 * sliceRadius K η + K * sliceRadius K η + 2 * quarticRadius K η ^ 2 +
        ellipticBound K * sliceRadius K η ≤ η := by
  unfold quarticRadius
  set S := ellipticBound K with hS
  have hS0 : 0 < S := one_pos.trans_le (one_le_ellipticBound K)
  have hr : sliceRadius K η * (96 * S ^ 6) = min 1 η := div_mul_cancel₀ _ (by positivity)
  have hr0 : (0 : ℝ) < sliceRadius K η := sliceRadius_pos K hη
  set r := sliceRadius K η
  have hm : (r : ℝ) * (96 * S ^ 6) ≤ 1 ∧ (r : ℝ) * (96 * S ^ 6) ≤ η := by
    constructor
    · exact_mod_cast hr.trans_le (min_le_left _ _)
    · exact_mod_cast hr.trans_le (min_le_right _ _)
  have hSK : (S : ℝ) = 1 + 48 * K := by
    rw [hS, ellipticBound]
    push_cast
    rfl
  have hK := K.coe_nonneg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hKS : (K : ℝ) ≤ S := by linarith
  have h1 : (S : ℝ) ^ 2 * (2 * (24 * S ^ 4 * r) ^ 2) ≤ 1 / 2 * (24 * S ^ 4 * r) := by
    have h2 : (S : ℝ) ^ 2 * (2 * (24 * S ^ 4 * r) ^ 2) =
        r * (96 * S ^ 6) * (1 / 2 * (24 * S ^ 4 * r)) := by ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) hm.1
  have h4 := one_le_pow₀ hS1 (n := 4)
  have h2 := one_le_pow₀ hS1 (n := 2)
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    push_cast
    calc (K * S * (2 * r + (K + 6 * K * K + 1) * r + 2 * (24 * S ^ 4 * r) ^ 2 +
          2 * 0 * (24 * S ^ 4 * r)) : ℝ)
        ≤ S * S * (9 * S ^ 2 * r + 2 * (24 * S ^ 4 * r) ^ 2) := by
          have h3 : (K + 6 * K * K + 3 : ℝ) ≤ 9 * S ^ 2 := by nlinarith
          have h5 : 2 * (r : ℝ) + (K + 6 * K * K + 1) * r + 2 * (24 * S ^ 4 * r) ^ 2 +
              2 * 0 * (24 * S ^ 4 * r) ≤ 9 * S ^ 2 * r + 2 * (24 * S ^ 4 * r) ^ 2 := by
            nlinarith
          gcongr
      _ = 9 / 24 * (24 * S ^ 4 * r) + S ^ 2 * (2 * (24 * S ^ 4 * r) ^ 2) := by ring
      _ < 24 * S ^ 4 * r := by
          have : (0 : ℝ) < 24 * S ^ 4 * r := by positivity
          linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    have h5 : (2 * (24 * S ^ 4 * r) ^ 2 : ℝ) ≤ S ^ 2 * (2 * (24 * S ^ 4 * r) ^ 2) :=
      le_mul_of_one_le_left (by positivity) h2
    have h6 : (2 * r + K * r + S * r : ℝ) ≤ 4 * (S ^ 4 * r) := by
      have h7 : (2 + K + S : ℝ) * r ≤ 4 * S ^ 4 * r := by
        gcongr
        nlinarith [pow_le_pow_right₀ hS1 (show 1 ≤ 4 by norm_num)]
      linarith
    calc (2 * r + K * r + 2 * (24 * S ^ 4 * r) ^ 2 + S * r : ℝ) ≤ 96 * (S ^ 4 * r) := by
          have : (0 : ℝ) < S ^ 4 * r := by positivity
          linarith
      _ ≤ r * (96 * S ^ 6) := by
          have h6 : (S : ℝ) ^ 4 * r * 1 ≤ S ^ 4 * r * S ^ 2 := by gcongr
          nlinarith
      _ ≤ η := hm.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A₀ A b g : M → FormSpace} {K : ℝ≥0}

namespace QuaternionBundle

/-- **The constants of the estimates at the connection `A`** are at most `K`. -/
structure IsSliceBound (F : QuaternionBundle T) (A : M → FormSpace) (K : ℝ≥0) : Prop where
  isCurvatureBound : F.imaginaryForms.IsCurvatureBound K
  isEmbedded : F.imaginaryForms.IsEmbedded K
  norm_le (x : M) : ‖A x‖ ≤ K
  curvature_le (i : Fin 3) (x : M) : ‖F.selfDualCurvature A i x‖ ≤ K
  hasPrimitives : F.HasPrimitives A K

namespace IsSliceBound

variable (h : F.IsSliceBound A K)
include h

/-- Greater constants. -/
theorem mono {K' : ℝ≥0} (hK : K ≤ K') : F.IsSliceBound A K' where
  isCurvatureBound := ⟨K'.coe_nonneg, fun u hu i j x =>
    (h.isCurvatureBound.norm_extDeriv_le u hu i j x).trans (by gcongr)⟩
  isEmbedded J := (h.isEmbedded J).trans (by gcongr)
  norm_le x := (h.norm_le x).trans hK
  curvature_le i x := (h.curvature_le i x).trans hK
  hasPrimitives := h.hasPrimitives.mono hK

/-- The bracket with the curvature. -/
private theorem eLpNorm_curvatureBracket_le {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hηζ : eLpNorm η 2 T.volume ≤ K * eLpNorm ζ 2 T.volume) :
    eLpNorm (F.curvatureBracket A η) 2 T.volume ≤ (6 * K * K : ℝ≥0) * eLpNorm ζ 2 T.volume := by
  have h1 : eLpNorm (F.curvatureBracket A η) 2 T.volume ≤ (6 * K : ℝ≥0) * eLpNorm η 2 T.volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := η) (c := 6 * K)
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2
    have h2 (i : Fin 3) : ‖⁅F.selfDualCurvature A i x, η x⁆‖ ≤ 2 * K * ‖η x‖ :=
      (norm_lie_le _ _).trans (by gcongr; exact h.curvature_le i x)
    refine (norm_le_sum_norm _).trans ?_
    rw [Fin.sum_univ_succ]
    refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h2 i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      coe_nnnorm]
    push_cast
    ring
  rw [ENNReal.coe_mul (6 * K) K, mul_assoc]
  exact h1.trans (mul_le_mul' le_rfl hηζ)

variable [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- The elliptic estimate for weak solutions. -/
private theorem exists_jet {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A)
    (hb : MemLp b 2 T.volume) (hb0 : ∀ x i, (b x i).re = 0) (hg : MemLp g 2 T.volume)
    (hbg : F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b fun x => g x - formBracket (A x) (b x)) :
    ∃ J : F.imaginaryForms.jets,
      (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b ∧
      (∀ᵐ x ∂T.volume, ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) =
        toForm (imaginaryPart (g x - formBracket (A x) (b x)))) ∧
      ‖J‖ₑ ≤ eLpNorm g 2 T.volume + ellipticBound K * eLpNorm b 2 T.volume := by
  obtain ⟨J, hJ, hD, hJn⟩ := QuaternionBundle.exists_jet_of_isWeakSolution hτ h.isCurvatureBound hA
    h.norm_le hb hb0 hg hbg
  refine ⟨J, hJ, hD, hJn.trans_eq ?_⟩
  rw [ellipticBound, add_assoc, ← add_mul]
  norm_num

/-- **Approximate solutions with a weak transform near `A`** are carried by gauge transformations to
the sum of `A` and a small smooth form in the slice, which is at most as far from `A`.  The terms of
the two equations nearly correspond to each other. -/
theorem exists_of_isWeakTransform (hE : finrank ℝ E = 4) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hA : F.IsConnection A) (hA₀ : F.IsConnection A₀) {Q Q₀ : M → FormSpace}
    (hQ : F.values.IsSmooth Q) (hQ₀ : F.values.IsSmooth Q₀)
    (hQQ₀ : ∀ b u, F.IsWeakTransform A₀ A b u → eLpNorm (fun x =>
      (WithLp.toLp 2 fun i => star (u x) * Q₀ x i * u x) - Q x) 2 T.volume ≤
        K * eLpNorm b 2 T.volume) {η : ℝ≥0} (hη : 0 < η)
    (hQA : eLpNorm (selfDualForm (F.selfDualCurvature A) + Q) 2 T.volume ≤ sliceRadius K η)
    (hQA₀ : eLpNorm (selfDualForm (F.selfDualCurvature A₀) + Q₀) 2 T.volume ≤ sliceRadius K η)
    {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]} (h₀ : F.IsWeakTransform A₀ A b₀ u₀)
    (h2 : eLpNorm b₀ 2 T.volume ≤ sliceRadius K η)
    (h4 : eLpNorm b₀ 4 T.volume ≤ quarticRadius K η) :
    ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
      F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent A₀ (A + fun x => toForm (w x)) ∧
        F.IsCoclosed A (fun x => toForm (w x)) ∧
        eLpNorm (fun x => toForm (w x)) 2 T.volume ≤ eLpNorm b₀ 2 T.volume ∧
        eLpNorm (fun x => toForm (w x)) 4 T.volume < quarticRadius K η := by
  set Φ := selfDualForm (F.selfDualCurvature A₀)
  have hΦ : F.HasSelfDualCurvature A₀ Φ := ⟨fun _ => A₀, fun _ => hA₀,
    fun _ hK => .const (hA₀.1.memLp_restrict 2 hK),
    fun _ hK => .const ((F.isSmooth_selfDualCurvature hA₀.1).memLp_restrict 1 hK)⟩
  have hcurv (b : M → FormSpace) (u : M → ℍ[ℝ]) (hbu : F.IsWeakTransform A₀ A b u) :
      eLpNorm (F.curvatureDifference Φ A u) 2 T.volume ≤
        (2 * sliceRadius K η : ℝ≥0) + K * eLpNorm b 2 T.volume := by
    have hum := hbu.isWeakGauge.aestronglyMeasurable
    have hmeas {Q : M → FormSpace} (hQ : F.values.IsSmooth Q) : AEStronglyMeasurable
        (fun x => (WithLp.toLp 2 fun i => star (u x) * Q x i * u x : FormSpace)) T.volume :=
      PropertyP.aestronglyMeasurable_form fun i =>
        ((PropertyP.conjugation.continuous.comp_aestronglyMeasurable hum).mul
          ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
            hQ.stronglyMeasurable.aestronglyMeasurable)).mul hum
    have hP := (F.isSmooth_selfDualCurvature hA.1).add hQ
    have hP₀ := (F.isSmooth_selfDualCurvature hA₀.1).add hQ₀
    have h5 : F.curvatureDifference Φ A u =
        (fun x => (WithLp.toLp 2 fun i => star (u x) * (Φ + Q₀) x i * u x : FormSpace)) -
          (selfDualForm (F.selfDualCurvature A) + Q) - fun x => (WithLp.toLp 2 fun i =>
            star (u x) * Q₀ x i * u x) - Q x := by
      funext x
      ext i : 1
      simp [QuaternionBundle.curvatureDifference, mul_add, add_mul]
      abel
    have h6 : eLpNorm (fun x => (WithLp.toLp 2 fun i => star (u x) * (Φ + Q₀) x i * u x :
        FormSpace)) 2 T.volume = eLpNorm (Φ + Q₀) 2 T.volume :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
        simp [PiLp.norm_eq_of_L2, hbu.isWeakGauge.norm_eq_one])
    have hPA' := hP.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
    rw [h5]
    refine (eLpNorm_sub_le ((hmeas hP₀).sub hPA') ((hmeas hQ₀).sub
      hQ.stronglyMeasurable.aestronglyMeasurable) one_le_two).trans (add_le_add
        ((eLpNorm_sub_le (hmeas hP₀) hPA' one_le_two).trans ?_) (hQQ₀ b u hbu))
    rw [two_mul, ENNReal.coe_add]
    exact add_le_add (h6.trans_le hQA₀) hQA
  obtain ⟨hδ, hδη⟩ := quarticRadius_bounds K hη
  set δ := quarticRadius K η
  obtain ⟨b, u, hbu, hbc, hb2, hb4, hg, hw⟩ :=
    QuaternionBundle.exists_isWeakTransform_isCoclosed hA h.hasPrimitives h.curvature_le hΦ
      (K := K * ellipticBound K) (N := 6 * K * K) (ν := 0) (κ := 2 * sliceRadius K η) (C₁ := K)
      (δ := δ) (ε := sliceRadius K η) (fun b g hb hb0 hg hbg => by
        obtain ⟨J, hJ, -, hJn⟩ := h.exists_jet hτ hA hb hb0 hg hbg
        rw [← eLpNorm_congr_ae hJ, ENNReal.coe_mul, mul_assoc]
        refine (eLpNorm_mono fun x => (toForm.norm_map _).le).trans
          ((h.isEmbedded J).trans (mul_le_mul' le_rfl (hJn.trans ?_)))
        rw [mul_add]
        exact add_le_add_left (le_mul_of_one_le_left'
          (ENNReal.one_le_coe_iff.2 (one_le_ellipticBound K))) _)
      (fun η ζ _ hηζ => by simpa using h.eLpNorm_curvatureBracket_le hηζ)
      (fun b u hbu _ _ => hcurv b u hbu) hδ h₀ h2 h4
  obtain ⟨J, hJ, hD, hJn⟩ := h.exists_jet hτ hA hbu.memLp hbu.re_eq_zero hg hw
  obtain ⟨w, hw, hbw, hg⟩ := hbu.exists_isJet hE hA₀ hA hJ hD
  refine ⟨J, w, ?_, hw, hg, hbc.congr hbw, (eLpNorm_congr_ae hbw).symm.trans_le hb2,
    (eLpNorm_congr_ae hbw).symm.trans_lt hb4⟩
  obtain ⟨h5, h6⟩ := memLp_half_formBracket_self ⟨hbu.memLp.1, hb4.trans ENNReal.coe_lt_top⟩
  have h7 : ‖J‖ₑ ≤ η := by
    have h8 := hb2.trans h2
    refine (hJn.trans (add_le_add_left ((eLpNorm_sub_le (hbu.memLp_curvatureDifference hA hΦ
      ((hcurv b u hbu).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top,
        ENNReal.mul_lt_top ENNReal.coe_lt_top hbu.memLp.2⟩))).1 h5.1 one_le_two).trans
          (add_le_add (hcurv b u hbu) h6)) _)).trans ?_
    refine le_trans (b := ((2 * sliceRadius K η + K * sliceRadius K η + 2 * δ ^ 2 +
      ellipticBound K * sliceRadius K η : ℝ≥0) : ℝ≥0∞)) ?_ (ENNReal.coe_le_coe.2 hδη)
    push_cast
    gcongr
  rw [enorm_eq_nnnorm] at h7
  exact_mod_cast h7

/-- **Approximate solutions near `A`** are carried by gauge transformations to the sum of `A` and a
small smooth form in the slice.  The terms of the two equations nearly correspond to each other. -/
theorem exists_isGaugeEquivalent (hE : finrank ℝ E = 4) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hA : F.IsConnection A) (hA₀ : F.IsConnection A₀) {Q Q₀ : M → FormSpace}
    (hQ : F.values.IsSmooth Q) (hQ₀ : F.values.IsSmooth Q₀)
    (hQQ₀ : ∀ b u, F.IsWeakTransform A₀ A b u → eLpNorm (fun x =>
      (WithLp.toLp 2 fun i => star (u x) * Q₀ x i * u x) - Q x) 2 T.volume ≤
        K * eLpNorm b 2 T.volume) {η : ℝ≥0} (hη : 0 < η)
    (hQA : eLpNorm (selfDualForm (F.selfDualCurvature A) + Q) 2 T.volume ≤ sliceRadius K η)
    (hQA₀ : eLpNorm (selfDualForm (F.selfDualCurvature A₀) + Q₀) 2 T.volume ≤ sliceRadius K η)
    (h2 : eLpNorm (A₀ - A) 2 T.volume ≤ sliceRadius K η)
    (h4 : eLpNorm (A₀ - A) 4 T.volume ≤ sliceRadius K η) :
    ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
      F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent A₀ (A + fun x => toForm (w x)) ∧
        F.IsCoclosed A fun x => toForm (w x) := by
  have h₀ : F.IsWeakTransform A₀ A (A₀ - A) 1 := by
    have h5 := QuaternionBundle.isWeakTransform_one (F := F) (A := A) (b₀ := A₀ - A)
      ⟨(hA₀.1.sub hA.1).stronglyMeasurable.aestronglyMeasurable, h2.trans_lt ENNReal.coe_lt_top⟩
      fun x i => by simp [hA₀.2 x i, hA.2 x i]
    simpa using h5
  obtain ⟨J, w, hJ, hw, hg, hc, -⟩ := h.exists_of_isWeakTransform hE hτ hA hA₀ hQ hQ₀ hQQ₀ hη hQA
    hQA₀ h₀ h2 (h4.trans (ENNReal.coe_le_coe.2 (sliceRadius_le_quarticRadius K η)))
  exact ⟨J, w, hJ, hw, hg, hc⟩

end IsSliceBound

end QuaternionBundle

namespace Perturbation

/-- **The constants of the estimates at the connection `A`** and that of the perturbation are at
most `K`. -/
structure IsSliceBound (P : Perturbation F) (A : M → FormSpace) (K : ℝ≥0) : Prop
    extends F.IsSliceBound A K where
  bound_le : P.majorant.bound ≤ K

/-- Bounded connections with a gap and with bounded self-dual curvature have such a constant, which
depends on the bounds only. -/
theorem exists_isSliceBound {N : ℝ} (hN : F.imaginaryForms.IsCurvatureBound N) {S : ℝ≥0}
    (hS : F.imaginaryForms.IsEmbedded S) (R L : ℝ) (C : ℝ≥0) :
    ∃ K, ∀ A : M → FormSpace, (∀ x, ‖A x‖ ≤ R) → (∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) →
      F.HasGap A C → P.IsSliceBound A K := by
  set K : ℝ≥0 := N.toNNReal + R.toNNReal + L.toNNReal + S + C + P.majorant.bound with hK
  have hK' : (K : ℝ) = max N 0 + max R 0 + max L 0 + S + C + P.majorant.bound := by
    simp [hK]
  have h1 := le_max_left N 0
  have h2 := le_max_left R 0
  have h3 := le_max_left L 0
  have h4 := le_max_right N 0
  have h5 := le_max_right R 0
  have h6 := le_max_right L 0
  have h7 := S.coe_nonneg
  have h8 := C.coe_nonneg
  have h9 := P.majorant.bound.coe_nonneg
  refine ⟨K, fun A hR hL hC => ⟨⟨⟨K.coe_nonneg, fun u hu i j x =>
    (hN.norm_extDeriv_le u hu i j x).trans ?_⟩, fun J => (hS J).trans ?_, fun x => (hR x).trans ?_,
      fun i x => (hL i x).trans ?_, hC.hasPrimitives.mono ?_⟩, ?_⟩⟩
  · gcongr
    linarith
  · gcongr
    rw [← NNReal.coe_le_coe]
    linarith
  · linarith
  · linarith
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    linarith

/-- **Approximate solutions near `A`** are carried by gauge transformations to the sum of `A` and a
small smooth form in the slice. -/
theorem IsSliceBound.exists_isGaugeEquivalent [SigmaCompactSpace M] [BoundarylessManifold I M]
    [T2Space M] (h : P.IsSliceBound A K) (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A)
    (hA₀ : F.IsConnection A₀) {η : ℝ≥0} (hη : 0 < η)
    (hPA : eLpNorm (P.equation A) 2 T.volume ≤ sliceRadius K η)
    (hPA₀ : eLpNorm (P.equation A₀) 2 T.volume ≤ sliceRadius K η)
    (h2 : eLpNorm (A₀ - A) 2 T.volume ≤ sliceRadius K η)
    (h4 : eLpNorm (A₀ - A) 4 T.volume ≤ sliceRadius K η) :
    ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
      F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent A₀ (A + fun x => toForm (w x)) ∧
        F.IsCoclosed A fun x => toForm (w x) :=
  h.toIsSliceBound.exists_isGaugeEquivalent hE hτ hA hA₀ (P.isSmooth hA) (P.isSmooth hA₀)
    (fun _ _ hbu => ((Perturbation.isTerm_toFun hA₀).eLpNorm_sub_le P.intertwinesUpTo hχ hA
      hbu).trans (mul_le_mul' (ENNReal.coe_le_coe.2 h.bound_le) le_rfl)) hη hPA hPA₀ h2 h4

end Perturbation

end FurtherProofs.InstantonKnot
