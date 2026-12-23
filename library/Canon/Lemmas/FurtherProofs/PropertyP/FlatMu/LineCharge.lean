/-
The charges of the solutions on the product of the line with a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.MovedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakFrame
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SlicePlace
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.ConstantGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapEnergy

/-!
# Charges on the line

On the product of the line with the neck of genus two the term of the neck is multiplied by a
function which falls from `1` to `-1`.  If the term is small, then the charge of a solution is twice
a natural number.  If it is zero and the section of the neck has a zero at the solution, then the
solution is a constant path at which the function of the term is largest.  The frame `f'` of the
metric on the slices may be another than the frame `f` of the neck.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_forall_charge_eq`
-/

open scoped ContDiff Quaternion
open Set Manifold Filter MeasureTheory
open InstantonFloer.Closed (Form OrientedFrame chernSimons matForm)
open FarTopology.InstantonClosed (chernSimons_matForm contMDiff_transition matForm_transition_symm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f f' : OrientedFrame o}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The charge is not negative**, up to an error, if the function of the term is nearly
constant. -/
theorem IsProductPart.neg_one_lt_charge {G : Type*} [Group G] [MulAction G N] [MulAction G M]
    {q : G → ℍ[ℝ]} (h : IsProductPart G f.toFun e univ τ R j) (ht : IsTwist e q)
    (ht' : IsTwist f.toFun q) {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm f.isFrame q}
    {B : Form N} {δ : ℝ} {ρ : ℝ → ℝ} {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
    (hS : S.IsPeak B δ) (hB : ∀ A, IsConnection (𝓡 3) q A → S.function B - S.function A ≤ 1)
    (hρ : IsTurn ρ) (hP : P.IsProductTerm S R j ρ) (hA : IsSolution he P A) : -1 < charge he A := by
  have hA' := (h.isConnectionOver he ht ht' hA.isConnection).isConnectionPath contDiff_id
    fun _ => mem_univ _
  have h1 := h.integral_mixed_le_of_isPeak ht ht' hS hρ hP hA
    (fun t _ => hB _ (hA'.isConnection t)) le_rfl
  have h2 := h1.trans' (intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)
  nlinarith [Real.pi_gt_three]

variable [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {O : Set M} {p : M → ℂ} {ι ν : Type*} [Fintype ν]
  {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {σ : ℤˣ} {x : (Fin 3 → ℤˣ) → Form N}

/-- **The charge of a solution** between flat connections is twice a natural number.  If it is zero
and an insertion holds, then the solution is the constant path at a peak. -/
theorem IsProductPart.exists_forall_charge_eq
    (h : IsProductPart (Fin 2 → ℤˣ) f'.toFun e univ τ R j) (ht : IsTwist e pairTwist)
    (ht' : IsTwist f'.toFun pairTwist) (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (hs : IsNeckSection f.isFrame σ up low d d' γ w)
    (hχ0 : χ 0 = 1) (hp : IsSlicePlace (Fin 2 → ℤˣ) up low j O p)
    (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (hxs : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g') :
    ∃ ε > 0, ∀ κ (hκ : IsLoopProfile κ), IsSmallProfile κ →
      (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) →
      ((hN.term f.isFrame hκ).moved hN.isTwist ht').IsQuietSystem
        (fun s => matForm (f.transition f') (x s)) →
      ∀ (ρ : ℝ → ℝ) (P : Perturbation (I := I) e pairTwist) (A : Fin 4 → M → ℍ[ℝ])
        (s s' : Fin 3 → ℤˣ), IsTurn ρ →
        P.IsProductTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht') R j ρ →
        IsSolution he P A → (∀ δ > 0, ∀ᶠ t in atTop, IsNearSlice pairTwist f'.isFrame
          (productForm R j A) (matForm (f.transition f') (x s)) (-t) δ) →
        (∀ δ > 0, ∀ᶠ t in atTop, IsNearSlice pairTwist f'.isFrame (productForm R j A)
          (matForm (f.transition f') (x s')) t δ) →
        ∃ n : ℕ, charge he A = 2 * n ∧ (Even n ↔ s 2 = s' 2) ∧ ∀ z : ι → M, ∀ i, z i ∈ O →
          (h.sliceInsertion ι (fun k => (γ k).inFrame f.isFrame f'.isFrame) w χ O p).value
            pairTwist A z i = 0 → n = 0 →
              s = s' ∧ s 0 = -σ ∧ s 1 = -σ ∧ ∀ X, IsConnection I pairTwist X →
                (∀ t, IsConstantAt R j X (matForm (f.transition f') (x s)) t) →
                  IsGaugeEquivalent e pairTwist A X := by
  obtain ⟨C₁, hC₁, h₁⟩ := hN.exists_isPeak_moved ht' σ
  obtain ⟨C₂, hC₂, h₂⟩ := hN.exists_function_sub_le ht' hs
  obtain ⟨ε₀, hε₀, h₃⟩ := h.exists_curvature_eq_zero (he := he) ht ht'
  have hε : 0 < min ε₀ 1 / (C₁ + C₂) := by positivity
  refine ⟨_, hε, fun κ hκ hκ' hκε hS ρ P A s s' hρ hP hA hk hl => ?_⟩
  set ε := min ε₀ 1 / (C₁ + C₂)
  have hle : ∀ {c}, c ≤ C₁ + C₂ → c * ε ≤ min ε₀ 1 := fun hc =>
    (mul_le_mul_of_nonneg_right hc hε.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  have h1 : C₁ * ε ≤ min ε₀ 1 := hle (by linarith)
  set S := (hN.term f.isFrame hκ).moved hN.isTwist ht'
  set s₀ : Fin 3 → ℤˣ := fun _ => -σ
  have hB : IsNeckPeak f.isFrame σ up (x s₀) :=
    (hxs s₀).choose_spec.choose_spec.isNeckPeak hN (hx _) rfl rfl
  obtain ⟨hpeak, hB'⟩ := h₁ κ hκ ε _ hε.le hκε hB
  have hAo := h.isConnectionOver he ht ht' hA.isConnection
  have hA0 : ∀ t, IsConnection (𝓡 3) pairTwist (sliceForm R j A t) :=
    (hAo.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have hT : ∀ {A : Form N}, IsConnection (𝓡 3) pairTwist A →
      IsConnection (𝓡 3) pairTwist (matForm (f'.transition f) A) := fun hA =>
    hA.matForm (contMDiff_transition f' f) (ht'.transition_smul hN.isTwist)
  have hx' : ∀ s, IsConnection (𝓡 3) pairTwist (matForm (f.transition f') (x s)) := fun s =>
    (hx s).matForm (contMDiff_transition f f') (hN.isTwist.transition_smul ht')
  have hβ : ∀ A, IsConnection (𝓡 3) pairTwist A → |S.function A| ≤ _ := fun A hA => by
    rw [← matForm_transition_symm f' f A, SliceTerm.moved_function]
    exact hN.abs_function_le (he := f.isFrame) (hκ := hκ) (hT hA)
  have h4 : Nat.card (Fin 2 → ℤˣ) = 4 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hcs : ∀ s, ∃ k : ℤ, chernSimons f' (matForm (f.transition f') (x s)) = 2 * k ∧
      (Odd k ↔ s 2 = -1) := fun s => by
    obtain ⟨g, g', hg⟩ := hxs s
    obtain ⟨k, hk, hk'⟩ := hg.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist
      hN.toIsNeckTwist (hx s)
    rw [h4] at hk
    push_cast at hk
    exact ⟨k, by rw [chernSimons_matForm f f' fun i => ⟨(hx s i).1, (hx s i).2.1⟩]; linarith, hk'⟩
  obtain ⟨n, hn⟩ := (hS.exists_eq_chernSimons_sub ht' hβ hAo hk hl
    (h.tendsto_integral_chargeDensity f'.isFrame hA)).1
  obtain ⟨a, ha, ha'⟩ := hcs s
  obtain ⟨b, hb, hb'⟩ := hcs s'
  have hc : charge he A = 2 * (b - a + 2 * n : ℤ) := by
    rw [← hn, ha, hb, h4]
    push_cast
    ring
  have hc1 := h.neg_one_lt_charge ht ht' hpeak
    (fun A hA => (hB' A hA).trans (h1.trans (min_le_right _ _))) hρ hP hA
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := b - a + 2 * n) (by
    rw [hc] at hc1
    have h5 : (-1 : ℤ) < 2 * (b - a + 2 * n) := by exact_mod_cast hc1
    omega)
  refine ⟨m, by rw [hc, hm, Int.cast_natCast], ?_, fun z i hzO hz0 hm0 => ?_⟩
  · rw [← Int.even_coe_nat, ← hm, Int.even_add, Int.even_sub]
    simp only [← Int.not_odd_iff_even, ha', hb']
    rcases Int.units_eq_one_or (s 2) with h5 | h5 <;>
      rcases Int.units_eq_one_or (s' 2) with h6 | h6 <;> simp [h5, h6]
  obtain ⟨y, hy, hzy⟩ : ∃ y ∈ neckSlice (Fin 2 → ℤˣ) up low, j (0, y) = z i :=
    hp.zeros_eq.subset ⟨hzO, congrArg Prod.snd hz0⟩
  have hy0 : transportSum pairTwist γ w (matForm (f'.transition f) (sliceForm R j A 0)) y = 0 := by
    rw [h.value_sliceInsertion O p (hs.isTransportWeight.inFrame (he := f.isFrame)
      (he' := f'.isFrame)) hχ0 hA.isConnection hzy.symm] at hz0
    exact (transportSum_inFrame _ _ _).symm.trans (congrArg Prod.fst hz0)
  have hF := h₃ S _ ρ P A (hpeak.mono (h1.trans (min_le_left _ _)))
    (fun A hA => (hB' A hA).trans (h1.trans (min_le_left _ _))) hρ hP hA (by simp [hc, hm, hm0])
    fun r hr => (h₂ κ hκ ε _ hε.le hκε hB _ (hA0 0) y hy hy0 r hr).trans
      (mul_le_mul_of_nonneg_right ((hle (by linarith)).trans (min_le_left _ _)) (sq_nonneg r))
  obtain ⟨⟨u, hu, h5⟩, h6⟩ := h.isGaugeEquivalent_of_isNearSlice he ht ht' hA.isConnection
    (fun i p => (hF p.1).2 i p.2) (hx' s) (hx' s')
    (fun ε hε => ((hk ε hε).exists).imp' _ fun _ h => h) fun ε hε => (hl ε hε).exists
  obtain ⟨g, g', hg⟩ := hxs s
  obtain ⟨k, k', hg'⟩ := hxs s'
  rw [gaugeTransform_matForm_transition] at h5
  have h7 := hg.eq_of_isGaugeEquivalent hN (hx s) (hx s') hg' ⟨u, hu, by
    rw [← matForm_transition_symm f f' (gaugeTransform _ u _), h5, matForm_transition_symm]⟩
  -- the value of the function at the limit
  obtain ⟨u, D, hu, -, hD, -⟩ := hAo.exists_temporalGauge ht'
  have h8 : (hN.term f.isFrame hκ).function (x s) = (hN.term f.isFrame hκ).function (x s₀) := by
    rw [← SliceTerm.moved_function _ hN.isTwist ht', ← SliceTerm.moved_function _ hN.isTwist ht']
    refine eq_of_forall_dist_le fun ε hε => ?_
    set K : ℝ := 3 * S.bound * (frameVolume f'.toFun).real univ
    have hK : 0 ≤ K := mul_nonneg (by positivity) measureReal_nonneg
    obtain ⟨t, ht⟩ := (hk (min 1 (ε / (K + 1))) (by positivity)).exists
    have h9 := (hS.exists_values_of_isNearSlice ht' hβ hAo hu hD (by positivity) (min_le_left _ _)
      ht).2
    rw [← (hF (-t)).1, dist_comm, Real.dist_eq]
    refine h9.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨k₁, k₁', hg₁⟩ := hxs s₀
  rw [hN.function_eq (hx s) hg, hN.function_eq (hx s₀) hg₁, Fin.sum_univ_two, Fin.sum_univ_two]
    at h8
  have h9 : ∀ k, σ • ∫ y, (hN.layer f.isFrame hκ k).weight y ∂frameVolume f.toFun < 0 := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using hN.integral_weight_neg (he := f.isFrame) (hκ := hκ)
        (fun k t r => by simpa using (hκε k t r).2) hκ'
    · simpa using hN.integral_weight_pos (he := f.isFrame) (hκ := hκ)
        (fun k t r => by simpa using (hκε k t r).2) hκ'
  refine ⟨h7, ?_, ?_, h6⟩
  all_goals
    have h12 := h9 0
    have h13 := h9 1
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or (s 0) with h10 | h10 <;>
        rcases Int.units_eq_one_or (s 1) with h11 | h11 <;>
          norm_num [loopSign, h10, h11, s₀] at h8 h12 h13 ⊢ <;> linarith

end FurtherProofs.PropertyP
