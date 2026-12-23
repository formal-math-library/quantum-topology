/-
Pairs of static ends of coupled operators with other couplings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings

/-!
# Pairs of ends with other couplings

Two copies of coupled static operators become complex linear beside each other, and all inverses
are bounded.  If the couplings of both copies change a little, then the inverses are still bounded.

## Main result

* `FurtherProofs.InstantonKnot.exists_areBoundedEnds_of_areNearCouplings`: **other couplings** in
  both copies.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open private isInvertible_path norm_termSum_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
open private isSmallTermWith_coupling_sub norm_smul_coupling_sub_le path_add_smul from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- The couplings on the way to other ones are bounded. -/
private theorem mul_norm_add_smul_le {H S : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {K κ θ : ℝ} {a a' b b' : H →L[ℝ] S} (hκ : 0 ≤ κ)
    (ha : κ * (‖a‖ + ‖a'‖) ≤ K) (hb : κ * (‖b‖ + ‖b'‖) ≤ K) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    κ * (‖a + θ • (b - a)‖ + ‖a' + θ • (b' - a')‖) ≤ K := by
  have h1 (a b : H →L[ℝ] S) : ‖a + θ • (b - a)‖ ≤ (1 - θ) * ‖a‖ + θ * ‖b‖ := by
    have h2 : a + θ • (b - a) = (1 - θ) • a + θ • b := by module
    rw [h2]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
  calc κ * (‖a + θ • (b - a)‖ + ‖a' + θ • (b' - a')‖)
    _ ≤ κ * ((1 - θ) * ‖a‖ + θ * ‖b‖ + ((1 - θ) * ‖a'‖ + θ * ‖b'‖)) := by
        gcongr <;> exact h1 _ _
    _ = (1 - θ) * (κ * (‖a‖ + ‖a'‖)) + θ * (κ * (‖b‖ + ‖b'‖)) := by ring
    _ ≤ (1 - θ) * K + θ * K := by
        have h3 := hθ.1
        have h4 := sub_nonneg.2 hθ.2
        gcongr
    _ = K := by ring

/-- **Direct sums** stay bounded below with small terms while they become complex linear. -/
private theorem exists_norm_le_linearTerm_sum {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {X X' : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X']
    [InnerProductSpace ℝ X'] [CompleteSpace X'] {R : PathOperator X} {R' : PathOperator X'}
    {M ε' : ℝ} {J C : WithLp 2 (X × X') →L[ℝ] WithLp 2 (X × X')} {β δ : X →L[ℝ] X}
    {β' δ' : X' →L[ℝ] X'},
    IsComplexFor (greenSum R R') J C → ‖J‖ ≤ K → (greenOperator R (.const ℝ β)).IsInvertible →
    (greenOperator R' (.const ℝ β')).IsInvertible →
    IsNearlyLinear K (greenSum R R') J C (termSum β β') → (∀ (z : unitInterval) f,
      ‖greenSum R R' f‖ ≤
        K * ‖greenOperator (greenSum R R') (.const ℝ (linearTerm J C z (termSum β β'))) f‖) →
    0 ≤ ε' → ε' ≤ ε →
    IsSmallTermWith ε' M (adjoint R) (adjoint (β.compLpL 2 volume))
      (adjoint (δ.compLpL 2 volume)) →
    IsSmallTermWith ε' M (adjoint R') (adjoint (β'.compLpL 2 volume))
      (adjoint (δ'.compLpL 2 volume)) →
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (z : unitInterval) f, ‖greenSum R R' f‖ ≤
      (2 * K + 1) * ‖greenOperator (greenSum R R')
        (.const ℝ (linearTerm J C z (termSum (β + θ • δ) (β' + θ • δ')))) f‖ := by
  obtain ⟨ε, hε, h⟩ := exists_norm_le_linearTerm.{u} hK
  refine ⟨ε, hε, ?_⟩
  intro X X' _ _ _ _ _ _ R R' M ε' J C β δ β' δ' hJ hJK hi hi' hC hb h0 hε' h1 h2 θ hθ z f
  have h3 := h (δ := termSum δ δ') hJ (isInvertible_greenOperator_termSum hi hi') hJK hC hb
    (.mono ⟨M, h1.sum h2 h0⟩ hε')
  exact h3 θ hθ z f

/-- **Other couplings** in both copies: the inverses are still bounded. -/
theorem exists_areBoundedEnds_of_areNearCouplings {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∃ L ≥ K,
    ∀ {H S H' S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
      [CompleteSpace S'] {R₁ : PathOperator H} {R₂ : PathOperator S} {R₁' : PathOperator H'}
      {R₂' : PathOperator S'} {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {κ : ℝ}
      {s : CoupledEnd H S} {s' : CoupledEnd H' S'} {n m : H →L[ℝ] S} {n' m' : H' →L[ℝ] S'},
    IsComplexFor (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C → ‖J‖ ≤ K → κ ∈ Icc 0 K →
    (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible →
    (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible →
    (greenOperator R₁' (.const ℝ s'.β₁)).IsInvertible →
    (greenOperator R₂' (.const ℝ s'.β₂)).IsInvertible →
    κ * (‖s.n‖ + ‖s.n'‖) ≤ K → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
    IsNearlyLinear K (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C
      (termSum (s.path κ 1) (s'.path κ 1)) →
    AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ s s' →
    κ * (‖n‖ + ‖m‖) ≤ K → s.AreNearCouplings ε R₁ n m →
    κ * (‖n'‖ + ‖m'‖) ≤ K → s'.AreNearCouplings ε R₁' n' m' → ∀ θ ∈ Icc (0 : ℝ) 1,
    ∀ {t : CoupledEnd H S} {t' : CoupledEnd H' S'},
      t = { s with n := s.n + θ • (n - s.n), n' := s.n' + θ • (m - s.n') } →
      t' = { s' with n := s'.n + θ • (n' - s'.n), n' := s'.n' + θ • (m' - s'.n') } →
        κ * (‖t.n‖ + ‖t.n'‖) ≤ L ∧ κ * (‖t'.n‖ + ‖t'.n'‖) ≤ L ∧
        IsNearlyLinear L (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C
          (termSum (t.path κ 1) (t'.path κ 1)) ∧
        AreBoundedEnds L R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ t t' := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_add_smul.{u} (K := K) (by linarith)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_norm_le_linearTerm_sum.{u} hK
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε > 0, 16 * K ^ 4 * ε ≤ ε₁ ∧ 16 * K ^ 4 * ε ≤ ε₂ := by
    refine ⟨min ε₁ ε₂ / (16 * K ^ 4), by positivity, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (by positivity)]
    exacts [min_le_left _ _, min_le_right _ _]
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  refine ⟨ε, hε, 7 * K ^ 3, by linarith, ?_⟩
  intro H S H' S' _ _ _ _ _ _ _ _ _ _ _ _ R₁ R₂ R₁' R₂' J C κ s s' n m n' m' hJ hJK hκ i₁ i₂ i₁' i₂'
    hs hs' hC hb hn h hn' h' θ hθ t t' rfl rfl
  have h3 (z) := isSmallTermWith_coupling_sub (R₂ := R₂) h hε.le hK hκ hs hn z
  have h3' (z) := isSmallTermWith_coupling_sub (R₂ := R₂') h' hε.le hK hκ hs' hn' z
  have h4 := isInvertible_path i₁ i₂ hb.norm_le_fst
  have h4' := isInvertible_path i₁' i₂' hb.norm_le_snd
  refine ⟨(mul_norm_add_smul_le hκ.1 hs hn hθ).trans (by linarith),
    (mul_norm_add_smul_le hκ.1 hs' hn' hθ).trans (by linarith), ?_,
    fun z f => ?_, fun z f => ?_, fun z f => ?_⟩
  · have h5 := norm_termSum_le (norm_smul_coupling_sub_le hκ.1 hs hn 1)
      (norm_smul_coupling_sub_le hκ.1 hs' hn' 1)
    have h6 := hC.add hJK ((norm_smul_le θ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_of_nonneg hθ.1).trans_le hθ.2)).trans h5))
    rw [path_add_smul, path_add_smul]
    exact h6.mono (by nlinarith)
  · rw [path_add_smul]
    exact (h1 (h4 z) (hb.norm_le_fst z) (.mono ⟨_, h3 z⟩ e1) θ hθ f).trans (by gcongr; linarith)
  · rw [path_add_smul]
    exact (h1 (h4' z) (hb.norm_le_snd z) (.mono ⟨_, h3' z⟩ e1) θ hθ f).trans (by gcongr; linarith)
  · have h5 := h2 hJ hJK (h4 1) (h4' 1) hC hb.norm_le_linearTerm (by positivity) e2 (h3 1) (h3' 1)
      θ hθ z f
    rw [path_add_smul, path_add_smul]
    exact h5.trans (by gcongr; linarith)

end FurtherProofs.InstantonKnot
