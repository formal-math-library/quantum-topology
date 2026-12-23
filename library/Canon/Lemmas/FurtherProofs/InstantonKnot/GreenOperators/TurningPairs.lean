/-
Pairs of ends of coupled operators which turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.JoinedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurningEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedBounds

/-!
# Pairs of ends which turn

Coupled operators stand beside each other. In both copies there are static limits with bounded
inverses, and an end near them. Both ends turn, their couplings change, and they stay near these
limits. Then their signs do not change.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_eq_of_isTurningEnd`: **two ends which turn.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- Small terms with a larger bound. -/
private theorem isSmallTermWith_mono {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R B E : X →L[ℝ] X} {ε ε' M : ℝ} (h : IsSmallTermWith ε M R B E)
    (hε : ε ≤ ε') : IsSmallTermWith ε' M R B E :=
  ⟨h.1, fun f => ⟨(h.2 f).1.trans (by gcongr), fun g => ((h.2 f).2 g).trans (by gcongr)⟩⟩

/-- The signs of partners which both move do not change, if this holds for the operators at which
they begin. -/
private theorem ArePairSigns.eq_of_both_moving {H H' : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {R : PathOperator H} {R' : PathOperator H'}
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
    {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'} {τ₀ τ' τ E}
    (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {x x' : 𝓛} {y y' : 𝓜} {p : unitInterval → unitInterval → H →L[ℝ] H}
    {q : unitInterval → unitInterval → H' →L[ℝ] H'} (hp : Continuous p.uncurry)
    (hq : Continuous q.uncurry) (hx : p 0 0 = β x) (hx' : p 1 0 = β x') (hy : q 0 0 = β' y)
    (hy' : q 1 0 = β' y') (hpq : ∀ z, ArePartnerPaths R R' J C (p z) (q z))
    (hτ : IsStaticSign σ R (fun z => p z 0) (τ₀ x x'))
    (hτ' : IsStaticSign σ R' (fun z => q z 0) (τ' y y')) :
    E ⟨(x, p 0), hx⟩ ⟨(y, q 0), hy⟩ = E ⟨(x', p 1), hx'⟩ ⟨(y', q 1), hy'⟩ := by
  have h1 : IsStaticSign σ (greenSum R R') (fun z => besidePath J C (p z) (q z) 0)
      (τ (x, y) (x', y')) := by
    simp only [besidePath_zero]
    exact h.areSumsOfSigns.isStaticSign h.isGreenLine h.isGreenLine_left.isGreen
      h.isGreenLine_right.isGreen (s := (x, y)) (t := (x', y'))
      (γ₁ := ⟨⟨fun z => p z 0, hp.comp (.prodMk_left 0)⟩, hx, hx'⟩)
      (γ₂ := ⟨⟨fun z => q z 0, hq.comp (.prodMk_left 0)⟩, hy, hy'⟩)
      (fun z => (hpq z).isInvertible_fst 0) (fun z => (hpq z).isInvertible_snd 0) hτ hτ'
  have h2 := h1.eq_one_of_isPathRatio (q := fun z => besidePath J C (p z) (q z)) hσ
    h.isGreenLine.isGreen h.isComplexFor ?_ (fun z w => (hpq z).isInvertible h.isComplexFor w)
      (fun z => by
        rw [besidePath_one]
        exact h.isComplexFor.conjugateTerm_linearTerm _)
      (h.isPathRatio (p := ⟨(x, p 0), hx⟩) (p' := ⟨(x', p 1), hx'⟩) (q := ⟨(y, q 0), hy⟩)
        (q' := ⟨(y', q 1), hy'⟩) (hpq 0) (hpq 1))
  · rw [← mul_one (E _ _), ← h.mul_self ⟨(x', p 1), hx'⟩ ⟨(y', q 1), hy'⟩, ← mul_assoc, h2, one_mul]
  · have h3 (a : unitInterval → ℝ) (ha : Continuous a) :
        Continuous fun x : unitInterval × unitInterval => projIcc 0 1 zero_le_one (a x.2) :=
      continuous_projIcc.comp (ha.comp continuous_snd)
    have h4 := h3 (fun z => 2 * z) (by fun_prop)
    have h5 := continuous_termSum (hp.comp (continuous_fst.prodMk h4))
      (hq.comp (continuous_fst.prodMk h4))
    exact h5.lineMap ((continuous_conjugateTerm J C).comp h5)
      ((continuous_subtype_val.comp (h3 (fun z => 2 * z - 1) (by fun_prop))).div_const 2)

/-- **Two ends which turn.** The inverses are bounded at the static limits `a₀` and `a₀'` in both
copies, and near them the ends `a` and `a'` turn to `s` and `s'`. Then both pairs of ends have the
same sign. -/
theorem ArePairSigns.exists_eq_of_isTurningEnd {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0,
    ∀ {H S H' S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
      [CompleteSpace S'] {R₁ : PathOperator H} {R₂ : PathOperator S} {R₁' : PathOperator H'}
      {R₂' : PathOperator S'} {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {M κ σ : ℝ}
      {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {β : 𝓛 → WithLp 2 (H × S) →L[ℝ] WithLp 2 (H × S)}
      {β' : 𝓜 → WithLp 2 (H' × S') →L[ℝ] WithLp 2 (H' × S')} {τ₀ τ' τ E} {x x' : 𝓛} {y y' : 𝓜}
      {a s : MovedEnd H S} {a₀ : CoupledEnd H S} {g c b : unitInterval → S →L[ℝ] S}
      {a' s' : MovedEnd H' S'} {a₀' : CoupledEnd H' S'} {g' c' b' : unitInterval → S' →L[ℝ] S'},
    ArePairSigns hσ (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C β β' τ₀ τ' τ E →
    ‖J‖ ≤ K → κ ∈ Icc 0 K →
    -- the static limits with bounded inverses
    (greenOperator R₁ (.const ℝ a₀.β₁)).IsInvertible →
    (greenOperator R₂ (.const ℝ a₀.β₂)).IsInvertible →
    (greenOperator R₁' (.const ℝ a₀'.β₁)).IsInvertible →
    (greenOperator R₂' (.const ℝ a₀'.β₂)).IsInvertible →
    κ * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K → κ * (‖a₀'.n‖ + ‖a₀'.n'‖) ≤ K →
    IsNearlyLinear K (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C
      (termSum (a₀.path κ 1) (a₀'.path κ 1)) →
    AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ a₀ a₀' →
    -- the ends which turn
    IsTurningEnd ε M R₁ R₂ a₀ a s g c b → κ * (‖s.n‖ + ‖s.n'‖) ≤ K →
    IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum a₀.β₁ (adjoint (b z))) (τ₀ x x') →
    IsTurningEnd ε M R₁' R₂' a₀' a' s' g' c' b' → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
    IsStaticSign σ (greenSum R₁' (adjoint R₂')) (fun z => termSum a₀'.β₁ (adjoint (b' z)))
      (τ' y y') →
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (s.path κ)
        (s'.path κ) ∧
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (a.path κ)
        (a'.path κ) ∧
      ∀ {p p₀ : LimitPath β} {q q₀ : LimitPath β'}, p.1 = (x', ⇑(s.path κ)) →
        p₀.1 = (x, ⇑(a.path κ)) → q.1 = (y', ⇑(s'.path κ)) → q₀.1 = (y, ⇑(a'.path κ)) →
          E p q = E p₀ q₀ := by
  obtain ⟨ε₁, hε₁, L, hL, h1⟩ := exists_areBoundedEnds_of_areNearCouplings.{u} hK
  obtain ⟨ε₂, hε₂, h2⟩ := AreBoundedEnds.exists_of_isSmallTerm.{u} (hK.trans hL)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro H S H' S' _ _ _ _ _ _ _ _ _ _ _ _ R₁ R₂ R₁' R₂' J C M κ σ hσ 𝓛 𝓜 β β' τ₀ τ' τ E x x' y y'
    a s a₀ g c b a' s' a₀' g' c' b' h hJ hκ i₁ i₂ i₁' i₂' hn hn' hC hb hs hsn hτ hs' hsn' hτ'
  obtain ⟨-, N, hN, hN₀, hN₁, hNf, hNi, hNs⟩ := hs.exists_family κ
  obtain ⟨-, N', hN', hN₀', hN₁', hNf', hNi', hNs'⟩ := hs'.exists_family κ
  let t (z : unitInterval) : CoupledEnd H S :=
    { a₀ with n := a₀.n + (z : ℝ) • (s.n - a₀.n), n' := a₀.n' + (z : ℝ) • (s.n' - a₀.n') }
  let t' (z : unitInterval) : CoupledEnd H' S' :=
    { a₀' with n := a₀'.n + (z : ℝ) • (s'.n - a₀'.n), n' := a₀'.n' + (z : ℝ) • (s'.n' - a₀'.n') }
  -- the inverses stay bounded
  have h3 (z : unitInterval) : AreBoundedEnds (2 * L + 1) R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ
      (N z).toCoupledEnd (N' z).toCoupledEnd := by
    obtain ⟨k₁, k₂, k₃, k₄⟩ := h1 h.isComplexFor hJ hκ i₁ i₂ i₁' i₂' hn hn' hC hb hsn
      (hs.areNearCouplings.mono (min_le_left _ _)) hsn'
        (hs'.areNearCouplings.mono (min_le_left _ _)) z z.2 (t := t z) (t' := t' z) rfl rfl
    have h5 := h2 (s := t z) (s' := t' z) h.isComplexFor (hJ.trans hL) hκ.1 i₁ i₂ i₁' i₂' k₁ k₂ k₃
      k₄ (isSmallTermWith_mono (hNs z) (min_le_right _ _))
        (isSmallTermWith_mono (hNs' z) (min_le_right _ _))
    have e₁ : ({ t z with β₂ := (t z).β₂ + ((N z).β₂ - a₀.β₂) } : CoupledEnd H S) =
        (N z).toCoupledEnd := by
      obtain ⟨k₁, -, k₂, k₃⟩ := hNf z
      change CoupledEnd.mk a₀.β₁ (a₀.β₂ + ((N z).β₂ - a₀.β₂)) (a₀.n + (z : ℝ) • (s.n - a₀.n))
        (a₀.n' + (z : ℝ) • (s.n' - a₀.n')) = _
      rw [add_sub_cancel, ← k₁, ← k₂, ← k₃]
    have e₂ : ({ t' z with β₂ := (t' z).β₂ + ((N' z).β₂ - a₀'.β₂) } : CoupledEnd H' S') =
        (N' z).toCoupledEnd := by
      obtain ⟨k₁, -, k₂, k₃⟩ := hNf' z
      change CoupledEnd.mk a₀'.β₁ (a₀'.β₂ + ((N' z).β₂ - a₀'.β₂))
        (a₀'.n + (z : ℝ) • (s'.n - a₀'.n)) (a₀'.n' + (z : ℝ) • (s'.n' - a₀'.n')) = _
      rw [add_sub_cancel, ← k₁, ← k₂, ← k₃]
    rwa [e₁, e₂] at h5
  have h4 (z : unitInterval) : ArePartnerPaths (greenSum R₁ (adjoint R₂))
      (greenSum R₁' (adjoint R₂')) J C ((N z).path κ) ((N' z).path κ) :=
    (h3 z).arePartnerPaths_moved h.isComplexFor ((hNf z).1 ▸ i₁) (hNi z) ((hNf' z).1 ▸ i₁') (hNi' z)
  refine ⟨hN₁ ▸ hN₁' ▸ h4 1, hN₀ ▸ hN₀' ▸ h4 0, fun {p p₀ q q₀} hp hp₀ hq hq₀ => ?_⟩
  obtain ⟨_, e⟩ := p
  obtain ⟨_, e₀⟩ := p₀
  obtain ⟨_, e'⟩ := q
  obtain ⟨_, e₀'⟩ := q₀
  rw [← hN₁] at hp
  rw [← hN₀] at hp₀
  rw [← hN₁'] at hq
  rw [← hN₀'] at hq₀
  subst hp hp₀ hq hq₀
  have h5 (z : unitInterval) : (N z).path κ 0 = termSum a₀.β₁ (adjoint (b z)) := by
    rw [Path.source, (hNf z).1, (hNf z).2.1]
  have h5' (z : unitInterval) : (N' z).path κ 0 = termSum a₀'.β₁ (adjoint (b' z)) := by
    rw [Path.source, (hNf' z).1, (hNf' z).2.1]
  exact (h.eq_of_both_moving (p := fun z => (N z).path κ) (q := fun z => (N' z).path κ) hN hN' e₀ e
    e₀' e' h4 (by simpa only [h5] using hτ) (by simpa only [h5'] using hτ')).symm

end FurtherProofs.InstantonKnot
