/-
Partners whose last terms move on.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedFamilies

/-!
# Partners whose last terms move on

Coupled static operators become complex linear beside each other. The terms of the second copy move
to a place near given static limits, or from there straight on to these limits. We show that both
paths have the same signs.

## Main definition

* `FurtherProofs.InstantonKnot.MovedEnd.joined`: an end whose last term moves straight on.

## Main results

* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_moving_partner`: the signs of partners which
  move.
* `FurtherProofs.InstantonKnot.ArePairSigns.exists_eq_of_joined`: **partners whose last terms move
  on** have the same signs.
-/

open AffineMap (lineMap lineMap_apply_module' lineMap_apply_one lineMap_apply_zero)
open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open scoped RealInnerProductSpace

open private isBelow_greenOperator norm_eq_of_lpProd from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- The terms of the end `a`, and then the last one moves straight on to that of `s`. -/
def MovedEnd.joined {H S : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (a : MovedEnd H S) (s : CoupledEnd H S) :
    MovedEnd H S where
  __ := s
  start := a.start
  terms := a.terms.trans
    ⟨⟨fun z => lineMap a.β₂ s.β₂ (z : ℝ), by fun_prop⟩, by simp, by simp⟩

/-- Both halves of two paths in a row. -/
private theorem trans_half {E : Type*} [TopologicalSpace E] {a b c : E} (γ : Path a b)
    (δ : Path b c) (w z : unitInterval) : ((w : ℝ) = z / 2 → γ.trans δ w = γ z) ∧
      ((w : ℝ) = (1 + z) / 2 → γ.trans δ w = δ z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [← (γ.trans δ).extend_extends' w, h]
  · rw [Path.extend_trans_of_le_half γ δ (by linarith [z.2.2]), mul_div_cancel₀ _ two_ne_zero]
    exact γ.extend_extends' z
  · rw [Path.extend_trans_of_half_le γ δ (by linarith [z.2.1]), mul_div_cancel₀ _ two_ne_zero,
      add_sub_cancel_left]
    exact δ.extend_extends' z

section Partner

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {σ : ℝ} {hσ : σ * σ = 1}
  {R : PathOperator H} {R' : PathOperator H'} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {𝓛 𝓜 : Type*} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'} {τ₀ τ' τ E}

/-- The signs of partners which move do not change, if this holds for the operators at which they
begin. -/
private theorem eq_of_moving (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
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

/-- **The signs of partners which move** do not change while their beginnings rest. -/
theorem ArePairSigns.eq_of_moving_partner (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {m : 𝓜}
    {q : unitInterval → unitInterval → H' →L[ℝ] H'} (hq : Continuous q.uncurry)
    (h₀ : ∀ z, q z 0 = β' m) {p : LimitPath β} (hpq : ∀ z, ArePartnerPaths R R' J C p.1.2 (q z)) :
    E p ⟨(m, q 0), h₀ 0⟩ = E p ⟨(m, q 1), h₀ 1⟩ :=
  eq_of_moving h (p := fun _ => p.1.2) ((hpq 0).continuous_fst.comp continuous_snd) hq p.2 p.2
    (h₀ 0) (h₀ 1) hpq (p.2 ▸ h.isGreenLine_left.isStaticSign_const p.1.1) (by
      simp only [h₀]
      exact h.isGreenLine_right.isStaticSign_const m)

end Partner

/-- Small terms stay small if they are made smaller. -/
private theorem isSmallTermWith_smul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R B E : X →L[ℝ] X} {ε M r : ℝ} (h : IsSmallTermWith ε M R B E)
    (hr : r ∈ Icc (0 : ℝ) 1) : IsSmallTermWith ε M R B (r • E) := by
  refine ⟨h.1, fun f => ⟨?_, fun g => ?_⟩⟩
  · refine le_trans ?_ (h.2 f).1
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · refine le_trans ?_ ((h.2 f).2 g)
    rw [smul_apply, real_inner_smul_left, abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hr.2)
      (zero_le_one.trans h.1)

/-- Bounds of a summand. -/
private theorem norm_le_of_sum {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] {R : PathOperator H} {G : PathOperator S}
    {β : H →L[ℝ] H} {γ : S →L[ℝ] S} {K : ℝ} (h : ∀ f, ‖greenSum R G f‖ ≤
      K * ‖greenOperator (greenSum R G) (.const ℝ (termSum β γ)) f‖) (g : SquarePaths S) :
    ‖G g‖ ≤ K * ‖greenOperator G (.const ℝ γ) g‖ := by
  obtain ⟨f, hf⟩ := (lpProd H S (volume : Measure ℝ)).surjective (0, g)
  have h1 := lpProd_greenSum (R := R) (R' := G) f
  have h2 := lpProd_greenOperator (R := R) (R' := G) (b := .const ℝ β) (b' := .const ℝ γ)
    (c := .const ℝ (termSum β γ)) (fun _ => rfl) f
  rw [hf] at h1 h2
  have h3 := h f
  rwa [norm_eq_of_lpProd (h1.trans (Prod.ext (map_zero R) rfl)),
    norm_eq_of_lpProd (h2.trans (Prod.ext (map_zero (greenOperator R _)) rfl))] at h3

/-- **Partners whose last terms move on.** The ends `s` and `s'` have bounded inverses beside each
other, and the last terms of `a` and `a'` are near theirs. Then `a'` has the same sign beside `a`,
if its last term moves straight on to that of `s'`. -/
theorem ArePairSigns.exists_eq_of_joined {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H S H' S' : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S']
    {R₁ : PathOperator H} {R₂ : PathOperator S} {R₁' : PathOperator H'} {R₂' : PathOperator S'}
    {M κ σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {β : 𝓛 → WithLp 2 (H × S) →L[ℝ] WithLp 2 (H × S)}
    {β' : 𝓜 → WithLp 2 (H' × S') →L[ℝ] WithLp 2 (H' × S')} {τ₀ τ' τ}
    {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {E} {a : MovedEnd H S} {a' : MovedEnd H' S'}
    {s : CoupledEnd H S} {s' : CoupledEnd H' S'},
    ArePairSigns hσ (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C β β' τ₀ τ' τ E →
    ‖J‖ ≤ K → 0 ≤ κ →
    -- the ends with bounded inverses
    (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible →
    (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible →
    (greenOperator R₁' (.const ℝ s'.β₁)).IsInvertible →
    (greenOperator R₂' (.const ℝ s'.β₂)).IsInvertible →
    κ * (‖s.n‖ + ‖s.n'‖) ≤ K → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
    IsNearlyLinear K (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C
      (termSum (s.path κ 1) (s'.path κ 1)) →
    AreBoundedEnds K R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ s s' →
    -- the ends near them
    a.β₁ = s.β₁ → a.n = s.n → a.n' = s.n' → a'.β₁ = s'.β₁ → a'.n = s'.n → a'.n' = s'.n' →
    (∀ z, (greenOperator R₂ (.const ℝ (a.terms z))).IsInvertible) →
    (∀ z, (greenOperator R₂' (.const ℝ (a'.terms z))).IsInvertible) →
    IsSmallTermWith ε M R₂ (s.β₂.compLpL 2 volume) ((a.β₂ - s.β₂).compLpL 2 volume) →
    IsSmallTermWith ε M R₂' (s'.β₂.compLpL 2 volume) ((a'.β₂ - s'.β₂).compLpL 2 volume) →
      (∀ z, (greenOperator R₂' (.const ℝ ((a'.joined s').terms z))).IsInvertible) ∧
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (a.path κ)
        (a'.path κ) ∧
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₁' (adjoint R₂')) J C (a.path κ)
        ((a'.joined s').path κ) ∧
      ∀ {m} (p : LimitPath β) (q q₀ : LimitPath β'), p.1.2 = a.path κ →
        q.1 = (m, ⇑((a'.joined s').path κ)) → q₀.1 = (m, ⇑(a'.path κ)) → E p q = E p q₀ := by
  obtain ⟨ε, hε, h1⟩ := AreBoundedEnds.exists_of_isSmallTerm.{u} hK
  refine ⟨ε, hε, ?_⟩
  intro H S H' S' _ _ _ _ _ _ _ _ _ _ _ _ R₁ R₂ R₁' R₂' M κ σ hσ 𝓛 𝓜 β β' τ₀ τ' τ J C E a a' s s'
    hE hJ hκ i₁ i₂ i₁' i₂' hn hn' hC hs e₁ e₂ e₃ e₁' e₂' e₃' hi hi' hδ hδ'
  -- the last terms on the way
  have h2 (r : unitInterval) : AreBoundedEnds (2 * K + 1) R₁ (adjoint R₂) R₁' (adjoint R₂') J C κ
      a.toCoupledEnd { s' with β₂ := lineMap a'.β₂ s'.β₂ (r : ℝ) } := by
    have h3 := h1 hE.isComplexFor hJ hκ i₁ i₂ i₁' i₂' hn hn' hC hs hδ
      (δ' := (1 - r : ℝ) • (a'.β₂ - s'.β₂)) (by
        rw [ContinuousLinearMap.smul_compLpL]
        exact isSmallTermWith_smul hδ' ⟨sub_nonneg.2 r.2.2, by linarith [r.2.1]⟩)
    have h4 : s'.β₂ + (1 - r : ℝ) • (a'.β₂ - s'.β₂) = lineMap a'.β₂ s'.β₂ (r : ℝ) := by
      rw [lineMap_apply_module']
      module
    rw [h4, add_sub_cancel, ← e₁, ← e₂, ← e₃] at h3
    exact h3
  -- the operators of the second copy
  have h3 (r : unitInterval) :
      (greenOperator R₂' (.const ℝ (lineMap a'.β₂ s'.β₂ (r : ℝ)))).IsInvertible := by
    have h4 (r : unitInterval) (g : SquarePaths S') : ‖adjoint R₂' g‖ ≤ (2 * K + 1) *
        ‖greenOperator (adjoint R₂') (.const ℝ (adjoint (lineMap a'.β₂ s'.β₂ (r : ℝ)))) g‖ :=
      norm_le_of_sum (R := R₁') (β := s'.β₁) (fun f => by
        have h5 := (h2 r).norm_le_snd 0 f
        rwa [CoupledEnd.path_zero] at h5) g
    have h5 := isInvertible_greenOperator_adjoint i₂'
    rw [adjointTerm_const] at h5
    have h6 := isInvertible_greenOperator_adjoint (isInvertible_of_isBelow
      (T := fun r : unitInterval => greenOperator (adjoint R₂')
        (.const ℝ (adjoint (lineMap a'.β₂ s'.β₂ (r : ℝ))))) (continuous_greenOperator_const
          continuous_const (by fun_prop)) (fun r => isBelow_greenOperator (h4 r)) (z₀ := 1)
            (by simpa using h5) r)
    rwa [ContinuousLinearMap.adjoint_adjoint, adjointTerm_const,
      ContinuousLinearMap.adjoint_adjoint] at h6
  have h4 (z : unitInterval) :
      (greenOperator R₂' (.const ℝ ((a'.joined s').terms z))).IsInvertible := by
    change (greenOperator R₂' (.const ℝ (Path.trans _ _ z))).IsInvertible
    rw [Path.trans_apply]
    split_ifs
    exacts [hi' _, h3 _]
  -- the ends on the way
  let φ (r z : unitInterval) : unitInterval := ⟨z * ((1 + r) / 2), by
    have := z.2.1
    have := r.2.1
    positivity, by nlinarith [z.2.1, z.2.2, r.2.1, r.2.2]⟩
  have hφ : Continuous fun y : unitInterval × unitInterval => φ y.1 y.2 := by fun_prop
  have hφ₁ (z : unitInterval) : φ 1 z = z := Subtype.ext (by simp [φ])
  have h5 (r : unitInterval) : (a'.joined s').terms (φ r 1) = lineMap a'.β₂ s'.β₂ (r : ℝ) :=
    (trans_half a'.terms _ _ _).2 (one_mul _)
  have h6 (z : unitInterval) : (a'.joined s').terms (φ 0 z) = a'.terms z :=
    (trans_half a'.terms _ _ _).1 (by simp [φ, div_eq_mul_inv])
  have h7 (r : unitInterval) : (a'.joined s').terms (φ r 0) = a'.start := by
    have e : φ r 0 = 0 := Subtype.ext (by simp [φ])
    rw [e]
    exact Path.source _
  let N (r : unitInterval) : MovedEnd H' S' :=
    { s' with
      β₂ := lineMap a'.β₂ s'.β₂ (r : ℝ)
      start := a'.start
      terms := ⟨⟨fun z => (a'.joined s').terms (φ r z), by fun_prop⟩, h7 r, h5 r⟩ }
  have h8 (r : unitInterval) := (h2 r).arePartnerPaths_moved (s := a) (s' := N r) hE.isComplexFor
    (e₁ ▸ i₁) hi i₁' fun z => h4 (φ r z)
  have hN₀ : ((N 0).path κ : unitInterval → _) = a'.path κ :=
    MovedEnd.path_congr (s := N 0) (s' := a') e₁'.symm h6 e₂'.symm e₃'.symm κ
  have hN₁ : ((N 1).path κ : unitInterval → _) = (a'.joined s').path κ :=
    MovedEnd.path_congr (s := N 1) (s' := a'.joined s') rfl
      (fun z => congrArg (a'.joined s').terms (hφ₁ z)) rfl rfl κ
  refine ⟨h4, hN₀ ▸ h8 0, hN₁ ▸ h8 1, ?_⟩
  rintro m p ⟨x, hx⟩ ⟨y, hy⟩ hp hq hq₀
  dsimp only at hq hq₀
  subst hq hq₀
  have h9 (r : unitInterval) : (N r).path κ 0 = β' m :=
    (((N r).path κ).source.trans (congrArg (termSum · (adjoint a'.start)) e₁'.symm)).trans
      ((a'.path κ).source.symm.trans hy)
  have h10 := hE.eq_of_moving_partner (q := fun r => (N r).path κ) (p := p)
    (continuous_movedEnd_path (s := N) (fun _ => rfl) ((a'.joined s').terms.continuous.comp hφ)
      continuous_const continuous_const κ) h9 fun r => hp ▸ h8 r
  simpa only [hN₀, hN₁] using h10.symm

end FurtherProofs.InstantonKnot
