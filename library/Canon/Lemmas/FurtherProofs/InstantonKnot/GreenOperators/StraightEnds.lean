/-
Ends of coupled operators whose terms move straight on.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedFamilies

/-!
# Ends whose terms move straight on

The terms of a coupled operator follow a path before the coupling is switched on.  If a part of this
path is straight, then the terms may stay at the beginning of this part, and the path behind it may
move to another one which begins there.  The signs beside a partner do not change.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_eq_of_straight`
-/

open MeasureTheory Set
open AffineMap (lineMap lineMap_apply_module')
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u v

/-- A path with a straight part moves to a path which begins with this part. -/
private theorem exists_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d d' : E}
    {p : Path c b} {p' : Path b d} {γ : Path a d'} {h : unitInterval} (hh : (h : ℝ) = 1 / 2)
    (hp : ∀ z, h ≤ z → p z = lineMap a b (2 * z - 1 : ℝ)) :
    ∃ T : unitInterval × unitInterval → E, Continuous T ∧ (∀ z, T (0, z) = p.trans p' z) ∧
      (∀ z, T (1, z) = γ z) ∧ (∀ l, T (l, 0) = p (min l h)) ∧
      (∀ l, ∃ θ ∈ Icc (0 : ℝ) 1, T (l, 1) = d + θ • (d' - d)) ∧
      ∀ l z, (∃ w, T (l, z) = p.trans p' w) ∨
        ∃ w, ∃ r ∈ Icc (0 : ℝ) 1, T (l, z) = lineMap (p' w) (γ w) r := by
  let S := (p.trans p').extend
  let G := γ.extend
  let P := p'.extend
  let F (w r : ℝ) : E := G w + r • (P w - G w)
  let r (z : ℝ) : ℝ := max 0 (min 1 (4 * z - 1))
  let m (l : ℝ) : ℝ := max 0 (2 * l - 1)
  have hr (z : ℝ) : r z ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hF (z : ℝ) (hz : z ≤ 1 / 4) : F (2 * z - 1) (r z) = a := by
    have h1 : r z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [F, h1, zero_smul, add_zero, G]
    exact γ.extend_of_le_zero (by linarith)
  have hS (z : ℝ) (hz : z ∈ Icc (1 / 4 : ℝ) 1) : S z = F (2 * z - 1) (r z) := by
    rcases le_total z (1 / 2) with h1 | h1
    · have h2 : r z = 4 * z - 1 := by
        simp only [r]
        rw [min_eq_right (by linarith), max_eq_right (by linarith [hz.1])]
      have h3 : S z = p.extend (2 * z) := Path.extend_trans_of_le_half _ _ h1
      rw [h3, p.extend_apply ⟨by linarith [hz.1], by linarith⟩, hp, lineMap_apply_module']
      · simp only [F, h2, G, P, γ.extend_of_le_zero (by linarith : 2 * z - 1 ≤ 0),
          p'.extend_of_le_zero (by linarith : 2 * z - 1 ≤ 0)]
        module
      · rw [← Subtype.coe_le_coe, hh]
        change 1 / 2 ≤ 2 * z
        linarith [hz.1]
    · have h2 : r z = 1 := by
        simp only [r]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have h3 : S z = P (2 * z - 1) := Path.extend_trans_of_half_le _ _ h1
      rw [h3]
      simp only [F, h2, one_smul, add_sub_cancel]
  let T (l z : ℝ) : E := S (max z (min (l / 2) (1 / 4))) +
    (F ((1 - m l) * (2 * z - 1) + m l * z) ((1 - m l) * r z) - F (2 * z - 1) (r z))
  have h1 (l z : ℝ) (hl : l ≤ 1 / 2) : T l z = S (max z (l / 2)) := by
    have h2 : m l = 0 := max_eq_left (by linarith)
    simp only [T, h2, sub_zero, one_mul, zero_mul, add_zero, sub_self]
    rw [min_eq_left (by linarith)]
  have h2 (l z : ℝ) (hl : 1 / 2 ≤ l) (hz : z ∈ Icc (0 : ℝ) 1) :
      T l z = F ((1 - m l) * (2 * z - 1) + m l * z) ((1 - m l) * r z) := by
    have h3 : S (max z (min (l / 2) (1 / 4))) = F (2 * z - 1) (r z) := by
      rw [min_eq_right (by linarith)]
      rcases le_total z (1 / 4) with h4 | h4
      · rw [max_eq_right h4, hF z h4, hS _ (by norm_num), hF _ le_rfl]
      · rw [max_eq_left h4, hS z ⟨h4, hz.2⟩]
    simp only [T, h3, add_sub_cancel]
  have hm (l : unitInterval) : m l ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [l.2.2])⟩
  have h3 (l : ℝ) (hl : 1 / 2 ≤ l) : m l = 2 * l - 1 := max_eq_right (by linarith)
  refine ⟨fun x => T x.1 x.2, ?_, fun z => ?_, fun z => ?_, fun l => ?_, fun l => ?_,
    fun l z => ?_⟩
  · have e1 := (p.trans p').continuous_extend
    have e2 := γ.continuous_extend
    have e3 := p'.continuous_extend
    simp only [T, F, S, G, P, r, m]
    fun_prop
  · have e1 := h1 0 z (by norm_num)
    rw [zero_div, max_eq_left z.2.1] at e1
    exact e1.trans ((p.trans p').extend_extends' z)
  · have e1 := h2 1 z (by norm_num) z.2
    have e2 : m 1 = 1 := by rw [h3 1 (by norm_num)]; norm_num
    rw [e2, sub_self, zero_mul, zero_mul, zero_add, one_mul] at e1
    simp only [F, zero_smul, add_zero] at e1
    exact e1.trans (γ.extend_extends' z)
  · rcases le_total (l : ℝ) (1 / 2) with e1 | e1
    · have e2 := h1 l 0 e1
      rw [max_eq_right (by linarith [l.2.1])] at e2
      refine e2.trans ((Path.extend_trans_of_le_half _ _ (by linarith)).trans ?_)
      rw [mul_div_cancel₀ _ two_ne_zero, Path.extend_extends', min_eq_left (by
        rwa [← Subtype.coe_le_coe, hh])]
    · have e2 : r 0 = 0 := max_eq_left ((min_le_right _ _).trans (by norm_num))
      refine (h2 l 0 e1 (by simp)).trans ?_
      rw [min_eq_right (by rwa [← Subtype.coe_le_coe, hh]), hp h le_rfl, hh, e2, mul_zero (1 - m l),
        mul_one_div_cancel two_ne_zero, sub_self, AffineMap.lineMap_apply_zero]
      change G _ + (0 : ℝ) • _ = a
      rw [zero_smul, add_zero]
      exact γ.extend_of_le_zero (by linarith [(hm l).2])
  · refine ⟨m l, hm l, ?_⟩
    rcases le_total (l : ℝ) (1 / 2) with e1 | e1
    · have e2 : m l = 0 := max_eq_left (by linarith)
      refine (h1 l 1 e1).trans ?_
      rw [e2, zero_smul, add_zero, max_eq_left (by linarith)]
      exact Path.extend_one _
    · have e2 : r 1 = 1 := by
        simp only [r]
        norm_num
      refine (h2 l 1 e1 (by simp)).trans ?_
      have e3 : (1 - m l) * (2 * 1 - 1) + m l * 1 = 1 := by ring
      simp only [F, e2, e3, G, P, Path.extend_one]
      module
  · rcases le_total (l : ℝ) (1 / 2) with e1 | e1
    · refine .inl ⟨max z ⟨l / 2, by linarith [l.2.1], by linarith⟩, (h1 l z e1).trans ?_⟩
      exact (p.trans p').extend_extends' (max z ⟨l / 2, _⟩)
    · have e2 : (1 - m l) * r z ∈ Icc 0 1 := ⟨mul_nonneg (by linarith [(hm l).2]) (hr z).1,
        mul_le_one₀ (by linarith [(hm l).1]) (hr z).1 (hr z).2⟩
      refine .inr ⟨projIcc 0 1 zero_le_one ((1 - m l) * (2 * z - 1) + m l * z), 1 - (1 - m l) * r z,
        ⟨by linarith [e2.2], by linarith [e2.1]⟩, (h2 l z e1 z.2).trans ?_⟩
      change γ _ + _ • (p' _ - γ _) = _
      rw [lineMap_apply_module']
      module

/-- **Ends whose terms move straight on.** The terms of the end `s` follow the path `p`, which is
straight behind the parameter `h`, and then `p'`. The terms of `s₁` begin at the term of `p` at `h`.
If the last terms of both ends differ by a small term, then both have the same signs. -/
theorem ArePairSigns.exists_eq_of_straight {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type v} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R' : PathOperator H'} {κ σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
    {β : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {β' : 𝓜 → H' →L[ℝ] H'} {τ₀ τ' τ}
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')} {E}
    {x x' : 𝓛} {q : LimitPath β'} {s s₁ : MovedEnd H₁ H₂} {b : H₂ →L[ℝ] H₂} {p : Path s.start b}
    {p' : Path b s.β₂} {h : unitInterval},
    ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C β β' τ₀ τ' τ E → ‖J‖ ≤ K → 0 < κ →
    Continuous q.1.2 → (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
    -- the end `s`
    IsBoundedEnd K R₁ R₂ R' J C κ s.toCoupledEnd (q.1.2 1) → s.terms = p.trans p' →
    (∀ z, (greenOperator R₂ (.const ℝ (s.terms z))).IsInvertible) → (h : ℝ) = 1 / 2 →
    (∀ z, h ≤ z → p z = lineMap s₁.start b (2 * z - 1 : ℝ)) →
    -- the end `s₁`
    s₁.β₁ = s.β₁ → s₁.n = s.n → s₁.n' = s.n' →
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ z,
      (greenOperator R₂ (.const ℝ (lineMap (p' z) (s₁.terms z) r))).IsInvertible) →
    IsSmallTerm ε R₂ (s.β₂.compLpL 2 volume) ((s₁.β₂ - s.β₂).compLpL 2 volume) →
    -- the signs of the beginnings
    IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum s.β₁ (adjoint (p (min z h))))
      (τ₀ x x') →
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) q.1.2 ∧
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s₁.path κ) q.1.2 ∧
      ∀ p p' : LimitPath β, p.1 = (x, ⇑(s.path κ)) → p'.1 = (x', ⇑(s₁.path κ)) →
        E p q = E p' q := by
  obtain ⟨ε, hε, h2⟩ := exists_isLinearEnd_of_isSmallTerm.{u, v} hK
  refine ⟨ε, hε, ?_⟩
  intro H₁ H₂ _ _ _ _ _ _ H' _ _ _ R₁ R₂ R' κ σ hσ 𝓛 𝓜 β β' τ₀ τ' τ J C E x x' q s s₁ b p p' h
    hE hJ hκ hq hqi hs hp hi hh hph hβ hn hn' hi' hsmall hτ
  obtain ⟨T, hT, hT₀, hT₁, hT₂, hT₃, hT₄⟩ := exists_family (p' := p') (γ := s₁.terms) hh hph
  let M (l : unitInterval) : MovedEnd H₁ H₂ :=
    { s.toCoupledEnd with
      β₂ := T (l, 1)
      start := T (l, 0)
      terms := ⟨⟨fun z => T (l, z), hT.comp (Continuous.prodMk_right l)⟩, rfl, rfl⟩ }
  have hM₀ : ((M 0).path κ : unitInterval → _) = s.path κ :=
    MovedEnd.path_congr (s := M 0) (s' := s) rfl
      (fun z => (hT₀ z).trans (DFunLike.congr_fun hp z).symm) rfl rfl κ
  have hM₁ : ((M 1).path κ : unitInterval → _) = s₁.path κ :=
    MovedEnd.path_congr (s := M 1) (s' := s₁) hβ.symm hT₁ hn.symm hn'.symm κ
  have hM (l : unitInterval) :
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C ((M l).path κ) q.1.2 := by
    obtain ⟨θ, hθ, h3⟩ := hT₃ l
    have h4 := h2 hE.isComplexFor hJ hκ (hqi 1) hs hsmall θ hθ
    refine IsLinearEnd.arePartnerPaths_moved ?_ hκ hs.isInvertible_fst (fun z => ?_) hq hqi
    · rw [← h3] at h4
      exact h4.2
    · rcases hT₄ l z with ⟨w, h5⟩ | ⟨w, r, hr, h5⟩
      · exact (congrArg (fun b => (greenOperator R₂ (.const ℝ b)).IsInvertible)
          (h5.trans (DFunLike.congr_fun hp w).symm)).mpr (hi w)
      · exact (congrArg (fun b => (greenOperator R₂ (.const ℝ b)).IsInvertible) h5).mpr (hi' r hr w)
  refine ⟨hM₀ ▸ hM 0, hM₁ ▸ hM 1, fun y y' hy hy' => ?_⟩
  exact hE.eq_of_movedEnds (M := M) (fun _ => rfl) hT continuous_const continuous_const hM
    (by simpa only [M, hT₂] using hτ) (by rw [hy, hM₀]) (by rw [hy', hM₁])

end FurtherProofs.InstantonKnot
