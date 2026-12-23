/-
Families of ends of coupled operators, and ends which turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticPairs

/-!
# Families of ends of coupled operators

The static limits of coupled operators, and the paths of terms which lead to them, may move. Then
the signs beside a partner do not change, provided that those of the beginnings do not jump. This is
so for an end which turns, if it stays near static limits with bounded inverses.

## Main results

* `FurtherProofs.InstantonKnot.continuous_movedEnd_path`: the paths of limits.
* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_movedEnds`: **signs of moving ends.**
* `FurtherProofs.InstantonKnot.ArePairSigns.exists_eq_of_turned`: **ends which turn.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set
open FloerAnalysis (fibreMul)
open private continuous_coupling from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u v

section Turns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {g c b b' : H →L[ℝ] H}

/-- Turns carry invertible operators to invertible ones. -/
theorem IsTurn.isInvertible_greenOperator (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (hb : g ∘L b = c + b' ∘L g) (hi : (greenOperator R (.const ℝ b)).IsInvertible) :
    (greenOperator R (.const ℝ b')).IsInvertible := by
  obtain ⟨U, hU⟩ := h.isInvertible_turnUnknowns
  have h1 := h.comp_greenOperator (b := .const ℝ b') (b' := .const ℝ b) fun _ => hb
  have h2 : greenOperator R (.const ℝ b') = (fibreMul volume 2 (.const ℝ g) ∘L
      greenOperator R (.const ℝ b)) ∘L U.symm.toContinuousLinearMap := by
    rw [h1, ← hU]
    exact ContinuousLinearMap.ext fun f => congrArg (greenOperator R (.const ℝ b'))
      (U.apply_symm_apply f).symm
  exact h2 ▸ (h.isInvertible_fibreMul.comp hi).comp ⟨U.symm, rfl⟩

end Turns

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The path of limits only depends on the terms and the couplings. -/
theorem MovedEnd.path_congr {s s' : MovedEnd H₁ H₂} (h₁ : s.β₁ = s'.β₁)
    (h₂ : ∀ z, s.terms z = s'.terms z) (hn : s.n = s'.n) (hn' : s.n' = s'.n') (κ : ℝ) :
    (s.path κ : unitInterval → _) = s'.path κ := by
  have h3 : s.β₂ = s'.β₂ := by simpa using h₂ 1
  funext z
  rw [MovedEnd.path, MovedEnd.path, Path.trans_apply, Path.trans_apply]
  split_ifs
  · change termSum s.β₁ (adjoint (s.terms _)) = termSum s'.β₁ (adjoint (s'.terms _))
    rw [h₁, h₂]
  · change s.toCoupledEnd.path κ _ = s'.toCoupledEnd.path κ _
    rw [CoupledEnd.path, CoupledEnd.path, h₁, h3, hn, hn']

/-- The paths of limits depend continuously on the terms and the couplings. -/
theorem continuous_movedEnd_path {W : Type*} [TopologicalSpace W] {s : W → MovedEnd H₁ H₂}
    {β : H₁ →L[ℝ] H₁} (h₁ : ∀ w, (s w).β₁ = β)
    (h₂ : Continuous fun y : W × unitInterval => (s y.1).terms y.2)
    (hn : Continuous fun w => (s w).n) (hn' : Continuous fun w => (s w).n') (κ : ℝ) :
    Continuous fun y : W × unitInterval => (s y.1).path κ y.2 := by
  have h3 : Continuous fun w => (s w).β₂ := by
    have h4 := h₂.comp (Continuous.prodMk_left (1 : unitInterval))
    exact h4.congr fun w => by simp
  refine Path.trans_continuous_family (fun w => (s w).uncoupled) ?_ (fun w => (s w).coupled κ) ?_
  · change Continuous fun y : W × unitInterval => termSum (s y.1).β₁ (adjoint ((s y.1).terms y.2))
    simp only [h₁]
    exact continuous_termSum continuous_const
      ((adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous.comp h₂)
  · change Continuous fun y : W × unitInterval => (s y.1).toCoupledEnd.path κ y.2
    simp only [CoupledEnd.path, h₁]
    have h4 := (adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous.comp h3
    exact ((continuous_termSum continuous_const h4).comp continuous_fst).add
      (((continuous_subtype_val.comp continuous_snd).mul continuous_const).smul
        ((continuous_coupling hn hn').comp continuous_fst))

section Families

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R' : PathOperator H'} {κ σ : ℝ} {hσ : σ * σ = 1}
  {𝓛 𝓜 : Type*} {β : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {β' : 𝓜 → H' →L[ℝ] H'}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')} {τ₀ τ' τ E}

/-- **Families of ends**: partners have the same signs if the signs do not jump while the beginnings
move. -/
theorem ArePairSigns.eq_of_movedEnds
    (h : ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C β β' τ₀ τ' τ E) {x x' : 𝓛}
    {q : LimitPath β'} {M : unitInterval → MovedEnd H₁ H₂} {β₁ : H₁ →L[ℝ] H₁}
    (h₁ : ∀ z, (M z).β₁ = β₁)
    (h₂ : Continuous fun y : unitInterval × unitInterval => (M y.1).terms y.2)
    (hn : Continuous fun z => (M z).n) (hn' : Continuous fun z => (M z).n')
    (hM : ∀ z, ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C ((M z).path κ) q.1.2)
    (hτ : IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum β₁ (adjoint (M z).start))
      (τ₀ x x')) {p p' : LimitPath β} (hp : p.1 = (x, ⇑((M 0).path κ)))
    (hp' : p'.1 = (x', ⇑((M 1).path κ))) : E p q = E p' q := by
  obtain ⟨_, h3⟩ := p
  obtain ⟨_, h3'⟩ := p'
  subst hp hp'
  have h4 (z : unitInterval) : (M z).path κ 0 = termSum β₁ (adjoint (M z).start) :=
    ((M z).path κ).source.trans (by rw [h₁])
  exact h.eq_of_arePartnerPaths (p := fun z => (M z).path κ)
    (continuous_movedEnd_path h₁ h₂ hn hn' κ) h3 h3' hM (by simpa only [h4] using hτ)

end Families

/-- **Ends which turn.** The end `s` is the end `a`, turned by the last map of the family `g`, with
other couplings. If `a` stays near static limits with bounded inverses while it turns, then both
ends have the same signs. -/
theorem ArePairSigns.exists_eq_of_turned {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type v} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R' : PathOperator H'} {κ σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
    {β : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {β' : 𝓜 → H' →L[ℝ] H'} {τ₀ τ' τ}
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')} {E}
    {x x' : 𝓛} {q : LimitPath β'} {s a : MovedEnd H₁ H₂} {β₂ : H₂ →L[ℝ] H₂}
    {g c b : unitInterval → H₂ →L[ℝ] H₂},
    ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C β β' τ₀ τ' τ E → ‖J‖ ≤ K → 0 < κ →
    Continuous q.1.2 → (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
    -- bounded inverses, and an end near them
    (∀ θ ∈ Icc (0 : ℝ) 1, IsBoundedEnd K R₁ R₂ R' J C κ { a with
      β₂ := β₂, n := a.n + θ • (s.n - a.n), n' := a.n' + θ • (s.n' - a.n') } (q.1.2 1)) →
    (∀ z, (greenOperator R₂ (.const ℝ (a.terms z))).IsInvertible) →
    -- the turns
    Continuous g → Continuous b → g 0 = .id ℝ H₂ → b 0 = a.start →
    (∀ z, IsTurn R₂ (.const ℝ (g z)) (.const ℝ (c z))) →
    (∀ z, g z ∘L a.start = c z + b z ∘L g z) →
    (∀ z b, g z ∘L a.β₂ = c z + b ∘L g z →
      IsSmallTerm ε R₂ (β₂.compLpL 2 volume) ((b - β₂).compLpL 2 volume)) →
    -- the turned end
    s.β₁ = a.β₁ → (∀ z, g 1 ∘L a.terms z = c 1 + s.terms z ∘L g 1) →
    -- the signs of the beginnings
    IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum a.β₁ (adjoint (b z))) (τ₀ x x') →
      s.start = b 1 ∧ ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) q.1.2 ∧
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (a.path κ) q.1.2 ∧
      ∀ p p' : LimitPath β, p.1 = (x', ⇑(s.path κ)) → p'.1 = (x, ⇑(a.path κ)) →
        E p q = E p' q := by
  obtain ⟨ε, hε, h2⟩ := exists_isLinearEnd_of_isSmallTerm.{u, v} hK
  refine ⟨ε, hε, ?_⟩
  intro H₁ H₂ _ _ _ _ _ _ H' _ _ _ R₁ R₂ R' κ σ hσ 𝓛 𝓜 β β' τ₀ τ' τ J C E x x' q s a β₂ g c b h
    hJ hκ hq hqi ha hai hg hbc hg0 hb0 ht hb hsmall hs₁ hsa hτ
  have hc : Continuous c := by
    rw [funext fun z => eq_sub_of_add_eq (hb z).symm]
    exact (hg.clm_comp continuous_const).sub (hbc.clm_comp hg)
  have hc0 : c 0 = 0 := by
    have h3 := hb 0
    rw [hg0, hb0] at h3
    exact add_eq_right.1 h3.symm
  -- the terms which the turns carry along
  let T (z : unitInterval) (b : H₂ →L[ℝ] H₂) : H₂ →L[ℝ] H₂ := (g z ∘L b - c z) ∘L (g z).inverse
  have hT (z : unitInterval) (b : H₂ →L[ℝ] H₂) : g z ∘L b = c z + T z b ∘L g z := by
    refine ContinuousLinearMap.ext fun x => ?_
    change g z (b x) = c z x + (g z (b ((g z).inverse (g z x))) - c z ((g z).inverse (g z x)))
    rw [(ht z).isInvertible.inverse_apply_self, add_sub_cancel]
  have hT' {z : unitInterval} {b b' : H₂ →L[ℝ] H₂} (h : g z ∘L b = c z + b' ∘L g z) :
      T z b = b' := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (g z ∘L b - c z) ((g z).inverse x) = b' x
    rw [h, add_sub_cancel_left]
    exact congrArg b' ((ht z).isInvertible.self_apply_inverse x)
  have hTc : Continuous fun y : unitInterval × (H₂ →L[ℝ] H₂) => T y.1 y.2 := by
    have h3 : Continuous fun z => (g z).inverse := continuous_iff_continuousAt.2 fun z =>
      ((ht z).isInvertible.contDiffAt_map_inverse (n := 0)).continuousAt.comp hg.continuousAt
    exact (((hg.comp continuous_fst).clm_comp continuous_snd).sub (hc.comp continuous_fst)).clm_comp
      (h3.comp continuous_fst)
  let M (z : unitInterval) : MovedEnd H₁ H₂ :=
    { β₁ := a.β₁
      β₂ := T z a.β₂
      n := a.n + (z : ℝ) • (s.n - a.n)
      n' := a.n' + (z : ℝ) • (s.n' - a.n')
      start := T z a.start
      terms := a.terms.map (f := T z) (hTc.comp (.prodMk_right z)) }
  have hM₀ : ((M 0).path κ : unitInterval → _) = a.path κ := by
    refine MovedEnd.path_congr (s := M 0) (s' := a) rfl (fun z => hT' ?_) ?_ ?_ κ
    · simp [hg0, hc0]
    · simp [M]
    · simp [M]
  have hM₁ : ((M 1).path κ : unitInterval → _) = s.path κ := by
    refine MovedEnd.path_congr (s := M 1) (s' := s) hs₁.symm (fun z => hT' (hsa z)) ?_ ?_ κ <;>
      simp [M]
  have hM (z : unitInterval) :
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C ((M z).path κ) q.1.2 := by
    have h3 := h2 h.isComplexFor hJ hκ (hqi 1) (ha z z.2) (hsmall z _ (hT z _)) 1 (by simp)
    refine IsLinearEnd.arePartnerPaths_moved ?_ hκ (ha z z.2).isInvertible_fst (fun w => ?_) hq hqi
    · simp only [one_smul, add_sub_cancel] at h3
      exact h3.2
    · exact (ht z).isInvertible_greenOperator (hT z _) (hai w)
  refine ⟨?_, hM₁ ▸ hM 1, hM₀ ▸ hM 0, fun p p' hp hp' => ?_⟩
  · have h3 := hT' (hsa 0)
    rw [a.terms.source, s.terms.source, hT' (hb 1)] at h3
    exact h3.symm
  have hn (n n' : H₁ →L[ℝ] H₂) : Continuous fun z : unitInterval => n + (z : ℝ) • (n' - n) := by
    fun_prop
  exact (h.eq_of_movedEnds (M := M) (fun _ => rfl)
    (hTc.comp (continuous_fst.prodMk (a.terms.continuous.comp continuous_snd))) (hn a.n s.n)
      (hn a.n' s.n') hM (by simpa only [M, hT' (hb _)] using hτ) (by rw [hp', hM₀])
        (by rw [hp, hM₁])).symm

end FurtherProofs.InstantonKnot
