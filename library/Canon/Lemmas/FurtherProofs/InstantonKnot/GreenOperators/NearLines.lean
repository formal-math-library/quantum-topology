/-
Signs of operators over a line which are near to those with a Green operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Reversed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NearClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Signs near a line

Let `S` be an operator over a line with the limits `x` and `y`. It may be glued with the constant
operator of `x` before it, or with that of `y` behind it, and the signs agree. So they do if all
operators move a little: the signs need not belong to a line any more.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.apply_const`: constant operators have the sign one.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_mul_eq_one`: **signs near a line**.
-/

open Set Filter
open scoped BoundedContinuousFunction

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {σ σ' : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
  {β : 𝓛 → H →L[ℝ] H} {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

omit [CompleteSpace H] in
/-- The constant operator with a given limit. -/
private theorem const_mem (β₀ : H →L[ℝ] H) :
    greenOperator R (.const ℝ β₀) ∈ greenOperators σ R β₀ β₀ :=
  ⟨_, tendsto_const_nhds, tendsto_const_nhds, rfl⟩

/-- **Constant operators** have the sign one. -/
theorem IsGreenLine.apply_const (h : IsGreenLine hσ R β τ) (s : 𝓛) :
    τ s s (withoutBorder (greenOperator R (.const ℝ (β s)))) = 1 := by
  have hi := isInvertible_withoutBorder (h.isInvertible s)
  have h0 : corner (withoutBorder (greenOperator R (.const ℝ (β s)))) ∈
    greenHull σ R (β s) (β s) := subset_hull _ (const_mem _)
  obtain ⟨ε, hε, e⟩ := h.multiplies 0 s s s _ _ h0 h0 hi hi
  obtain ⟨r, e, hr⟩ := (e.and (h.isGreen.isSplitting hσ 0 (const_mem (β s)) ε hε)).exists
  have h1 := e (greenOperator R (.const ℝ (β s))) h0 hr
  rw [glued_withoutBorder] at h1
  have h2 := (h.isSignedLine.orients s s).mul_self h0 hi
  simpa [h2] using h1

/-- **Degrees of limits.** -/
theorem IsGreenLine.exists_degree (h : IsGreenLine hσ R β τ) :
    ∃ d : 𝓛 → ZMod 2, ∀ s t, HasParity (greenHull σ R (β s) (β t)) (d s + d t) := by
  rcases isEmpty_or_nonempty 𝓛 with _ | ⟨⟨s₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim⟩
  let : TopologicalSpace 𝓛 := ⊥
  have : DiscreteTopology 𝓛 := ⟨rfl⟩
  obtain ⟨D, hD⟩ := h.isGreen.exists_isMoving hσ (continuous_const (y := β s₀))
    (continuous_of_discreteTopology (f := β)) (fun _ => h.isInvertible s₀) h.isInvertible
  obtain ⟨d, -, h1, -⟩ := InstantonKnot.exists_degree (fun r s t => (h.isGreen.isGlueing hσ 0
    (h.isInvertible r) (h.isInvertible s) (h.isInvertible t)).hull) hD.hull
  exact ⟨d, h1⟩

/-- Operators near two invertible ones are invertible, and so are their direct sums. -/
private theorem exists_norm_together_le {T : SquarePaths H →L[ℝ] SquarePaths H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)} (hT : T.IsInvertible)
    (hS : S.IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃T' S'⦄, ‖T' - T‖ ≤ δ → ‖S' - S‖ ≤ δ → T'.IsInvertible ∧ S'.IsInvertible ∧
      ‖together (withoutBorder T') S' - together (withoutBorder T) S‖ ≤ ε := by
  have h1 : Continuous fun z : (SquarePaths H →L[ℝ] SquarePaths H) ×
      (SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) =>
      together (withoutBorder z.1) z.2 := by
    unfold together beside withoutBorder
    exact continuous_const.clm_comp ((continuous_const.clm_comp (((continuous_fst.prod_mapL ℝ
      continuous_const).prod_mapL ℝ continuous_snd).clm_comp continuous_const)).clm_comp
        continuous_const)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 ((hT.eventually_nhds.prod_inl_nhds S).and
    ((hS.eventually_nhds.prod_inr_nhds T).and
      (Metric.tendsto_nhds.1 (h1.tendsto (T, S)) ε hε)))
  refine ⟨δ / 2, half_pos hδ, fun T' S' hT' hS' => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 (y := (T', S')) (by
    rw [dist_eq_norm]
    exact (max_le hT' hS').trans_lt (half_lt_self hδ))
  exact ⟨h3, h4, (dist_eq_norm _ _).symm.trans_le h5.le⟩

/-- **Signs near a line.** -/
theorem IsGreenLine.exists_mul_eq_one (h : IsGreenLine hσ R β τ) (hσ' : σ' * σ' = 1)
    (hσσ' : σ' = -σ) {x y : 𝓛} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ R (β x) (β y)) (iS : S.IsInvertible) (a a' : ℝ) :
    ∃ ε > 0, ∀ ⦃T T' S₁ S₂⦄, ‖T - greenOperator R (.const ℝ (β x))‖ ≤ ε →
      ‖T' - greenOperator R (.const ℝ (β y))‖ ≤ ε → ‖S₁ - S‖ ≤ ε → ‖S₂ - S‖ ≤ ε →
      ∀ ⦃𝒟 𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ ς s r⦄, IsGlueing atTop (timePieces hσ a) 𝒟 𝒟₁ 𝒟₂ →
      IsGlueing atTop (timePieces hσ' a') 𝒟 𝒟₃ 𝒟₄ → Orients 𝒟 ς → T ∈ 𝒟₁ → corner S₁ ∈ 𝒟₂ →
      T' ∈ 𝒟₃ → corner S₂ ∈ 𝒟₄ →
      HasGluedSign atTop (timePieces hσ a) 𝒟 ς (withoutBorder T) S₁ s →
      HasGluedSign atTop (timePieces hσ' a') 𝒟 ς (withoutBorder T') S₂ r → s * r = 1 := by
  obtain ⟨d, hd⟩ := h.exists_degree
  obtain ⟨τ', h', e'⟩ := h.exists_reversed hd (hσ' := hσ') hσσ'
  have ix := isInvertible_withoutBorder (h.isInvertible x)
  have iy := isInvertible_withoutBorder (h.isInvertible y)
  have mx := subset_hull _ (const_mem (σ := σ) (R := R) (β x))
  have my := subset_hull _ (const_mem (σ := σ') (R := R) (β y))
  have hc : greenHull σ' R (β y) (β x) = greenHull σ R (β x) (β y) := greenHull_neg hσσ'
  have gx : IsGlueing atTop (timePieces hσ a) (greenHull σ R (β x) (β y))
      (greenHull σ R (β x) (β x)) (greenHull σ R (β x) (β y)) :=
    (h.isGreen.isGlueing hσ a (h.isInvertible x) (h.isInvertible x) (h.isInvertible y)).hull
  have gy : IsGlueing atTop (timePieces hσ' a') (greenHull σ' R (β y) (β x))
      (greenHull σ' R (β y) (β y)) (greenHull σ' R (β y) (β x)) :=
    (h.isGreen.isGlueing hσ' a' (h.isInvertible y) (h.isInvertible y) (h.isInvertible x)).hull
  have h1 := h.multiplies a x x y (withoutBorder (greenOperator R (.const ℝ (β x)))) S mx hS ix iS
  have h2 : IsMultiple ((-1) ^ (d x * (d y + d x)).val) (greenHull σ' R (β y) (β x)) (τ' y x)
      (τ x y) := fun m n A hA iA => by
    rw [e' (hc ▸ hA) iA, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  rw [hc] at gy h2
  have h3 := h'.multiplies a' y y x
  rw [hc] at h3
  replace h3 := gy.multiplies_of_isMultiple h3 h2 (.refl _ _) h2 (one_mul 1)
    (neg_one_pow_mul_self _) (withoutBorder (greenOperator R (.const ℝ (β y)))) S my hS iy iS
  rw [h.apply_const] at h1
  rw [h'.apply_const, one_mul, neg_one_pow_mul_self] at h3
  have h4 := gx.hasGluedRelSign (S₁ := withoutBorder (greenOperator R (.const ℝ (β x))))
    (S₃ := withoutBorder (greenOperator R (.const ℝ (β y)))) gy (h.isSignedLine.orients x y) mx hS
      my hS ix iS iy iS h1 h3
  obtain ⟨ε, hε, e⟩ := (isExhausting_timePieces hσ a).exists_glued_rel_sign_eq
    (isExhausting_timePieces hσ' a') (isInvertible_together ix iS) (isInvertible_together iy iS)
  obtain ⟨δ, hδ, hx⟩ := exists_norm_together_le (h.isInvertible x) iS hε
  obtain ⟨δ', hδ', hy⟩ := exists_norm_together_le (h.isInvertible y) iS hε
  refine ⟨min δ δ', lt_min hδ hδ', fun T T' S₁ S₂ hT hT' hS₁ hS₂ 𝒟 𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ ς s r g g' hς m₁ m₂
    m₃ m₄ hs hr => ?_⟩
  obtain ⟨i₁, i₂, k⟩ := hx (hT.trans (min_le_left _ _)) (hS₁.trans (min_le_left _ _))
  obtain ⟨i₃, i₄, k'⟩ := hy (hT'.trans (min_le_right _ _)) (hS₂.trans (min_le_right _ _))
  have h5 := e k k' gx.whole g.whole h4 (g.hasGluedRelSign (S₁ := withoutBorder T)
    (S₃ := withoutBorder T') g' hς m₁ m₂ m₃ m₄ (isInvertible_withoutBorder i₁) i₂
      (isInvertible_withoutBorder i₃) i₄ hs hr)
  rw [← h5]
  have h6 := (h.isSignedLine.orients x y).mul_self hS iS
  simpa using h6

end FurtherProofs.InstantonKnot
