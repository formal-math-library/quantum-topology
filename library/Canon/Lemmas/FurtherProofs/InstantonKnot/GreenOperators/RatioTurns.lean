/-
Turns of the values of paths and the ratio of coherent signs and complex ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing

/-!
# Ratios of signs along turned paths of limits

The limits of operators over a line move along paths to complex linear limits, and the ratio of
coherent signs and complex ones is a product of two numbers, which belong to the paths.  A turn of
the values which commutes with the complex structure and keeps the coherent signs changes all these
numbers by the same sign.

## Main result

* `FurtherProofs.InstantonKnot.IsTurn.exists_forall_eq_mul`: **one sign for all paths.**
-/

open Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : PathOperator H} {σ : ℝ} {J C g c : H →L[ℝ] H}

/-- The ratio of coherent signs and complex ones is the same for turned paths of limits. -/
private theorem IsPathRatio.eq_of_isTurn (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hR : Function.Injective R) (hJ : IsComplexFor R J C) (hgJ : J ∘L g = g ∘L J)
    {p₀ p₁ p₀' p₁' : unitInterval → H →L[ℝ] H} (h₀ : conjugateTerm J C (p₀ 1) = p₀ 1)
    (h₁ : conjugateTerm J C (p₁ 1) = p₁ 1) (hp₀ : ∀ z, g ∘L p₀ z = c + p₀' z ∘L g)
    (hp₁ : ∀ z, g ∘L p₁ z = c + p₁' z ∘L g) {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)}
    (hτ : ∀ {m n : ℕ} {T T' : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
      corner T ∈ greenHull σ R (p₀ 0) (p₁ 0) → T.IsInvertible →
      (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
        T' ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _) → τ' T' = τ T)
    {k k' : ℤ} (h : IsPathRatio σ R J C p₀ p₁ τ k) (h' : IsPathRatio σ R J C p₀' p₁' τ' k') :
    k' = k := by
  obtain ⟨D, ς, hD, h1, h2⟩ := h
  obtain ⟨D', ς', hD', h1', h2'⟩ := h'
  have hc : fibreMul volume 2 (.const ℝ g) = g.compLpL 2 (volume : Measure ℝ) :=
    ContinuousLinearMap.ext (fibreMul_const g)
  obtain ⟨u, hu⟩ := hg.isInvertible_turnUnknowns
  obtain ⟨e, he⟩ := hg.isInvertible_fibreMul
  rw [hc] at he
  have hmem (z) {T : PathOperator H} (hT : T ∈ greenHull σ R (p₀ z) (p₁ z)) :
      e.toContinuousLinearMap ∘L T ∘L u.symm.toContinuousLinearMap ∈
        greenHull σ R (p₀' z) (p₁' z) := by
    refine hg.comp_mem_greenHull (hp₀ z) (hp₁ z) hT ?_
    rw [← he, ← hu]
    exact ContinuousLinearMap.ext fun f => by simp
  have hu' (f : SquarePaths H) : R (u f) = g.compLpL 2 volume (R f) :=
    ((congrArg R (DFunLike.congr_fun hu f)).trans (hg.apply_turnUnknowns f)).trans
      (DFunLike.congr_fun hc (R f))
  have he' (f : SquarePaths H) : e f = g.compLpL 2 volume f := DFunLike.congr_fun he f
  have heJ (f : SquarePaths H) : e (J.compLpL 2 volume f) = J.compLpL 2 volume (e f) := by
    rw [he', he', compLpL_compLpL, compLpL_compLpL, hgJ]
  have huJ (f : SquarePaths H) : u (onUnknowns R J C f) = onUnknowns R J C (u f) := hR <| by
    rw [hu', hJ.apply_onUnknowns, hJ.apply_onUnknowns, hu', ← he', heJ, he']
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨s, hs, h3⟩ := hD.exists_isMultiple_carried hD' (e := id) (a := u) (b := fun _ => e)
    (fun z T => hmem z) fun z₀ z₁ => by
      obtain ⟨γ⟩ := PathConnectedSpace.joined z₀ z₁
      exact ⟨γ.extend, γ.continuous_extend, γ.continuous_extend, continuous_const, γ.extend_zero,
        γ.extend_one⟩
  have h4 {z} {m n : ℕ} {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
      (hS : corner S ∈ greenHull σ R (p₀ z) (p₁ z)) :
      corner (carried u e S) ∈ greenHull σ R (p₀' z) (p₁' z) := by
    rw [corner_carried]
    exact hmem z hS
  obtain ⟨m, n, S, hS, i⟩ := (hD.isOperatorClass 0).exists_isInvertible
  obtain ⟨m', n', T, hT, j⟩ := (hD.isOperatorClass 1).exists_isInvertible
  have h5 : ς 0 S = 1 * τ S := h1 S hS i
  have h6 : ς' 0 (carried u e S) = 1 * τ' (carried u e S) := h1' _ (h4 hS) (isInvertible_carried i)
  have h7 : ς' 0 (carried u e S) = s * ς 0 S := h3 0 S hS i
  have h8 : τ' (carried u e S) = τ S := hτ hS i <| by
    rw [← he, ← hu]
    exact ContinuousLinearMap.ext fun f => congrArg
      (e.toContinuousLinearMap.prodMap (.id ℝ _) <| S ·) (Prod.ext (u.symm_apply_apply f.1).symm rfl)
  have h9 : ς 1 T = k * complexSigns (onUnknowns R J C) (J.compLpL 2 volume) T := h2 T hT j
  have h10 := h2' _ (h4 hT) (isInvertible_carried j)
  have h11 : ς' 1 (carried u e T) = s * ς 1 T := h3 1 T hT j
  have hlin {K : PathOperator H} (hK : K ∈ greenHull σ R (p₀ 1) (p₁ 1)) :
      PropertyP.IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) K := by
    have i1 := hJ.neg_comp_comp_mem_greenHull hK
    rw [h₀, h₁] at i1
    have i2 := (hD.isOperatorClass 1).sub_mem hK i1
    obtain ⟨Y, hY⟩ : ∃ Y : PathOperator H, Y = (-1 / 2 : ℝ) •
      (-(J.compLpL 2 volume ∘L K ∘L onUnknowns R J C) - K) := ⟨_, rfl⟩
    have i3 (f : SquarePaths H) : onUnknowns R J C (onUnknowns R J C f) = -f :=
      hJ.onUnknowns_onUnknowns f
    have i4 (f : SquarePaths H) : J.compLpL 2 volume (J.compLpL 2 volume f) = -f :=
      hJ.apply_apply f
    have i5 : (K - Y) ∘L onUnknowns R J C - J.compLpL 2 volume ∘L (K - Y) = 0 := by
      rw [hY]
      refine ContinuousLinearMap.ext fun f => ?_
      change K (onUnknowns R J C f) - (-1 / 2 : ℝ) •
          (-J.compLpL 2 volume (K (onUnknowns R J C (onUnknowns R J C f))) -
            K (onUnknowns R J C f)) -
        J.compLpL 2 volume (K f - (-1 / 2 : ℝ) •
          (-J.compLpL 2 volume (K (onUnknowns R J C f)) - K f)) = 0
      simp only [map_sub, map_neg, map_smul, i3, i4]
      module
    have i6 : PropertyP.IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) (K - Y) := by
      rw [PropertyP.IsAlmostComplex, i5]
      exact zero_mem _
    refine i6.of_sub_mem ?_
    rw [sub_sub_cancel, hY]
    exact Submodule.smul_mem _ _ i2
  have h12 : complexSigns (onUnknowns R J C) (J.compLpL 2 volume) (carried u e T) =
      1 * complexSigns (onUnknowns R J C) (J.compLpL 2 volume) T :=
    isMultiple_complexSigns (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) huJ heJ (fun T hT => hlin hT) T hT j
  have h13 := (hD.orients 0).mul_self hS i
  have h14 := (hD.orients 1).mul_self hT j
  have h15 : s = 1 := by
    rw [h6, h8, h5] at h7
    rw [h5] at h13
    linear_combination -τ S * h7 + (1 - s) * h13
  rw [h11, h12, h9, one_mul, h15, one_mul] at h10
  refine (mul_right_cancel₀ (fun h => ?_) h10).symm
  rw [h9, h, mul_zero, mul_zero] at h14
  exact zero_ne_one h14

/-- **A turn changes the numbers of all paths by one sign** if it keeps the coherent signs and
commutes with the complex structure. -/
theorem IsTurn.exists_forall_eq_mul (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hR : Function.Injective R) (hJ : IsComplexFor R J C) (hgJ : J ∘L g = g ∘L J) {𝓛 : Type*}
    {p p' : 𝓛 → unitInterval → H →L[ℝ] H} (h1 : ∀ s, conjugateTerm J C (p s 1) = p s 1)
    (hp : ∀ s z, g ∘L p s z = c + p' s z ∘L g)
    {τ τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hτ : ∀ {s t} {m n : ℕ} {T T' : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
      corner T ∈ greenHull σ R (p s 0) (p t 0) → T.IsInvertible →
      (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
        T' ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _) → τ' s t T' = τ s t T)
    {ρ ρ' : 𝓛 → ℤ} (hρ : ∀ s, ρ s * ρ s = 1) (hρ' : ∀ s, ρ' s * ρ' s = 1)
    (h : ∀ s t, IsPathRatio σ R J C (p s) (p t) (τ s t) (ρ s * ρ t))
    (h' : ∀ s t, IsPathRatio σ R J C (p' s) (p' t) (τ' s t) (ρ' s * ρ' t)) :
    ∃ χ : ℤ, χ * χ = 1 ∧ ∀ s, ρ' s = χ * ρ s := by
  have h2 (s t : 𝓛) : ρ' s * ρ' t = ρ s * ρ t :=
    (h s t).eq_of_isTurn hg hR hJ hgJ (h1 s) (h1 t) (hp s) (hp t) hτ (h' s t)
  rcases isEmpty_or_nonempty 𝓛 with h3 | ⟨⟨r⟩⟩
  · exact ⟨1, one_mul 1, h3.elim⟩
  refine ⟨ρ' r * ρ r, by linear_combination ρ r * ρ r * hρ' r + hρ r, fun s => ?_⟩
  linear_combination ρ' r * h2 r s - ρ' s * hρ' r

end FurtherProofs.InstantonKnot
