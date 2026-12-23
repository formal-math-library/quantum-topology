/-
Terms of equations with a coupling on the way to their complex linear part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ColumnBounds

/-!
# Couplings which become complex linear

An equation with a coupling becomes complex linear beside a static one. We collect the terms which
arise on the way, and deduce that the equation stays bounded below.

## Main definition

* `FurtherProofs.InstantonKnot.HasLinearTerms`: the terms of the equation.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_le_linearised_add`: **equations with a coupling** stay
  bounded below.
-/

open ContinuousLinearMap MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The values of an equation with a coupling `E`. -/
private theorem norm_values_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q E : X →L[ℝ] X} {κ C r : ℝ} {q u d : X} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hr : r ∈ Icc (0 : ℝ) 1)
    (hQ : ‖Q‖ ≤ 1) (hQE : ‖Q ∘L E‖ ≤ C) (hE : ‖E q‖ ≤ C * (‖q‖ + ‖Q u‖)) (hd : ‖d‖ ≤ C * ‖q‖) :
    ‖u‖ ≤ (1 + κ * C) * (1 + C + κ * C) * (‖q‖ + ‖u - r • d + κ • E q‖) := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - r • d + κ • E q := ⟨_, rfl⟩
  have hu : u = p + r • d - κ • E q := by rw [hp]; abel
  have hrd : ‖r • d‖ ≤ C * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) hr.2).trans hd
  have hpd : ‖p + r • d‖ ≤ ‖p‖ + C * ‖q‖ := (norm_add_le _ _).trans (by gcongr)
  have h1 : ‖Q u‖ ≤ ‖p‖ + C * ‖q‖ + κ * (C * ‖q‖) := by
    rw [hu, map_sub, map_smul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (Q.le_of_opNorm_le hQ _).trans ((one_mul _).trans_le hpd)
    · rw [norm_smul, Real.norm_of_nonneg hκ]
      gcongr
      exact (Q ∘L E).le_of_opNorm_le hQE q
  have h2 : ‖u‖ ≤ ‖p‖ + C * ‖q‖ + κ * (C * (‖q‖ + ‖Q u‖)) := by
    conv_lhs => rw [hu]
    refine (norm_sub_le _ _).trans (add_le_add hpd ?_)
    rw [norm_smul, Real.norm_of_nonneg hκ]
    gcongr
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hC)
  rw [← hp]
  have hk := mul_nonneg hκ hC
  have n1 := norm_nonneg p
  have n2 := norm_nonneg q
  linarith [mul_nonneg hC n1, mul_nonneg hk n1, mul_nonneg hk n2, mul_nonneg (mul_nonneg hk hC) n1,
    mul_nonneg (mul_nonneg hk hk) n1]

/-- Products with the solutions of the adjoint equations. -/
private theorem abs_inner_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {E : X →L[ℝ] X} {κ C r : ℝ} {q u d p v : X} (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ⟪u, p⟫ = ⟪q, v⟫) (hd : ‖d‖ ≤ C * ‖q‖) :
    |⟪u - r • d + κ • E q, p⟫ - ⟪q, v + κ • adjoint E p⟫| ≤ C * (‖q‖ * ‖p‖) := by
  have h1 : ⟪u - r • d + κ • E q, p⟫ - ⟪q, v + κ • adjoint E p⟫ = -(r * ⟪d, p⟫) := by
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_right, real_inner_smul_right, adjoint_inner_right E, h]
    ring
  rw [h1, abs_neg, abs_mul, abs_of_nonneg hr.1, ← mul_assoc]
  refine (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ((abs_real_inner_le_norm _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

/-- The values of the adjoint equations with a coupling. -/
private theorem norm_add_norm_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {Q E : X →L[ℝ] X} {κ C : ℝ} {p v : X} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hQ : ‖Q‖ ≤ 1) (hEQ : ‖adjoint E - Q ∘L adjoint E‖ ≤ C) :
    ‖p‖ + ‖v - Q v‖ ≤ (2 + κ * C) * (‖p‖ + ‖v + κ • adjoint E p‖) := by
  obtain ⟨w, hw⟩ : ∃ w, w = v + κ • adjoint E p := ⟨_, rfl⟩
  have h1 : v - Q v = w - Q w - κ • (adjoint E - Q ∘L adjoint E) p := by
    rw [hw, map_add, map_smul]
    change _ = v + κ • adjoint E p - (Q v + κ • Q (adjoint E p)) -
      κ • (adjoint E p - Q (adjoint E p))
    module
  have h2 : ‖v - Q v‖ ≤ 2 * ‖w‖ + κ * (C * ‖p‖) := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · linarith [Q.le_of_opNorm_le hQ w]
    · rw [norm_smul, Real.norm_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left ((adjoint E - Q ∘L adjoint E).le_of_opNorm_le hEQ p) hκ
  rw [← hw]
  linarith [norm_nonneg p, mul_nonneg (mul_nonneg hκ hC) (norm_nonneg w)]

/-- **The terms of an equation** `T + κ E G` on the way to its complex linear part, where `J` and
`U` are the complex structures of the values and of the unknowns. The operator `E` is a coupling,
and `Q` is a projection. At the unknown `f` the equation has the value `u`, up to the terms `d` and
`S`, which are bounded. The operator `S` is small as a form for the solutions `adjoint G g` of the
adjoint equation, which have the values `v g`. With the columns `a` the equation is bounded
below. -/
structure HasLinearTerms {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (κ C C₁ ε r : ℝ) (G T E Q J U S : X →L[ℝ] X) {m : ℕ} (a : Fin m → X)
    (𝒯 : Set X) (v : X → X) (f u d : X) : Prop where
  equation : T f - r • (T f + J (T (U f))) = u - r • (d + S (G f))
  norm_le : ‖d‖ ≤ C₁ * ‖G f‖
  norm_coupling_le : ‖E (G f)‖ ≤ C₁ * (‖G f‖ + ‖Q u‖)
  norm_add_le : ‖E (G f) + J (E (J (G f)))‖ ≤ ε * (‖G f‖ + ‖u‖)
  below (y : Fin m → ℝ) : ‖G f‖ + ‖y‖ ≤ C * ‖u - r • d + κ • E (G f) + ∑ i, y i • a i‖
  inner_eq {g : X} (hg : g ∈ 𝒯) : ⟪u, adjoint G g⟫ = ⟪G f, v g⟫
  abs_inner_le {g : X} (hg : g ∈ 𝒯) : |⟪S (G f), adjoint G g⟫| ≤
    ε * ((‖G f‖ + ‖u‖) * (‖adjoint G g‖ + ‖v g - Q (v g)‖))

/-- Operators with a coupling, up to two terms. -/
private theorem exists_small_terms {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {G T T₀ E Q J U S : X →L[ℝ] X} {κ C C₁ A ε ε₀ r : ℝ} {𝒮 𝒯 : Set X} {m : ℕ}
    {a : Fin m → X} {v : X → X} (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) (hr : r ∈ Icc (0 : ℝ) 1)
    (hA : A = 1 + (1 + κ * C₁) * (1 + C₁ + κ * C₁)) (hε : 0 ≤ ε)
    (hε₀ : ε * A * (2 + κ * C₁) * (1 + κ) = ε₀) (hT : ∀ f, T f = T₀ f + κ • E (G f))
    (hU : ∀ f, G (U f) = J (G f)) (hQ : ‖Q‖ ≤ 1) (hQE : ‖Q ∘L E‖ ≤ C₁)
    (hEQ : ‖adjoint E - Q ∘L adjoint E‖ ≤ C₁) (hS : ‖S‖ ≤ C₁)
    (h : ∀ f ∈ 𝒮, ∃ u d, HasLinearTerms κ C C₁ ε r G T₀ E Q J U S a 𝒯 v f u d) :
    ∃ S D : X →L[ℝ] X, let P f := T f - r • (T f + J (T (U f))) - D (G f) - S (G f)
      (∀ f ∈ 𝒮, ‖S (G f)‖ ≤ C₁ * ‖G f‖ ∧ ‖D (G f)‖ ≤ ε₀ * (‖G f‖ + ‖P f‖) ∧
        ∀ y : Fin m → ℝ, ‖G f‖ + ‖y‖ ≤ C * ‖P f + ∑ i, y i • a i‖) ∧
      ∀ g ∈ 𝒯, ∃ w, ∀ f ∈ 𝒮, |⟪P f, adjoint G g⟫ - ⟪G f, w⟫| ≤ C₁ * (‖G f‖ * ‖adjoint G g‖) ∧
        |⟪S (G f), adjoint G g⟫| ≤ ε₀ * ((‖G f‖ + ‖P f‖) * (‖adjoint G g‖ + ‖w‖)) := by
  choose! u d h using h
  have hκC : 0 ≤ κ * C₁ := by positivity
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hεA : 0 ≤ ε * A := by positivity
  refine ⟨-(r • S), -((r * κ) • (E + J ∘L E ∘L J)), ?_⟩
  intro P
  have hP : ∀ f ∈ 𝒮, P f = u f - r • d f + κ • E (G f) := fun f hf => by
    have h2 : P f = (T₀ f - r • (T₀ f + J (T₀ (U f)))) + κ • E (G f) + r • S (G f) := by
      change T f - r • (T f + J (T (U f))) - -((r * κ) • (E (G f) + J (E (J (G f))))) -
        -(r • S (G f)) = _
      rw [hT, hT, hU, map_add, map_smul]
      module
    rw [h2, (h f hf).equation]
    module
  have hu : ∀ f ∈ 𝒮, ‖G f‖ + ‖u f‖ ≤ A * (‖G f‖ + ‖P f‖) := fun f hf => by
    have h5 := norm_values_le hκ hC₁ hr hQ hQE (h f hf).norm_coupling_le (h f hf).norm_le
    rw [← hP f hf] at h5
    rw [hA, add_mul, one_mul]
    linarith [norm_nonneg (P f)]
  refine ⟨fun f hf => ⟨?_, ?_, fun y => ?_⟩, fun g hg => ⟨v g + κ • adjoint E (adjoint G g),
    fun f hf => ⟨?_, ?_⟩⟩⟩
  · change ‖-(r • S (G f))‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (S.le_of_opNorm_le hS _)
  · change ‖-((r * κ) • (E (G f) + J (E (J (G f)))))‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 hκ)]
    have h3 := mul_le_mul_of_nonneg_left (hu f hf) hε
    have h4 : ε * A * κ ≤ ε₀ := by
      rw [← hε₀, mul_assoc (ε * A)]
      refine mul_le_mul_of_nonneg_left ?_ hεA
      linarith [mul_nonneg hκC hκ]
    calc _ ≤ κ * (ε * (‖G f‖ + ‖u f‖)) := mul_le_mul (mul_le_of_le_one_left hκ hr.2)
          (h f hf).norm_add_le (norm_nonneg _) hκ
      _ ≤ κ * (ε * (A * (‖G f‖ + ‖P f‖))) := mul_le_mul_of_nonneg_left h3 hκ
      _ = ε * A * κ * (‖G f‖ + ‖P f‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  · rw [hP f hf]
    exact (h f hf).below y
  · rw [hP f hf]
    exact abs_inner_sub_le hr ((h f hf).inner_eq hg) (h f hf).norm_le
  · change |⟪-(r • S (G f)), adjoint G g⟫| ≤ _
    rw [inner_neg_left, abs_neg, real_inner_smul_left, abs_mul, abs_of_nonneg hr.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (((h f hf).abs_inner_le hg).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hu f hf) (norm_add_norm_sub_le hκ hC₁ hQ hEQ)
      (by positivity) (by positivity)) hε).trans ?_
    rw [← hε₀]
    have h3 : 0 ≤ (‖G f‖ + ‖P f‖) *
      (‖adjoint G g‖ + ‖v g + κ • adjoint E (adjoint G g)‖) := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (mul_nonneg hεA (by linarith)) (by linarith)) h3)
    ring

universe u v

/-- **Coupled operators with further unknowns become complex linear** beside a static one. -/
theorem exists_norm_le_linearised_add {κ C C₁ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ ε > 0, ∀ {H : Type u} {H' : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {R B K : PathOperator H} {R' : PathOperator H'} {β' : H' →L[ℝ] H'}
      {J J' : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {m : ℕ} {c : Fin m → SquarePaths H}
      {𝒮 𝒯 : Set (SquarePaths (WithLp 2 (H × H')))} {T₀ E Q : PathOperator (WithLp 2 (H × H'))},
      K = .id ℝ _ + B ∘L R → IsComplexFor (greenSum R R') J J' → DenseRange (greenSum R R') →
      Dense 𝒮 → Dense 𝒯 →
      let a (i : Fin m) := (lpProd H H' volume).symm (c i, 0)
      AreLinearColumns J ε a → ∑ i, ‖a i‖ ≤ C₁ →
      let G := greenSum R R'
      (∀ f, greenSum K (greenOperator R' (.const ℝ β')) f = T₀ f + κ • E (G f)) → ‖Q‖ ≤ 1 →
      ‖Q ∘L E‖ ≤ C₁ → ‖adjoint E - Q ∘L adjoint E‖ ≤ C₁ → ∀ z : unitInterval,
      (∃ S v, ‖S‖ ≤ C₁ ∧ ∀ f ∈ 𝒮, ∃ u d, HasLinearTerms κ C C₁ ε (z / 2) G T₀ E Q
        (J.compLpL 2 volume) (onUnknowns G J J') S a 𝒯 v f u d) →
      ∀ x, ‖G x.1‖ + ‖x.2‖ ≤ 4 * (2 * C + 1) * ‖linearised G J J' z
        (greenTogether (withColumns K c) (withoutBorder (greenOperator R' (.const ℝ β')))) x‖ := by
  obtain ⟨ε₀, hε₀, h0⟩ := exists_norm_le_linearised.{u, v} hC hC₁
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (1 + κ * C₁) * (1 + C₁ + κ * C₁) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    linarith [show 0 ≤ (1 + κ * C₁) * (1 + C₁ + κ * C₁) by positivity]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ε₀ / ((1 + κ) * A * (2 + κ * C₁)) := ⟨_, rfl⟩
  have hκC : 0 ≤ κ * C₁ := by positivity
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hε1 : ε * A * (2 + κ * C₁) * (1 + κ) = ε₀ := by
    rw [hε]
    field_simp
  refine ⟨ε, hε0, ?_⟩
  intro H H' _ _ _ _ _ _ R B K R' β' J J' m c 𝒮 𝒯 T₀ E Q hK hJ hG h𝒮 h𝒯 a ha ha' G hT hQ hQE hEQ z
    ⟨S, v, hS, h1⟩
  refine h0 hK hJ hG h𝒮 h𝒯 (ha.mono ?_) ha' z (exists_small_terms hκ hC₁ ?_ hA hε0.le hε1 hT
    hJ.apply_onUnknowns hQ hQE hEQ hS h1)
  · rw [← hε1, mul_assoc, mul_assoc]
    refine le_mul_of_one_le_right hε0.le (one_le_mul_of_one_le_of_one_le hA1 ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · exact ⟨by linarith [z.2.1], by linarith [z.2.2]⟩

end FurtherProofs.InstantonKnot
