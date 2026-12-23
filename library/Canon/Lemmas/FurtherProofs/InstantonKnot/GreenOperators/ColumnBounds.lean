/-
Lower bounds for operators on paths with further unknowns.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearColumns

/-!
# Small terms of operators with further unknowns

An operator `1 + B G` with further columns is bounded below after `G`.  This stays so if we add a
term `E G` whose products with the values of the adjoint of `G` are small, although its norm may be
large.  We need not know whether the operator is invertible.  So operators with further columns can
become complex linear beside a static one.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_le_columns_of_forms`: small terms.
* `FurtherProofs.InstantonKnot.exists_norm_le_linearised`: **operators with further unknowns
  become complex linear**, and stay bounded below.
-/

open ContinuousLinearMap MeasureTheory
open FloerAnalysis (fibreMul)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A functional which is bounded by a linear map is the product with a vector. -/
private theorem exists_inner_eq {V X : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (T : V →ₗ[ℝ] X) (l : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, |l w| ≤ C * ‖T w‖) : ∃ k : X, ‖k‖ ≤ C ∧ ∀ w, ⟪k, T w⟫ = l w := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hTs : ∀ y : T.range, T (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  obtain ⟨Φ, hΦ, hn⟩ := exists_extension_norm_eq T.range ((l ∘ₗ s).mkContinuous C fun y => by
    simpa [hTs] using h (s y))
  refine ⟨(InnerProductSpace.toDual ℝ X).symm Φ, ?_, fun w => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · have h0 := h (s ⟨T w, w, rfl⟩ - w)
    rw [map_sub T, hTs, sub_self, norm_zero, mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at h0
    rw [InnerProductSpace.toDual_symm_apply, ← h0]
    exact hΦ ⟨T w, w, rfl⟩

/-- The adjoint equations of an operator which is bounded below have solutions. -/
private theorem exists_adjoint {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {G B : X →L[ℝ] X} {m : ℕ} {c : Fin m → X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f (y : Fin m → ℝ), ‖G f‖ + ‖y‖ ≤ C * ‖f + B (G f) + ∑ i, y i • c i‖) (f : X)
    (y : Fin m → ℝ) : ∃ g, ‖adjoint G g‖ ≤ C ∧ ‖g + adjoint B (adjoint G g)‖ ≤ 1 ∧
      ⟪f + B (G f) + ∑ i, y i • c i, adjoint G g⟫ = ‖G f‖ + ‖y‖ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_vector'' ℝ y
  obtain ⟨v, hv, hv'⟩ : ∃ v : X, ‖v‖ ≤ 1 ∧ ⟪v, G f⟫ = ‖G f‖ := by
    obtain ⟨ψ, hψ, hψ'⟩ := exists_dual_vector'' ℝ (G f)
    exact ⟨(InnerProductSpace.toDual ℝ X).symm ψ, by rwa [LinearIsometryEquiv.norm_map],
      by rw [InnerProductSpace.toDual_symm_apply, hψ']; rfl⟩
  let T : X × (Fin m → ℝ) →L[ℝ] X := .fst ℝ _ _ ∘L withColumns (.id ℝ X + B ∘L G) c
  have hT (f) (y : Fin m → ℝ) : T (f, y) = f + B (G f) + ∑ i, y i • c i :=
    congrArg Prod.fst (withColumns_apply (ContinuousLinearMap.id ℝ X + B ∘L G) c (f, y))
  let l : X × (Fin m → ℝ) →L[ℝ] ℝ := (innerSL ℝ v ∘L G).coprod φ
  have hl (f) (y : Fin m → ℝ) : l (f, y) = ⟪v, G f⟫ + φ y := rfl
  obtain ⟨k, hk, hk'⟩ := exists_inner_eq T.toLinearMap l.toLinearMap hC fun ⟨f, y⟩ => by
    change |l (f, y)| ≤ C * ‖T (f, y)‖
    rw [hl, hT]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (h f y))
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
    · exact (φ.le_of_opNorm_le hφ y).trans_eq (one_mul _)
  have hk' (f) (y : Fin m → ℝ) : ⟪k, f + B (G f) + ∑ i, y i • c i⟫ = ⟪v, G f⟫ + φ y := by
    rw [← hT, ← hl]
    exact hk' (f, y)
  have h1 : adjoint G (v - adjoint B k) = k := ext_inner_right ℝ fun f => by
    have h1 := hk' f 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_zero,
      inner_add_right] at h1
    rw [adjoint_inner_left, inner_sub_left, adjoint_inner_left]
    linarith
  refine ⟨v - adjoint B k, ?_, ?_, ?_⟩
  · rwa [h1]
  · rwa [h1, sub_add_cancel]
  · rw [h1, real_inner_comm, hk', hv', hφ']
    rfl

/-- A vector is not much larger than its sum with bounded terms. -/
private theorem norm_le_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : X →L[ℝ] X}
    {m : ℕ} {c : Fin m → X} {C' : ℝ} (hE : ‖E‖ ≤ C') (hc : ∑ i, ‖c i‖ ≤ C') (u x : X)
    (y : Fin m → ℝ) : ‖u‖ ≤ ‖u + E x + ∑ i, y i • c i‖ + C' * (‖x‖ + ‖y‖) := by
  have h1 : ‖∑ i, y i • c i‖ ≤ C' * ‖y‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)
  have h2 := norm_sub_le (u + E x + ∑ i, y i • c i) (E x + ∑ i, y i • c i)
  rw [add_assoc, add_sub_cancel_right, ← add_assoc] at h2
  linarith [norm_add_le (E x) (∑ i, y i • c i), E.le_of_opNorm_le hE x]

/-- **Small terms of operators with further unknowns.** The term `E` is bounded by `C'`, and its
products are smaller than `ε`. Then `1 + (B + E) G` with the columns `c` is bounded below, as
`1 + B G` with these columns is. -/
theorem exists_norm_le_columns_of_forms {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      {G B E : X →L[ℝ] X} {m : ℕ} {c : Fin m → X} {𝒮 𝒯 : Set X}, Dense 𝒮 → Dense 𝒯 →
      (∀ f ∈ 𝒮, ∀ y : Fin m → ℝ, ‖G f‖ + ‖y‖ ≤ C * ‖f + B (G f) + ∑ i, y i • c i‖) → ‖E‖ ≤ C' →
      ∑ i, ‖c i‖ ≤ C' → (∀ f ∈ 𝒮, ∀ g ∈ 𝒯, |⟪E (G f), adjoint G g⟫| ≤
        ε * ((‖G f‖ + ‖f + B (G f)‖) * (‖adjoint G g‖ + ‖g + adjoint B (adjoint G g)‖))) →
      ∀ f (y : Fin m → ℝ),
        ‖G f‖ + ‖y‖ ≤ (2 * C + 1) * ‖f + (B + E) (G f) + ∑ i, y i • c i‖ := by
  refine ⟨(2 * ((C + 1) * (C' + 1)))⁻¹, by positivity, ?_⟩
  intro X _ _ _ G B E m c 𝒮 𝒯 h𝒮 h𝒯 h1 hE hc h2 f y
  have h1 (f) (y : Fin m → ℝ) : ‖G f‖ + ‖y‖ ≤ C * ‖f + B (G f) + ∑ i, y i • c i‖ :=
    h𝒮.induction (P := fun f => ‖G f‖ + ‖y‖ ≤ C * ‖f + B (G f) + ∑ i, y i • c i‖)
      (fun f hf => h1 f hf y) (isClosed_le (by fun_prop) (by fun_prop)) f
  have h2 (f g : X) : |⟪E (G f), adjoint G g⟫| ≤ (2 * ((C + 1) * (C' + 1)))⁻¹ *
      ((‖G f‖ + ‖f + B (G f)‖) * (‖adjoint G g‖ + ‖g + adjoint B (adjoint G g)‖)) := by
    induction g using h𝒯.induction with
    | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)
    | mem g hg =>
      induction f using h𝒮.induction with
      | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)
      | mem f hf => exact h2 f hf g hg
  obtain ⟨g, hg, hg', h3⟩ := exists_adjoint hC h1 f y
  have h4 := norm_le_add hE hc (f + B (G f)) (G f) y
  have h5 : f + B (G f) + E (G f) + ∑ i, y i • c i = f + (B + E) (G f) + ∑ i, y i • c i := by
    rw [add_apply, add_assoc f]
  rw [h5] at h4
  obtain ⟨u, hu⟩ : ∃ u, u = f + (B + E) (G f) + ∑ i, y i • c i := ⟨_, rfl⟩
  rw [← hu] at h4 ⊢
  have h6 : f + B (G f) + ∑ i, y i • c i = u - E (G f) := by
    rw [hu, ← h5]
    abel
  rw [h6, inner_sub_left] at h3
  have h7 := (real_inner_le_norm u (adjoint G g)).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg u))
  have h8 : |⟪E (G f), adjoint G g⟫| ≤ 1 / 2 * (‖G f‖ + ‖y‖ + ‖u‖) := by
    refine (h2 f g).trans ?_
    have h8 : (‖G f‖ + ‖f + B (G f)‖) * (‖adjoint G g‖ + ‖g + adjoint B (adjoint G g)‖) ≤
        ((C' + 1) * (‖G f‖ + ‖y‖ + ‖u‖)) * (C + 1) := by
      have := mul_nonneg hC' (norm_nonneg u)
      have := norm_nonneg y
      gcongr
      linarith
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq ?_
    field_simp
  linarith [neg_abs_le ⟪E (G f), adjoint G g⟫]

/-- The size of a vector is seen by products with a dense set. -/
private theorem norm_le_of_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {G : X →L[ℝ] X} (hG : DenseRange G) {𝒮 : Set X} (h𝒮 : Dense 𝒮) {d : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ 𝒮, |⟪G f, d⟫| ≤ c * ‖G f‖) : ‖d‖ ≤ c := by
  have h1 : |⟪d, d⟫| ≤ c * ‖d‖ := by
    refine hG.induction_on (p := fun x => |⟪x, d⟫| ≤ c * ‖x‖) d
      (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    exact h𝒮.induction (P := fun f => |⟪G f, d⟫| ≤ c * ‖G f‖) h
      (isClosed_le (by fun_prop) (by fun_prop)) f
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg d).eq_or_lt with h2 | h2
  exacts [h2 ▸ hc, le_of_mul_le_mul_right h1 h2]

/-- Small terms of operators with further unknowns, where `w` are the values of the formal adjoint
equations. The term `D` is small in comparison with the unknowns and the values. -/
private theorem exists_norm_le_of_values {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      {G B S D : X →L[ℝ] X} {m : ℕ} {c : Fin m → X} {𝒮 𝒯 : Set X}, DenseRange G → Dense 𝒮 →
      Dense 𝒯 → ∑ i, ‖c i‖ ≤ C' →
      (∀ f ∈ 𝒮, ‖S (G f)‖ ≤ C' * ‖G f‖ ∧ ‖D (G f)‖ ≤ ε * (‖G f‖ + ‖f + B (G f)‖) ∧
        ∀ y : Fin m → ℝ, ‖G f‖ + ‖y‖ ≤ C * ‖f + B (G f) + ∑ i, y i • c i‖) →
      (∀ g ∈ 𝒯, ∃ w, ∀ f ∈ 𝒮,
        |⟪f + B (G f), adjoint G g⟫ - ⟪G f, w⟫| ≤ C' * (‖G f‖ * ‖adjoint G g‖) ∧
        |⟪S (G f), adjoint G g⟫| ≤ ε * ((‖G f‖ + ‖f + B (G f)‖) * (‖adjoint G g‖ + ‖w‖))) →
      ∀ f (y : Fin m → ℝ), ‖G f‖ + ‖y‖ ≤
        2 * (2 * C + 1) * ‖f + B (G f) + S (G f) + D (G f) + ∑ i, y i • c i‖ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_columns_of_forms hC hC'
  refine ⟨min (ε₁ / (1 + C')) (2 * ((1 + C') * (2 * C + 1) + 1))⁻¹, by positivity, ?_⟩
  intro X _ _ _ G B S D m c 𝒮 𝒯 hG h𝒮 h𝒯 hc h2 h3 f y
  have hS : ‖S‖ ≤ C' := by
    refine opNorm_le_bound _ hC' fun x => ?_
    refine hG.induction_on (p := fun x => ‖S x‖ ≤ C' * ‖x‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    exact h𝒮.induction (P := fun f => ‖S (G f)‖ ≤ C' * ‖G f‖) (fun f hf => (h2 f hf).1)
      (isClosed_le (by fun_prop) (by fun_prop)) f
  have h4 := h1 (G := G) (B := B) (E := S) h𝒮 h𝒯 (fun f hf => (h2 f hf).2.2) hS hc
    (fun f hf g hg => ?_) f y
  · have h5 : ‖D (G f)‖ ≤ (2 * ((1 + C') * (2 * C + 1) + 1))⁻¹ * (‖G f‖ + ‖f + B (G f)‖) :=
      h𝒮.induction (P := fun f => ‖D (G f)‖ ≤ (2 * ((1 + C') * (2 * C + 1) + 1))⁻¹ *
        (‖G f‖ + ‖f + B (G f)‖)) (fun f hf => (h2 f hf).2.1.trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
        (isClosed_le (by fun_prop) (by fun_prop)) f
    have h6 := norm_le_add hS hc (f + B (G f)) (G f) y
    rw [add_apply, ← add_assoc f] at h4
    rw [add_right_comm _ (D (G f))]
    obtain ⟨v, hv⟩ : ∃ v, v = f + B (G f) + S (G f) + ∑ i, y i • c i := ⟨_, rfl⟩
    rw [← hv] at h4 h6 ⊢
    have h7 : ‖G f‖ + ‖f + B (G f)‖ ≤ ((1 + C') * (2 * C + 1) + 1) * ‖v‖ := by
      have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + C')
      linarith [norm_nonneg y]
    have h8 : ‖D (G f)‖ ≤ 1 / 2 * ‖v‖ := by
      refine (h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))).trans_eq ?_
      field_simp
    have h9 := norm_sub_le (v + D (G f)) (D (G f))
    rw [add_sub_cancel_right] at h9
    refine h4.trans ?_
    rw [mul_comm 2 (2 * C + 1), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · obtain ⟨w, hw⟩ := h3 g hg
    have h7 : ‖w - (g + adjoint B (adjoint G g))‖ ≤ C' * ‖adjoint G g‖ := by
      refine norm_le_of_inner hG h𝒮 (by positivity) fun f hf => ?_
      have h8 : ⟪G f, w - (g + adjoint B (adjoint G g))⟫ =
          -(⟪f + B (G f), adjoint G g⟫ - ⟪G f, w⟫) := by
        rw [inner_sub_right, inner_add_right, adjoint_inner_right B, inner_add_left,
          adjoint_inner_right G f g]
        ring
      rw [h8, abs_neg]
      exact (hw f hf).1.trans_eq (by ring)
    have h8 := norm_le_norm_sub_add w (g + adjoint B (adjoint G g))
    refine (hw f hf).2.trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε₁.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_nonneg hC' (norm_nonneg (g + adjoint B (adjoint G g)))
    linarith

/-- **Operators with further unknowns become complex linear** beside a static one, and on the way
they stay bounded below, if they are so up to two terms. The term `S` is small as a form for the
solutions `adjoint G g` of the adjoint equations, which have the values `w`. The term `D` is small
in comparison with the unknowns and the values. -/
theorem exists_norm_le_linearised {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R B K : PathOperator H}
      {R' : PathOperator H'} {β' : H' →L[ℝ] H'} {J J' : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
      {m : ℕ} {c : Fin m → SquarePaths H} {𝒮 𝒯 : Set (SquarePaths (WithLp 2 (H × H')))},
      K = .id ℝ _ + B ∘L R → IsComplexFor (greenSum R R') J J' → DenseRange (greenSum R R') →
      Dense 𝒮 → Dense 𝒯 →
      let a (i : Fin m) := (lpProd H H' volume).symm (c i, 0)
      AreLinearColumns J ε a → ∑ i, ‖a i‖ ≤ C' →
      let G := greenSum R R'
      let T := greenSum K (greenOperator R' (.const ℝ β'))
      ∀ z : unitInterval, (∃ S D : PathOperator (WithLp 2 (H × H')),
        let P f := T f - (z / 2 : ℝ) • (T f + J.compLpL 2 volume (T (onUnknowns G J J' f))) -
          D (G f) - S (G f)
        (∀ f ∈ 𝒮, ‖S (G f)‖ ≤ C' * ‖G f‖ ∧ ‖D (G f)‖ ≤ ε * (‖G f‖ + ‖P f‖) ∧
          ∀ y : Fin m → ℝ, ‖G f‖ + ‖y‖ ≤ C * ‖P f + ∑ i, y i • a i‖) ∧
        ∀ g ∈ 𝒯, ∃ w, ∀ f ∈ 𝒮,
          |⟪P f, adjoint G g⟫ - ⟪G f, w⟫| ≤ C' * (‖G f‖ * ‖adjoint G g‖) ∧
          |⟪S (G f), adjoint G g⟫| ≤ ε * ((‖G f‖ + ‖P f‖) * (‖adjoint G g‖ + ‖w‖))) →
      ∀ x, ‖G x.1‖ + ‖x.2‖ ≤ 4 * (2 * C + 1) * ‖linearised G J J' z
        (greenTogether (withColumns K c) (withoutBorder (greenOperator R' (.const ℝ β')))) x‖ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_of_values hC hC'
  refine ⟨min ε₁ (4 * (2 * C + 1))⁻¹, by positivity, ?_⟩
  intro H H' _ _ _ _ _ _ R B K R' β' J J' m c 𝒮 𝒯 hK hJ hG h𝒮 h𝒯 a hc hc' G T z ⟨S, D, h4, h5⟩
  obtain ⟨A, hA⟩ : ∃ A, T = .id ℝ _ + A ∘L G := ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), by
    subst hK
    exact greenSum_id_add_comp _⟩
  have hT (f) : T f = f + A (G f) := DFunLike.congr_fun hA f
  obtain ⟨X, hX⟩ : ∃ X : PathOperator (WithLp 2 (H × H')),
      ∀ f, T f + J.compLpL 2 volume (T (onUnknowns G J J' f)) = X (G f) := by
    refine ⟨A + J.compLpL 2 volume ∘L J'.compLpL 2 volume +
      J.compLpL 2 volume ∘L A ∘L J.compLpL 2 volume, fun f => ?_⟩
    change _ = A (G f) + J.compLpL 2 volume (J'.compLpL 2 volume (G f)) +
      J.compLpL 2 volume (A (J.compLpL 2 volume (G f)))
    have e1 : onUnknowns G J J' f = J.compLpL 2 volume f + J'.compLpL 2 volume (G f) := rfl
    rw [hT, hT, hJ.apply_onUnknowns, e1, map_add, map_add, hJ.apply_apply]
    abel
  refine norm_le_linearised_withColumns hJ hK hc h𝒮 fun f _ y e he => ?_
  obtain ⟨B', hB'⟩ : ∃ B', B' = A - (z / 2 : ℝ) • X - D - S := ⟨_, rfl⟩
  have h3 (f) : T f - (z / 2 : ℝ) • (T f + J.compLpL 2 volume (T (onUnknowns G J J' f))) -
      D (G f) - S (G f) = f + B' (G f) := by
    rw [hX, hT, hB']
    simp only [sub_apply, smul_apply]
    abel
  simp only [h3] at h4 h5
  have h6 := h1 (G := G) hG h𝒮 h𝒯 hc' (fun f hf => ⟨(h4 f hf).1, (h4 f hf).2.1.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)), (h4 f hf).2.2⟩) (fun g hg => by
      obtain ⟨w, hw⟩ := h5 g hg
      exact ⟨w, fun f hf => ⟨(hw f hf).1, (hw f hf).2.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩⟩) f y
  change _ ≤ 4 * (2 * C + 1) * ‖T f - (z / 2 : ℝ) • (T f + J.compLpL 2 volume
    (T (onUnknowns G J J' f))) + ∑ i, y i • a i + e‖
  rw [← h3, sub_add_cancel, sub_add_cancel] at h6
  generalize T f - (z / 2 : ℝ) • (T f + J.compLpL 2 volume (T (onUnknowns G J J' f))) +
    ∑ i, y i • a i = v at h6 ⊢
  have h7 : ‖v‖ ≤ ‖v + e‖ + (4 * (2 * C + 1))⁻¹ * ‖y‖ := by
    have h7 := norm_sub_le (v + e) e
    rw [add_sub_cancel_right] at h7
    exact h7.trans (add_le_add_right (he.trans (by gcongr; exact min_le_right _ _)) _)
  have h8 := h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  rw [mul_add, ← mul_assoc (2 * (2 * C + 1)) (4 * (2 * C + 1))⁻¹, show 2 * (2 * C + 1) *
    (4 * (2 * C + 1))⁻¹ = 1 / 2 by field_simp; norm_num] at h8
  linarith [norm_nonneg (G f)]

end FurtherProofs.InstantonKnot
