/-
Terms whose products with solutions of the adjoint equation are small.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cores

/-!
# Terms which are small in products

Let `R` be the inverse of an operator over a line.  A bounded term may be removed from an invertible
operator `1 + A R`, if its products with the unknowns and with solutions of the adjoint equation are
small, also if its norm is not.

## Main results

* `FurtherProofs.InstantonKnot.norm_le_of_abs_inner_term_le`: bounds below without the term.
* `FurtherProofs.InstantonKnot.exists_staysBelow`: **operators which become
  complex linear**, with such a term left on the way.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R T A A₀ B : E →L[ℝ] E} {c M ε : ℝ}

/-- **Terms which are small in products.**  The operator `1 + A R` is invertible and bounded below,
and the term `B` has small products with solutions of the equation `1 + A₀ R` and its adjoint. Then
the operator without `B` is bounded below. -/
theorem norm_le_of_abs_inner_term_le (hT : T = .id ℝ E + A ∘L R) (hi : T.IsInvertible) (hc : 0 < c)
    (hc' : ∀ f, c * ‖R f‖ ≤ ‖T f‖) (hA : ‖A - A₀‖ ≤ M) (hB : ‖B‖ ≤ M) (hε0 : 0 ≤ ε)
    (hε : ε * ((1 + 2 * M) * (1 + (1 + M) / c)) ≤ 1 / 2)
    (hw : ∀ f h, |⟪B (R f), adjoint R h⟫| ≤ ε * (‖R f‖ + ‖f + A₀ (R f)‖) *
      (‖adjoint R h‖ + ‖h + adjoint A₀ (adjoint R h)‖)) (f : E) :
    ‖R f‖ ≤ (2 / c + 1) * ‖T f - B (R f)‖ := by
  obtain ⟨T', hT'⟩ := hi
  have hM : 0 ≤ M := (norm_nonneg _).trans hB
  set r := ‖T f - B (R f)‖ with hr
  set G : E →L[ℝ] E := R ∘L T'.symm.toContinuousLinearMap with hG
  have h1 (g : E) : ‖G g‖ ≤ c⁻¹ * ‖g‖ := by
    have h2 := hc' (T'.symm g)
    rw [← hT', ContinuousLinearEquiv.coe_coe, T'.apply_symm_apply] at h2
    rwa [inv_mul_eq_div, le_div_iff₀' hc]
  set x := R f with hx
  set y := adjoint G x with hy
  have h2 : ‖y‖ ≤ c⁻¹ * ‖x‖ := (adjoint G).le_of_opNorm_le ((LinearIsometryEquiv.norm_map _
    G).trans_le (G.opNorm_le_bound (inv_pos.2 hc).le h1)) x
  have h3 (g : E) : ⟪T g, y⟫ = ⟪R g, x⟫ := by
    have h4 : G (T g) = R g := by
      rw [hG, ← hT']
      exact congrArg R (T'.symm_apply_apply g)
    rw [hy, ContinuousLinearMap.adjoint_inner_right, h4]
  -- the solution of the adjoint equation
  set h := x - adjoint A y with hh
  have h4 : adjoint R h = y := by
    refine ext_inner_left ℝ fun g => ?_
    have h5 := h3 g
    rw [hT, add_apply, inner_add_left] at h5
    have h6 : ⟪(A ∘L R) g, y⟫ = ⟪R g, adjoint A y⟫ :=
      (ContinuousLinearMap.adjoint_inner_right A (R g) y).symm
    rw [ContinuousLinearMap.adjoint_inner_right, hh, inner_sub_right, ← h5, h6,
      add_sub_cancel_right]
    rfl
  have h5 : h + adjoint A₀ (adjoint R h) = x - adjoint (A - A₀) y := by
    rw [h4, hh, map_sub, sub_apply]
    abel
  have h6 : ‖adjoint (A - A₀) y‖ ≤ M * ‖y‖ := (adjoint (A - A₀)).le_of_opNorm_le
    ((LinearIsometryEquiv.norm_map _ _).trans_le hA) y
  have h7 : ‖adjoint R h‖ + ‖h + adjoint A₀ (adjoint R h)‖ ≤ (1 + (1 + M) / c) * ‖x‖ := by
    rw [h5, h4]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + M)
    calc _ ≤ ‖y‖ + (‖x‖ + M * ‖y‖) := add_le_add le_rfl ((norm_sub_le _ _).trans
          (add_le_add le_rfl h6))
      _ = ‖x‖ + (1 + M) * ‖y‖ := by ring
      _ ≤ ‖x‖ + (1 + M) * (c⁻¹ * ‖x‖) := add_le_add le_rfl h8
      _ = _ := by ring
  have h8 : ‖f + A₀ x‖ ≤ r + 2 * M * ‖x‖ := by
    have h9 : f + A₀ x = T f - B x + (B x - (A - A₀) x) := by
      rw [hT, add_apply, sub_apply, ContinuousLinearMap.comp_apply, ← hx]
      change _ = f + A x - B x + _
      abel
    rw [h9]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
    have := B.le_of_opNorm_le hB x
    have := (A - A₀).le_of_opNorm_le hA x
    linarith
  have h9 : ‖x‖ ^ 2 ≤ r * (c⁻¹ * ‖x‖) + 1 / 2 * (r + ‖x‖) * ‖x‖ := by
    have k1 : ‖x‖ ^ 2 = ⟪T f - B x, y⟫ + ⟪B x, adjoint R h⟫ := by
      rw [h4, ← inner_add_left, sub_add_cancel, h3, real_inner_self_eq_norm_sq]
    have k2 := (real_inner_le_norm (T f - B x) y).trans (mul_le_mul_of_nonneg_left h2
      (norm_nonneg _))
    have k3 : ‖x‖ + ‖f + A₀ x‖ ≤ (1 + 2 * M) * (r + ‖x‖) := by
      have : 0 ≤ 2 * M * r := by positivity
      linarith
    have k4 : ε * (‖x‖ + ‖f + A₀ x‖) * (‖adjoint R h‖ + ‖h + adjoint A₀ (adjoint R h)‖) ≤
        1 / 2 * (r + ‖x‖) * ‖x‖ := by
      calc _ ≤ ε * ((1 + 2 * M) * (r + ‖x‖)) * ((1 + (1 + M) / c) * ‖x‖) := by gcongr
        _ = ε * ((1 + 2 * M) * (1 + (1 + M) / c)) * ((r + ‖x‖) * ‖x‖) := by ring
        _ ≤ 1 / 2 * ((r + ‖x‖) * ‖x‖) := mul_le_mul_of_nonneg_right hε (by positivity)
        _ = _ := by ring
    rw [k1]
    exact add_le_add k2 ((le_abs_self _).trans ((hw f h).trans k4))
  rcases (norm_nonneg x).eq_or_lt with h10 | h10
  · rw [← h10]
    positivity
  · have h11 : ‖x‖ ≤ r * c⁻¹ + 1 / 2 * (r + ‖x‖) :=
      le_of_mul_le_mul_right ((sq ‖x‖).symm.trans_le (h9.trans_eq (by ring))) h10
    have h12 : (2 / c + 1) * r = 2 * (r * c⁻¹) + r := by ring
    rw [h12]
    linarith

omit [CompleteSpace E] in
/-- Products which are small on test functions. -/
theorem IsKnownOn.abs_inner_le {R' T' : E →L[ℝ] E} {ι κ : Type*} {x ℓ : ι → E} {y m : κ → E} {η : ℝ}
    (h : IsKnownOn R T η x ℓ) (h' : IsKnownOn R' T' η y m) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hB : ∀ i k, |⟪B (x i), y k⟫| ≤ ε * (‖x i‖ + ‖ℓ i‖) * (‖y k‖ + ‖m k‖)) (f g : E) :
    |⟪B (R f), R' g⟫| ≤ ε * (1 + η) ^ 2 * (‖R f‖ + ‖T f‖) * (‖R' g‖ + ‖T' g‖) := by
  obtain ⟨u, hu, h1⟩ := h
  obtain ⟨v, hv, h2⟩ := h'
  have key {R T : E →L[ℝ] E} {x ℓ u : E} (h : R u = x ∧ ‖T u - ℓ‖ ≤ η * ‖x‖) :
      ‖x‖ + ‖ℓ‖ ≤ (1 + η) * (‖R u‖ + ‖T u‖) := by
    have h3 := norm_sub_norm_le ℓ (T u)
    rw [norm_sub_rev] at h3
    have h4 := mul_nonneg hη (norm_nonneg (T u))
    rw [h.1]
    linarith [h.2]
  refine hu.induction_on (p := fun f => |⟪B (R f), R' g⟫| ≤
    ε * (1 + η) ^ 2 * (‖R f‖ + ‖T f‖) * (‖R' g‖ + ‖T' g‖)) f
    (isClosed_le (by fun_prop) (by fun_prop)) fun i => ?_
  refine hv.induction_on (p := fun g => |⟪B (R (u i)), R' g⟫| ≤
    ε * (1 + η) ^ 2 * (‖R (u i)‖ + ‖T (u i)‖) * (‖R' g‖ + ‖T' g‖)) g
    (isClosed_le (by fun_prop) (by fun_prop)) fun k => ?_
  rw [(h1 i).1, (h2 k).1]
  refine (hB i k).trans ?_
  have h3 := key (h1 i)
  have h4 := key (h2 k)
  rw [(h1 i).1] at h3
  rw [(h2 k).1] at h4
  calc _ ≤ ε * ((1 + η) * (‖x i‖ + ‖T (u i)‖)) * ((1 + η) * (‖y k‖ + ‖T' (v k)‖)) := by gcongr
    _ = _ := by ring

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Operators which become complex linear** stay bounded below if they do so on test functions,
also if a term `B` is left on the way whose products are small. -/
theorem exists_staysBelow {δ M : ℝ} (hδ0 : 0 < δ) (hM : 0 ≤ M) : ∃ ε > 0,
    ∀ {R T A A₀ B : PathOperator H} {J c : ℝ →ᵇ H →L[ℝ] H} {η : ℝ} {x ℓ ℓ₀ : ι → SquarePaths H}
      {y m : κ → SquarePaths H} {j : ι → ι}, IsKnownOn R T η x ℓ → T = .id ℝ _ + A ∘L R → 0 ≤ η →
      Function.Injective R → CommutesUpTo R J c → J * J = -1 → T.IsInvertible →
      (∀ i, x (j i) = fibreMul volume 2 J (x i)) → (∀ (z : unitInterval) (i : ι), δ * ‖x i‖ ≤
        ‖ℓ i - (z / 2 : ℝ) • (ℓ i + fibreMul volume 2 J (ℓ (j i))) + (z : ℝ) • B (x i)‖) →
      (1 + ‖fibreMul (V := H) (volume : Measure ℝ) 2 J‖ ^ 2) * η ≤ δ / 2 → ‖B‖ ≤ M →
      ‖A - A₀‖ ≤ M → ‖A + fibreMul volume 2 J ∘L (fibreMul volume 2 c + A ∘L fibreMul volume 2 J)‖ ≤
        M → IsKnownOn R (.id ℝ _ + A₀ ∘L R) η x ℓ₀ →
      IsKnownOn (adjoint R) (.id ℝ _ + adjoint A₀ ∘L adjoint R) η y m →
      (∀ i k, |⟪B (x i), y k⟫| ≤ ε * (‖x i‖ + ‖ℓ₀ i‖) * (‖y k‖ + ‖m k‖)) → StaysBelow R J T := by
  set K : ℝ := (1 + δ) ^ 2 * ((1 + 2 * (3 * M)) * (1 + (1 + 3 * M) / (δ / 2))) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(2 * K)⁻¹, by positivity, fun {R T A A₀ B J c η x ℓ ℓ₀ y m j} h hT hη hR hJ hJJ hi hj hδ
    hηδ hB hA hC h₀ h₀' hw => ?_⟩
  obtain ⟨L, h1, h2, h3⟩ := h.exists_path hT hη hR hJ hJJ hj
  set P : PathOperator H := fibreMul volume 2 J
  set Q : PathOperator H := A + P ∘L (fibreMul volume 2 c + A ∘L P)
  have hη' : η ≤ δ := by
    have : 0 ≤ ‖P‖ ^ 2 * η := by positivity
    linarith
  -- with the term
  have h4 (z : ℝ) : L z + (z • B) ∘L R = .id ℝ _ + (A - (z / 2) • Q + z • B) ∘L R := by
    rw [h1, add_assoc, ← ContinuousLinearMap.add_comp]
  have h5 (z : unitInterval) (f : SquarePaths H) :
      δ / 2 * ‖R f‖ ≤ ‖(L z + ((z : ℝ) • B) ∘L R) f‖ := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
      (((h3 z z.2).add_comp ((z : ℝ) • B)).mul_norm_le (hδ z) f)
    linarith
  have h6 (z : unitInterval) : (L z + ((z : ℝ) • B) ∘L R).IsInvertible := by
    refine isInvertible_of_isBelow (T := fun z : unitInterval => L z + ((z : ℝ) • B) ∘L R) ?_
      (fun z => isBelow_of_mul_norm_le (h4 z) (half_pos hδ0) (h5 z)) (z₀ := 0) ?_ z
    · simp only [h4]
      fun_prop
    · have h7 : L (0 : unitInterval) + (((0 : unitInterval) : ℝ) • B) ∘L R = T := by
        rw [h4, hT, Set.Icc.coe_zero, zero_div, zero_smul, zero_smul, sub_zero, add_zero]
      exact h7 ▸ hi
  intro z
  have hz := z.2
  have hzB : ‖(z : ℝ) • B‖ ≤ M := by
    rw [norm_smul, Real.norm_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans hB
  have hAz : ‖A - (z / 2 : ℝ) • Q + (z : ℝ) • B - A₀‖ ≤ 3 * M := by
    have h7 : A - (z / 2 : ℝ) • Q + (z : ℝ) • B - A₀ = A - A₀ - (z / 2 : ℝ) • Q + (z : ℝ) • B := by
      abel
    have h8 : ‖(z / 2 : ℝ) • Q‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hz.1])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hz.2])).trans hC
    rw [h7]
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  have h7 := norm_le_of_abs_inner_term_le (h4 z) (h6 z) (half_pos hδ0) (h5 z) hAz
    (hzB.trans (by linarith)) (ε := (2 * K)⁻¹ * (1 + δ) ^ 2) (by positivity) (by
      rw [mul_assoc, ← hK]
      exact (by field_simp : (2 * K)⁻¹ * K = 1 / 2).le) fun f g => by
    have h8 := h₀.abs_inner_le h₀' hη (by positivity) hw f g
    rw [smul_apply, real_inner_smul_left, abs_mul, abs_of_nonneg hz.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (h8.trans ?_)
    change _ * (‖R f‖ + ‖f + A₀ (R f)‖) * (‖adjoint R g‖ + ‖g + adjoint A₀ (adjoint R g)‖) ≤ _
    gcongr
  obtain ⟨b, hb, h8⟩ := isBelow_of_mul_norm_le (h1 z) (c := (2 / (δ / 2) + 1)⁻¹) (by positivity)
    fun f => by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (h7 f).trans_eq (congrArg (fun v => (2 / (δ / 2) + 1) * ‖v‖) (add_sub_cancel_right _ _))
  exact ⟨b, hb, fun g g' hg => (h8 g).trans_eq (congrArg norm (h2 z g g' hg))⟩

end FurtherProofs.InstantonKnot
