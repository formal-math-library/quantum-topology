/-
Signs of operators which are coupled weakly.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknown

/-!
# Weak coupling

Let one operator become invertible with a further equation, and another one with a further unknown.
If they are coupled weakly, the equation and the unknown can be removed: the coupling makes the
unknown a positive multiple of the value of the equation.

## Main results

* `FurtherProofs.InstantonKnot.OrientsMoving.eq_of_weak`: the sign of an operator with a small
  further term.
* `FurtherProofs.InstantonKnot.OrientsMoving.eq_together_of_weak`: **the sign of two operators
  which are coupled weakly**.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ}

omit [CompleteSpace E] [NormedSpace ℝ F] in
private theorem norm_prod_zero (y : F) : ‖(y, (0 : Fin 1 → ℝ))‖ = ‖y‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

section Small

variable {κ : ℝ} {S : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin 1 → ℝ)} {N : E →L[ℝ] F}

omit [CompleteSpace E] in
private theorem withCorner_add_apply (x : E × (Fin 1 → ℝ)) :
    withCorner S (corner S + κ • N) x = S x + (κ • N x.1, 0) := by
  simp [withCorner]

variable (hS : IsInvertibleBy S K) (hK : 1 ≤ K) (hN : ‖N‖ ≤ K) (hκ : 0 ≤ κ)
  (hκK : 4 * K ^ 6 * κ ≤ 1)

include hS hK hN hκ hκK

/-- The operator stays invertible. -/
private theorem isInvertible_withCorner : (withCorner S (corner S + κ • N)).IsInvertible ∧
    ∀ x, ‖x‖ ≤ 2 * K * ‖withCorner S (corner S + κ • N) x‖ := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h0 : κ * K * (2 * K) ≤ 1 := by
    have h1 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ, mul_nonneg hκ (sq_nonneg K)]
  have h1 (x : E × (Fin 1 → ℝ)) : ‖(κ • N x.1, (0 : Fin 1 → ℝ))‖ ≤ κ * K * ‖x‖ := by
    rw [norm_prod_zero, norm_smul, Real.norm_of_nonneg hκ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (N.le_of_opNorm_le_of_le hN (norm_fst_le x)) hκ
  refine ⟨isInvertible_of_norm_sub_lt hS.isInvertible (c := K⁻¹) (fun x => ?_) ?_, fun x => ?_⟩
  · rw [inv_mul_le_iff₀ hK0]
    exact hS.norm_le x
  · refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_).trans_lt
      (b := κ * K) ?_
    · rw [sub_apply, withCorner_add_apply, add_sub_cancel_left]
      exact h1 x
    · rw [← one_div, lt_div_iff₀ hK0]
      linarith
  · have h3 := norm_sub_le (withCorner S (corner S + κ • N) x) (κ • N x.1, 0)
    rw [withCorner_add_apply, add_sub_cancel_right, ← withCorner_add_apply] at h3
    nlinarith [hS.norm_le x, mul_le_mul_of_nonneg_left h3 hK0.le,
      mul_le_mul_of_nonneg_left (h1 x) hK0.le, mul_le_mul_of_nonneg_right h0 (norm_nonneg x)]

/-- The unknown is positive if the value of the equation is. -/
private theorem exists_pos {e : E} (he : S (e, 0) = (0, 1)) {b : E × (Fin 1 → ℝ)}
    (hb : S b = (N e, 0)) (hbK : b.2 0 ≤ -K⁻¹) (hκ0 : κ ≠ 0) :
    ∃ z, withCorner S (corner S + κ • N) z = (0, 1) ∧ 0 < z.2 0 := by
  obtain ⟨h1, h2⟩ := isInvertible_withCorner hS hK hN hκ hκK
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hκ1 : 0 < κ := hκ.lt_of_ne' hκ0
  obtain ⟨y, hy⟩ := h1.surjective (N b.1, 0)
  refine ⟨(e, 0) - κ • b + κ ^ 2 • y, ?_, ?_⟩
  · rw [map_add, map_sub, map_smul, map_smul, hy, withCorner_add_apply, withCorner_add_apply, he,
      hb]
    ext <;> simp [smul_smul, sq]
  · have h3 : ‖e‖ ≤ K := by
      have h4 := (norm_fst_le (e, (0 : Fin 1 → ℝ))).trans (hS.norm_le _)
      rwa [he, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at h4
    have h4 : ‖b‖ ≤ K * (K * K) := by
      have h5 := hS.norm_le b
      rw [hb, norm_prod_zero] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left (N.le_of_opNorm_le_of_le hN h3) hK0.le)
    have h5 : ‖y‖ ≤ 2 * K * (K * (K * (K * K))) := by
      have h6 := h2 y
      rw [hy, norm_prod_zero] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left (N.le_of_opNorm_le_of_le hN
        ((norm_fst_le b).trans h4)) (by positivity))
    have h6 := (abs_le.1 ((norm_le_pi_norm y.2 0).trans ((norm_snd_le y).trans h5))).1
    have h7 : κ * (2 * K * (K * (K * (K * K)))) < K⁻¹ := by
      rw [← one_div, lt_div_iff₀ hK0]
      linarith
    have h8 : ((e, 0) - κ • b + κ ^ 2 • y).2 0 = κ * (κ * y.2 0 - b.2 0) := by
      simp
      ring
    rw [h8]
    refine mul_pos hκ1 ?_
    nlinarith

end Small

variable [CompleteSpace F] {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {κ : Z → ℝ}
  {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F}

namespace OrientsMoving

/-- **An operator with a small further term.**  Let `S` have one further unknown and one further
equation.  Let the unknown be zero for the solution `e` with value one, and negative for the
solution `b` which belongs to the further term on `e`.  Then the operator with the further term is
invertible and has the sign of `S`. -/
theorem eq_of_weak (h : OrientsMoving D 𝒟 σ) (hκ : Continuous κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hκK : ∀ z, 4 * K ^ 6 * κ z ≤ 1) (hK : 1 ≤ K) {S : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin 1 → ℝ)}
    (hS : IsInvertibleBy S K) {N : E →L[ℝ] F} (hN : ‖N‖ ≤ K)
    (hc : ∀ z, corner S + κ z • N ∈ 𝒟 z) {e : E} (he : S (e, 0) = (0, 1)) {b : E × (Fin 1 → ℝ)}
    (hb : S b = (N e, 0)) (hbK : b.2 0 ≤ -K⁻¹) {z₀ z : Z} (hz₀ : κ z₀ = 0) (hz : κ z ≠ 0) :
    (withForms (corner S + κ z • N) (0 : E →L[ℝ] Fin 0 → ℝ)).IsInvertible ∧
      σ z (withForms (corner S + κ z • N) (0 : E →L[ℝ] Fin 0 → ℝ)) = σ z₀ S := by
  have h1 (z) := (isInvertible_withCorner hS hK hN (hκ0 z) (hκK z)).1
  obtain ⟨x, hx, hp⟩ := exists_pos hS hK hN (hκ0 z) (hκK z) he hb hbK hz
  have h2 := (h.orients z).withForms_eq (k := 0) (m := 1) (n := 1) rfl rfl
    (S := withCorner S (corner S + κ z • N)) (by rw [corner_withCorner]; exact hc z) (h1 z) (z := x)
    (hx.trans (Prod.ext rfl (funext fun i => by simp [Subsingleton.elim i 0]))) hp (ℓ := 0)
    fun _ i => i.elim0
  rw [corner_withCorner, pow_zero, one_mul] at h2
  refine ⟨h2.1, h2.2.trans ((h.eq_of_continuous (S := fun z => withCorner S (corner S + κ z • N))
    ((continuous_withCorner S).comp (by fun_prop)) (fun z => ?_) h1 z z₀).trans ?_)⟩
  · rw [corner_withCorner]
    exact hc z
  · rw [hz₀, zero_smul, add_zero, withCorner_corner]

end OrientsMoving

section Pair

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

private theorem norm_swap {α β γ δ : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    [SeminormedAddCommGroup γ] [SeminormedAddCommGroup δ] (a : α) (b : β) (c : γ) (d : δ) :
    ‖((a, b), (c, d))‖ = ‖((a, c), (b, d))‖ := by
  simp only [Prod.norm_mk]
  exact max_max_max_comm _ _ _ _

/-- The direct sum of invertible operators, with bounds. -/
theorem IsInvertibleBy.together {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (h₁ : IsInvertibleBy S₁ K)
    (h₂ : IsInvertibleBy S₂ K) (hK : 0 ≤ K) :
    IsInvertibleBy (InstantonKnot.together S₁ S₂) K := by
  have h0 := h₁.prodMap h₂ hK
  have h1 (x : (E₁ × E₂) × (Fin (p₁ + p₂) → ℝ)) : ∃ y : (E₁ × (Fin p₁ → ℝ)) × E₂ × (Fin p₂ → ℝ),
      ‖x‖ = ‖y‖ ∧ ‖InstantonKnot.together S₁ S₂ x‖ = ‖S₁.prodMap S₂ y‖ := by
    obtain ⟨x, p⟩ := x
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective p
    refine ⟨((x.1, a), (x.2, b)), ?_, ?_⟩
    · rw [norm_swap, Prod.norm_mk, norm_append]
      rfl
    · rw [together_apply, Prod.norm_mk, norm_append, ← Prod.norm_mk, norm_swap]
      rfl
  refine ⟨isInvertible_together h₁.isInvertible h₂.isInvertible, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, hx, hy⟩ := h1 x
    rw [hx, hy]
    exact h0.norm_apply_le y
  · obtain ⟨y, hx, hy⟩ := h1 x
    rw [hx, hy]
    exact h0.norm_le y

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  {D : Z → E₁ × E₂ →L[ℝ] F₁ × F₂} {𝒟 : Z → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
  {σ : Z → BorderFunction (E₁ × E₂) (F₁ × F₂)}

/-- **The sign of two operators which are coupled weakly.**  Let `S₁` have a further equation, and
let `e` be its solution with the value one.  Let `S₂` have a further unknown, and let this be
negative for the coupling term of `e`.  Then the coupled operator is invertible and has the sign of
the direct sum. -/
theorem OrientsMoving.eq_together_of_weak (h : OrientsMoving D 𝒟 σ) (hκ : Continuous κ)
    (hκ0 : ∀ z, 0 ≤ κ z) (hκK : ∀ z, 4 * K ^ 6 * κ z ≤ 1) (hK : 1 ≤ K)
    {S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin 1 → ℝ)} (h₁ : IsInvertibleBy S₁ K)
    {S₂ : E₂ × (Fin 1 → ℝ) →L[ℝ] F₂ × (Fin 0 → ℝ)} (h₂ : IsInvertibleBy S₂ K)
    {N : E₁ × E₂ →L[ℝ] F₁ × F₂} (hN : ‖N‖ ≤ K)
    (hc : ∀ z, (corner S₁).prodMap (corner S₂) + κ z • N ∈ 𝒟 z) {e : E₁} (he : S₁ (e, 0) = (0, 1))
    {b : E₂ × (Fin 1 → ℝ)} (hb : (S₂ b).1 = (N (e, 0)).2) (hbK : b.2 0 ≤ -K⁻¹) {z₀ z : Z}
    (hz₀ : κ z₀ = 0) (hz : κ z ≠ 0) :
    (withForms ((corner S₁).prodMap (corner S₂) + κ z • N) (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible ∧
      σ z (withForms ((corner S₁).prodMap (corner S₂) + κ z • N) (0 : _ →L[ℝ] Fin 0 → ℝ)) =
        σ z₀ (together S₁ S₂) := by
  obtain ⟨a, ha⟩ := h₁.isInvertible.surjective ((N (e, 0)).1, 0)
  have h3 := h.eq_of_weak hκ hκ0 hκK hK (h₁.together h₂ (zero_le_one.trans hK)) hN
    (by rwa [corner_together]) (e := (e, 0)) ?_ (b := ((a.1, b.1), append 0 1 (a.2, b.2))) ?_ ?_
    hz₀ hz
  · rwa [corner_together] at h3
  · have h4 := together_apply (S₁ := S₁) (S₂ := S₂) (e, 0) 0 0
    rw [Prod.mk_zero_zero, map_zero, he, Prod.mk_zero_zero, map_zero] at h4
    exact h4.trans (Prod.ext rfl (funext fun i => (Fin.append_left _ _ i)))
  · refine (together_apply (a.1, b.1) a.2 b.2).trans ?_
    rw [ha, hb, Subsingleton.elim (S₂ b).2 0]
    exact Prod.ext rfl (map_zero (append 1 0))
  · exact (Fin.append_right a.2 b.2 0).trans_le hbK

end Pair

end FurtherProofs.InstantonKnot
