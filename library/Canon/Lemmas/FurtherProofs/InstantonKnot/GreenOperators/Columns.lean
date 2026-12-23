/-
Operators on paths with two further unknowns.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Moves

/-!
# Operators with further unknowns

We add finitely many unknown numbers to an operator on paths in a Hilbert space, which multiply
given paths, its further columns.  If there are two columns and they belong together for a complex
structure, then they stay as they are while the operator becomes complex linear.

## Main definition

* `FurtherProofs.InstantonKnot.withColumns K c`: the operator `K` with the further columns `c`.

## Main results

* `FurtherProofs.InstantonKnot.isBelow_withColumns`: such operators are bounded below if this is
  so on a dense set.
* `FurtherProofs.InstantonKnot.IsComplexFor.linearised_withColumns`: **complex linear columns**
  are kept.
* `FurtherProofs.InstantonKnot.isLinearBeside_withColumns`: operators with complex linear columns
  become complex linear beside a static one.
-/

open ContinuousLinearMap MeasureTheory
open AffineMap (lineMap)
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Columns

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m : ℕ}

/-- The operator `K` with further unknowns `y`, which add `∑ i, y i • c i`. -/
def withColumns (K : E →L[ℝ] F) (c : Fin m → F) : E × (Fin m → ℝ) →L[ℝ] F × (Fin 0 → ℝ) :=
  (K.coprod (∑ i, (ContinuousLinearMap.proj i).smulRight (c i))).prod 0

@[simp]
theorem withColumns_apply (K : E →L[ℝ] F) (c : Fin m → F) (x : E × (Fin m → ℝ)) :
    withColumns K c x = (K x.1 + ∑ i, x.2 i • c i, 0) := by
  simp [withColumns]

theorem corner_withColumns (K : E →L[ℝ] F) (c : Fin m → F) : corner (withColumns K c) = K := by
  ext x
  simp

theorem lineMap_withColumns (K K' : E →L[ℝ] F) (c : Fin m → F) (z : ℝ) :
    lineMap (withColumns K c) (withColumns K' c) z = withColumns (lineMap K K' z) c := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
  simp only [AffineMap.lineMap_apply_module', add_apply, smul_apply, sub_apply, withColumns_apply,
    Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
  module

end Columns

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂]

/-- Operators beside each other, if the second one has two further unknowns. -/
theorem greenTogether_withColumns (A : PathOperator H₁) (B : PathOperator H₂)
    (c : Fin 2 → SquarePaths H₂) :
    greenTogether (withoutBorder A :) (withColumns B c :) =
      withColumns (greenSum A B) fun i => (lpProd H₁ H₂ volume).symm (0, c i) := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => Prod.ext ((lpProd H₁ H₂ volume).injective ?_)
    (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  obtain ⟨⟨a, y⟩, rfl⟩ := (append 0 2).surjective y
  refine ((lpProd H₁ H₂ volume).apply_symm_apply _).trans ((congrArg Prod.fst (together_apply
    (S₁ := withoutBorder A) (S₂ := withColumns B c) (lpProd H₁ H₂ volume f) a y)).trans ?_)
  have h2 := withColumns_apply (greenSum A B) (fun i => (lpProd H₁ H₂ volume).symm (0, c i)) (f, y)
  refine Eq.trans ?_ (congrArg (fun w => lpProd H₁ H₂ volume w.1) h2.symm)
  rw [withColumns_apply, map_add, map_sum, lpProd_greenSum]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp [withoutBorder]
  · simp

/-- Operators beside each other, if the first one has two further unknowns. -/
theorem greenTogether_withColumns_left (A : PathOperator H₁) (B : PathOperator H₂)
    (c : Fin 2 → SquarePaths H₁) :
    greenTogether (withColumns A c :) (withoutBorder B :) =
      withColumns (greenSum A B) fun i => (lpProd H₁ H₂ volume).symm (c i, 0) := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => Prod.ext ((lpProd H₁ H₂ volume).injective ?_)
    (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  obtain ⟨⟨y, a⟩, rfl⟩ := (append 2 0).surjective y
  refine ((lpProd H₁ H₂ volume).apply_symm_apply _).trans ((congrArg Prod.fst (together_apply
    (S₁ := withColumns A c) (S₂ := withoutBorder B) (lpProd H₁ H₂ volume f) y a)).trans ?_)
  have h2 := withColumns_apply (greenSum A B) (fun i => (lpProd H₁ H₂ volume).symm (c i, 0))
    (f, append 2 0 (y, a))
  refine Eq.trans ?_ (congrArg (fun w => lpProd H₁ H₂ volume w.1) h2.symm)
  rw [withColumns_apply, map_add, map_sum, lpProd_greenSum]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (· • c i) (Fin.append_left y a i).symm)
  · simp [withoutBorder]

section Below

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C : H →L[ℝ] H}

private theorem max_norm_le {f r y x s N M b E : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hN : 0 ≤ N)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (h₁ : r + y ≤ b * E) (h₂ : s ≤ M * y) (h₃ : f ≤ E + (x + s))
    (h₄ : x ≤ N * r) : max f y ≤ (1 + (1 + N + M) * b) * E := by
  have h1 := mul_le_mul_of_nonneg_left (by linarith : r ≤ b * E) hN
  have h2 := mul_le_mul_of_nonneg_left (by linarith : y ≤ b * E) hM
  have h3 : 0 ≤ b * E := by linarith
  have h4 := mul_nonneg hN h3
  have h5 := mul_nonneg hM h3
  have h6 : (1 + (1 + N + M) * b) * E = E + b * E + N * (b * E) + M * (b * E) := by ring
  rw [h6]
  exact max_le (by linarith) (by linarith)

/-- Operators `1 + B R` with further columns are bounded below if this is so after `R`, on a dense
set. -/
theorem isBelow_withColumns {m : ℕ} {B : PathOperator H} (c : Fin m → SquarePaths H)
    {𝒯 : Set (SquarePaths H)} (h𝒯 : Dense 𝒯) {b : ℝ}
    (h : ∀ f ∈ 𝒯, ∀ y : Fin m → ℝ, ‖R f‖ + ‖y‖ ≤ b * ‖f + B (R f) + ∑ i, y i • c i‖) :
    IsBelow (withColumns (.id ℝ (SquarePaths H) + B ∘L R) c) := by
  have h1 (y : Fin m → ℝ) (f : SquarePaths H) :
      ‖R f‖ + ‖y‖ ≤ b * ‖f + B (R f) + ∑ i, y i • c i‖ := by
    have hcl : IsClosed {f | ‖R f‖ + ‖y‖ ≤ b * ‖f + B (R f) + ∑ i, y i • c i‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact hcl.closure_subset_iff.2 (fun f hf => h f hf y) (h𝒯 f)
  refine ⟨(1 + (1 + ‖B‖ + ∑ i, ‖c i‖) * |b|)⁻¹, by positivity, fun ⟨f, y⟩ =>
    (inv_mul_le_iff₀ (by positivity)).2 ?_⟩
  have h2 : ‖withColumns (.id ℝ (SquarePaths H) + B ∘L R) c (f, y)‖ =
      ‖f + B (R f) + ∑ i, y i • c i‖ := by
    rw [withColumns_apply, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rfl
  have h3 := (h1 y f).trans (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _))
  have h4 : ‖∑ i, y i • c i‖ ≤ (∑ i, ‖c i‖) * ‖y‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)
  have h5 : ‖f‖ ≤ ‖f + B (R f) + ∑ i, y i • c i‖ + (‖B (R f)‖ + ‖∑ i, y i • c i‖) := by
    have h6 := norm_sub_le (f + B (R f) + ∑ i, y i • c i) (B (R f) + ∑ i, y i • c i)
    rw [add_assoc, add_sub_cancel_right] at h6
    rw [add_assoc]
    exact h6.trans (add_le_add_right (norm_add_le _ _) _)
  have h6 := B.le_opNorm (R f)
  have h7 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  rw [h2, Prod.norm_mk]
  exact max_norm_le (norm_nonneg _) (norm_nonneg _) B.opNorm_nonneg h7 (norm_nonneg _) h3 h4 h5 h6

private theorem sub_smul_withColumns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K I U : E →L[ℝ] E) {c : Fin 2 → E} (h₀ : I (c 0) = c 1) (h₁ : I (c 1) = -c 0) (r : ℝ) :
    withColumns K c - r • (withColumns K c + I.prodMap (pairI 0) ∘L withColumns K c ∘L
      U.prodMap (pairI 2)) = withColumns (K - r • (K + I ∘L K ∘L U)) c := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => Prod.ext ?_ (Subsingleton.elim _ _)
  have h2 : pairI 2 y 0 = -y 1 := by simp [pairI_apply]
  have h3 : pairI 2 y 1 = y 0 := by simp [pairI_apply]
  change (withColumns K c (f, y)).1 - r • ((withColumns K c (f, y)).1 +
    I (withColumns K c (U f, pairI 2 y)).1) = _
  simp only [withColumns_apply, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    Fin.sum_univ_two, h2, h3, map_add, map_smul, h₀, h₁]
  module

/-- The complex linear part of an operator without further unknowns and equations. -/
private theorem IsComplexFor.linearised_withoutBorder (h : IsComplexFor R J C) {B : PathOperator H}
    (z : unitInterval) :
    linearised R J C z (withoutBorder (.id ℝ (SquarePaths H) + B ∘L R)) =
      withoutBorder (.id ℝ (SquarePaths H) + (B - (z / 2 : ℝ) • (B + (J ∘L C).compLpL 2 volume +
        J.compLpL 2 volume ∘L B ∘L J.compLpL 2 volume)) ∘L R) := by
  refine ContinuousLinearMap.ext fun u => Prod.ext ?_ (Subsingleton.elim _ _)
  change u.1 + B (R u.1) - (z / 2 : ℝ) • (u.1 + B (R u.1) + J.compLpL 2 volume
      (onUnknowns R J C u.1 + B (R (onUnknowns R J C u.1)))) =
    u.1 + (B (R u.1) - (z / 2 : ℝ) • (B (R u.1) + (J ∘L C).compLpL 2 volume (R u.1) +
      J.compLpL 2 volume (B (J.compLpL 2 volume (R u.1)))))
  have h0 : (J ∘L C).compLpL 2 volume (R u.1) =
      J.compLpL 2 volume (C.compLpL 2 volume (R u.1)) := by
    refine Lp.ext ?_
    filter_upwards [(J ∘L C).coeFn_compLpL (R u.1), C.coeFn_compLpL (R u.1),
      J.coeFn_compLpL (C.compLpL 2 volume (R u.1))] with t h2 h3 h4
    exact h2.trans ((congrArg J h3).symm.trans h4.symm)
  have h1 : J.compLpL 2 volume (onUnknowns R J C u.1) =
      -u.1 + (J ∘L C).compLpL 2 volume (R u.1) := by
    rw [h0, ← h.apply_apply]
    exact map_add _ _ _
  rw [map_add, h1, h.apply_onUnknowns]
  module

/-- **Complex linear columns** are kept. -/
theorem IsComplexFor.linearised_withColumns (h : IsComplexFor R J C) {B : PathOperator H}
    (z : unitInterval) {c : Fin 2 → SquarePaths H} (hc : J.compLpL 2 volume (c 0) = c 1) :
    linearised R J C z (withColumns (.id ℝ (SquarePaths H) + B ∘L R) c) =
      withColumns (.id ℝ (SquarePaths H) + (B - (z / 2 : ℝ) • (B + (J ∘L C).compLpL 2 volume +
        J.compLpL 2 volume ∘L B ∘L J.compLpL 2 volume)) ∘L R) c := by
  have h1 := congrArg corner (h.linearised_withoutBorder (B := B) z)
  refine (sub_smul_withColumns _ _ _ hc (by rw [← hc, h.apply_apply]) _).trans
    (congrArg (withColumns · c) ?_)
  exact h1

end Below

section Beside

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R B K : PathOperator H} {R' : PathOperator H'}

theorem greenSum_id_add_comp (B' : PathOperator H') :
    greenSum (.id ℝ _ + B ∘L R) (.id ℝ _ + B' ∘L R') =
      .id ℝ _ + greenSum B B' ∘L greenSum R R' := by
  refine ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective ?_
  refine Eq.trans ?_ (map_add (lpProd H H' volume) f (greenSum B B' (greenSum R R' f))).symm
  rw [lpProd_greenSum, lpProd_greenSum, lpProd_greenSum]
  generalize lpProd H H' volume f = p
  rfl

/-- **Operators with complex linear columns become complex linear** beside a static one if they are
bounded below on a dense set all the time. -/
theorem isLinearBeside_withColumns {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {β' : H' →L[ℝ] H'} (hJ : IsComplexFor (greenSum R R') J C) (hK : K = .id ℝ _ + B ∘L R)
    {c : Fin 2 → SquarePaths H} (hc : J.compLpL 2 volume ((lpProd H H' volume).symm (c 0, 0)) =
      (lpProd H H' volume).symm (c 1, 0))
    {𝒯 : Set (SquarePaths (WithLp 2 (H × H')))} (h𝒯 : Dense 𝒯)
    (h : ∀ z : unitInterval, ∃ M : ℝ, ∀ f ∈ 𝒯, ∀ y : Fin 2 → ℝ, ‖greenSum R R' f‖ + ‖y‖ ≤
      M * ‖greenSum K (greenOperator R' (.const ℝ β')) f - (z / 2 : ℝ) •
        (greenSum K (greenOperator R' (.const ℝ β')) f + J.compLpL 2 volume
          (greenSum K (greenOperator R' (.const ℝ β')) (onUnknowns (greenSum R R') J C f))) +
        ∑ i, y i • (lpProd H H' volume).symm (c i, 0)‖) :
    IsLinearBeside R R' J C β' (withColumns K c) := by
  intro z
  obtain ⟨B', hB'⟩ : ∃ B', greenSum K (greenOperator R' (.const ℝ β')) =
      .id ℝ _ + B' ∘L greenSum R R' := ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), by
    rw [hK]
    exact greenSum_id_add_comp _⟩
  rw [greenTogether_withColumns_left, hB']
  obtain ⟨M, hM⟩ := h z
  have h1 := congrArg corner (hJ.linearised_withoutBorder (B := B') z)
  rw [hJ.linearised_withColumns z hc]
  refine isBelow_withColumns _ h𝒯 (b := M) fun f hf y => ?_
  have h2 := hM f hf y
  rw [hB'] at h2
  refine h2.trans_eq (congrArg (fun w => M * ‖w + _‖) ?_)
  exact DFunLike.congr_fun h1 f

end Beside

end FurtherProofs.InstantonKnot
