/-
The kernels of operators which split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered

/-!
# Kernels of operators which split in the limit

Let operators split in the limit, and let the operator on the pieces be onto, with a kernel of
finite dimension.  Then in the end the operators are onto, and their kernels are close to the glued
kernel.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.exists_kernel`: kernels of operators.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_kernel_prodMap`: the same for two operators
  side by side.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] {T : ∀ i, E i →L[ℝ] F i}

/-- **Kernels of operators which split in the limit.**  The linear values `φ` are coordinates of the
kernels, and the kernels tend to the glued kernel. -/
theorem IsExhausting.exists_kernel {E' F' Θ : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {P : ∀ i, Pieces (E i) (F i) E' F'} (hP : IsExhausting l P)
    {S : E' →L[ℝ] F'} (hT : IsSplitting l P T S) {φ : E' →L[ℝ] Θ} (h : (S.prod φ).IsInvertible) :
    ∃ u : ∀ i, Θ →L[ℝ] E i,
      (∀ᶠ i in l, ((T i).prod (φ ∘L (P i).cut)).IsInvertible ∧
        ∀ w, T i (u i w) = 0 ∧ φ ((P i).cut (u i w)) = w) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ w, ‖u i w - (P i).glue ((S.prod φ).inverse (0, w))‖ ≤ ε * ‖w‖ := by
  have := FiniteDimensional.complete ℝ Θ
  let S' : E' × Unit →L[ℝ] F' × Θ := S.prod φ ∘L .fst ℝ E' Unit
  have hS' : S'.IsInvertible := h.comp ⟨.prodUnique ℝ E' Unit, rfl⟩
  have h1 := hP.isSplitting_glued (T := T) (S := S') hT
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  obtain ⟨c, hc1, hc, hb⟩ := (hP.extend (U := Unit) (W := Θ)).exists_one_le
    (max ‖S'.inverse‖ ‖(S.prod φ).inverse‖)
  have hc0 : 0 < c := one_pos.trans_le hc1
  -- the inverse operators
  have h2 : ∀ ε > 0, ∀ᶠ i in l, ((T i).prod (φ ∘L (P i).cut)).IsInvertible ∧
      (∀ y, ‖((T i).prod (φ ∘L (P i).cut)).inverse y‖ ≤ 2 * c ^ 3 * ‖y‖) ∧
        ∀ v, ‖(T i).prod (φ ∘L (P i).cut) ((P i).glue v) - ((P i).glueF (S v), φ v)‖ ≤
          ε * ‖v‖ := by
    intro ε hε
    filter_upwards [hb, h1 (1 / (2 * c ^ 2)) (by positivity), h1 ε hε] with i hb h1 h2
    obtain ⟨D, hD, hDb⟩ := h1.exists_equiv hb hS' hc1
      (ContinuousLinearMap.le_of_opNorm_le _ ((le_max_left _ _).trans hc)) (by positivity)
      (mul_one_div_cancel (by positivity)).le
    have h3 (x : E i × Unit) : (T i).prod (φ ∘L (P i).cut) x.1 = D x := by
      have h4 : D x = (P i).glued (T i) S' x := DFunLike.congr_fun hD x
      have h5 : (P i).glueF (S' (0, x.2)).1 = 0 :=
        (congrArg _ (map_zero S)).trans (map_zero (P i).glueF)
      rw [h4, Pieces.glued_apply, h5, add_zero]
      rfl
    let D' : E i ≃L[ℝ] F i × Θ := (ContinuousLinearEquiv.prodUnique ℝ (E i) Unit).symm.trans D
    have h4 : (D' : E i →L[ℝ] F i × Θ) = (T i).prod (φ ∘L (P i).cut) :=
      ContinuousLinearMap.ext fun x => (h3 (x, ())).symm
    refine ⟨⟨D', h4⟩, fun y => ?_, fun v => ?_⟩
    · rw [← h4, ContinuousLinearMap.inverse_equiv]
      exact (norm_fst_le (D.symm y)).trans (hDb y)
    · have h5 := h2.comm_glue (v, ())
      have h6 : ‖(v, ())‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [h6, ← hD] at h5
      exact (congrArg (fun y => ‖y - ((P i).glueF (S v), φ v)‖) (h3 ((P i).glue v, ()))).trans_le h5
  refine ⟨fun i => ((T i).prod (φ ∘L (P i).cut)).inverse ∘L .inr ℝ (F i) Θ, ?_, fun ε hε => ?_⟩
  · filter_upwards [h2 1 one_pos] with i hi
    refine ⟨hi.1, fun w => ?_⟩
    have h3 := hi.1.self_apply_inverse (0, w)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  · filter_upwards [h2 (ε / (2 * c ^ 4)) (by positivity)] with i hi w
    set v := (S.prod φ).inverse (0, w)
    have hv : ‖v‖ ≤ c * ‖w‖ := (ContinuousLinearMap.le_of_opNorm_le _
      ((le_max_right _ _).trans hc) _).trans_eq (by simp [Prod.norm_def])
    have h3 := h.self_apply_inverse (0, w)
    have h4 : ((P i).glueF (S v), φ v) = (0, w) := by
      rw [show S v = 0 from congrArg Prod.fst h3, map_zero]
      exact congrArg (Prod.mk 0) (congrArg Prod.snd h3)
    have h5 := hi.2.2 v
    have h6 := hi.2.1 ((0, w) - (T i).prod (φ ∘L (P i).cut) ((P i).glue v))
    rw [map_sub, hi.1.inverse_apply_self, norm_sub_rev (0, w)] at h6
    rw [h4] at h5
    refine h6.trans ((mul_le_mul_of_nonneg_left (h5.trans
      (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity)).trans_eq ?_)
    field_simp

section Beside

variable {E₁ F₁ Θ₁ E₂ F₂ Θ₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup Θ₁] [NormedSpace ℝ Θ₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup Θ₂] [NormedSpace ℝ Θ₂] {S₁ : E₁ →L[ℝ] F₁} {φ₁ : E₁ →L[ℝ] Θ₁}
  {S₂ : E₂ →L[ℝ] F₂} {φ₂ : E₂ →L[ℝ] Θ₂}

/-- Two operators side by side with further conditions. -/
private theorem isInvertible_prodMap_prod (h₁ : (S₁.prod φ₁).IsInvertible)
    (h₂ : (S₂.prod φ₂).IsInvertible) : ((S₁.prodMap S₂).prod (φ₁.prodMap φ₂)).IsInvertible ∧
      ∀ w : Θ₁ × Θ₂, ((S₁.prodMap S₂).prod (φ₁.prodMap φ₂)).inverse (0, w) =
        ((S₁.prod φ₁).inverse (0, w.1), (S₂.prod φ₂).inverse (0, w.2)) := by
  have h0 : ((S₁.prodMap S₂).prod (φ₁.prodMap φ₂)).IsInvertible :=
    (ContinuousLinearMap.isInvertible_equiv (f := .prodProdProdComm ℝ F₁ Θ₁ F₂ Θ₂)).comp
      (h₁.prodMap h₂)
  refine ⟨h0, fun w => ?_⟩
  have h1 := h₁.self_apply_inverse (0, w.1)
  have h2 := h₂.self_apply_inverse (0, w.2)
  rw [← h0.inverse_apply_self ((S₁.prod φ₁).inverse (0, w.1), (S₂.prod φ₂).inverse (0, w.2))]
  refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  exacts [(congrArg Prod.fst h1).symm, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h1).symm,
    (congrArg Prod.snd h2).symm]

/-- **Kernels of operators which split in the limit** into two operators side by side. -/
theorem IsExhausting.exists_kernel_prodMap [FiniteDimensional ℝ Θ₁] [FiniteDimensional ℝ Θ₂]
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} (hP : IsExhausting l P)
    (hT : IsSplitting l P T (S₁.prodMap S₂)) (h₁ : (S₁.prod φ₁).IsInvertible)
    (h₂ : (S₂.prod φ₂).IsInvertible) : ∃ u : ∀ i, Θ₁ × Θ₂ →L[ℝ] E i,
      (∀ᶠ i in l, ((T i).prod (φ₁.prodMap φ₂ ∘L (P i).cut)).IsInvertible ∧
        ∀ w, T i (u i w) = 0 ∧ φ₁.prodMap φ₂ ((P i).cut (u i w)) = w) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ w, ‖u i w - (P i).glue ((S₁.prod φ₁).inverse (0, w.1),
        (S₂.prod φ₂).inverse (0, w.2))‖ ≤ ε * ‖w‖ := by
  obtain ⟨h1, h2⟩ := isInvertible_prodMap_prod h₁ h₂
  obtain ⟨u, hu, hu'⟩ := hP.exists_kernel hT h1
  refine ⟨u, hu, fun ε hε => (hu' ε hε).mono fun i hi w => ?_⟩
  rw [← h2]
  exact hi w

end Beside

end FurtherProofs.InstantonKnot
