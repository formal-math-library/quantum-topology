/-
An operator which is moved away has the same sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CylinderSigns

/-!
# Operators which are moved

If an operator over a cylinder is glued behind an operator which does not change with the time, the
result looks like the operator itself, moved to a late time.  A movement does not change signs: it
is twice the movement by half the time.

## Main definition

* `FurtherProofs.InstantonKnot.movedBy a b S`: the operator `S` after changes of the two spaces.

## Main results

* `FurtherProofs.InstantonKnot.sign_movedBy_movedBy`: to move an operator twice does not change
  signs.
* `FurtherProofs.InstantonKnot.isNeutral_of_tendsto`: operators which look like moved operators.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E₀ F₀ U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The operator `S` after changes of the two spaces. -/
def movedBy (a : E ≃ₗᵢ[ℝ] E) (b : F ≃ₗᵢ[ℝ] F) (S : E × U →L[ℝ] F × W) : E × U →L[ℝ] F × W :=
  (b : F →L[ℝ] F).prodMap (.id ℝ W) ∘L S ∘L (a : E →L[ℝ] E).prodMap (.id ℝ U)

variable {a : E ≃ₗᵢ[ℝ] E} {b : F ≃ₗᵢ[ℝ] F}

theorem movedBy_apply (S : E × U →L[ℝ] F × W) (x : E × U) :
    movedBy a b S x = (b (S (a x.1, x.2)).1, (S (a x.1, x.2)).2) := rfl

theorem corner_movedBy (S : E × U →L[ℝ] F × W) :
    corner (movedBy a b S) = (b : F →L[ℝ] F) ∘L corner S ∘L (a : E →L[ℝ] E) := rfl

theorem isInvertible_movedBy {S : E × U →L[ℝ] F × W} (hS : S.IsInvertible) :
    (movedBy a b S).IsInvertible :=
  (ContinuousLinearMap.IsInvertible.prodMap ⟨b.toContinuousLinearEquiv, rfl⟩
    ⟨.refl ℝ W, rfl⟩).comp (hS.comp (ContinuousLinearMap.IsInvertible.prodMap
      ⟨a.toContinuousLinearEquiv, rfl⟩ ⟨.refl ℝ U, rfl⟩))

/-- Moved operators have the same bounds from below. -/
theorem norm_movedBy (S : E × U →L[ℝ] F × W) (x : E × U) :
    ‖movedBy a b S x‖ = ‖S (a x.1, x.2)‖ := by
  rw [movedBy_apply, Prod.norm_def, Prod.norm_def, b.norm_map]

variable {p q : ℕ} {V : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- **To move an operator twice** does not change its signs. -/
theorem sign_movedBy_movedBy [CompleteSpace E] [CompleteSpace F] (hV : V.IsInvertible)
    (h : corner (movedBy a b V) - corner V ∈ approximable E F)
    (h' : corner (movedBy a b (movedBy a b V)) - corner (movedBy a b V) ∈ approximable E F) :
    sign V (movedBy a b (movedBy a b V)) = 1 := by
  have h1 := isInvertible_movedBy (a := a) (b := b) hV
  rw [← sign_mul_sign hV h1 (isInvertible_movedBy h1) h h', show sign (movedBy a b V)
    (movedBy a b (movedBy a b V)) = sign V (movedBy a b V) from sign_comp_prodMap hV h1 h
      ⟨a.toContinuousLinearEquiv, rfl⟩ ⟨b.toContinuousLinearEquiv, rfl⟩]
  rcases sign_eq_one_or hV h1 h with h2 | h2 <;> rw [h2] <;> norm_num

/-- An operator which is glued behind an operator without further unknowns is near the moved
operator if this is so for the unknowns and equations. -/
private theorem norm_glued_sub_movedBy_le {P : Pieces E F (E₀ × E) (F₀ × F)} {S : E × U →L[ℝ] F × W}
    {R : (E₀ × E) × U →L[ℝ] (F₀ × F) × W} {ε : ℝ}
    (hR : ∀ u, (R (0, u)).1 = (0, (S (0, u)).1))
    (hR' : ∀ x u, (R (x, u)).2 = (S (x.2, u)).2)
    (hb : ∀ u, ‖P.glueF (0, (S (0, u)).1) - b (S (0, u)).1‖ ≤ ε * ‖u‖)
    (ha : ∀ x, ‖(S ((P.cut x).2 - a x, 0)).2‖ ≤ ε * ‖x‖) (hε : 0 ≤ ε) :
    ‖P.glued (corner (movedBy a b S)) R - movedBy a b S‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun ⟨x, u⟩ => ?_
  have h1 : (P.glued (corner (movedBy a b S)) R - movedBy a b S) (x, u) =
      (P.glueF (0, (S (0, u)).1) - b (S (0, u)).1, (S ((P.cut x).2 - a x, 0)).2) := by
    have h2 (y : E) : S (y, u) = S (y, 0) + S (0, u) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h3 : S ((P.cut x).2 - a x, 0) = S ((P.cut x).2, u) - S (a x, u) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
    rw [sub_apply, Pieces.glued_apply, movedBy_apply, corner_movedBy, hR, hR', h3]
    refine Prod.ext ?_ rfl
    show b (S (a x, 0)).1 + _ - b (S (a x, u)).1 = _
    rw [h2 (a x), Prod.fst_add, map_add]
    exact add_sub_add_left_eq_sub _ _ _
  rw [h1]
  exact max_le ((hb u).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε))
    ((ha x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε))

private theorem cons_zero (x : (Fin 0 → ℝ) × Tail) : Tail.cons 0 x = x.2 := by
  ext k
  rw [Tail.cons_apply, dif_neg (Nat.not_lt_zero k)]
  rfl

private theorem padded_together_zero {K : E₀ × (Fin 0 → ℝ) →L[ℝ] F₀ × (Fin 0 → ℝ)} (x : E₀ × E)
    (u : Tail) : padded (E := E₀ × E) (F := F₀ × F) (together K V) (x, u) =
      (((K (x.1, 0)).1, (padded V (x.2, u)).1), (padded V (x.2, u)).2) := by
  have h : (Tail.cons 0).symm u = (0, u) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, cons_zero]
  rw [padded_together]
  show (deal F₀ F (Tail.cons 0)).symm (K.prodMap (padded V) (deal E₀ E (Tail.cons 0) (x, u))) = _
  rw [deal_apply, deal_symm_apply, h, cons_zero]
  rfl

variable {ι : Type*} {l : Filter ι}

/-- The moved operator is near the glued operator. -/
private theorem eventually_norm_sub_lt {P : ι → Pieces E F (E₀ × E) (F₀ × F)}
    (hP : IsExhausting l P) (K : E₀ × (Fin 0 → ℝ) →L[ℝ] F₀ × (Fin 0 → ℝ))
    (V : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) {a : ι → E ≃ₗᵢ[ℝ] E} {b : ι → F ≃ₗᵢ[ℝ] F}
    (ha : ∀ φ : E →L[ℝ] ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ x, |φ (((P i).cut x).2 - a i x)| ≤ ε * ‖x‖)
    (hb : ∀ w, Tendsto (fun i => (P i).glueF (0, w) - b i w) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ‖padded ((P i).glued (corner (movedBy (a i) (b i) V)) (together K V)) -
      padded (movedBy (a i) (b i) V)‖ < ε := by
  obtain ⟨c, hc⟩ := hP.exists_isBoundedBy
  have h0 := padded_sub_prodMap_mem V
  have h1 : .fst ℝ F Tail ∘L padded V ∘L .inr ℝ E Tail ∈ approximable Tail F := by
    convert comp_mem_approximable (.fst ℝ F Tail) (mem_approximable_comp h0 (.inr ℝ E Tail)) using 1
    ext1 u
    simp [show V (0, 0) = 0 from map_zero V]
  have h2 : .snd ℝ F Tail ∘L padded V ∘L .inl ℝ E Tail ∈ approximable E Tail := by
    convert comp_mem_approximable (.snd ℝ F Tail) (mem_approximable_comp h0 (.inl ℝ E Tail)) using 1
    ext1 u
    simp
  have h3 : ∀ᶠ i in l, ‖(P i).glueF ∘L .inr ℝ F₀ F - (b i : F →L[ℝ] F)‖ ≤ max c 0 + 1 := by
    refine hc.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((hi.norm_glueF _).trans ?_) ((b i).norm_map w).le)
    refine (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _)).trans_eq ?_
    exact congrArg _ (by simp)
  have h4 : ∀ᶠ i in l, ‖.snd ℝ E₀ E ∘L (P i).cut - (a i : E →L[ℝ] E)‖ ≤ max c 0 + 1 := by
    refine hc.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_snd_le _).trans ((hi.norm_cut w).trans
      (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _)))) ((a i).norm_map w).le)
  have h5 := tendsto_comp_of_mem_approximable h1 h3 (A₀ := 0) hb
  have h6 := tendsto_of_mem_approximable_comp h2 h4 (A₀ := 0) fun φ => by
    refine Metric.tendsto_nhds.2 fun δ hδ => (ha φ _ (half_pos hδ)).mono fun i hi => ?_
    rw [ContinuousLinearMap.comp_zero, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hδ).le hi).trans_lt (half_lt_self hδ)
  rw [ContinuousLinearMap.zero_comp] at h5
  rw [ContinuousLinearMap.comp_zero] at h6
  filter_upwards [h5.norm.eventually_lt_const (norm_zero.trans_lt (half_pos hε)),
    h6.norm.eventually_lt_const (norm_zero.trans_lt (half_pos hε))] with i h7 h8
  rw [Pieces.padded_glued]
  refine (norm_glued_sub_movedBy_le (S := padded V) (ε := ε / 2) (fun u => ?_) (fun x u => ?_)
    (fun u => ContinuousLinearMap.le_of_opNorm_le _ h7.le u)
    (fun x => ContinuousLinearMap.le_of_opNorm_le _ h8.le x) (half_pos hε).le).trans_lt
      (half_lt_self hε)
  · rw [padded_together_zero]
    exact congrArg (·, (padded V (0, u)).1) (congrArg Prod.fst (map_zero K))
  · rw [padded_together_zero]

/-- **Operators which look like moved operators** have the same signs. -/
theorem isNeutral_of_tendsto [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₀]
    [CompleteSpace F₀] {P : ι → Pieces E F (E₀ × E) (F₀ × F)} (hP : IsExhausting l P)
    {𝒟 : Set (E →L[ℝ] F)} (h𝒟 : ∀ T ∈ 𝒟, ∀ T' ∈ 𝒟, T' - T ∈ approximable E F)
    {a : ι → E ≃ₗᵢ[ℝ] E} {b : ι → F ≃ₗᵢ[ℝ] F}
    (hab : ∀ i, ∀ T ∈ 𝒟, (b i : F →L[ℝ] F) ∘L T ∘L (a i : E →L[ℝ] E) ∈ 𝒟)
    (ha : ∀ φ : E →L[ℝ] ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ x,
      |φ (((P i).cut x).2 - a i (a i x))| ≤ ε * ‖x‖)
    (hb : ∀ w, Tendsto (fun i => (P i).glueF (0, w) - b i (b i w)) l (𝓝 0))
    {T₀ : E₀ →L[ℝ] F₀} {T : E →L[ℝ] F} {M : ι → E →L[ℝ] F} (hs : IsSplitting l P M (T₀.prodMap T))
    (hM : ∀ i, (b i : F →L[ℝ] F) ∘L ((b i : F →L[ℝ] F) ∘L T ∘L (a i : E →L[ℝ] E)) ∘L
      (a i : E →L[ℝ] E) = M i) {K : E₀ × (Fin 0 → ℝ) →L[ℝ] F₀ × (Fin 0 → ℝ)}
    (hKT : corner K = T₀) (hK : K.IsInvertible) (hVT : corner V = T) (hV : T ∈ 𝒟)
    (hi : V.IsInvertible) : IsNeutral l P 𝒟 K V := by
  subst hKT hVT
  obtain rfl : (fun i => corner (movedBy (a i) (b i) (movedBy (a i) (b i) V))) = M := funext hM
  obtain ⟨c, hc⟩ := exists_isInvertibleBy (isInvertible_padded hi)
  have hi' := isInvertible_together hK hi
  obtain ⟨ε₁, hε₁, h₁⟩ := hP.exists_isInvertible_glued hi'
  obtain ⟨ε₂, hε₂, h₂⟩ := hP.exists_sign_glued_eq hi' hi' (by rw [sub_self]; exact zero_mem _)
  rw [corner_together] at h₁ h₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [h₁, h₂, hs _ (lt_min hε₁ hε₂), eventually_norm_sub_lt hP K V
    (a := fun i => (a i).trans (a i)) (b := fun i => (b i).trans (b i)) ha hb
      (inv_pos.2 (show 0 < max c 1 by positivity))] with i h₁ h₂ h₃ h₄ T hT h₅
  have hM := isInvertible_movedBy (a := a i) (b := b i) hi
  have hM' := isInvertible_movedBy (a := a i) (b := b i) hM
  have hMV : corner (movedBy (a i) (b i) V) ∈ 𝒟 := hab i _ hV
  have hMV' : corner (movedBy (a i) (b i) (movedBy (a i) (b i) V)) ∈ 𝒟 := hab i _ hMV
  have hG := h₁ _ (h₃.mono (min_le_left _ _))
  have hG' := h₁ _ (h₅.mono (min_le_left _ _))
  have e : corner ((P i).glued (corner (movedBy (a i) (b i) (movedBy (a i) (b i) V)))
      (together K V)) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have e' : corner ((P i).glued T (together K V)) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have h₆ : sign (movedBy (a i) (b i) (movedBy (a i) (b i) V)) ((P i).glued
      (corner (movedBy (a i) (b i) (movedBy (a i) (b i) V))) (together K V)) = 1 := by
    refine relSign_eq_one_of_norm_lt (isInvertible_padded hM')
      (padded_sub_padded_mem hM' hG (h𝒟 _ hMV' _ e)) (fun x => ?_) h₄
    have h7 : ‖padded (movedBy (a i) (b i) (movedBy (a i) (b i) V)) x‖ =
        ‖padded V (a i (a i x.1), x.2)‖ :=
      (norm_movedBy (movedBy (a i) (b i) (padded V)) x).trans (norm_movedBy _ _)
    have h8 : ‖(a i (a i x.1), x.2)‖ = ‖x‖ := by
      rw [Prod.norm_def, Prod.norm_def, (a i).norm_map, (a i).norm_map]
    rw [inv_mul_le_iff₀ (by positivity), h7, ← h8]
    exact (hc.norm_le _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [← sign_mul_sign hi hM' hG' (h𝒟 _ hV _ hMV') (h𝒟 _ hMV' _ e'), ← sign_mul_sign hM' hG hG'
    (h𝒟 _ hMV' _ e) (h𝒟 _ e _ e'), sign_movedBy_movedBy hi (h𝒟 _ hV _ hMV) (h𝒟 _ hMV _ hMV'), h₆,
    h₂ _ _ (h₃.mono (min_le_right _ _)) (h₅.mono (min_le_right _ _)) (h𝒟 _ hMV' _ hT), sign_self,
    mul_one, mul_one]

end FurtherProofs.InstantonKnot
