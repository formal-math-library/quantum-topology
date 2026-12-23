/-
Operators with further unknowns and equations on the pieces of a manifold which is cut.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The pieces of invertible operators

Let operators over manifolds with longer and longer necks split in the limit.  If they are
invertible and their inverses have a common bound, then the operator on the pieces is invertible as
well, with a bound for the inverse.  So the signs of these operators are products.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.isInvertible_of_norm_le`: the operator on the pieces.
* `FurtherProofs.InstantonKnot.IsGlueing.isInvertible_and_sign_eq`: the operators on both pieces
  and their signs.
-/

open Filter Set Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c K : ℝ}

/-- An operator onto the whole space with a bound is invertible. -/
private theorem isInvertible_of_surjective [CompleteSpace E] [CompleteSpace F] {S : E →L[ℝ] F}
    (hK : ∀ x, ‖x‖ ≤ K * ‖S x‖) (hS : Function.Surjective S) : S.IsInvertible := by
  have h1 : S.ker = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
    have h2 := hK v
    rw [show S v = 0 from hv, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  exact ⟨.ofBijective S h1 (LinearMap.range_eq_top.2 hS),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

section Whole

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : ι → Pieces E F E' F'} {R G : ι → E →L[ℝ] F} {S : E' →L[ℝ] F'}

/-- Bounds for the operator on the pieces. -/
private theorem norm_le_of_isSplitting [l.NeBot] (hP : IsExhausting l P) (hc : 1 ≤ c)
    (hPc : ∀ᶠ i in l, (P i).IsBoundedBy c) (hG : IsSplitting l P G S)
    (hR : ∀ᶠ i in l, ∀ x, ‖x‖ ≤ K * ‖R i x‖) (hRG : Tendsto (fun i => R i - G i) l (𝓝 0)) (v : E') :
    ‖v‖ ≤ c ^ 2 * K * ‖S v‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨φ, hφ, hφv⟩ := exists_dual_vector'' ℝ v
  have h1 : Tendsto (fun i => φ ((P i).cut ((P i).glue v))) l (𝓝 ‖v‖) := by
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto φ).comp (hP.tendsto_comp φ)
    exact (congrArg 𝓝 hφv) ▸ h2
  set k := max K 0
  have hk : 0 ≤ k := le_max_right _ _
  have h2 {δ : ℝ} (hδ : 0 < δ) : ‖v‖ ≤ c ^ 2 * k * ‖S v‖ + c * k * (1 + c) * ‖v‖ * δ := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hPc, hG δ hδ, hR, (tendsto_norm_zero.comp hRG).eventually_le_const hδ] with i
      h3 h4 h5 h6
    set x := (P i).glue v
    have h7 : φ ((P i).cut x) ≤ c * ‖x‖ := (le_abs_self _).trans ((φ.le_of_opNorm_le hφ _).trans
      ((one_mul _).trans_le (h3.norm_cut x)))
    have h8 : ‖x‖ ≤ k * ‖R i x‖ :=
      (h5 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h9 : ‖R i x‖ ≤ c * ‖S v‖ + δ * ‖v‖ + δ * (c * ‖v‖) := by
      have e1 : R i x = (P i).glueF (S v) + (G i x - (P i).glueF (S v)) + (R i - G i) x := by
        rw [sub_apply]
        abel
      rw [e1]
      exact (norm_add₃_le).trans (add_le_add_three (h3.norm_glueF _) (h4.comm_glue v)
        (((R i - G i).le_of_opNorm_le h6 x).trans (mul_le_mul_of_nonneg_left (h3.norm_glue v)
          hδ.le)))
    calc φ ((P i).cut x) ≤ c * (k * (c * ‖S v‖ + δ * ‖v‖ + δ * (c * ‖v‖))) :=
          h7.trans (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h9 hk)) hc0)
      _ = _ := by ring
  have h3 : ‖v‖ ≤ c ^ 2 * k * ‖S v‖ := by
    have h4 : Tendsto (fun δ : ℝ => c ^ 2 * k * ‖S v‖ + c * k * (1 + c) * ‖v‖ * δ) (𝓝[>] 0)
        (𝓝 (c ^ 2 * k * ‖S v‖)) := by
      have h5 : Continuous fun δ : ℝ => c ^ 2 * k * ‖S v‖ + c * k * (1 + c) * ‖v‖ * δ := by fun_prop
      simpa using (h5.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono fun δ hδ => h2 hδ)
  rcases le_total 0 K with hK | hK
  · rwa [show k = K from max_eq_left hK] at h3
  · rw [show k = 0 from max_eq_right hK, mul_zero, zero_mul] at h3
    have h4 : v = 0 := norm_le_zero_iff.1 h3
    simp [h4]

/-- **The operator on the pieces is invertible** if the operators are, with common bounds. -/
theorem IsExhausting.isInvertible_of_norm_le [l.NeBot] [CompleteSpace E'] [CompleteSpace F']
    (hP : IsExhausting l P) (hc : 1 ≤ c) (hPc : ∀ᶠ i in l, (P i).IsBoundedBy c)
    (hG : IsSplitting l P G S)
    (hR : ∀ᶠ i in l, (R i).IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖R i x‖)
    (hRG : Tendsto (fun i => R i - G i) l (𝓝 0)) :
    S.IsInvertible ∧ ∀ v, ‖v‖ ≤ c ^ 2 * K * ‖S v‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h1 := norm_le_of_isSplitting hP hc hPc hG (hR.mono fun i hi => hi.2) hRG
  refine ⟨isInvertible_of_surjective h1 fun w => ?_, h1⟩
  have h3 : IsClosed (range S) := by
    refine AntilipschitzWith.isClosed_range (K := (c ^ 2 * K).toNNReal)
      (S.antilipschitz_of_bound fun v => (h1 v).trans (mul_le_mul_of_nonneg_right
        (Real.le_coe_toNNReal _) (norm_nonneg _))) S.uniformContinuous
  refine h3.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set k := max K 0
  have hk : 0 ≤ k := le_max_right _ _
  set M := 1 + (c + 1) * (k * (c * ‖w‖))
  have hM : 0 < M := by positivity
  have hδ : 0 < ε / (2 * M) := by positivity
  have h5 := Metric.tendsto_nhds.1 (hP.tendsto_glueF w) _ hδ
  obtain ⟨i, h5, h6, ⟨h7, h8⟩, h9, h10⟩ := (hPc.and ((hG _ hδ).and (hR.and
    (((tendsto_norm_zero.comp hRG).eventually_le_const hδ).and h5)))).exists
  set u := (R i).inverse ((P i).glueF w)
  have h11 : R i u = (P i).glueF w := h7.self_apply_inverse _
  have h12 : ‖u‖ ≤ k * (c * ‖w‖) := by
    refine ((h8 u).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left ?_ hk)
    rw [h11]
    exact h5.norm_glueF w
  refine ⟨S ((P i).cut u), mem_range_self _, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h13 : S ((P i).cut u) - w = ((P i).cutF ((P i).glueF w) - w) +
      (S ((P i).cut u) - (P i).cutF (G i u)) + -(P i).cutF ((R i - G i) u) := by
    rw [sub_apply, h11, map_sub]
    abel
  rw [h13]
  have h14 : ‖-(P i).cutF ((R i - G i) u)‖ ≤ c * (ε / (2 * M) * ‖u‖) := by
    rw [norm_neg]
    exact (h5.norm_cutF _).trans (mul_le_mul_of_nonneg_left ((R i - G i).le_of_opNorm_le h9 u) hc0)
  refine (norm_add₃_le.trans (add_le_add_three ((dist_eq_norm _ _).symm.trans_le h10.le)
    (h6.comm_cut u) h14)).trans_lt ?_
  have h15 : ε / (2 * M) + ε / (2 * M) * ‖u‖ + c * (ε / (2 * M) * ‖u‖) ≤ ε / (2 * M) * M := by
    have h16 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ ε / (2 * M) * (c + 1))
    simp only [M]
    linarith
  refine h15.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end Whole

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

/-- Operators with the same corner differ by operators of finite rank. -/
private theorem sub_mem_of_corner_eq {p q : ℕ} {S S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (h : corner S' = corner S) : S' - S ∈ approximable (E × (Fin p → ℝ)) (F × (Fin q → ℝ)) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  have h1 : .fst ℝ F (Fin q → ℝ) ∘L (S' - S) =
      (.fst ℝ F (Fin q → ℝ) ∘L (S' - S) ∘L .inr ℝ E (Fin p → ℝ)) ∘L .snd ℝ E (Fin p → ℝ) :=
    ContinuousLinearMap.ext fun x => by
      have h2 : ((S' - S) (x.1, 0)).1 = 0 := sub_eq_zero.2 (DFunLike.congr_fun h x.1)
      have h3 : (S' - S) x = (S' - S) (x.1, 0) + (S' - S) (0, x.2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact (congrArg Prod.fst h3).trans ((congrArg (· + _) h2).trans (zero_add _))
  rw [h1]
  exact comp_mem_approximable _ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))

section Parts

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- The summands of an invertible operator are invertible. -/
private theorem isInvertible_of_together (h : (together S₁ S₂).IsInvertible)
    (hK : ∀ x, ‖x‖ ≤ K * ‖together S₁ S₂ x‖) :
    (S₁.IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖S₁ x‖) ∧ S₂.IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖S₂ x‖ := by
  have h1 (x : E₁ × (Fin p₁ → ℝ)) (y : E₂ × (Fin p₂ → ℝ)) :
      together S₁ S₂ ((deal E₁ E₂ (append p₁ p₂)).symm (x, y)) =
        (deal F₁ F₂ (append q₁ q₂)).symm (S₁ x, S₂ y) := together_apply (x.1, y.1) x.2 y.2
  have h2 (x : E₁ × (Fin p₁ → ℝ)) (y : E₂ × (Fin p₂ → ℝ)) : ‖(x, y)‖ ≤ K * ‖(S₁ x, S₂ y)‖ := by
    have h3 := hK ((deal E₁ E₂ (append p₁ p₂)).symm (x, y))
    rwa [h1, norm_deal_symm (norm_append _ _), norm_deal_symm (norm_append _ _)] at h3
  have h3 (x : E₁ × (Fin p₁ → ℝ)) : ‖x‖ ≤ K * ‖S₁ x‖ := by simpa [Prod.norm_mk] using h2 x 0
  have h4 (y : E₂ × (Fin p₂ → ℝ)) : ‖y‖ ≤ K * ‖S₂ y‖ := by simpa [Prod.norm_mk] using h2 0 y
  have h5 (a : F₁ × (Fin q₁ → ℝ)) (b : F₂ × (Fin q₂ → ℝ)) : ∃ x y, S₁ x = a ∧ S₂ y = b := by
    obtain ⟨e, he⟩ := h
    obtain ⟨z, hz⟩ := e.surjective ((deal F₁ F₂ (append q₁ q₂)).symm (a, b))
    obtain ⟨⟨x, y⟩, rfl⟩ := (deal E₁ E₂ (append p₁ p₂)).symm.surjective z
    have h6 := (deal F₁ F₂ (append q₁ q₂)).symm.injective ((h1 x y).symm.trans
      ((DFunLike.congr_fun he _).symm.trans hz))
    exact ⟨x, y, congrArg Prod.fst h6, congrArg Prod.snd h6⟩
  exact ⟨⟨isInvertible_of_surjective h3 fun a => (h5 a 0).imp fun x ⟨_, h, _⟩ => h, h3⟩,
    isInvertible_of_surjective h4 fun b => (h5 0 b).choose_spec.imp fun y h => h.2, h4⟩

end Parts

variable [CompleteSpace E] [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂]
  [CompleteSpace F₂] {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ : BorderFunction E F}
  {σ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {χ : ℤ}
  {R : ι → E × (Fin (p₁ + p₂) → ℝ) →L[ℝ] F × (Fin (q₁ + q₂) → ℝ)}

/-- **The pieces of invertible operators are invertible**, and their signs multiply. -/
theorem IsGlueing.isInvertible_and_sign_eq [l.NeBot] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hσ : Orients 𝒟 σ) (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hc : 1 ≤ c)
    (hP : ∀ᶠ i in l, (P i).IsBoundedBy c) (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂)
    (hR : ∀ᶠ i in l, corner (R i) ∈ 𝒟 ∧ (R i).IsInvertible ∧ ∀ x, ‖x‖ ≤ K * ‖R i x‖)
    (hs : IsSplitting l P (fun i => corner (R i)) ((corner S₁).prodMap (corner S₂)))
    (hb : Tendsto (fun i => R i - (P i).glued (corner (R i)) (together S₁ S₂)) l (𝓝 0)) :
    (S₁.IsInvertible ∧ ∀ x, ‖x‖ ≤ c ^ 2 * K * ‖S₁ x‖) ∧
      (S₂.IsInvertible ∧ ∀ x, ‖x‖ ≤ c ^ 2 * K * ‖S₂ x‖) ∧
      ∀ᶠ i in l, σ (R i) = (-1) ^ (p₁ * (p₂ + q₂)) * (χ * (σ₁ S₁ * σ₂ S₂)) := by
  have h1 : HasCompactBorder (E' := E₁ × E₂) (F' := F₁ × F₂) (together S₁ S₂) :=
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  rw [← corner_together] at hs
  have h2 := h.isExhausting.isSplitting_glued hs h1
  have h0 := h.isExhausting.extend (U := Fin (p₁ + p₂) → ℝ) (W := Fin (q₁ + q₂) → ℝ)
  obtain ⟨h3, h4⟩ := h0.isInvertible_of_norm_le hc (hP.mono fun i hi => hi.extend hc) h2
    (hR.mono fun i hi => hi.2) hb
  obtain ⟨h5, h6⟩ := isInvertible_of_together h3 h4
  refine ⟨h5, h6, ?_⟩
  obtain ⟨ε, hε, h7⟩ := hχ S₁ S₂ hS₁ hS₂ h5.1 h6.1
  have hk : 0 < (max K 1)⁻¹ := by positivity
  filter_upwards [h7, hR, hs ε hε, (tendsto_norm_zero.comp hb).eventually_lt_const hk] with i e₁
    ⟨e₂, e₃, e₄⟩ e₅ e₆
  rw [corner_together] at e₅
  rw [← e₁ _ e₂ e₅]
  set G := (P i).glued (corner (R i)) (together S₁ S₂)
  have e₇ : corner G = corner (R i) := Pieces.corner_glued
  have e₈ (x) : (max K 1)⁻¹ * ‖x‖ ≤ ‖R i x‖ := (inv_mul_le_iff₀ (by positivity)).2
    ((e₄ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have e₉ : ‖G - R i‖ < (max K 1)⁻¹ := (norm_sub_rev _ _).trans_lt e₆
  have f₁ := isInvertible_of_norm_sub_lt e₃ e₈ e₉
  have f₂ := sub_mem_of_corner_eq e₇
  have f₃ := hσ.mul_eq_sign e₂ (e₇ ▸ e₂) e₃ f₁
  rw [sign_eq_relSign e₃ f₁ f₂, relSign_eq_one_of_norm_lt e₃ f₂ e₈ e₉] at f₃
  have f₄ := hσ.mul_self (e₇ ▸ e₂) f₁
  linear_combination σ G * f₃ - σ (R i) * f₄

end FurtherProofs.InstantonKnot
