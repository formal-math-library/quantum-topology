/-
Further equations of operators on paths, which change.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Changes of further equations

We add finitely many equations to an operator on paths in a Hilbert space: the products with given
paths, its further rows, are to vanish.  Assume that they see multiples of given modes, up to the
operator itself and small errors.  Then the modes or other paths near them are rows with the same
sign, if the number of rows is even.

## Main results

* `FurtherProofs.InstantonKnot.Orients.eq_of_smul`: multiples of an even number of equations.
* `FurtherProofs.InstantonKnot.Orients.eq_of_rows`: **the sign does not change** with the rows.
-/

open ContinuousLinearMap MeasureTheory Set
open AffineMap (lineMap lineMap_apply_module)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Segments

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
  {S S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- Signs do not change on the way to an operator with the same corner. -/
theorem Orients.eq_of_isBelow [CompleteSpace E] [CompleteSpace F] (hσ : Orients 𝒟 σ)
    (hS : corner S ∈ 𝒟) (hc : corner S' = corner S) (i : S.IsInvertible)
    (h : ∀ z : unitInterval, IsBelow (lineMap S S' (z : ℝ))) :
    S'.IsInvertible ∧ σ S' = σ S := by
  have h1 := isInvertible_of_isBelow (T := fun z : unitInterval => lineMap S S' (z : ℝ))
    (AffineMap.lineMap_continuous.comp continuous_subtype_val) h (z₀ := 0) (by simpa using i)
  have h2 : S'.IsInvertible := by simpa using h1 1
  have h3 : sign S S = sign S S' := by
    refine sign_eq_of_segment (fun R hR => ?_) (fun R hR => ?_) ?_ ?_
    · rw [segment_same] at hR
      exact hR ▸ i
    · rw [segment_eq_image_lineMap] at hR
      obtain ⟨z, hz, rfl⟩ := hR
      exact h1 ⟨z, hz⟩
    · exact (sub_self (corner S)).symm ▸ zero_mem _
    · exact (sub_eq_zero.2 hc).symm ▸ zero_mem _
  exact ⟨h2, by rw [hσ.eq_mul_sign hS (hc ▸ hS) i h2, ← h3, sign_self, mul_one]⟩

/-- **Multiples of an even number of equations** have the same sign. -/
theorem Orients.eq_of_smul (hσ : Orients 𝒟 σ) (hS : corner S ∈ 𝒟) (hq : Even q) {c : ℝ}
    (hc : c ≠ 0) (h : ∀ x, S' x = ((S x).1, c • (S x).2)) (i : S.IsInvertible) :
    S'.IsInvertible ∧ σ S' = σ S := by
  have h0 (x : E × (Fin p → ℝ)) : (S' x).1 = (S x).1 := by rw [h]
  have h1 : corner S' = corner S := ContinuousLinearMap.ext fun x => h0 (x, 0)
  have h2 : S' = (ContinuousLinearEquiv.prodCongr (.refl ℝ F)
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).toContinuousLinearMap ∘L S :=
    ContinuousLinearMap.ext h
  have h3 : S'.IsInvertible := h2 ▸ ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ i
  have h4 : S' - S ∈ approximable _ _ := by
    convert comp_mem_approximable (.inr ℝ F (Fin q → ℝ)) (mem_approximable_of_finiteDimensional
      (.snd ℝ F (Fin q → ℝ) ∘L (S' - S)) (.inr inferInstance)) using 1
    exact ContinuousLinearMap.ext fun x => Prod.ext (sub_eq_zero.2 (h0 x)) rfl
  refine ⟨h3, ?_⟩
  rw [hσ.eq_mul_sign hS (h1 ▸ hS) i h3, sign_eq_relSign i h3 h4,
    WeakSpaces.relSign_eq_sign_det i h3 h0 (C := c • .id ℝ _) fun x y hx => by rw [h, hx]; rfl,
    ContinuousLinearMap.det]
  have h5 : (c • .id ℝ (Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] Fin q → ℝ).toLinearMap =
    c • LinearMap.id := rfl
  rw [h5, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
    sign_pos (hq.pow_pos hc)]
  simp

end Segments

private theorem le_of_mul_le {r k l n s M C ε : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hε : M * ε < 1)
    (h₁ : r ≤ M * (k + n)) (h₂ : n ≤ l + (C * k + ε * r)) (hk : k ≤ s) (hl : l ≤ s) :
    r ≤ M * (2 + C) / (1 - M * ε) * s := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h₂ hM
  have h4 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ M * (1 + C))
  have h5 := mul_le_mul_of_nonneg_left hl hM
  linarith

private theorem abs_le_of_near {z w a g l E : ℝ} (hz : z ∈ Icc 0 1) (hw : |w - g| ≤ E)
    (ha : |a - g| ≤ E) (hl : |(1 - z) * w + z * a| ≤ l) : |g| ≤ l + E := by
  rw [abs_le] at *
  have h1 := mul_le_mul_of_nonneg_left hw.1 (sub_nonneg.2 hz.2)
  have h2 := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 hz.2)
  have h3 := mul_le_mul_of_nonneg_left ha.1 hz.1
  have h4 := mul_le_mul_of_nonneg_left ha.2 hz.1
  constructor <;> linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R B K : PathOperator H} {m : ℕ}

/-- Operators whose solutions are bounded by the rows are bounded below. -/
private theorem isBelow_of_rows (hK : K = .id ℝ _ + B ∘L R)
    {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin m → ℝ)}
    (hS : ∀ x, (S x).1 = K x.1) {𝒯 : Set (SquarePaths H)} (h𝒯 : Dense 𝒯) {b : ℝ}
    (h : ∀ f ∈ 𝒯, ‖R f‖ ≤ b * ‖S (f, 0)‖) : IsBelow S := by
  have hcl : IsClosed {f | ‖R f‖ ≤ b * ‖S (f, 0)‖} := isClosed_le (by fun_prop) (by fun_prop)
  refine ⟨(1 + ‖B‖ * |b|)⁻¹, by positivity, fun ⟨f, y⟩ => (inv_mul_le_iff₀ (by positivity)).2 ?_⟩
  obtain rfl : y = 0 := Subsingleton.elim _ _
  have h1 : ‖R f‖ ≤ |b| * ‖S (f, 0)‖ := (hcl.closure_subset_iff.2 h (h𝒯 f)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _))
  have h2 : ‖K f‖ ≤ ‖S (f, 0)‖ := hS (f, 0) ▸ norm_fst_le (S (f, 0))
  have h3 : f = K f - B (R f) := by simp [hK]
  have h4 := (B.le_opNorm (R f)).trans (mul_le_mul_of_nonneg_left h1 B.opNorm_nonneg)
  have h5 := (congrArg norm h3).trans_le (norm_sub_le _ _)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  linarith

/-- **The sign does not change** with the rows: the rows `w i` see multiples of the modes `g i`, and
they may be replaced by rows `a i` near the modes. -/
theorem Orients.eq_of_rows [CompleteSpace H] {𝒟 : Set (PathOperator H)}
    {σ : BorderFunction (SquarePaths H) (SquarePaths H)} (hσ : Orients 𝒟 σ) (h𝒟 : K ∈ 𝒟)
    (hK : K = .id ℝ _ + B ∘L R) (hm : Even m) {g w a : Fin m → SquarePaths H}
    {S S' : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin m → ℝ)}
    (hS : ∀ x, S x = (K x.1, fun i => ⟪w i, R x.1⟫))
    (hS' : ∀ x, S' x = (K x.1, fun i => ⟪a i, R x.1⟫)) {𝒯 : Set (SquarePaths H)} (h𝒯 : Dense 𝒯)
    {M C c ε : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hc : c ≠ 0) (hε : 0 ≤ ε) (hMε : M * ε < 1)
    (hg : ∀ f ∈ 𝒯, ‖R f‖ ≤ M * (‖K f‖ + ‖fun i => ⟪g i, R f⟫‖))
    (hw : ∀ f ∈ 𝒯, ∀ i, |c * ⟪w i, R f⟫ - ⟪g i, R f⟫| ≤ C * ‖K f‖ + ε * ‖R f‖)
    (ha : ∀ i, ‖a i - g i‖ ≤ ε) (i : S.IsInvertible) : S'.IsInvertible ∧ σ S' = σ S := by
  have h1 : corner S = K := ContinuousLinearMap.ext fun f => congrArg Prod.fst (hS (f, 0))
  have h2 : corner S' = K := ContinuousLinearMap.ext fun f => congrArg Prod.fst (hS' (f, 0))
  obtain ⟨T, hT⟩ : ∃ T : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin m → ℝ),
    ∀ x, T x = ((S x).1, c • (S x).2) :=
    ⟨(.fst ℝ _ _ ∘L S).prod (c • .snd ℝ _ _ ∘L S), fun _ => rfl⟩
  obtain ⟨i', h3⟩ := hσ.eq_of_smul (h1 ▸ h𝒟) hm hc hT i
  have h4 : corner T = K := ContinuousLinearMap.ext fun f => (congrArg Prod.fst (hT (f, 0))).trans
    (congrArg Prod.fst (hS (f, 0)))
  have h5 (z : ℝ) (x : SquarePaths H × (Fin 0 → ℝ)) : lineMap T S' z x =
      (K x.1, fun i => (1 - z) * (c * ⟪w i, R x.1⟫) + z * ⟪a i, R x.1⟫) := by
    rw [lineMap_apply_module, add_apply, smul_apply, smul_apply, hT, hS, hS', Prod.smul_mk,
      Prod.smul_mk, Prod.mk_add_mk, ← add_smul, sub_add_cancel, one_smul]
    rfl
  rw [← h3]
  refine hσ.eq_of_isBelow (h4 ▸ h𝒟) (h2.trans h4.symm) i' fun z => ?_
  refine isBelow_of_rows hK (fun x => by rw [h5]) h𝒯 fun f hf => le_of_mul_le hM hC hMε (hg f hf)
    (l := ‖(lineMap T S' (z : ℝ) (f, 0)).2‖) ?_ (hk := by rw [h5]; exact norm_fst_le (K f, _))
      (norm_snd_le _)
  rw [h5]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h6 := norm_le_pi_norm (fun i => (1 - z) * (c * ⟪w i, R f⟫) + z * ⟪a i, R f⟫) j
  refine abs_le_of_near z.2 (hw f hf j) ?_ h6
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (ha j)
    (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity)))

end FurtherProofs.InstantonKnot
