/-
Windows of frames and deep steps of a cocompact Fuchsian group.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Coding

/-!
# Windows of frames and deep steps

A window of a frame is a translate, by a lift of the image of the Fuchsian homomorphism, of one of
finitely many triples of endpoints, seen from the frame in three fixed intervals.  If one frame
is the other times a deep matrix, the interval of the window of the first lies strictly inside
that of the second, and for bounded matrices only finitely many steps lead from the one window to
the other.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.IsWindow`: windows.
* `GarsideBaxter.HigherTeichmuller.IsDeep`: deep matrices.
* `GarsideBaxter.HigherTeichmuller.exists_windowFamily`: every frame has a window.
* `GarsideBaxter.HigherTeichmuller.IsWindow.step`: the step to a deeper window.
* `GarsideBaxter.HigherTeichmuller.exists_finite_steps`: finiteness of the bounded steps.
-/

open Matrix FockGoncharov Projectivization Topology Pointwise GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}
  {T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ))}

/-- A matrix is deep when it carries the lines of slope at least `1 / 2` in absolute value to
lines of slope more than `4`, with room to spare. -/
def IsDeep (P : SL(2, ℝ)) : Prop :=
  4 * (|P.1 1 0| + 2 * |P.1 1 1|) + 2 * |P.1 0 1| < |P.1 0 0|

/-- `(g, t)` is a **window** of the frame `e`: `t` is one of the triples `T`, and in the frame
`L⁻¹ e ∈ C`, for a lift `L` of `ρ₀ g`, its slopes lie in the three standard intervals. -/
def IsWindow (ρ₀ : Γ →* PSL(2, ℝ)) (C : Set SL(2, ℝ)) (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)))
    (e : SL(2, ℝ)) (g : Γ) (t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  t ∈ T ∧ ∃ (L : SL(2, ℝ)) (v : Fin 3 → Fin 2 → ℝ), (L : PSL(2, ℝ)) = ρ₀ g ∧ L⁻¹ * e ∈ C ∧
    InWindow (L⁻¹ * e) v ∧ ∀ i, ∃ h : v i ≠ 0, t i = mk ℝ (v i) h

/-- Every frame has a window in one finite family of triples of endpoints. -/
theorem exists_windowFamily (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    ∃ T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)), (∀ t ∈ T, ∀ i, t i ∈ geodesicEndpoints ρ₀) ∧
      ∀ e, ∃ g t, IsWindow ρ₀ C T e g t := by
  classical
  obtain ⟨V, hV, hVC⟩ := exists_windows hC hcov
  refine ⟨V.attach.image fun v i => mk ℝ (v.1 i) (hV v.1 v.2 i).1, fun t ht i => ?_, fun e => ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
    exact (hV v.1 v.2 i).2
  · obtain ⟨g, L, hL, hc⟩ := hcov e
    obtain ⟨v, hv, hwin⟩ := hVC _ hc
    exact ⟨g, _, Finset.mem_image.2 ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, L, v, hL, hc, hwin,
      fun i => ⟨(hV v hv i).1, rfl⟩⟩

/-- A lift of an image carries windows to windows. -/
theorem IsWindow.smul {e : SL(2, ℝ)} {g γ : Γ} {t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)}
    (h : IsWindow ρ₀ C T e g t) {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ γ) :
    IsWindow ρ₀ C T (M * e) (γ * g) t := by
  obtain ⟨ht, L, v, hL, hc, hwin, hv⟩ := h
  refine ⟨ht, M * L, v, ?_, ?_, ?_, hv⟩
  · rw [map_mul, ← hM, ← hL]
    rfl
  · simpa [mul_assoc] using hc
  · simpa [mul_assoc] using hwin

/-- The axis point of a frame lies beyond the inner point of its window. -/
theorem IsWindow.isInPositiveOrder_axis {e : SL(2, ℝ)} {g : Γ} {t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)}
    (h : IsWindow ρ₀ C T e g t) {w : Fin 2 → ℝ} (hw : w ≠ 0) (hw1 : w 1 = 0) :
    ∃ L : SL(2, ℝ), (L : PSL(2, ℝ)) = ρ₀ g ∧
      IsInPositiveOrder ![t 0, t 1, t 2, L⁻¹ • e • mk ℝ w hw] := by
  obtain ⟨-, L, v, hL, -, hwin, hv⟩ := h
  choose hv ht using hv
  set c := L⁻¹ * e with hc
  set x : Fin 3 → ℝ := fun i => ((c⁻¹).1 *ᵥ v i) 0 / ((c⁻¹).1 *ᵥ v i) 1 with hx
  have b0 : x 0 ∈ Set.Ioo (-2 : ℝ) (-(1 / 2)) := (hwin 0).2
  have b1 : x 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := (hwin 1).2
  have b2 : x 2 ∈ Set.Ioo (3 : ℝ) 4 := (hwin 2).2
  have haxis : L⁻¹ • e • mk ℝ w hw = mk ℝ ((c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0])
      (mulVec_ne_zero c fun h => one_ne_zero (congrFun h 0)) := by
    rw [smul_smul, ← hc, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (w 0) ?_
    rw [← Matrix.mulVec_smul]
    congr 1
    ext k
    fin_cases k <;> simp [hw1]
  refine ⟨L, hL, (isInPositiveOrder_iff _).2 ⟨fun i => (c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    ![![x 0, 1], ![x 1, 1], ![x 2, 1], ![1, 0]] i, fun i => ?_, fun i j hij => ?_⟩⟩
  · refine ⟨mulVec_ne_zero c (by fin_cases i <;> simp), ?_⟩
    fin_cases i
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 0) (hwin 0).1 1 one_ne_zero
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 1) (hwin 1).1 1 one_ne_zero
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 2) (hwin 2).1 1 one_ne_zero
    · exact haxis
  · rw [crossValue_mulVec, c.2, one_mul]
    fin_cases i <;> fin_cases j <;> simp [crossValue] at hij ⊢ <;>
      linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

/-- A deep matrix makes the image of a line of slope at least `1 / 2` steep, and is monotone on
such lines. -/
theorem IsDeep.image {P : SL(2, ℝ)} (hP : IsDeep P) {s : ℝ} (hs : |s| ≤ 2) :
    P.1 0 0 + P.1 0 1 * s ≠ 0 ∧
      |(P.1 1 0 + P.1 1 1 * s) / (P.1 0 0 + P.1 0 1 * s)| < 1 / 4 := by
  have h1 : |P.1 0 1 * s| ≤ 2 * |P.1 0 1| := by
    rw [abs_mul, mul_comm]
    gcongr
  have h2 : |P.1 1 0 + P.1 1 1 * s| ≤ |P.1 1 0| + 2 * |P.1 1 1| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm]
    gcongr
  have h3 := abs_sub_abs_le_abs_add (P.1 0 0) (P.1 0 1 * s)
  have h4 : 4 * |P.1 1 0 + P.1 1 1 * s| < |P.1 0 0 + P.1 0 1 * s| := by
    unfold IsDeep at hP
    linarith
  have h5 : 0 < |P.1 0 0 + P.1 0 1 * s| := by linarith [abs_nonneg (P.1 1 0 + P.1 1 1 * s)]
  refine ⟨abs_pos.1 h5, ?_⟩
  rw [abs_div, div_lt_iff₀ h5]
  linarith

/-- The images of lines under a deep matrix keep their order. -/
theorem IsDeep.image_lt {P : SL(2, ℝ)} (hP : IsDeep P) {s s' : ℝ} (hs : |s| ≤ 2) (hs' : |s'| ≤ 2)
    (h : s < s') : (P.1 1 0 + P.1 1 1 * s) / (P.1 0 0 + P.1 0 1 * s) <
      (P.1 1 0 + P.1 1 1 * s') / (P.1 0 0 + P.1 0 1 * s') := by
  obtain ⟨hne, -⟩ := hP.image hs
  obtain ⟨hne', -⟩ := hP.image hs'
  have hdet : P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact P.2
  have hsame : 0 < (P.1 0 0 + P.1 0 1 * s) * (P.1 0 0 + P.1 0 1 * s') := by
    have hb : ∀ u : ℝ, |u| ≤ 2 → |P.1 0 1 * u| < |P.1 0 0| := fun u hu => by
      have : |P.1 0 1 * u| ≤ 2 * |P.1 0 1| := by
        rw [abs_mul, mul_comm]
        gcongr
      unfold IsDeep at hP
      linarith [abs_nonneg (P.1 1 0), abs_nonneg (P.1 1 1)]
    obtain ⟨l, r⟩ := abs_lt.1 (hb s hs)
    obtain ⟨l', r'⟩ := abs_lt.1 (hb s' hs')
    rcases le_or_gt 0 (P.1 0 0) with hp | hp
    · rw [abs_of_nonneg hp] at l r l' r'
      exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_neg hp] at l r l' r'
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have e : (P.1 1 0 + P.1 1 1 * s') / (P.1 0 0 + P.1 0 1 * s') -
      (P.1 1 0 + P.1 1 1 * s) / (P.1 0 0 + P.1 0 1 * s) =
      (s' - s) / ((P.1 0 0 + P.1 0 1 * s) * (P.1 0 0 + P.1 0 1 * s')) := by
    rw [div_sub_div _ _ hne' hne, mul_comm (P.1 0 0 + P.1 0 1 * s) (P.1 0 0 + P.1 0 1 * s')]
    congr 1
    linear_combination (s' - s) * hdet
  linarith [div_pos (sub_pos.2 h) hsame]

/-- **A step to a deeper window** maps the closed interval of its end into the open interval of
its start. -/
theorem IsWindow.step {e P : SL(2, ℝ)} {g g' : Γ} {t t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ)}
    (h : IsWindow ρ₀ C T e g t) (h' : IsWindow ρ₀ C T (e * P) g' t') (hP : IsDeep P) :
    ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ₀ (g⁻¹ * g') ∧
      IsInPositiveOrder ![t 0, t 1, t 2, M • t' 1, M • t' 2, M • t' 0] := by
  obtain ⟨-, L, v, hL, -, hwin, hv⟩ := h
  obtain ⟨-, L', v', hL', -, hwin', hv'⟩ := h'
  choose hv ht using hv
  choose hv' ht' using hv'
  refine ⟨L⁻¹ * L', by rw [map_mul, map_inv, ← hL, ← hL']; rfl, ?_⟩
  set c := L⁻¹ * e with hc
  set c' := L'⁻¹ * (e * P) with hc'
  set M := L⁻¹ * L'
  have hMc : c⁻¹ * M = P * c'⁻¹ := by simp [c, c', M, mul_assoc]
  set x : Fin 3 → ℝ := fun i => ((c⁻¹).1 *ᵥ v i) 0 / ((c⁻¹).1 *ᵥ v i) 1 with hx
  set y : Fin 3 → ℝ := fun i => ((c'⁻¹).1 *ᵥ v' i) 0 / ((c'⁻¹).1 *ᵥ v' i) 1 with hy
  set s : Fin 3 → ℝ := fun i => (y i)⁻¹ with hs
  set u : Fin 3 → ℝ := fun i =>
    (P.1 1 0 + P.1 1 1 * s i) / (P.1 0 0 + P.1 0 1 * s i) with hu
  have b0 : x 0 ∈ Set.Ioo (-2 : ℝ) (-(1 / 2)) := (hwin 0).2
  have b1 : x 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := (hwin 1).2
  have b2 : x 2 ∈ Set.Ioo (3 : ℝ) 4 := (hwin 2).2
  have d0 : y 0 ∈ Set.Ioo (-2 : ℝ) (-(1 / 2)) := (hwin' 0).2
  have d1 : y 1 ∈ Set.Ioo (1 / 2 : ℝ) 2 := (hwin' 1).2
  have d2 : y 2 ∈ Set.Ioo (3 : ℝ) 4 := (hwin' 2).2
  have hy0 : ∀ i, y i ≠ 0 := fun i => by fin_cases i <;> grind
  have hs2 : ∀ i, |s i| ≤ 2 := fun i => by
    have : 1 / 2 ≤ |y i| := le_abs.2 <| match i with
      | 0 => Or.inr (by linarith [d0.2])
      | 1 => Or.inl d1.1.le
      | 2 => Or.inl (by linarith [d2.1])
    rw [hs, abs_inv]
    exact (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)
  have hs20 : s 2 < s 1 := inv_strictAnti₀ (by grind) (by grind)
  have hs02 : s 0 < s 2 :=
    (inv_lt_zero.2 (by grind : y 0 < 0)).trans (inv_pos.2 (by grind : 0 < y 2))
  have hu20 : u 2 < u 1 := hP.image_lt (hs2 2) (hs2 1) hs20
  have hu02 : u 0 < u 2 := hP.image_lt (hs2 0) (hs2 2) hs02
  have hub : ∀ i, -(1 / 4) < u i ∧ u i < 1 / 4 := fun i => abs_lt.1 (hP.image (hs2 i)).2
  have hxu : ∀ i j, x i * u j < 1 := fun i j => by
    have hxi : |x i| < 4 := abs_lt.2 <| match i with
      | 0 => ⟨by linarith [b0.1], by linarith [b0.2]⟩
      | 1 => ⟨by linarith [b1.1], by linarith [b1.2]⟩
      | 2 => ⟨by linarith [b2.1], b2.2⟩
    calc x i * u j ≤ |x i| * |u j| := by rw [← abs_mul]; exact le_abs_self _
      _ < 4 * (1 / 4) := mul_lt_mul'' hxi (abs_lt.2 (hub j)) (abs_nonneg _) (abs_nonneg _)
      _ = 1 := by norm_num
  have key : ∀ i, M • t' i = mk ℝ ((c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, u i])
      (mulVec_ne_zero c fun h => one_ne_zero (congrFun h 0)) := fun i => by
    have hne := (hwin' i).1
    have hne' := (hP.image (hs2 i)).1
    have hv0 : ((c'⁻¹).1 *ᵥ v' i) 0 = y i * ((c'⁻¹).1 *ᵥ v' i) 1 :=
      (div_mul_cancel₀ _ hne).symm
    rw [ht' i, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _
      (((c'⁻¹).1 *ᵥ v' i) 0 * (P.1 0 0 + P.1 0 1 * s i)) ?_
    have e0 : M.1 *ᵥ v' i = c.1 *ᵥ (P.1 *ᵥ ((c'⁻¹).1 *ᵥ v' i)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc, ← hMc, mul_inv_cancel_left]
    rw [e0, ← Matrix.mulVec_smul]
    congr 1
    have hyi := hy0 i
    have e1 : ((c'⁻¹).1 *ᵥ v' i) 1 = ((c'⁻¹).1 *ᵥ v' i) 0 * s i := by
      rw [hv0, hs]
      field_simp
    generalize (c'⁻¹).1 *ᵥ v' i = w at e1 ⊢
    ext k
    fin_cases k
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1, hu]
      field_simp
      rw [eq_div_iff fun h => hne' (by linarith)]
  refine (isInPositiveOrder_iff _).2 ⟨fun i => (c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    ![![x 0, 1], ![x 1, 1], ![x 2, 1], ![1, u 1], ![1, u 2], ![1, u 0]] i, fun i => ?_,
    fun i j hij => ?_⟩
  · refine ⟨mulVec_ne_zero c (by fin_cases i <;> simp), ?_⟩
    fin_cases i
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 0) (hwin 0).1 1 one_ne_zero
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 1) (hwin 1).1 1 one_ne_zero
    · simpa [ht, hx] using mk_eq_mk_slope c (hv 2) (hwin 2).1 1 one_ne_zero
    · exact key 1
    · exact key 2
    · exact key 0
  · rw [crossValue_mulVec, c.2, one_mul]
    have := hxu 0 0
    have := hxu 0 1
    have := hxu 0 2
    have := hxu 1 0
    have := hxu 1 1
    have := hxu 1 2
    have := hxu 2 0
    have := hxu 2 1
    have := hxu 2 2
    fin_cases i <;> fin_cases j <;> simp [crossValue] at hij ⊢ <;>
      linarith [b0.2, b1.1, b1.2, b2.1]

/-- The elements of `SL₂(ℝ)` with entries bounded by `r`. -/
theorem isCompact_setOf_abs_le (r : ℝ) :
    IsCompact {g : SL(2, ℝ) | ∀ i j, |g.1 i j| ≤ r} := by
  have h : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 =>
      Set.Icc (-r) r) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  rw [show {g : SL(2, ℝ) | ∀ i j, |g.1 i j| ≤ r} = Subtype.val ⁻¹'
      (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-r) r) from Set.ext
    fun g => ⟨fun hg i _ j _ => abs_le.1 (hg i j), fun hg i j => abs_le.2 (hg i trivial j trivial)⟩]
  exact h.isCompact_preimage hbox

/-- **Only finitely many bounded steps** lead from a window to another. -/
theorem exists_finite_steps (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C) {S : Set SL(2, ℝ)}
    (hS : IsCompact S) : ∃ Δ : Finset Γ, ∀ e, ∀ P ∈ S, ∀ g g' t t',
      IsWindow ρ₀ C T e g t → IsWindow ρ₀ C T (e * P) g' t' → g⁻¹ * g' ∈ Δ := by
  refine ⟨(finite_setOf_exists_lift h₀ ((hC.mul hS).mul hC.inv)).toFinset, ?_⟩
  rintro e P hP g g' t t' ⟨-, L, -, hL, hc, -, -⟩ ⟨-, L', -, hL', hc', -, -⟩
  refine (Set.Finite.mem_toFinset _).2 ⟨L⁻¹ * L', ?_, by rw [map_mul, map_inv, ← hL, ← hL']; rfl⟩
  exact ⟨_, ⟨_, hc, P, hP, rfl⟩, _, Set.inv_mem_inv.2 hc', by simp [mul_assoc]⟩

/-- Deep matrices form an open set. -/
theorem isOpen_isDeep : IsOpen {P : SL(2, ℝ) | IsDeep P} := by
  have hc : ∀ i j, Continuous fun P : SL(2, ℝ) => |P.1 i j| := fun i j =>
    (continuous_subtype_val.matrix_elem i j).abs
  exact isOpen_lt ((continuous_const.mul ((hc 1 0).add (continuous_const.mul (hc 1 1)))).add
    (continuous_const.mul (hc 0 1))) (hc 0 0)

/-- The positive powers of the stretch are deep. -/
theorem isDeep_stretch_pow {n : ℕ} (hn : 1 ≤ n) : IsDeep (stretch ^ n) := by
  have h1 : (4 : ℝ) ≤ 4 ^ n := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hn
  have h2 : ((1 : ℝ) / 4) ^ n ≤ (1 / 4) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  rw [IsDeep, coe_stretch_pow]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, abs_zero, zero_add, mul_zero, add_zero, abs_pow]
  norm_num [abs_of_pos] at h2 ⊢
  linarith

/-- The conjugate by powers of the stretch of a matrix fixing the axis point, shifted suitably, is
deep and bounded, from some power on. -/
theorem exists_shift {R : SL(2, ℝ)} (hR : R.1 1 0 = 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ n' : ℕ, IsDeep ((stretch ^ n)⁻¹ * R * stretch ^ n') ∧
      ∀ i j, |((stretch ^ n)⁻¹ * R * stretch ^ n').1 i j| ≤ 65 := by
  have hdet : R.1 0 0 * R.1 1 1 = 1 := by
    have := Matrix.det_fin_two R.1
    rw [R.2, hR, mul_zero, sub_zero] at this
    exact this.symm
  have ha : (0 : ℝ) < |R.1 0 0| := abs_pos.2 (left_ne_zero_of_mul_eq_one hdet)
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow (div_pos (by norm_num : (0 : ℝ) < 64) ha)
    (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (2 * |R.1 0 1|) (show (1 : ℝ) < 4 by norm_num)
  refine ⟨N₀ + j.natAbs, fun n hn => ⟨(n + j).toNat, ?_⟩⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n + j := ⟨(n + j).toNat, by omega⟩
  rw [← hn', Int.toNat_natCast]
  have hpow : (4 : ℝ) ^ n' = 4 ^ n * 4 ^ j := by
    rw [← zpow_natCast, hn', zpow_add₀ (by norm_num), zpow_natCast]
  have hmat : ((stretch ^ n)⁻¹ * R * stretch ^ n').1 =
      !![R.1 0 0 * 4 ^ j, R.1 0 1 / (4 ^ n * 4 ^ n'); 0, R.1 1 1 / 4 ^ j] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, coe_stretch_pow, coe_stretch_pow,
      Matrix.adjugate_fin_two_of]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hR, one_div, inv_pow,
        hpow] <;> field_simp
  have h4j : (0 : ℝ) < 4 ^ j := zpow_pos (by norm_num) j
  have hA : 16 ≤ |R.1 0 0| * 4 ^ j ∧ |R.1 0 0| * 4 ^ j ≤ 64 := by
    rw [zpow_add_one₀ (by norm_num)] at hj'
    rw [le_div_iff₀ ha] at hj
    rw [div_lt_iff₀ ha] at hj'
    constructor <;> linarith
  have hD : |R.1 1 1 / 4 ^ j| ≤ 1 / 16 := by
    rw [show R.1 1 1 / 4 ^ j = 1 / (R.1 0 0 * 4 ^ j) by
      rw [eq_div_iff (mul_ne_zero (left_ne_zero_of_mul_eq_one hdet) h4j.ne')]
      field_simp
      linear_combination hdet, abs_div, abs_one, abs_mul, abs_of_pos h4j]
    exact one_div_le_one_div_of_le (by norm_num) hA.1
  have hB : |R.1 0 1 / (4 ^ n * 4 ^ n')| ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ N₀ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num)
        ((Nat.le_add_right _ _).trans hn)
    have h2 : (1 : ℝ) ≤ 4 ^ n' := one_le_pow₀ (by norm_num)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n * 4 ^ n'),
      div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, fun i k => ?_⟩
  · rw [IsDeep, hmat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_zero, zero_add, abs_mul, abs_of_pos h4j]
    linarith
  · rw [hmat]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero, abs_mul, abs_of_pos h4j] <;>
      linarith

end GarsideBaxter.HigherTeichmuller
