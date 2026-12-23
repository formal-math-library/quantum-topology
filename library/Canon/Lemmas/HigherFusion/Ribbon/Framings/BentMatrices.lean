import Canon.Lemmas.HigherFusion.Ribbon.Framings.InjectiveFactor

/-!
# Bending the normal direction

Near a plane of `ℝ³` let invertible matrices `A` and matrices `C` of rank two be given that agree
there, up to a small error.  The matrices `A` are then bent in the direction in which `C` vanishes
so that they tend to `C`.  On the way they remain invertible.

## Main definitions

* `HigherFusion.bending D h`: the matrix that bends, for `D = C * A⁻¹`.

## Main results

* `HigherFusion.eq_zero_of_bending`
* `HigherFusion.tendsto_bending`
-/

open Matrix Set Filter Topology

noncomputable section

namespace HigherFusion

variable {A C D P : Matrix (Fin 3) (Fin 3) ℝ} {h : ℝ}

/-- The minors of a matrix without cofactors vanish. -/
theorem mul_eq_mul_of_adjugate_eq_zero (hP : P.adjugate = 0) (i j k l : Fin 3) :
    P i j * P k l = P i l * P k j := by
  have H (i j : Fin 3) := congrFun (congrFun ((adjugate_fin_three P).symm.trans hP) i) j
  have h00 := H 0 0
  have h01 := H 0 1
  have h02 := H 0 2
  have h10 := H 1 0
  have h11 := H 1 1
  have h12 := H 1 2
  have h20 := H 2 0
  have h21 := H 2 1
  have h22 := H 2 2
  simp at h00 h01 h02 h10 h11 h12 h20 h21 h22
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> linarith

/-- The square of the length of a matrix. -/
def lengthSq (P : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, P i j ^ 2

theorem lengthSq_nonneg (P : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ lengthSq P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The matrix that bends the direction in which `D` vanishes. -/
def bending (D : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (lengthSq D.adjugate + h)⁻¹ • (D.adjugate * D.adjugateᵀ)

/-- The cofactors of a singular matrix have rank one. -/
theorem mul_transpose_mul_adjugate (hD : D.det = 0) :
    D.adjugate * D.adjugateᵀ * D.adjugate = lengthSq D.adjugate • D.adjugate := by
  have hP : D.adjugate.adjugate = 0 := by
    rw [adjugate_adjugate _ (by simp), hD]
    simp
  ext i l
  rw [mul_apply, Matrix.smul_apply, smul_eq_mul, lengthSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transpose_apply]
  linear_combination D.adjugate j k * mul_eq_mul_of_adjugate_eq_zero hP i k j l

/-- A matrix does not stretch vectors by more than its length. -/
theorem mulVec_dotProduct_self_le (P : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ lengthSq P * (x ⬝ᵥ x) := by
  rw [dotProduct, lengthSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P i) x
  simpa [mulVec, dotProduct, sq] using this

/-- **Bending keeps vectors away from zero.** -/
theorem eq_zero_of_bending (hD : D.det = 0) (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : Fin 3 → ℝ} (hx : x - t • (bending D h *ᵥ (x - D *ᵥ x)) = 0) : x = 0 := by
  have hτ : 0 < lengthSq D.adjugate + h := add_pos_of_nonneg_of_pos (lengthSq_nonneg _) hh
  have h1 (y : Fin 3 → ℝ) : D *ᵥ (bending D h *ᵥ y) = 0 := by
    rw [bending, smul_mulVec, mulVec_smul, ← mulVec_mulVec, mulVec_mulVec _ D, mul_adjugate, hD,
      zero_smul, zero_mulVec, smul_zero]
  have h2 : D *ᵥ x = 0 := by
    rw [sub_eq_zero.1 hx, mulVec_smul, h1, smul_zero]
  rw [h2, sub_zero, sub_eq_zero] at hx
  have h3 : (lengthSq D.adjugate + h) * (x ⬝ᵥ x) =
      t * ((D.adjugateᵀ *ᵥ x) ⬝ᵥ (D.adjugateᵀ *ᵥ x)) := by
    have e : x ⬝ᵥ (bending D h *ᵥ x) =
        (lengthSq D.adjugate + h)⁻¹ * ((D.adjugateᵀ *ᵥ x) ⬝ᵥ (D.adjugateᵀ *ᵥ x)) := by
      rw [bending, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec,
        ← mulVec_transpose, smul_eq_mul]
    rw [(congrArg (x ⬝ᵥ ·) hx).trans (dotProduct_smul ..), e, smul_eq_mul]
    field_simp
  have h4 := mulVec_dotProduct_self_le D.adjugateᵀ x
  have h5 : lengthSq D.adjugateᵀ = lengthSq D.adjugate := Finset.sum_comm
  have h6 (y : Fin 3 → ℝ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  rw [h5] at h4
  refine dotProduct_self_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right (a := h) ?_ hh) (h6 x))
  nlinarith [mul_le_of_le_one_left (h6 (D.adjugateᵀ *ᵥ x)) ht.2]

/-- The entries of the bending matrices are bounded. -/
theorem abs_bending_le (hh : 0 ≤ h) (i j : Fin 3) : |bending D h i j| ≤ 1 := by
  have h1 (i : Fin 3) : ∑ k, D.adjugate i k ^ 2 ≤ lengthSq D.adjugate :=
    Finset.single_le_sum (f := fun i => ∑ k, D.adjugate i k ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |(D.adjugate * D.adjugateᵀ) i j| ≤ lengthSq D.adjugate := by
    have h3 : |(D.adjugate * D.adjugateᵀ) i j| ≤
        ∑ k, (D.adjugate i k ^ 2 + D.adjugate j k ^ 2) / 2 := by
      rw [mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [transpose_apply, abs_le]
      constructor <;> nlinarith [sq_nonneg (D.adjugate i k + D.adjugate j k),
        sq_nonneg (D.adjugate i k - D.adjugate j k)]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
    linarith [h1 i, h1 j]
  rw [bending, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_nonneg (add_nonneg (lengthSq_nonneg _) hh)]
  exact (mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_right hh))
    (inv_nonneg.2 (add_nonneg (lengthSq_nonneg _) hh))).trans inv_mul_le_one

theorem continuous_lengthSq : Continuous lengthSq := by
  unfold lengthSq
  fun_prop

/-- The bending matrices are continuous as long as the height is positive. -/
theorem continuousAt_bending (hh : 0 < h) :
    ContinuousAt (fun z : Matrix (Fin 3) (Fin 3) ℝ × ℝ => bending z.1 z.2) (D, h) := by
  have ha : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × ℝ => z.1.adjugate :=
    continuous_fst.matrix_adjugate
  have h1 : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × ℝ => lengthSq z.1.adjugate + z.2 :=
    (continuous_lengthSq.comp ha).add continuous_snd
  have h2 : ContinuousAt (fun z : Matrix (Fin 3) (Fin 3) ℝ × ℝ => (lengthSq z.1.adjugate + z.2)⁻¹)
    (D, h) := h1.continuousAt.inv₀ (add_pos_of_nonneg_of_pos (lengthSq_nonneg _) hh).ne'
  exact h2.smul (ha.matrix_mul ha.matrix_transpose).continuousAt

/-- The bent matrices are continuous as long as the height is positive. -/
theorem tendsto_bending_of_pos {Y : Type*} {l : Filter Y} {A C : Y → Matrix (Fin 3) (Fin 3) ℝ}
    {A₀ C₀ : Matrix (Fin 3) (Fin 3) ℝ} {h : Y → ℝ} {h₀ : ℝ} (hA : Tendsto A l (𝓝 A₀))
    (hC : Tendsto C l (𝓝 C₀)) (hA₀ : A₀.det ≠ 0) (hh : Tendsto h l (𝓝 h₀)) (h0 : 0 < h₀) :
    Tendsto (fun y => A y - bending (C y * (A y)⁻¹) (h y) * (A y - C y)) l
      (𝓝 (A₀ - bending (C₀ * A₀⁻¹) h₀ * (A₀ - C₀))) := by
  have hm : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ => z.1 * z.2 :=
    continuous_fst.matrix_mul continuous_snd
  have hi : ContinuousAt Inv.inv A₀ := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hA₀)
  have hD : Tendsto (fun y => C y * (A y)⁻¹) l (𝓝 (C₀ * A₀⁻¹)) :=
    (hm.tendsto (C₀, A₀⁻¹)).comp (hC.prodMk_nhds (hi.tendsto.comp hA))
  have hb := (continuousAt_bending h0).tendsto.comp (hD.prodMk_nhds hh)
  have h1 := (hm.tendsto (bending (C₀ * A₀⁻¹) h₀, A₀ - C₀)).comp (hb.prodMk_nhds (hA.sub hC))
  exact hA.sub h1

/-- **The bent matrices tend to those of rank two.** -/
theorem tendsto_bending {Y : Type*} {l : Filter Y} {A C : Y → Matrix (Fin 3) (Fin 3) ℝ}
    {C₀ : Matrix (Fin 3) (Fin 3) ℝ} {U₀ : Matrix (Fin 3) (Fin 2) ℝ} {h : Y → ℝ}
    (hA : ∀ᶠ y in l, (A y).det ≠ 0) (hC : ∀ᶠ y in l, (C y).det = 0) (hCl : Tendsto C l (𝓝 C₀))
    (hU : Tendsto (fun z : Y × Matrix (Fin 3) (Fin 2) ℝ => A z.1 * z.2) (l ×ˢ 𝓝 U₀)
      (𝓝 (C₀ * U₀)))
    (hi : Function.Injective ((C₀ * U₀) *ᵥ ·)) (hh : ∀ᶠ y in l, 0 ≤ h y)
    (hl : Tendsto h l (𝓝 0)) :
    Tendsto (fun y => A y - bending (C y * (A y)⁻¹) (h y) * (A y - C y)) l (𝓝 C₀) := by
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  have hv {m n : ℕ} : Continuous fun z : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) => z.1 *ᵥ z.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  let b (y : Y) := bending (C y * (A y)⁻¹) (h y)
  have hU₀ (u : Fin 2 → ℝ) : Tendsto (fun y => A y *ᵥ (U₀ *ᵥ u)) l (𝓝 (C₀ *ᵥ (U₀ *ᵥ u))) := by
    have h1 := (hv.tendsto (_, u)).comp
      ((hU.comp (tendsto_id.prodMk tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def, id, mulVec_mulVec] using h1
  -- small vectors remain small
  have hA0 (δ : Y → Fin 3 → ℝ) (hδ : Tendsto δ l (𝓝 0)) :
      Tendsto (fun y => A y *ᵥ δ y) l (𝓝 0) := by
    have h1 : Tendsto (fun y => U₀ + replicateCol (Fin 2) (δ y)) l (𝓝 U₀) := by
      have h2 : Tendsto (fun y => replicateCol (Fin 2) (δ y)) l (𝓝 0) :=
        tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.1 hδ i
      simpa using tendsto_const_nhds.add h2
    have h2 := (hU.comp (tendsto_id.prodMk h1)).sub
      (hU.comp (tendsto_id.prodMk (tendsto_const_nhds (x := U₀))))
    rw [sub_self] at h2
    refine tendsto_pi_nhds.2 fun i =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 i) 0).congr fun y => ?_
    simp [Matrix.mul_add, ← replicateCol_mulVec]
  have hb0 (δ : Y → Fin 3 → ℝ) (hδ : Tendsto δ l (𝓝 0)) :
      Tendsto (fun y => b y *ᵥ δ y) l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => squeeze_zero_norm' (a := fun y => ∑ j, |δ y j|) ?_ ?_
    · filter_upwards [hh] with y hy
      change |∑ j, b y i j * δ y j| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_bending_le hy i j)
    · simpa using tendsto_finsetSum Finset.univ fun j _ => (tendsto_pi_nhds.1 hδ j).abs
  have hC0 (δ : Y → Fin 3 → ℝ) (hδ : Tendsto δ l (𝓝 0)) :
      Tendsto (fun y => C y *ᵥ δ y) l (𝓝 0) := by
    have h1 := (hv.tendsto (C₀, 0)).comp (hCl.prodMk_nhds hδ)
    rwa [mulVec_zero] at h1
  let M (y : Y) := A y - b y * (A y - C y)
  have hM (y : Y) (v : Fin 3 → ℝ) : M y *ᵥ v = A y *ᵥ v - b y *ᵥ (A y *ᵥ v - C y *ᵥ v) := by
    rw [sub_mulVec, ← mulVec_mulVec, sub_mulVec]
  have hM0 (δ : Y → Fin 3 → ℝ) (hδ : Tendsto δ l (𝓝 0)) :
      Tendsto (fun y => M y *ᵥ δ y) l (𝓝 0) := by
    have h1 := (hA0 δ hδ).sub (hb0 _ ((sub_zero (0 : Fin 3 → ℝ)) ▸ (hA0 δ hδ).sub (hC0 δ hδ)))
    rw [sub_zero] at h1
    exact h1.congr fun y => (hM y _).symm
  have hMU (u : Fin 2 → ℝ) : Tendsto (fun y => M y *ᵥ (U₀ *ᵥ u)) l (𝓝 (C₀ *ᵥ (U₀ *ᵥ u))) := by
    have h1 := (hv.tendsto (C₀, U₀ *ᵥ u)).comp (hCl.prodMk_nhds tendsto_const_nhds)
    have h2 := (hU₀ u).sub (hb0 _ (sub_self (C₀ *ᵥ (U₀ *ᵥ u)) ▸ (hU₀ u).sub h1))
    rw [sub_zero] at h2
    exact h2.congr fun y => (hM y _).symm
  -- the cofactors of the plane
  obtain ⟨u₁, u₂, hu, h₁, h₂⟩ : ∃ u₁ u₂, (∀ s t : ℝ, U₀ *ᵥ ![s, t] = s • u₁ + t • u₂) ∧
      Tendsto (fun y => A y *ᵥ u₁) l (𝓝 (C₀ *ᵥ u₁)) ∧
        Tendsto (fun y => A y *ᵥ u₂) l (𝓝 (C₀ *ᵥ u₂)) := by
    refine ⟨_, _, fun s t => ?_, hU₀ (Pi.single 0 1), hU₀ (Pi.single 1 1)⟩
    ext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  let q := (C₀ *ᵥ u₁) ⨯₃ (C₀ *ᵥ u₂)
  have hq : q ≠ 0 := by
    refine crossProduct_ne_zero_iff_linearIndependent.2 (LinearIndependent.pair_iff.2 ?_)
    intro s t hst
    have h1 : (C₀ * U₀) *ᵥ ![s, t] = (C₀ * U₀) *ᵥ 0 := by
      rw [mulVec_zero, ← mulVec_mulVec, hu, mulVec_add, mulVec_smul, mulVec_smul, hst]
    have h2 := hi h1
    exact ⟨congrFun h2 0, congrFun h2 1⟩
  have hq' : 0 < q ⬝ᵥ q := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (q i))
    fun h0 => hq (dotProduct_self_eq_zero.1 h0.symm)
  have hτ : ∀ᶠ y in l, 1 / 2 ≤ lengthSq (C y * (A y)⁻¹).adjugate := by
    have hx : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1 ⨯₃ z.2) ⬝ᵥ (z.1 ⨯₃ z.2) := by
      simp only [cross_apply, dotProduct, Fin.sum_univ_three]
      fun_prop
    have h1 (u : Fin 3 → ℝ) : Tendsto (fun y => C y *ᵥ u) l (𝓝 (C₀ *ᵥ u)) :=
      (hv.tendsto (C₀, u)).comp (hCl.prodMk_nhds tendsto_const_nhds)
    have h2 := (hx.tendsto _).comp ((h1 u₁).prodMk_nhds (h1 u₂))
    have h3 := (hx.tendsto _).comp (h₁.prodMk_nhds h₂)
    have h4 := (h2.sub (h3.const_mul (1 / 2))).eventually (lt_mem_nhds (a := 0) (by
      change 0 < q ⬝ᵥ q - 1 / 2 * (q ⬝ᵥ q)
      linarith))
    filter_upwards [h4, hA] with y hy hyA
    have h5 : C y * (A y)⁻¹ * A y = C y := nonsing_inv_mul_cancel_right _ _ hyA.isUnit
    have h6 := mulVec_dotProduct_self_le (C y * (A y)⁻¹).adjugateᵀ ((A y *ᵥ u₁) ⨯₃ (A y *ᵥ u₂))
    have h7 : lengthSq (C y * (A y)⁻¹).adjugateᵀ = lengthSq (C y * (A y)⁻¹).adjugate :=
      Finset.sum_comm
    have h8 : 0 ≤ ((A y *ᵥ u₁) ⨯₃ (A y *ᵥ u₂)) ⬝ᵥ ((A y *ᵥ u₁) ⨯₃ (A y *ᵥ u₂)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [adjugate_transpose_mulVec_cross, mulVec_mulVec, mulVec_mulVec, h5, h7] at h6
    change 0 < ((C y *ᵥ u₁) ⨯₃ (C y *ᵥ u₂)) ⬝ᵥ ((C y *ᵥ u₁) ⨯₃ (C y *ᵥ u₂)) -
      1 / 2 * (((A y *ᵥ u₁) ⨯₃ (A y *ᵥ u₂)) ⬝ᵥ ((A y *ᵥ u₁) ⨯₃ (A y *ᵥ u₂))) at hy
    by_contra! hlt
    linarith [h6.trans (mul_le_mul_of_nonneg_right hlt.le h8)]
  have hdet : C₀.det = 0 := tendsto_nhds_unique ((continuous_id.matrix_det.tendsto C₀).comp hCl)
    (tendsto_const_nhds.congr' (hC.mono fun y hy => hy.symm))
  obtain ⟨e, he⟩ : ∃ e, C₀.adjugate *ᵥ e ≠ 0 := by
    by_contra! h0
    have h1 : C₀.adjugate = 0 := toLin'.injective (LinearMap.ext fun v => by simpa using h0 v)
    have h2 := adjugate_transpose_mulVec_cross (m := C₀) u₁ u₂
    rw [h1, transpose_zero, zero_mulVec] at h2
    exact hq h2.symm
  have hν : Tendsto (fun y => M y *ᵥ (C₀.adjugate *ᵥ e)) l (𝓝 0) := by
    have h1 : Tendsto (fun y => (C y).adjugate *ᵥ e) l (𝓝 (C₀.adjugate *ᵥ e)) :=
      ((continuous_id.matrix_adjugate.matrix_mulVec continuous_const).tendsto C₀).comp hCl
    have h2 := hM0 _ (sub_self (C₀.adjugate *ᵥ e) ▸ tendsto_const_nhds.sub h1)
    have h3 : Tendsto (fun y => h y / (lengthSq (C y * (A y)⁻¹).adjugate + h y)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (mul_zero (2 : ℝ) ▸ hl.const_mul 2) ?_ ?_
      · filter_upwards [hτ, hh] with y h6 h7
        positivity
      · filter_upwards [hτ, hh] with y h6 h7
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    have h4 : Tendsto (fun y => M y *ᵥ ((C y).adjugate *ᵥ e)) l (𝓝 0) := by
      have h5 := hA0 _ (zero_smul ℝ (C₀.adjugate *ᵥ e) ▸ h3.smul h1)
      refine h5.congr' ?_
      filter_upwards [hτ, hh, hA, hC] with y h6 h7 h8 h9
      have h10 : (C y * (A y)⁻¹).det = 0 := by rw [det_mul, h9, zero_mul]
      have h11 : A y * (C y).adjugate = (A y).det • (C y * (A y)⁻¹).adjugate := by
        conv_lhs => rw [← nonsing_inv_mul_cancel_right (A y) (C y) h8.isUnit, adjugate_mul_distrib,
          ← Matrix.mul_assoc, mul_adjugate, smul_mul, Matrix.one_mul]
      have h12 : lengthSq (C y * (A y)⁻¹).adjugate + h y ≠ 0 := by linarith
      rw [hM, mulVec_mulVec e (C y), mul_adjugate, h9, zero_smul, zero_mulVec, sub_zero,
        mulVec_mulVec, mulVec_smul, mulVec_mulVec, h11, mulVec_mulVec]
      change _ = _ - (bending _ _ * _) *ᵥ _
      rw [bending, smul_mul, Matrix.mul_smul, mul_transpose_mul_adjugate h10]
      simp only [smul_mulVec, smul_smul]
      rw [← sub_smul]
      congr 1
      field_simp
      ring
    have h5 := h2.add h4
    rw [add_zero] at h5
    exact h5.congr fun y => by rw [← mulVec_add, sub_add_cancel]
  -- the plane and the direction span everything
  have hν₀ : C₀ *ᵥ (C₀.adjugate *ᵥ e) = 0 := by
    rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  have hs : Function.Surjective (U₀.mulVecLin.coprod (LinearMap.toSpanSingleton ℝ _
      (C₀.adjugate *ᵥ e))) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    have h1 : U₀ *ᵥ z.1 + z.2 • (C₀.adjugate *ᵥ e) = 0 := by simpa using hz
    have h2 : z.1 = 0 := hi (by
      have h3 := congrArg (C₀ *ᵥ ·) h1
      simpa [mulVec_add, mulVec_smul, hν₀] using h3)
    rw [h2, mulVec_zero, zero_add] at h1
    exact Prod.ext h2 ((smul_eq_zero.1 h1).resolve_right he)
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  obtain ⟨z, hz⟩ := hs (Pi.single j 1)
  have hz : U₀ *ᵥ z.1 + z.2 • (C₀.adjugate *ᵥ e) = Pi.single j 1 := by simpa using hz
  have h1 := tendsto_pi_nhds.1 ((hMU z.1).add (hν.const_smul z.2)) i
  have e' : C₀ *ᵥ (U₀ *ᵥ z.1) + z.2 • (0 : Fin 3 → ℝ) = C₀ *ᵥ Pi.single j 1 := by
    rw [← hz, mulVec_add, mulVec_smul, hν₀]
  rw [e', mulVec_single_one] at h1
  refine h1.congr fun y => ?_
  rw [← mulVec_smul, ← mulVec_add, hz, mulVec_single_one]
  rfl

end HigherFusion
