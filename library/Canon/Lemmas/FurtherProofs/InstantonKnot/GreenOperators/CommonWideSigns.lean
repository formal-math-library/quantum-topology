/-
Coherent signs on a wide strip which serve all bounds.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClocks
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages

/-!
# Signs on a wide strip for all bounds

Operators on a wide strip with walls keep the signs of the operators on `[0, 1] × ℝ` if the strip is
short. How short it has to be depends on the bounds of the walls and of the operators. The signs
themselves do not depend on these bounds: two choices agree for slow passages from one limit to
another one.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_wide_forall`: **signs on the wide strip for all
  bounds.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open AffineMap (lineMap lineMap_apply_module)
open FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {d : ℕ} {K κ r A L α β : ℝ}

private theorem prodMap_id_comp {E F G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : F →L[ℝ] G) (T : E →L[ℝ] F) :
    S.prodMap (.id ℝ W) ∘L T.prodMap (.id ℝ W) = (S ∘L T).prodMap (.id ℝ W) :=
  rfl

private theorem corner_coprod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m n : ℕ}
    (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) (θ : SquarePaths H →L[ℝ] Fin n → ℝ)
    (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    corner ((clockOperator R b θ).coprod N) = greenOperator R b :=
  ContinuousLinearMap.ext fun x =>
    (congrArg (greenOperator R b x + ·.1) (map_zero N)).trans (add_zero _)

/-- The limit `b` is the sum of thin walls and a bounded operator. -/
private def IsWalled (K r A : ℝ) (b : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β) :
    Prop :=
  ∃ (B : Fin d → Set ℝ) (m c : Fin d → ℝ × ℝ →ᵇ ℝ),
    (∀ j, IsThinWall K r α β (B j) (timeSlice (m j) 0) (timeSlice (c j) 0)) ∧
      ‖b - sliceTerm α β (wallField m c) 0‖ ≤ A

private theorem IsWalled.mono {K' : ℝ} {b : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWalled K r A b) (hr : 0 < r) (hK : K ≤ K') : IsWalled K' r A b := by
  obtain ⟨B, m, c, hw, hb⟩ := h
  exact ⟨B, m, c, fun j => (hw j).mono hr hK, hb⟩

/-- Walls vanish on `[0, 1] × ℝ`. -/
private theorem sliceTerm_changeInterval {B : Fin d → Set ℝ} {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {t : ℝ}
    (hw : ∀ j, IsThinWall K r α β (B j) (timeSlice (m j) t) (timeSlice (c j) t))
    (x : IntervalFunctions d 0 1) :
    sliceTerm α β (wallField m c) t (changeInterval 0 1 α β x) = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t)
    (changeInterval 0 1 α β x), coeFn_changeInterval (α := α) (β := β) x] with s h1 h2
  refine h1.trans ?_
  rw [h2]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have h3 (j : Fin d) := (hw j).page hs
    simp only [timeSlice_apply] at h3
    rw [timeSlice_apply, wallField_apply]
    ext j
    simp [wallMap_apply, h3]
  · rw [indicator_of_notMem hs, map_zero]
    rfl

/-- Passages between limits with walls. -/
private theorem IsWalled.isWidened_passage {k : ℝ}
    {b b' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {b₀ b₀' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (h : IsWalled K r A b) (h' : IsWalled K r A b')
    (hb : ∀ x, ‖changeInterval α β 0 1 (b (changeInterval 0 1 α β x)) - b₀ x‖ ≤ A * L * ‖x‖)
    (hb' : ∀ x, ‖changeInterval α β 0 1 (b' (changeInterval 0 1 α β x)) - b₀' x‖ ≤ A * L * ‖x‖)
    (hK : 0 < K) (hr : 0 < r) (hk : |k| ≤ κ) :
    IsWidened (2 * K) κ r A L α β (passage k b₀ b₀') (passage k b b') := by
  obtain ⟨B, m, c, hw, h⟩ := h
  obtain ⟨B', n, e, hw', h'⟩ := h'
  choose o o' ho using fun j => exists_isSlowWall_stripPassage (hw j) (hw' j) hK hr hk
  refine ⟨fun j => B j ∪ B' j, _, o, _, o', passage k (b - sliceTerm α β (wallField m c) 0)
    (b' - sliceTerm α β (wallField n e) 0), ho, fun t => ?_, fun t x => ?_, ?_⟩
  · rw [passage_apply, ← mem_closedBall_zero_iff]
    exact (convex_closedBall _ _).lineMap_mem (mem_closedBall_zero_iff.2 h)
      (mem_closedBall_zero_iff.2 h') ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  · have h1 := (convex_closedBall (0 : IntervalFunctions d 0 1) (A * L * ‖x‖)).lineMap_mem
      (mem_closedBall_zero_iff.2 (hb x)) (mem_closedBall_zero_iff.2 (hb' x))
      (t := Real.sigmoid (k * t)) ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    rw [mem_closedBall_zero_iff] at h1
    refine le_of_eq_of_le (congrArg _ ?_) h1
    simp only [passage_apply, lineMap_apply_module, add_apply, smul_apply, sub_apply, map_add,
      map_smul, sliceTerm_changeInterval hw, sliceTerm_changeInterval hw', sub_zero]
    module
  · ext1 t
    rw [BoundedContinuousFunction.coe_add, Pi.add_apply, wallField_stripPassage,
      sliceTerm_stripPassage, passage_apply, passage_apply]
    simp only [lineMap_apply_module]
    module

/-- The limits of terms on the wide strip have walls, and they are near the limits of the terms on
`[0, 1] × ℝ`. -/
private theorem IsWidened.isWalled_limit {l : Filter ℝ} [l.NeBot] {u : ℝ → ℝ}
    {b₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {x₀ : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {x₁ : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (h : IsWidened K κ r A L α β b₀ b)
    (h₀ : Tendsto (fun t => b₀ (u t)) l (𝓝 x₀)) (h₁ : Tendsto (fun t => b (u t)) l (𝓝 x₁)) :
    IsWalled K r (A + 1) x₁ ∧
      ∀ x, ‖changeInterval α β 0 1 (x₁ (changeInterval 0 1 α β x)) - x₀ x‖ ≤ A * L * ‖x‖ := by
  obtain ⟨B, m, m', c, c', e, hw, he, heb, rfl⟩ := h
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨t, ht⟩ := (h₁.eventually (Metric.closedBall_mem_nhds x₁ one_pos)).exists
    let m₀ (j : Fin d) : ℝ × ℝ →ᵇ ℝ := (m j).compContinuous ⟨fun p => (p.1, u t), by fun_prop⟩
    let c₀ (j : Fin d) : ℝ × ℝ →ᵇ ℝ := (c j).compContinuous ⟨fun p => (p.1, u t), by fun_prop⟩
    refine ⟨B, m₀, c₀, fun j => (hw j).isThinWall (u t), ?_⟩
    have h2 : sliceTerm α β (wallField m₀ c₀) 0 = sliceTerm α β (wallField m c) (u t) := rfl
    rw [h2]
    rw [dist_comm, dist_eq_norm, BoundedContinuousFunction.coe_add, Pi.add_apply] at ht
    refine (norm_le_norm_add_norm_sub' _ (e (u t))).trans (add_le_add (he _) ?_)
    rwa [sub_sub]
  · have h2 := ((changeInterval α β 0 1 ∘L .apply ℝ (IntervalFunctions d α β)
      (changeInterval 0 1 α β x)).continuous.tendsto _).comp h₁
    have h3 := ((ContinuousLinearMap.apply ℝ (IntervalFunctions d 0 1) x).continuous.tendsto _).comp
      h₀
    refine le_of_tendsto (h2.sub h3).norm
      (.of_forall fun t => le_of_eq_of_le (congrArg _ ?_) (heb (u t) x))
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      BoundedContinuousFunction.coe_add, Pi.add_apply, add_apply,
      sliceTerm_changeInterval fun j => (hw j).isThinWall (u t), zero_add]

/-- The bounds of wide terms may be larger. -/
private theorem IsWidened.mono {K' κ' A' : ℝ}
    {b₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWidened K κ r A L α β b₀ b) (hr : 0 < r) (hL : 0 ≤ L) (hK : |K| ≤ K') (hκ : |κ| ≤ κ')
    (hA : A ≤ A') : IsWidened K' κ' r A' L α β b₀ b := by
  obtain ⟨B, m, m', c, c', e, hw, he, heb, hb⟩ := h
  exact ⟨B, m, m', c, c', e, fun j => (hw j).mono hr hK hκ, fun t => (he t).trans hA,
    fun t x => (heb t x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hL)
      (norm_nonneg x)), hb⟩

/-- Passages between two limits with walls, also between a limit and itself. -/
private theorem IsWalled.isWidened {σ : ℝ} (hσ : σ * σ = 1)
    {b b' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    {b₀ b₀' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (h : IsWalled K r (A + 1) b ∧
      ∀ x, ‖changeInterval α β 0 1 (b (changeInterval 0 1 α β x)) - b₀ x‖ ≤ A * L * ‖x‖)
    (h' : IsWalled K r (A + 1) b' ∧
      ∀ x, ‖changeInterval α β 0 1 (b' (changeInterval 0 1 α β x)) - b₀' x‖ ≤ A * L * ‖x‖)
    (hr : 0 < r) (hL : 0 ≤ L) :
    IsWidened (2 * |K| + 1) (|κ| + 1) r (A + 1) L α β (passage (σ * 1) b₀ b₀')
      (passage (σ * 1) b b') := by
  have h1 (x : IntervalFunctions d 0 1) : A * L * ‖x‖ ≤ (A + 1) * L * ‖x‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL) (norm_nonneg x)
  have h2 : K ≤ |K| + 1 / 2 := by linarith [le_abs_self K]
  have h3 : |σ * 1| ≤ |κ| + 1 := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have h4 := (h.1.mono hr h2).isWidened_passage (h'.1.mono hr h2)
    (fun x => (h.2 x).trans (h1 x)) (fun x => (h'.2 x).trans (h1 x)) (by positivity) hr h3
  rwa [mul_add, mul_one_div_cancel two_ne_zero] at h4

/-- Signs on the wide strip, in the unit of time of `[0, 1] × ℝ`. -/
private theorem exists_isGreenLine_forall {σ : ℝ} {hσ : σ * σ = 1} {𝓛₀ : Type*} [Finite 𝓛₀]
    {b₀ : 𝓛₀ → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {τ : 𝓛₀ → 𝓛₀ → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (hτ : IsGreenLine hσ (timeGreen (intervalInverse 0 1)) b₀ τ) :
    ∃ W : ℝ → ℝ → ℝ → ℝ, (∀ K κ A, 0 < W K κ A) ∧ ∀ {r α β K₀ κ₀ A₀ L₀ : ℝ} {𝓛 : Type*}
      {f : 𝓛 → 𝓛₀} {b : 𝓛 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}, 0 < r →
      L₀ ≤ W K₀ κ₀ A₀ → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ l, IsWidened K₀ κ₀ r A₀ L₀ α β (.const ℝ (b₀ (f l))) (.const ℝ (b l))) →
      ∃ τ', IsGreenLine hσ (timeGreen (intervalInverse α β)) b τ' ∧
        ∀ {K κ L A : ℝ}, L ≤ W K κ A → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
          ∀ {s t : 𝓛} {m n : ℕ} {B₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
            {B : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
            {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ}
            {N : (Fin m → ℝ) →L[ℝ] SquarePaths (IntervalFunctions d 0 1) × (Fin n → ℝ)},
            Tendsto (fun t => B₀ (σ * t)) atBot (𝓝 (b₀ (f s))) →
            Tendsto (fun t => B₀ (σ * t)) atTop (𝓝 (b₀ (f t))) →
            Tendsto (fun t => B (σ * t)) atBot (𝓝 (b s)) →
            Tendsto (fun t => B (σ * t)) atTop (𝓝 (b t)) →
            IsWidened K κ r A L α β B₀ B → ‖θ‖ ≤ A → ‖N‖ ≤ A →
            let S₀ := (clockOperator (timeGreen (intervalInverse 0 1)) B₀ θ).coprod N
            let S := (clockOperator (timeGreen (intervalInverse α β)) B
              (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)).coprod
                (((changeInterval 0 1 α β).compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
            S₀.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖S₀ x‖) →
              S.IsInvertible ∧ τ' s t S = τ (f s) (f t) S₀ := by
  have hR : Function.Injective (timeGreen (intervalInverse (d := d) 0 1)) :=
    injective_timeGreen (isSymmetric_intervalInverse zero_lt_one subset_rfl)
      (injective_intervalInverse zero_lt_one)
  obtain ⟨A₂, h1⟩ := hτ.exists_forall_clocks hR one_pos
  choose m₀ n₀ θ₀ N₀ hθ₀ hN₀ hi₀ hA₂ using h1
  choose e he using hτ.isInvertible
  obtain ⟨A₃, hA₃⟩ := Finite.exists_le fun s => ‖(e s).symm.toContinuousLinearMap‖
  let A₁ := max A₂ A₃
  choose W hW hk using fun K κ A : ℝ => exists_isGreenLine_widened d (K := 2 * |K| + 1)
    (κ := |κ| + 1) (by positivity) (by positivity) (max (A + 1) A₁)
  refine ⟨W, hW, fun {r α β K₀ κ₀ A₀ L₀ 𝓛 f b} hr hL₀ hα hβ hb => ?_⟩
  have h0 {L α : ℝ} (h : α ∈ Icc (-L) 0) : 0 ≤ L := by linarith [h.1, h.2]
  have hp {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
      passage (σ * 1) x x = .const ℝ x :=
    BoundedContinuousFunction.ext fun t => AffineMap.lineMap_same_apply x _
  have h4 (l : 𝓛) := (hb l).isWalled_limit (l := atTop) (u := id) (x₀ := b₀ (f l)) (x₁ := b l)
    tendsto_const_nhds tendsto_const_nhds
  have h5 (l : 𝓛) {A L K κ : ℝ} (hL : 0 ≤ L) (h : IsWalled K r (A + 1) (b l) ∧ ∀ x,
      ‖changeInterval α β 0 1 (b l (changeInterval 0 1 α β x)) - b₀ (f l) x‖ ≤ A * L * ‖x‖) :
      IsWidened (2 * |K| + 1) (|κ| + 1) r (max (A + 1) A₁) L α β (.const ℝ (b₀ (f l)))
        (.const ℝ (b l)) := by
    have h6 := IsWalled.isWidened (κ := κ) hσ h h hr hL
    rw [hp, hp] at h6
    exact h6.mono hr hL (abs_of_pos (by positivity)).le (abs_of_pos (by positivity)).le
      (le_max_left _ _)
  have h6 (l : 𝓛) (A : ℝ) (x : SquarePaths (IntervalFunctions d 0 1)) : ‖x‖ ≤ max (A + 1) A₁ *
      ‖greenOperator (timeGreen (intervalInverse 0 1)) (.const ℝ (b₀ (f l))) x‖ := by
    have h6 := (e (f l)).symm.toContinuousLinearMap.le_of_opNorm_le ((hA₃ (f l)).trans
      ((le_max_right A₂ A₃).trans (le_max_right (A + 1) A₁))) (e (f l) x)
    rw [← he]
    simpa using h6
  obtain ⟨τ', hτ', h7⟩ := hk K₀ κ₀ A₀ hr hL₀ hα hβ (hτ.comp f) (fun l => h5 l (h0 hα) (h4 l))
    fun l => h6 l A₀
  refine ⟨τ', hτ', fun {K κ L A} hL hα' hβ' {s t m n B₀ B θ N} hs ht hs' ht' hB hθ hN => ?_⟩
  intro S₀ S hS hS'
  have h8 := hB.isWalled_limit hs hs'
  have h9 := hB.isWalled_limit ht ht'
  have hA {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ A * x) : y ≤ max (A + 1) A₁ * x :=
    h.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_max_left _ _)) hx)
  -- the signs for the bounds of the operator `S`
  have h10 (l : {l // l = s ∨ l = t}) : IsWalled K r (A + 1) (b l) ∧ ∀ x,
      ‖changeInterval α β 0 1 (b l (changeInterval 0 1 α β x)) - b₀ (f l) x‖ ≤ A * L * ‖x‖ := by
    obtain ⟨l, rfl | rfl⟩ := l
    exacts [h8, h9]
  obtain ⟨υ, hυ, hk'⟩ := hk K κ A (𝓛 := {l // l = s ∨ l = t}) (b := fun l => b l) hr hL hα' hβ'
    (hτ.comp fun l : {l // l = s ∨ l = t} => f l) (fun l => h5 l (h0 hα') (h10 l)) fun l => h6 l A
  obtain ⟨i₁, e₁⟩ := hk' (s := ⟨s, .inl rfl⟩) (t := ⟨t, .inr rfl⟩) hs ht hs' ht'
    (hB.mono hr (h0 hα') (by linarith [abs_nonneg K]) (by linarith)
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
    (hθ.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
    (hN.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))) hS
      fun x => hA (norm_nonneg _) (hS' x)
  -- both systems of signs agree for a passage
  have k0 {A : ℝ} : A₂ ≤ max (A + 1) A₁ := (le_max_left _ _).trans (le_max_right _ _)
  have k1 := hθ₀ (f s) (f t)
  have k2 := hN₀ (f s) (f t)
  have k4 {A : ℝ} (x) := (hA₂ (f s) (f t) x).trans (mul_le_mul_of_nonneg_right (k0 (A := A))
    (norm_nonneg _))
  obtain ⟨i₂, e₂⟩ := hk' (s := ⟨s, .inl rfl⟩) (t := ⟨t, .inr rfl⟩)
    (tendsto_passage_atBot hσ one_pos) (tendsto_passage_atTop hσ one_pos)
    (tendsto_passage_atBot hσ one_pos) (tendsto_passage_atTop hσ one_pos)
    ((IsWalled.isWidened (κ := κ) hσ h8 h9 hr (h0 hα')).mono hr (h0 hα')
      (abs_of_pos (by positivity)).le (abs_of_pos (by positivity)).le (le_max_left _ _))
    (k1.trans k0) (k2.trans k0) (hi₀ _ _) k4
  obtain ⟨i₃, e₃⟩ := h7 (s := s) (t := t)
    (tendsto_passage_atBot hσ one_pos) (tendsto_passage_atTop hσ one_pos)
    (tendsto_passage_atBot hσ one_pos) (tendsto_passage_atTop hσ one_pos)
    ((IsWalled.isWidened (κ := κ₀) hσ (h4 s) (h4 t) hr (h0 hα)).mono hr (h0 hα)
      (abs_of_pos (by positivity)).le (abs_of_pos (by positivity)).le (le_max_left _ _))
    (k1.trans k0) (k2.trans k0) (hi₀ _ _) k4
  refine ⟨i₁, ?_⟩
  have m₁ : corner S ∈ greenHull σ (timeGreen (intervalInverse α β)) (b s) (b t) := by
    rw [corner_coprod]
    exact subset_hull _ ⟨B, hs', ht', rfl⟩
  have m₂ := greenOperator_passage_mem hσ one_pos (timeGreen (intervalInverse α β)) (b s) (b t)
  rw [← corner_coprod _ _ (θ₀ (f s) (f t) ∘L (changeInterval α β 0 1).compLpL 2 volume)
    (((changeInterval 0 1 α β).compLpL 2 volume).prodMap (.id ℝ _) ∘L N₀ (f s) (f t))] at m₂
  rw [← e₁, (hτ'.isSignedLine.orients s t).eq_mul_sign m₂ m₁ i₃ i₁, e₃, ← e₂]
  exact ((hυ.isSignedLine.orients ⟨s, .inl rfl⟩ ⟨t, .inr rfl⟩).eq_mul_sign m₂ m₁ i₂ i₁).symm

/-- **Coherent signs on the wide strip serve all bounds**, in another unit of time. Operators with
clocks and further unknowns keep their signs if the strip is not longer than `W K κ A`. The limits
on the wide strip belong to those on `[0, 1] × ℝ` by the map `f`. -/
theorem IsGreenLine.exists_wide_forall {σ : ℝ} {hσ : σ * σ = 1} {𝓛₀ : Type*} [Finite 𝓛₀]
    {b₀ : 𝓛₀ → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {τ : 𝓛₀ → 𝓛₀ → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (hτ : IsGreenLine hσ (timeGreen (intervalInverse 0 1)) b₀ τ) :
    ∃ W : ℝ → ℝ → ℝ → ℝ, (∀ K κ A, 0 < W K κ A) ∧ ∀ {r α β c K₀ κ₀ A₀ L₀ : ℝ} (hc : 0 < c)
      {𝓛 : Type*} {f : 𝓛 → 𝓛₀} {b : 𝓛 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {Q₀ : 𝓛 → ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}, 0 < r →
      L₀ ≤ W K₀ κ₀ A₀ → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ l, ‖Q₀ l‖ ≤ A₀ ∧ pageStripTerm 0 1 (Q₀ l) = .const ℝ (b₀ (f l)) ∧
        IsWideTerm K₀ κ₀ r L₀ α β (Q₀ l) (.const ℝ (b l))) →
      ∃ τ', IsGreenLine hσ (dilatedOperator hc (timeGreen (intervalInverse α β))) b τ' ∧
        ∀ {K κ L A : ℝ}, L ≤ W K κ A → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
          KeepsWideSigns σ K κ r L A hc (fun l => b₀ (f l)) b (fun l l' => τ (f l) (f l')) τ' := by
  obtain ⟨W, hW, h⟩ := exists_isGreenLine_forall hτ
  have h0 (A : ℝ) : A ≤ A + (Real.pi + 2) := by linarith [Real.pi_pos]
  refine ⟨fun K κ A => min (W K κ (A + (Real.pi + 2))) 1, fun K κ A => lt_min (hW K κ _) one_pos,
    fun {r α β c K₀ κ₀ A₀ L₀} hc {𝓛 f b Q₀} hr hL₀ hα hβ hb => ?_⟩
  obtain ⟨τ', hτ', h1⟩ := h hr (hL₀.trans (min_le_left _ _)) hα hβ fun l => (hb l).2.1 ▸
    (hb l).2.2.isWidened (hL₀.trans (min_le_right _ _)) hα hβ (add_le_add_left (hb l).1 _)
  refine ⟨_, hτ'.dilated hc, fun {K κ L A} hL hα' hβ' {s t m n Q B B' θ N} hQ hθ hN hs ht hs' ht'
    hB hB' => ?_⟩
  intro S₀ S hS hS'
  obtain ⟨h2, h3⟩ := h1 (hL.trans (min_le_left _ _)) hα' hβ' hs ht hs' ht'
    (hB.isWidened (hL.trans (min_le_right _ _)) hα' hβ'
      (add_le_add_left hQ _)) (hθ.trans (h0 A)) (hN.trans (h0 A)) hS
        fun x => (hS' x).trans (mul_le_mul_of_nonneg_right (h0 A) (norm_nonneg _))
  have h4 := carried_coprod hc (timeGreen (intervalInverse α β)) hB'
    (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)
      (((changeInterval 0 1 α β).compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _ _ N,
    prodMap_id_comp] at h4
  simp only [S, ← h4]
  exact ⟨isInvertible_carried h2, ((τ' s t).carried_apply _ _ _).trans h3⟩

end FurtherProofs.InstantonKnot
