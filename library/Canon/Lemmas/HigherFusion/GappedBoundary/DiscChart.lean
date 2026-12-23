import Canon.Lemmas.HigherFusion.GappedBoundary.SnakeChart

/-!
# From the fold to a round cap

Around the fold the sheet `t₀³ - 3 t₀ + t₂ - t₁²` has as part at positive height a thickened
disc.  A family joins it to the round cap `2 - √(1 + (t₀ + 1)² + t₁²)`, which stays negative far
out in the direction `0`, so that the intervals of that direction move outwards.

## Main definitions

* `HigherFusion.Cap.radiusSq`, `HigherFusion.Cap.cap`, `HigherFusion.Cap.bump`
* `HigherFusion.Cap.chart`: the chart of the family.

## Main results

* `HigherFusion.Cap.isCell_fold`, `HigherFusion.Cap.isCell_widen`
-/

open CategoryTheory Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion.Cap

open HigherCat HigherBord CobordismProgram BdryChart Snake

/-- The squared distance to the axis `t₀ = -1`, `t₁ = 0`. -/
def radiusSq (p : Fin 3 → ℝ) : ℝ := (p 0 + 1) ^ 2 + p 1 ^ 2

/-- The squared distance is nonnegative. -/
theorem radiusSq_nonneg (p : Fin 3 → ℝ) : 0 ≤ radiusSq p := by
  unfold radiusSq
  positivity

/-- The round cap. -/
def cap (p : Fin 3 → ℝ) : ℝ := 2 - Real.sqrt (1 + radiusSq p)

/-- The gradient of the cap. -/
def capGrad (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-((p 0 + 1) / Real.sqrt (1 + radiusSq p)), -(p 1 / Real.sqrt (1 + radiusSq p)), 0]

/-- The cap is smooth. -/
theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  contDiff_const.sub ((by unfold radiusSq; fun_prop :
    ContDiff ℝ ∞ fun p : Fin 3 → ℝ => 1 + radiusSq p).sqrt fun p => by
      linarith [radiusSq_nonneg p])

/-- The derivative of the cap along lines. -/
theorem hasDerivAt_cap (p v : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => cap (p + ε • v)) (∑ i, capGrad p i * v i) 0 := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have h := ((((e 0).add_const 1).pow 2).add ((e 1).pow 2)).const_add 1
  have h0 : 1 + ((p 0 + 0 * v 0 + 1) ^ 2 + (p 1 + 0 * v 1) ^ 2) ≠ 0 := by positivity
  refine (((h.sqrt h0).const_sub 2).congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
  · simp [cap, radiusSq]
  · have hs : Real.sqrt (1 + radiusSq p) ≠ 0 :=
      (Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])).ne'
    simp only [capGrad, Fin.sum_univ_three]
    simp [radiusSq] at hs ⊢
    field_simp
    ring

/-- Outside the sphere of radius `√3` the cap is negative, inside it is not. -/
theorem cap_nonneg_iff (p : Fin 3 → ℝ) : 0 ≤ cap p ↔ radiusSq p ≤ 3 := by
  rw [cap, sub_nonneg, Real.sqrt_le_left zero_le_two]
  constructor <;> intro h <;> linarith

/-- The cut-off: `1` on the axis and `0` at distance `1/2` from it. -/
def bump (p : Fin 3 → ℝ) : ℝ := 1 - Real.smoothTransition (4 * radiusSq p)

/-- The cut-off is nonnegative. -/
theorem bump_nonneg (p : Fin 3 → ℝ) : 0 ≤ bump p :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The cut-off vanishes far from the axis. -/
theorem bump_eq_zero {p : Fin 3 → ℝ} (h : 1 / 4 ≤ radiusSq p) : bump p = 0 :=
  sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by linarith)).symm

/-- The vector field of the cap: its gradient, tilted up at the axis. -/
def capField (p : Fin 3 → ℝ) : Fin 3 → ℝ := capGrad p + bump p • ![0, 0, 1]

/-- The vector field of the cap does not point down. -/
theorem capField_not_down (p : Fin 3 → ℝ) :
    capField p 0 ≠ 0 ∨ capField p 1 ≠ 0 ∨ 0 < capField p 2 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨h₀, h₁, h₂⟩ := hc
  have hs : Real.sqrt (1 + radiusSq p) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])).ne'
  simp [capField, capGrad, hs] at h₀ h₁ h₂
  have hρ : radiusSq p = 0 := by
    rw [radiusSq, h₁, h₀]
    ring
  rw [bump, hρ, mul_zero, Real.smoothTransition.zero] at h₂
  linarith

/-- The vector field is continuous. -/
theorem continuous_capField : Continuous capField := by
  have hs : Continuous fun p : Fin 3 → ℝ => Real.sqrt (1 + radiusSq p) :=
    Real.continuous_sqrt.comp (by unfold radiusSq; fun_prop)
  have hne : ∀ p : Fin 3 → ℝ, Real.sqrt (1 + radiusSq p) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])).ne'
  have hb : Continuous bump :=
    continuous_const.sub (Real.smoothTransition.continuous.comp (by unfold radiusSq; fun_prop))
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp [capField, capGrad]
    exact ((continuous_apply 0).add continuous_const).div hs hne |>.neg
  · simp [capField, capGrad]
    exact ((continuous_apply 1).div hs hne).neg
  · simpa [capField, capGrad] using hb

/-- The family from the fold to the cap. -/
def height (q : ℝ × (Fin 3 → ℝ)) : ℝ := (1 - q.1) * Snake.height (0, q.2) + q.1 * cap q.2

/-- Its gradient. -/
def grad (τ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := (1 - τ) • Snake.grad 0 p + τ • capGrad p

/-- The vector field of the family. -/
def field (τ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := (1 - τ) • Snake.grad 0 p + τ • capField p

/-- The family is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height :=
  ((contDiff_const.sub contDiff_fst).mul
    (Snake.contDiff_height.comp (contDiff_const.prodMk contDiff_snd))).add
    (contDiff_fst.mul (contDiff_cap.comp contDiff_snd))

/-- Its derivative along lines. -/
theorem hasDerivAt_height (τ : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => height (τ, p + ε • v)) (∑ i, grad τ p i * v i) 0 := by
  refine (((Snake.hasDerivAt_height 0 p v).const_mul (1 - τ)).add
    ((hasDerivAt_cap p v).const_mul τ)).congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [grad]; ring

/-- The vector field does not point down at times in `[0, 1]`. -/
theorem field_not_down {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    field τ p 0 ≠ 0 ∨ field τ p 1 ≠ 0 ∨ 0 < field τ p 2 := by
  rcases hτ.2.eq_or_lt with rfl | h
  · simpa [field] using capField_not_down p
  · right; right
    have := mul_nonneg hτ.1 (bump_nonneg p)
    simp [field, capField, capGrad, Snake.grad]
    linarith

/-- The basis: that of the field, at the nearest time in `[0, 1]`. -/
def basis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  fieldBasis 1 1 1 (field (Set.projIcc 0 1 zero_le_one q.1) q.2)

/-- The basis is continuous. -/
theorem continuous_basis : Continuous basis := by
  have hc : Continuous fun q : ℝ × (Fin 3 → ℝ) => (Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hg : Continuous fun q : ℝ × (Fin 3 → ℝ) => Snake.grad 0 q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> (simp [Snake.grad]; fun_prop)
  exact continuous_fieldBasis.comp (continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (((continuous_const.sub hc).smul hg).add
      (hc.smul (continuous_capField.comp continuous_snd))))))

/-- The chart of the family. -/
def chart : BdryChart 2 0 :=
  graphOf height contDiff_height basis continuous_basis fun q =>
    linearIndependent_fieldBasis one_pos one_pos one_pos (field_not_down (Subtype.prop _) q.2)

/-- Near the axis the family is positive over the middle interval of the direction `2`. -/
theorem height_pos_of_near {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : radiusSq p < 1 / 4) (h₂ : -(1 / 2) ≤ p 2) : 0 < height (τ, p) := by
  have hcap : 1 / 2 ≤ cap p := by
    rw [cap, le_sub_comm]
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    linarith
  have hh : (p 0 + 1) ^ 2 + p 1 ^ 2 < 1 / 4 := h
  have h₀ : (p 0 + 1) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 1)]
  have h₁ : p 1 ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 0 + 1)]
  have hs : 1 / 4 ≤ Snake.height (0, p) := by
    have ha : -(3 / 2) ≤ p 0 := by nlinarith
    have hb : p 0 ≤ -(1 / 2) := by nlinarith
    simp [Snake.height]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
  have e₁ := mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hτ.2)
  have e₂ := mul_le_mul_of_nonneg_left hcap hτ.1
  simp only [height]
  linarith [hτ.1, hτ.2]

/-- The frame at the zeros is inward. -/
theorem inward {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (h₂ : -(1 / 2) ≤ p 2)
    (hz : height (τ, p) = 0) :
    ∑ i, grad τ p i * basis (τ, p) 0 i = 0 ∧ ∑ i, grad τ p i * basis (τ, p) 1 i = 0 ∧
      0 < ∑ i, grad τ p i * basis (τ, p) 2 i := by
  have hρ : 1 / 4 ≤ radiusSq p := le_of_not_gt fun h => (height_pos_of_near hτ h h₂).ne' hz
  have hg : field τ p = grad τ p := by simp [field, grad, capField, bump_eq_zero hρ]
  have h : (Set.projIcc 0 1 zero_le_one τ : ℝ) = τ := by rw [Set.projIcc_of_mem _ hτ]
  obtain ⟨e₀, e₁, e₂⟩ := dot_fieldBasis 1 1 1 (grad τ p) (by simp)
  simp only [basis, h, hg]
  refine ⟨e₀, e₁, e₂ ▸ ?_⟩
  rw [one_mul, fieldNorm_sq]
  rcases hg ▸ field_not_down hτ p with h' | h' | h'
  · positivity
  · positivity
  · positivity

/-- The level of the cells. -/
abbrev capLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The intervals of the direction `0` around the fold. -/
def humpPair : IntSimplex 1 0 :=
  pairInt (-7) (-4) (3 / 4) (5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals of the direction `0` far out. -/
def widePair : IntSimplex 1 0 :=
  pairInt (-32) (-31) 30 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals around the fold. -/
def humpInts : ∀ i, IntSimplex (capLevel i).len 0 := ints humpPair sidePair midInt

/-- The intervals far out. -/
def wideInts : ∀ i, IntSimplex (capLevel i).len 0 := ints widePair sidePair midInt

/-- The family over the intervals around the fold. -/
theorem isCell_fold : chart.IsCell humpInts humpInts := by
  have hbox : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box humpInts humpInts τ →
      (-7 < p 0 ∧ p 0 < 5 / 4) ∧ |p 1| ≤ 8 ∧ |p 2| ≤ 1 / 2 := fun {τ p} hp => by
    have h₀ := hp 0
    have h₁ := hp 1
    have h₂ := hp 2
    rw [intA_self, intB_self] at h₀ h₁ h₂
    exact ⟨h₀, abs_le.2 ⟨h₁.1.le, h₁.2.le⟩, abs_le.2 ⟨h₂.1.le, h₂.2.le⟩⟩
  refine isCell_graphOf hasDerivAt_height (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => absurd hz ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p hp hz => inward ht (abs_le.1 (hbox hp).2.2).1 hz
  · rw [intA_self] at ha
    rw [intB_self] at hb
    obtain ⟨-, h₁, h₂⟩ := hbox hp
    have h2 := (abs_le.1 h₂).2
    have hs : Snake.height (0, p) < 0 ∧ cap p < 0 := by
      fin_cases j
      · have ha' : -7 ≤ p 0 := ha
        have hb' : p 0 ≤ -4 := hb
        refine ⟨?_, not_le.1 fun h => ?_⟩
        · simp [Snake.height]
          nlinarith [sq_nonneg (p 1), mul_nonneg (sub_nonneg.2 hb') (sq_nonneg (p 0 - 4))]
        · have := (cap_nonneg_iff p).1 h
          simp [radiusSq] at this
          nlinarith [sq_nonneg (p 1)]
      · have ha' : 3 / 4 ≤ p 0 := ha
        have hb' : p 0 ≤ 5 / 4 := hb
        refine ⟨?_, not_le.1 fun h => ?_⟩
        · simp [Snake.height]
          nlinarith [sq_nonneg (p 1), mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
            mul_nonneg (mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'))
              (show 0 ≤ p 0 by linarith)]
        · have := (cap_nonneg_iff p).1 h
          simp [radiusSq] at this
          nlinarith [sq_nonneg (p 1)]
    refine ne_of_lt ?_
    rcases ht.1.eq_or_lt with rfl | hp'
    · simpa [height] using hs.1
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hs.1.le
      have := mul_neg_of_pos_of_neg hp' hs.2
      simp only [height]
      linarith
  · rw [intA_self] at ha
    rw [intB_self] at hb
    obtain ⟨⟨hl, hr⟩, -, h₂⟩ := hbox hp
    have hsq : 49 ≤ p 1 ^ 2 := by
      have := mem_sidePair ha hb
      nlinarith [sq_abs (p 1)]
    have h2 := (abs_le.1 h₂).2
    have hG : p 0 ^ 3 - 3 * p 0 ≤ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (p 0 + 1)) (show (0 : ℝ) ≤ 2 - p 0 by linarith)]
    have hs : Snake.height (0, p) ≤ -1 := by simp [Snake.height]; linarith
    have hcap : cap p < 0 := not_le.1 fun h => by
      have := (cap_nonneg_iff p).1 h
      simp [radiusSq] at this
      nlinarith [sq_nonneg (p 0 + 1)]
    refine ne_of_lt ?_
    rcases ht.1.eq_or_lt with rfl | hp'
    · simp [height]; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2)
        (show Snake.height (0, p) ≤ 0 by linarith)
      have := mul_neg_of_pos_of_neg hp' hcap
      simp only [height]
      linarith
  · obtain ⟨⟨hl, hr⟩, -, h₂⟩ := hbox hp
    obtain ⟨h₂a, h₂b⟩ := abs_le.1 h₂
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨hg₀, hg₁⟩ := hc
    have hs : 0 < Real.sqrt (1 + radiusSq p) :=
      Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])
    have h1 : p 1 = 0 := by
      simp [grad, Snake.grad, capGrad] at hg₁
      by_contra hne
      have hk : 0 < 2 * (1 - τ) + τ / Real.sqrt (1 + radiusSq p) := by
        rcases ht.1.eq_or_lt with rfl | hp'
        · simp
        · have := div_pos hp' hs
          linarith [ht.2]
      refine hne (mul_left_cancel₀ hk.ne' ?_)
      rw [mul_zero]
      field_simp at hg₁ ⊢
      linarith
    rcases eq_or_ne (p 0) (-1) with he | he
    · exact (height_pos_of_near ht (by simp [radiusSq, h1, he]) h₂a).ne' hz
    · have hk : 3 * (1 - τ) * (p 0 - 1) = τ / Real.sqrt (1 + radiusSq p) := by
        simp [grad, Snake.grad, capGrad] at hg₀
        refine mul_left_cancel₀ (show p 0 + 1 ≠ 0 from fun h => he (by linarith)) ?_
        field_simp at hg₀ ⊢
        linear_combination hg₀
      have h0 : 0 ≤ τ / Real.sqrt (1 + radiusSq p) := div_nonneg ht.1 hs.le
      have hτ1 : τ < 1 := ht.2.lt_of_ne fun h => by subst h; simp at hk; linarith
      have h01 : 1 ≤ p 0 := by nlinarith
      have hcap : cap p < 0 := not_le.1 fun h => by
        have := (cap_nonneg_iff p).1 h
        simp [radiusSq] at this
        nlinarith
      have hsn : Snake.height (0, p) < 0 := by
        simp [Snake.height, h1]
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 hr.le)]
      have := mul_neg_of_pos_of_neg (sub_pos.2 hτ1) hsn
      have := mul_nonpos_of_nonneg_of_nonpos ht.1 hcap.le
      simp only [height] at hz
      linarith

/-- The cap while the intervals move out. -/
theorem isCell_widen : (chart.at_ 1).IsCell humpInts wideInts := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcap : ∀ p : Fin 3 → ℝ, height (1, p) = cap p := fun p => by simp [height]
  refine isCell_graphOf (h := fun q => height (1, q.2))
    (hh := contDiff_height.comp (contDiff_const.prodMk contDiff_snd))
    (g := fun _ => grad 1) (fun _ p v => hasDerivAt_height 1 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => absurd hz ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p hp hz => inward h1 ?_ hz
  · obtain ⟨ht₀, ht₁⟩ := ht
    show height (1, p) ≠ 0
    rw [hcap]
    refine (not_le.1 fun h => ?_).ne
    have := (cap_nonneg_iff p).1 h
    simp [radiusSq] at this
    fin_cases j
    · have e : intB humpInts wideInts τ (0 : Fin 3) (0 : Fin 2) = (1 - τ) * (-4) + τ * (-31) := rfl
      have : p 0 ≤ (1 - τ) * (-4) + τ * (-31) := e ▸ hb
      nlinarith [sq_nonneg (p 1)]
    · have e : intA humpInts wideInts τ (0 : Fin 3) (1 : Fin 2) = (1 - τ) * (3 / 4) + τ * 30 := rfl
      have : (1 - τ) * (3 / 4) + τ * 30 ≤ p 0 := e ▸ ha
      nlinarith [sq_nonneg (p 1)]
  · show height (1, p) ≠ 0
    rw [hcap]
    refine (not_le.1 fun h => ?_).ne
    have := (cap_nonneg_iff p).1 h
    simp [radiusSq] at this
    have ha' : sidePair.a j (ExtSimplex.vertex 0) ≤ p 1 := by
      have e : intA humpInts wideInts τ 1 j = sidePair.a j (ExtSimplex.vertex 0) := by
        show (1 - τ) * sidePair.a j _ + τ * sidePair.a j _ = sidePair.a j _
        ring
      exact e ▸ ha
    have hb' : p 1 ≤ sidePair.b j (ExtSimplex.vertex 0) := by
      have e : intB humpInts wideInts τ 1 j = sidePair.b j (ExtSimplex.vertex 0) := by
        show (1 - τ) * sidePair.b j _ + τ * sidePair.b j _ = sidePair.b j _
        ring
      exact e ▸ hb
    nlinarith [sq_abs (p 1), mem_sidePair ha' hb', sq_nonneg (p 0 + 1)]
  · have hz' : cap p = 0 := (hcap p).symm.trans hz
    have hρ := (cap_nonneg_iff p).1 hz'.ge
    by_contra hc
    simp only [not_or, not_not] at hc
    have hs : Real.sqrt (1 + radiusSq p) ≠ 0 :=
      (Real.sqrt_pos.2 (by linarith [radiusSq_nonneg p])).ne'
    simp [grad, capGrad, hs] at hc
    simp [cap, radiusSq, hc] at hz'
    norm_num at hz'
  · have := hp 2
    have e : intA humpInts wideInts τ (2 : Fin 3) (0 : Fin 1) = (1 - τ) * -(1 / 2) + τ * -(1 / 2) :=
      rfl
    have h := e ▸ this.1
    linarith

end HigherFusion.Cap
