import Canon.Bordism.Higher.ColouredPoint
import Canon.Lemmas.Bordism.Torus.ProductCuts
import Canon.Lemmas.HigherFusion.GappedBoundary.GraphChart

/-!
# The folded sheet and its straightening

The zero set of `t₀³ - 3 t₀ + t₂ - t₁²` in `ℝ³` is a folded sheet: far down in the direction
`2` and far up it is one sheet, in between it has a fold along the direction `1`.  The family
`(1 - τ) (t₀³ - 3 t₀ + t₂ - t₁²) + τ (t₀ - 1/2)` straightens it over the outer cuts in every
direction, and a turn of its frame ends at the product of the half-interval with a square.

## Main definitions

* `HigherFusion.Snake.ints`: intervals at a level of three directions.
* `HigherFusion.Snake.chart`, `HigherFusion.Snake.turnChart`: the two charts.

## Main results

* `HigherFusion.Snake.isCell_long`, `HigherFusion.Snake.isCell_square`,
  `HigherFusion.Snake.isCell_triple`: the cells of the folded sheet.
* `HigherFusion.Snake.isCell_turn`: the turn is a cell.
-/

open CategoryTheory Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion.Snake

open HigherCat HigherBord CobordismProgram BdryChart

/-- The intervals of a level of three directions. -/
def ints {K : Fin 3 → SimplexCategory} (J₀ : IntSimplex (K 0).len 0) (J₁ : IntSimplex (K 1).len 0)
    (J₂ : IntSimplex (K 2).len 0) : ∀ i, IntSimplex (K i).len 0 :=
  Fin.cases J₀ (Fin.cases J₁ (Fin.cases J₂ finZeroElim))

/-- The intervals `[a, b]` and `[a', b']`. -/
def pairInt (a b a' b' : ℝ) (h : a < b) (h' : a' < b') (ha : a ≤ a') (hb : b ≤ b') :
    IntSimplex 1 0 :=
  IntSimplex.ofEnds ![a, a'] ![b, b'] (fun j => by fin_cases j <;> assumption)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; simpa using ha)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; simpa using hb)

/-- The single interval `[-1/2, 1/2]`. -/
def midInt : IntSimplex 0 0 :=
  IntSimplex.ofEnds ![-(1 / 2)] ![1 / 2] (fun j => by fin_cases j; norm_num)
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])

/-- The outer intervals of the direction `0`. -/
def longPair : IntSimplex 1 0 :=
  pairInt (-7) (-4) 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals of the direction `0` with one inside the fold. -/
def foldTriple : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![-7, 3 / 4, 6] ![-4, 5 / 4, 7] (fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)

/-- The outer intervals of the direction `1`. -/
def sidePair : IntSimplex 1 0 :=
  pairInt (-8) (-7) 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The outer intervals of the direction `2`. -/
def sheetPair : IntSimplex 1 0 :=
  pairInt (-40) (-30) 30 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals of the direction `2`. -/
def sheetTriple : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![-40, -(1 / 2), 30] ![-30, 1 / 2, 40]
    (fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)

/-- The family of functions. -/
def height (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  (1 - q.1) * (q.2 0 ^ 3 - 3 * q.2 0 + q.2 2 - q.2 1 ^ 2) + q.1 * (q.2 0 - 1 / 2)

/-- Its gradient. -/
def grad (τ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 - τ) * (3 * p 0 ^ 2 - 3) + τ, -(2 * (1 - τ) * p 1), 1 - τ]

/-- The family is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height := by
  unfold height
  fun_prop

/-- Its derivative along lines. -/
theorem hasDerivAt_height (τ : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => height (τ, p + ε • v)) (∑ i, grad τ p i * v i) 0 := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have h := ((((((e 0).pow 3).sub ((e 0).const_mul 3)).add (e 2)).sub ((e 1).pow 2)).const_mul
    (1 - τ)).add (((e 0).sub_const (1 / 2)).const_mul τ)
  refine (h.congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
  · simp [height]
  · simp [grad, Fin.sum_univ_three]
    ring

/-- The gradient does not point down at times in `[0, 1]`. -/
theorem grad_not_down {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    grad τ p 0 ≠ 0 ∨ grad τ p 1 ≠ 0 ∨ 0 < grad τ p 2 := by
  rcases hτ.2.eq_or_lt with rfl | h
  · left
    simp [grad]
  · right; right
    simpa [grad] using h

/-- The basis: that of the gradient, at the nearest time in `[0, 1]`. -/
def basis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  fieldBasis 1 1 1 (grad (Set.projIcc 0 1 zero_le_one q.1) q.2)

/-- The basis is continuous. -/
theorem continuous_basis : Continuous basis := by
  have h : Continuous fun q : ℝ × (Fin 3 → ℝ) =>
      grad (Set.projIcc 0 1 zero_le_one q.1) q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> (simp [grad]; fun_prop)
  exact continuous_fieldBasis.comp
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk h)))

/-- The chart of the family. -/
def chart : BdryChart 2 0 :=
  graphOf height contDiff_height basis continuous_basis fun q =>
    linearIndependent_fieldBasis one_pos one_pos one_pos (grad_not_down (Subtype.prop _) q.2)

/-- The frame at the zeros is inward. -/
theorem inward {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    ∑ i, grad τ p i * basis (τ, p) 0 i = 0 ∧ ∑ i, grad τ p i * basis (τ, p) 1 i = 0 ∧
      0 < ∑ i, grad τ p i * basis (τ, p) 2 i := by
  have h : (Set.projIcc 0 1 zero_le_one τ : ℝ) = τ := by rw [Set.projIcc_of_mem _ hτ]
  obtain ⟨e₀, e₁, e₂⟩ := dot_fieldBasis 1 1 1 (grad τ p) (by simp)
  simp only [basis, h]
  refine ⟨e₀, e₁, e₂ ▸ ?_⟩
  rw [one_mul, fieldNorm_sq]
  rcases grad_not_down hτ p with h' | h' | h'
  · positivity
  · positivity
  · positivity

/-- In the direction `0` the zeros avoid the outer intervals. -/
theorem height_ne_zero_of_outer {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h₁ : |p 1| ≤ 8) (h₂ : |p 2| ≤ 40) (h : -7 ≤ p 0 ∧ p 0 ≤ -4 ∨ 6 ≤ p 0 ∧ p 0 ≤ 7) :
    height (τ, p) ≠ 0 := by
  obtain ⟨h₂a, h₂b⟩ := abs_le.1 h₂
  have hsq : p 1 ^ 2 ≤ 64 := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e : p 0 ^ 3 - 3 * p 0 + p 2 - p 1 ^ 2 ≤ -1 := by
      nlinarith [sq_nonneg (p 1), mul_nonneg (sub_nonneg.2 hb) (sq_nonneg (p 0 - 4))]
    refine ne_of_lt ?_
    rcases hτ.1.eq_or_lt with rfl | hp
    · simp only [height]; linarith
    · have := mul_le_mul_of_nonneg_left e (sub_nonneg.2 hτ.2)
      simp only [height]
      nlinarith
  · have e : 1 ≤ p 0 ^ 3 - 3 * p 0 + p 2 - p 1 ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (sq_nonneg (p 0 + 6))]
    refine ne_of_gt ?_
    have := mul_le_mul_of_nonneg_left e (sub_nonneg.2 hτ.2)
    simp only [height]
    nlinarith [hτ.1]

/-- Where the gradient has no component in the direction `0`, the straightening has a bounded
time and lies inside the fold. -/
theorem crit_bounds {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (h : grad τ p 0 = 0) :
    τ ≤ 3 / 4 ∧ -1 ≤ p 0 ∧ p 0 ≤ 1 := by
  simp [grad] at h
  have h1 : τ < 1 := hτ.2.lt_of_ne fun he => by subst he; simp at h
  have hsq : p 0 ^ 2 ≤ 1 := by nlinarith [hτ.1, sub_pos.2 h1]
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith [mul_nonneg (sub_pos.2 h1).le (sq_nonneg (p 0))]

/-- In the direction `1` the zeros over the outer intervals have a component in the direction
`0`. -/
theorem grad_ne_zero_of_side {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : height (τ, p) = 0) (h₁ : 7 ≤ |p 1|) (h₂ : p 2 ≤ 40) : grad τ p 0 ≠ 0 := by
  intro hg
  obtain ⟨hτ', ha, hb⟩ := crit_bounds hτ hg
  have hsq : 49 ≤ p 1 ^ 2 := by nlinarith [sq_abs (p 1)]
  have e : p 0 ^ 3 - 3 * p 0 + p 2 - p 1 ^ 2 ≤ -7 := by
    nlinarith [mul_nonneg (sq_nonneg (p 0 + 1)) (show (0 : ℝ) ≤ 2 - p 0 by linarith)]
  have := mul_le_mul_of_nonneg_left e (sub_nonneg.2 hτ.2)
  simp only [height] at h
  nlinarith [hτ.1]

/-- In the direction `2` the zeros over the outer intervals, and at time `0` over the middle one,
have a horizontal component. -/
theorem grad_ne_zero_of_sheet {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h : height (τ, p) = 0) (h₂ : p 2 ≤ -30 ∨ 30 ≤ p 2 ∨ τ = 0 ∧ |p 2| ≤ 1 / 2) :
    grad τ p 0 ≠ 0 ∨ grad τ p 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hg, hg'⟩ := hc
  obtain ⟨hτ', ha, hb⟩ := crit_bounds hτ hg
  have h1 : p 1 = 0 := by
    simp [grad] at hg'
    rcases hg' with h' | h'
    · linarith
    · exact h'
  simp [height, h1] at h
  have e₁ := mul_nonneg (sq_nonneg (p 0 + 1)) (show (0 : ℝ) ≤ 2 - p 0 by linarith)
  have e₂ := mul_nonneg (sq_nonneg (p 0 - 1)) (show (0 : ℝ) ≤ 2 + p 0 by linarith)
  rcases h₂ with h₂ | h₂ | ⟨rfl, h₂⟩
  · have := mul_le_mul_of_nonneg_left (show p 0 ^ 3 - 3 * p 0 + p 2 ≤ -28 by nlinarith)
      (sub_nonneg.2 hτ.2)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show 28 ≤ p 0 ^ 3 - 3 * p 0 + p 2 by nlinarith)
      (sub_nonneg.2 hτ.2)
    nlinarith
  · simp [grad] at hg
    obtain ⟨h₂a, h₂b⟩ := abs_le.1 h₂
    rcases eq_or_eq_neg_of_sq_eq_sq (p 0) 1 (by linarith) with he | he <;>
      (rw [he] at h; norm_num at h; linarith)

/-- The levels of the cells: one step in each direction, two steps in the direction `2`, two
steps in the direction `0` and none in the direction `2`. -/
abbrev longLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The level with two steps in the direction `2`. -/
abbrev squareLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))

/-- The level with two steps in the direction `0` and none in the direction `2`. -/
abbrev tripleLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋2⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The outer intervals in every direction. -/
def longInts : ∀ i, IntSimplex (longLevel i).len 0 := ints longPair sidePair sheetPair

/-- The outer intervals, with the middle one of the direction `2`. -/
def squareInts : ∀ i, IntSimplex (squareLevel i).len 0 := ints longPair sidePair sheetTriple

/-- The intervals around the fold over the middle interval of the direction `2`. -/
def tripleInts : ∀ i, IntSimplex (tripleLevel i).len 0 := ints foldTriple sidePair midInt

/-- The box of the outer intervals. -/
theorem mem_box_long {τ : ℝ} {p : Fin 3 → ℝ} (hp : p ∈ box longInts longInts τ) :
    (-7 < p 0 ∧ p 0 < 7) ∧ |p 1| ≤ 8 ∧ |p 2| ≤ 40 := by
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  rw [intA_self, intB_self] at h₀ h₁ h₂
  exact ⟨h₀, abs_le.2 ⟨h₁.1.le, h₁.2.le⟩, abs_le.2 ⟨h₂.1.le, h₂.2.le⟩⟩

/-- The box with the middle interval is that of the outer intervals. -/
theorem mem_box_square {τ : ℝ} {p : Fin 3 → ℝ} (hp : p ∈ box squareInts squareInts τ) :
    (-7 < p 0 ∧ p 0 < 7) ∧ |p 1| ≤ 8 ∧ |p 2| ≤ 40 := by
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  rw [intA_self, intB_self] at h₀ h₁ h₂
  exact ⟨h₀, abs_le.2 ⟨h₁.1.le, h₁.2.le⟩, abs_le.2 ⟨h₂.1.le, h₂.2.le⟩⟩

/-- A value in one of the outer intervals of the direction `0`. -/
theorem mem_longPair {j : Fin 2} {x : ℝ} (ha : longPair.a j (ExtSimplex.vertex 0) ≤ x)
    (hb : x ≤ longPair.b j (ExtSimplex.vertex 0)) : -7 ≤ x ∧ x ≤ -4 ∨ 6 ≤ x ∧ x ≤ 7 := by
  fin_cases j
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩

/-- A value in one of the outer intervals of the direction `1`. -/
theorem mem_sidePair {j : Fin 2} {x : ℝ} (ha : sidePair.a j (ExtSimplex.vertex 0) ≤ x)
    (hb : x ≤ sidePair.b j (ExtSimplex.vertex 0)) : 7 ≤ |x| := by
  fin_cases j
  · exact le_abs.2 (Or.inr (by linarith [show x ≤ -7 from hb]))
  · exact le_abs.2 (Or.inl ha)

/-- The folded sheet over the outer intervals, straightened over time. -/
theorem isCell_long : chart.IsCell longInts longInts := by
  refine isCell_graphOf hasDerivAt_height (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p _ _ => inward ht p
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact height_ne_zero_of_outer ht (mem_box_long hp).2.1 (mem_box_long hp).2.2
      (mem_longPair ha hb)
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact grad_ne_zero_of_side ht hz (mem_sidePair ha hb) (abs_le.1 (mem_box_long hp).2.2).2
  · rw [intA_self] at ha
    rw [intB_self] at hb
    refine grad_ne_zero_of_sheet ht hz ?_
    fin_cases j
    · exact Or.inl hb
    · exact Or.inr (Or.inl ha)

/-- The folded sheet over the middle and the outer intervals of the direction `2`. -/
theorem isCell_square : (chart.at_ 0).IsCell squareInts squareInts := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine isCell_graphOf (h := fun q => height (0, q.2))
    (hh := contDiff_height.comp (contDiff_const.prodMk contDiff_snd))
    (g := fun _ => grad 0)
    (fun _ p v => hasDerivAt_height 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p _ _ => inward h0 p
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact height_ne_zero_of_outer h0 (mem_box_square hp).2.1 (mem_box_square hp).2.2
      (mem_longPair ha hb)
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact grad_ne_zero_of_side h0 hz (mem_sidePair ha hb) (abs_le.1 (mem_box_square hp).2.2).2
  · rw [intA_self] at ha
    rw [intB_self] at hb
    refine grad_ne_zero_of_sheet h0 hz ?_
    fin_cases j
    · exact Or.inl hb
    · exact Or.inr (Or.inr ⟨rfl, abs_le.2 ⟨ha, hb⟩⟩)
    · exact Or.inr (Or.inl ha)

/-- The folded sheet around the fold, over the middle interval of the direction `2`. -/
theorem isCell_triple : (chart.at_ 0).IsCell tripleInts tripleInts := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbox : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box tripleInts tripleInts τ →
      |p 1| ≤ 8 ∧ |p 2| ≤ 1 / 2 := fun {τ p} hp => by
    have h₁ := hp 1
    have h₂ := hp 2
    rw [intA_self, intB_self] at h₁ h₂
    exact ⟨abs_le.2 ⟨h₁.1.le, h₁.2.le⟩, abs_le.2 ⟨h₂.1.le, h₂.2.le⟩⟩
  refine isCell_graphOf (h := fun q => height (0, q.2))
    (hh := contDiff_height.comp (contDiff_const.prodMk contDiff_snd))
    (g := fun _ => grad 0)
    (fun _ p v => hasDerivAt_height 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p _ _ => inward h0 p
  · rw [intA_self] at ha
    rw [intB_self] at hb
    obtain ⟨h₁, h₂⟩ := hbox hp
    fin_cases j
    · exact height_ne_zero_of_outer h0 h₁ (h₂.trans (by norm_num)) (Or.inl ⟨ha, hb⟩)
    · have ha' : 3 / 4 ≤ p 0 := ha
      have hb' : p 0 ≤ 5 / 4 := hb
      have := (abs_le.1 h₂).2
      refine ne_of_lt ?_
      simp only [height]
      nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'), sq_nonneg (p 1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb')) (show 0 ≤ p 0 by linarith)]
    · exact height_ne_zero_of_outer h0 h₁ (h₂.trans (by norm_num)) (Or.inr ⟨ha, hb⟩)
  · rw [intA_self] at ha
    rw [intB_self] at hb
    exact grad_ne_zero_of_side h0 hz (mem_sidePair ha hb)
      ((abs_le.1 (hbox hp).2).2.trans (by norm_num))
  · exact grad_ne_zero_of_sheet h0 hz (Or.inr (Or.inr ⟨rfl, (hbox hp).2⟩))

/-- The frame of the turn. -/
def turnBasis (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  ![![0, q.1, -(1 - q.1)], ![0, 1 - q.1, q.1], ![1, 0, 0]]

/-- The frame of the turn is independent. -/
theorem linearIndependent_turnBasis (q : ℝ × (Fin 3 → ℝ)) :
    LinearIndependent ℝ (turnBasis q) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 2
  simp [turnBasis, Fin.sum_univ_three] at h₀ h₁ h₂
  have hpos : 0 < q.1 ^ 2 + (1 - q.1) ^ 2 := by nlinarith [sq_nonneg (2 * q.1 - 1)]
  have ha : c 0 * (q.1 ^ 2 + (1 - q.1) ^ 2) = 0 := by
    linear_combination q.1 * h₁ - (1 - q.1) * h₂
  have hb : c 1 * (q.1 ^ 2 + (1 - q.1) ^ 2) = 0 := by
    linear_combination (1 - q.1) * h₁ + q.1 * h₂
  intro i
  fin_cases i
  · simpa [hpos.ne'] using ha
  · simpa [hpos.ne'] using hb
  · exact h₀

/-- The flat sheet with its frame turning. -/
def turnChart : BdryChart 2 0 :=
  graphOf (fun q => q.2 0 - 1 / 2) (by fun_prop) turnBasis
    (continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> (simp [turnBasis]; fun_prop))
    linearIndependent_turnBasis

/-- The intervals of the half-interval times a square. -/
def flatInts : ∀ i, IntSimplex (longLevel i).len 0 :=
  ints (pairInt 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (IntSimplex.unitFamily 1 0) (IntSimplex.unitFamily 1 0)

/-- The turn of the frame, from the outer intervals to those of the half-interval. -/
theorem isCell_turn : turnChart.IsCell longInts flatInts := by
  refine isCell_graphOf (g := fun _ _ => ![1, 0, 0]) (fun τ p v => ?_)
    (fun j τ ht p hp ha hb => ?_) (fun j τ ht p hp hz ha hb => by simp)
    (fun j τ ht p hp hz ha hb => Or.inl (by simp))
    fun τ ht p _ _ => by simp [turnBasis, Fin.sum_univ_three]
  · simpa [Fin.sum_univ_three] using
      (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
        HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)
  · obtain ⟨ht₀, ht₁⟩ := ht
    fin_cases j
    · have e : intB longInts flatInts τ (0 : Fin 3) (0 : Fin 2) =
          (1 - τ) * (-4) + τ * (1 / 4) := rfl
      have : p 0 ≤ (1 - τ) * (-4) + τ * (1 / 4) := e ▸ hb
      have := mul_nonneg (sub_nonneg.2 ht₁) (show (0 : ℝ) ≤ 17 / 4 by norm_num)
      refine ne_of_lt ?_
      show p 0 - 1 / 2 < 0
      linarith
    · have e : intA longInts flatInts τ (0 : Fin 3) (1 : Fin 2) =
          (1 - τ) * 6 + τ * (3 / 4) := rfl
      have : (1 - τ) * 6 + τ * (3 / 4) ≤ p 0 := e ▸ ha
      have := mul_nonneg (sub_nonneg.2 ht₁) (show (0 : ℝ) ≤ 21 / 4 by norm_num)
      refine ne_of_gt ?_
      show 0 < p 0 - 1 / 2
      linarith

end HigherFusion.Snake
