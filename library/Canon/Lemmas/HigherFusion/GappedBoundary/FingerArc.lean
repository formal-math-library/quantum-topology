import Canon.Lemmas.HigherFusion.GappedBoundary.CircleRelations

/-!
# An arc with two free ends and its half next to the empty end

For `m - ε ≤ t₁ ≤ m + ε` and `ε ≤ κ / 16` the part at positive height of the sheet
`κ (1/4 - (t₀ - 1)²) + t₁ - m` is a thickened arc with both ends free, whose middle lies over
`3/4 ≤ t₀ ≤ 5/4`.  Cut there it is a composite along an object: a straightening of the first half
joins this half to the half-interval.

## Main definitions

* `HigherFusion.FingerArc.chart`: the straightening.
* `HigherFusion.FingerArc.tripleInts`, `HigherFusion.FingerArc.pairInts`: the intervals.

## Main results

* `HigherFusion.FingerArc.isCell_pair`, `HigherFusion.FingerArc.isCell_triple`: the arc.
* `HigherFusion.FingerArc.π₀_mk_half`: the first half is joined to the half-interval.
-/

open CategoryTheory Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion.FingerArc

open HigherCat HigherBord CobordismProgram BdryChart

/-- The middle profile of the arc. -/
def profile (x : ℝ) : ℝ := 1 / 4 - (x - 1) ^ 2

/-- The derivative of the profile. -/
def profileDeriv (x : ℝ) : ℝ := -(2 * (x - 1))

/-- The family of functions, from the arc to the straight half. -/
def height (κ m : ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  (1 - q.1) * (κ * profile (q.2 0) + (q.2 1 - m)) + q.1 * (q.2 0 - 1 / 2)

/-- The component of the gradient in the direction `0`. -/
def slope (κ τ x : ℝ) : ℝ := (1 - τ) * (κ * profileDeriv x) + τ

/-- Its gradient. -/
def grad (κ τ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![slope κ τ (p 0), 1 - τ, 0]

/-- The family is smooth. -/
theorem contDiff_height (κ m : ℝ) : ContDiff ℝ ∞ (height κ m) := by
  unfold height profile
  fun_prop

/-- Its derivative along lines. -/
theorem hasDerivAt_height (κ m τ : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => height κ m (τ, p + ε • v)) (∑ i, grad κ τ p i * v i) 0 := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have h := ((((((e 0).sub_const 1).pow 2).const_sub (1 / 4)).const_mul κ).add
    ((e 1).sub_const m)).const_mul (1 - τ) |>.add (((e 0).sub_const (1 / 2)).const_mul τ)
  refine (h.congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
  · simp [height, profile]
  · simp [grad, slope, profileDeriv, Fin.sum_univ_three]
    ring

/-- The basis at the nearest time in `[0, 1]`. -/
def basis (κ : ℝ) (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  let τ : ℝ := Set.projIcc 0 1 zero_le_one q.1
  ![![-(1 - τ), slope κ τ (q.2 0), 0], ![0, 0, 1], ![τ * slope κ τ (q.2 0), 1 - τ, 0]]

/-- The basis is continuous. -/
theorem continuous_basis (κ : ℝ) : Continuous (basis κ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> (simp [basis, slope, profileDeriv]; fun_prop)

/-- The quadratic form of the gradient is positive at times in `[0, 1]`. -/
theorem sq_pos (κ x : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - τ) ^ 2 + τ * slope κ τ x ^ 2 := by
  rcases hτ.2.eq_or_lt with rfl | h
  · simp [slope]
  · have := pow_pos (sub_pos.2 h) 2
    have := mul_nonneg hτ.1 (sq_nonneg (slope κ τ x))
    linarith

/-- The basis is independent. -/
theorem linearIndependent_basis (κ : ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    LinearIndependent ℝ (basis κ q) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 2
  simp [basis, Fin.sum_univ_three] at h₀ h₁ h₂
  obtain ⟨τ, hτ, hq⟩ : ∃ τ ∈ Set.Icc (0 : ℝ) 1, (Set.projIcc 0 1 zero_le_one q.1 : ℝ) = τ :=
    ⟨_, Subtype.prop _, rfl⟩
  rw [hq] at h₀ h₁
  have hpos := sq_pos κ (q.2 0) hτ
  set A := slope κ τ (q.2 0)
  have ha : c 0 * ((1 - τ) ^ 2 + τ * A ^ 2) = 0 := by
    linear_combination (τ * A) * h₁ - (1 - τ) * h₀
  have hb : c 2 * ((1 - τ) ^ 2 + τ * A ^ 2) = 0 := by
    linear_combination A * h₀ + (1 - τ) * h₁
  intro i
  fin_cases i
  · simpa [hpos.ne'] using ha
  · exact h₂
  · simpa [hpos.ne'] using hb

/-- The chart of the straightening. -/
def chart (κ m : ℝ) : BdryChart 2 0 :=
  graphOf (height κ m) (contDiff_height κ m) (basis κ) (continuous_basis κ)
    (linearIndependent_basis κ)

/-- The frame is adapted to the sheet at all times in `[0, 1]`. -/
theorem inward (κ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    ∑ i, grad κ τ p i * basis κ (τ, p) 0 i = 0 ∧ ∑ i, grad κ τ p i * basis κ (τ, p) 1 i = 0 ∧
      0 < ∑ i, grad κ τ p i * basis κ (τ, p) 2 i := by
  have h : (Set.projIcc 0 1 zero_le_one τ : ℝ) = τ := by rw [Set.projIcc_of_mem _ hτ]
  have hpos := sq_pos κ (p 0) hτ
  simp [grad, basis, h, Fin.sum_univ_three]
  refine ⟨by ring, ?_⟩
  linear_combination hpos

/-- The level with two steps in the direction `0`. -/
abbrev tripleLevel : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋2⦌, zeroIndex 2)

/-- The intervals around the middle of the arc. -/
def middleTriple : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![0, 3 / 4, 7 / 4] ![1 / 4, 5 / 4, 2]
    (fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)

/-- The intervals of the arc with its middle. -/
def tripleInts (J₁ J₂ : IntSimplex 0 0) : ∀ i, IntSimplex (tripleLevel i).len 0 :=
  Snake.ints middleTriple J₁ J₂

/-- The intervals of the arc. -/
def pairInts (J₁ J₂ : IntSimplex 0 0) : ∀ i, IntSimplex (arrowIndex 2 i).len 0 :=
  Snake.ints (Snake.pairInt 0 (1 / 4) (7 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) J₁ J₂

/-- The intervals of the half-interval, with those of the arc in the other directions. -/
def halfInts (J₁ J₂ : IntSimplex 0 0) : ∀ i, IntSimplex (arrowIndex 2 i).len 0 :=
  Snake.ints (Snake.pairInt 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) J₁ J₂

/-- The selection of the first step. -/
def firstStep : arrowIndex 2 ⟶ tripleLevel :=
  (consFunctor 2).map ((SimplexCategory.δ 2, 𝟙 _) :
    ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 2))

/-- The selection of both steps at once. -/
def longStep : arrowIndex 2 ⟶ tripleLevel :=
  (consFunctor 2).map ((SimplexCategory.δ 1, 𝟙 _) :
    ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 2))

variable {κ m : ℝ} {J₁ J₂ : IntSimplex 0 0}

/-- Over the middle interval of the direction `1` the term `t₁ - m` is small. -/
theorem abs_sub_le {τ x : ℝ} (hε : ∀ y ∈ Set.Icc (J₁.a 0 (ExtSimplex.vertex 0))
      (J₁.b 0 (ExtSimplex.vertex 0)), |y - m| ≤ κ / 16)
    {k : Fin 3 → ℕ} {J J' : ∀ i, IntSimplex (k i) 0} {j : Fin (k 1 + 1)}
    (hJ : intA J J' τ 1 j = J₁.a 0 (ExtSimplex.vertex 0))
    (hJ' : intB J J' τ 1 j = J₁.b 0 (ExtSimplex.vertex 0))
    (ha : intA J J' τ 1 j ≤ x) (hb : x ≤ intB J J' τ 1 j) : -(κ / 16) ≤ x - m ∧ x - m ≤ κ / 16 :=
  abs_le.1 (hε x ⟨hJ ▸ ha, hJ' ▸ hb⟩)

/-- The height is negative on the outer intervals and positive on the middle one. -/
theorem height_sign (hκ : 0 < κ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h₁ : -(κ / 16) ≤ p 1 - m ∧ p 1 - m ≤ κ / 16) :
    (p 0 ≤ 1 / 4 → height κ m (τ, p) < 0) ∧
      (7 / 4 ≤ p 0 → τ = 0 → height κ m (τ, p) < 0) ∧
      (3 / 4 ≤ p 0 → p 0 ≤ 5 / 4 → 0 < height κ m (τ, p)) := by
  have hs := sub_nonneg.2 hτ.2
  refine ⟨fun h => ?_, fun h h0 => ?_, fun h h' => ?_⟩
  · have e : κ * profile (p 0) + (p 1 - m) ≤ -(κ / 4) := by
      simp only [profile]
      nlinarith [mul_nonneg hκ.le (mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 7 / 4 - p 0 by linarith))]
    simp only [height]
    rcases hτ.1.eq_or_lt with rfl | hp
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left e hs,
        mul_le_mul_of_nonneg_left (show p 0 - 1 / 2 ≤ -(1 / 4) by linarith) hp.le]
  · subst h0
    simp only [height, profile]
    nlinarith [mul_nonneg hκ.le (mul_nonneg (sub_nonneg.2 h) (show 0 ≤ p 0 - 1 / 4 by linarith))]
  · have e : κ / 8 ≤ κ * profile (p 0) + (p 1 - m) := by
      simp only [profile]
      nlinarith [mul_nonneg hκ.le (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'))]
    simp only [height]
    rcases hτ.1.eq_or_lt with rfl | hp
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left e hs,
        mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 ≤ p 0 - 1 / 2 by linarith) hp.le]

/-- Before the middle the height grows along the direction `0`. -/
theorem slope_pos (hκ : 0 < κ) {τ x : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hx : x < 1) :
    0 < slope κ τ x := by
  have h : 0 < κ * profileDeriv x := mul_pos hκ (by simp only [profileDeriv]; linarith)
  simp only [slope]
  rcases hτ.1.eq_or_lt with rfl | hp
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) h.le]

/-- The zeros of the arc are away from its middle. -/
theorem slope_ne_zero (hκ : 0 < κ) {p : Fin 3 → ℝ}
    (h₁ : -(κ / 16) ≤ p 1 - m ∧ p 1 - m ≤ κ / 16) (hz : height κ m (0, p) = 0) :
    slope κ 0 (p 0) ≠ 0 := by
  simp only [slope, profileDeriv, sub_zero, one_mul, add_zero]
  refine mul_ne_zero hκ.ne' fun h => ?_
  exact (((height_sign hκ ⟨le_rfl, zero_le_one⟩ h₁).2.2 (by linarith) (by linarith))).ne' hz

variable (hκ : 0 < κ) (hε : ∀ y ∈ Set.Icc (J₁.a 0 (ExtSimplex.vertex 0))
  (J₁.b 0 (ExtSimplex.vertex 0)), |y - m| ≤ κ / 16)

include hκ hε

/-- The arc with its middle. -/
theorem isCell_triple :
    ((chart κ m).at_ 0).IsCell (tripleInts J₁ J₂) (tripleInts J₁ J₂) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb₁ : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box (tripleInts J₁ J₂) (tripleInts J₁ J₂) τ →
      -(κ / 16) ≤ p 1 - m ∧ p 1 - m ≤ κ / 16 := fun {τ p} hp =>
    abs_sub_le (J := tripleInts J₁ J₂) (J' := tripleInts J₁ J₂) (j := 0) hε (intA_self _ τ _ _)
      (intB_self _ τ _ _) (hp 1).1.le (hp 1).2.le
  refine isCell_graphOf (h := fun q => height κ m (0, q.2))
    (hh := (contDiff_height κ m).comp (contDiff_const.prodMk contDiff_snd))
    (g := fun _ => grad κ 0)
    (fun _ p v => hasDerivAt_height κ m 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => slope_ne_zero hκ (hb₁ hp) hz)
    (fun j τ ht p hp hz ha hb => Or.inl (slope_ne_zero hκ (hb₁ hp) hz))
    fun τ ht p _ _ => inward κ h0 p
  rw [intA_self] at ha
  rw [intB_self] at hb
  obtain ⟨e₀, e₂, e₁⟩ := height_sign hκ h0 (hb₁ hp)
  fin_cases j
  · exact (e₀ hb).ne
  · exact (e₁ ha hb).ne'
  · exact (e₂ ha rfl).ne

omit hκ hε in
/-- The intervals of the arc are those with its middle, without the middle. -/
theorem reindex_longStep :
    (fun i => (tripleInts J₁ J₂ i).reindex (longStep i).toOrderHom) = pairInts J₁ J₂ := by
  funext i
  fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The arc. -/
theorem isCell_pair : ((chart κ m).at_ 0).IsCell (pairInts J₁ J₂) (pairInts J₁ J₂) := by
  have h := (isCell_triple hκ hε (J₂ := J₂)).reindex fun i => (longStep i).toOrderHom
  rwa [show (fun i => (tripleInts J₁ J₂ i).reindex (longStep i).toOrderHom) = pairInts J₁ J₂ from
    reindex_longStep] at h

/-- The straightening of the first half. -/
theorem isCell_half :
    (chart κ m).IsCell (fun i => (tripleInts J₁ J₂ i).reindex (firstStep i).toOrderHom)
      (halfInts J₁ J₂) := by
  set J := fun i => (tripleInts J₁ J₂ i).reindex (firstStep i).toOrderHom
  have hb₁ : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box J (halfInts J₁ J₂) τ →
      -(κ / 16) ≤ p 1 - m ∧ p 1 - m ≤ κ / 16 := fun {τ p} hp =>
    abs_sub_le (J := J) (J' := halfInts J₁ J₂) (j := 0) hε
      (intA_self (halfInts J₁ J₂) τ 1 0 :) (intB_self (halfInts J₁ J₂) τ 1 0 :)
      (hp 1).1.le (hp 1).2.le
  have hzero : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 → p ∈ box J (halfInts J₁ J₂) τ →
      height κ m (τ, p) = 0 → 0 < slope κ τ (p 0) := fun {τ p} hτ hp hz => by
    refine slope_pos hκ hτ (lt_of_not_ge fun h1 => ?_)
    have e : p 0 < (1 - τ) * (5 / 4) + τ * 1 := (hp 0).2
    exact ((height_sign hκ hτ (hb₁ hp)).2.2 (by linarith) (by nlinarith [hτ.1])).ne' hz
  refine isCell_graphOf (g := grad κ) (hasDerivAt_height κ m) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => (hzero ht hp hz).ne')
    (fun j τ ht p hp hz ha hb => Or.inl (hzero ht hp hz).ne')
    fun τ ht p _ _ => inward κ ht p
  obtain ⟨e₀, -, e₁⟩ := height_sign hκ ht (hb₁ hp)
  fin_cases j
  · have e : p 0 ≤ (1 - τ) * (1 / 4) + τ * (1 / 4) := hb
    exact (e₀ (by linarith)).ne
  · have e : (1 - τ) * (3 / 4) + τ * (3 / 4) ≤ p 0 := ha
    have e' : p 0 ≤ (1 - τ) * (5 / 4) + τ * 1 := hb
    exact (e₁ (by linarith) (by nlinarith [ht.1])).ne'

omit hκ hε in
/-- The flat half over the intervals of the directions `1` and `2`, moved to the unit ones. -/
theorem isCell_flat : ((Snake.turnChart).at_ 1).IsCell (halfInts J₁ J₂)
    (halfInts (IntSimplex.unitFamily 0 0) (IntSimplex.unitFamily 0 0)) := by
  refine isCell_graphOf (h := fun q => q.2 0 - 1 / 2) (hh := by fun_prop)
    (g := fun _ _ => ![1, 0, 0]) (fun τ p v => ?_) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => by simp) (fun j τ ht p hp hz ha hb => Or.inl (by simp))
    fun τ ht p _ _ => by
      simp [Snake.turnChart, graphOf, Snake.turnBasis, Fin.sum_univ_three]
  · simpa [Fin.sum_univ_three] using
      (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
        HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)
  · fin_cases j
    · have e : p 0 ≤ (1 - τ) * (1 / 4) + τ * (1 / 4) := hb
      exact ne_of_lt (show p 0 - 1 / 2 < 0 by linarith)
    · have e : (1 - τ) * (3 / 4) + τ * (3 / 4) ≤ p 0 := ha
      exact ne_of_gt (show 0 < p 0 - 1 / 2 by linarith)

omit hκ hε in
/-- The half-interval, as a cell of a chart. -/
theorem halfInterval_eq_cell :
    halfInterval 2 =
      BdryChart.cell (isCell_flat (J₁ := J₁) (J₂ := J₂)) fun _ : Fin 1 => (1 : ℝ) := by
  let sect : arrowIndex 2 ⟶ Snake.longLevel :=
    (consFunctor 2).map ((𝟙 _, fun i => SimplexCategory.const ⦋0⦌ _ 0) :
      ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))))
  have hs : sect ≫ Circle.thickenHom = 𝟙 _ := by
    funext i
    fin_cases i <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)) <;>
      fin_cases j <;> rfl
  have e : halfInterval 2 = (((freeBoundaryBord 2).obj (1 : ℕ)).map sect.op).app (op ⦋0⦌)
      (BdryChart.cell Snake.isCell_turn fun _ : Fin 1 => (1 : ℝ)) := by
    rw [Circle.cell_turn_one]
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) (halfInterval 2))
      (((freeBoundaryBord 2).obj (1 : ℕ)).map_comp Circle.thickenHom.op sect.op))
    rw [← op_comp, hs]
    exact (congrArg (fun t => t.app (op ⦋0⦌) (halfInterval 2))
      (((freeBoundaryBord 2).obj (1 : ℕ)).map_id (op (arrowIndex 2)))).symm
  refine e.trans ((cell_reindex Snake.isCell_turn _ fun i => (sect i).toOrderHom).trans
    (cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_))
  · rw [moving_one, moving_one]
    funext i
    fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  · rw [ExtSimplex.stepTime_one, Circle.frame_at]
    exact ⟨rfl, fun _ => rfl⟩

/-- **The first half of the arc is joined to the half-interval.** -/
theorem π₀_mk_half :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (arrowIndex 2)))
        (BdryChart.cell (isCell_half hκ hε (J₂ := J₂)) fun _ : Fin 1 => 0) =
      SSet.π₀.mk (halfInterval 2) := by
  have e : (BdryChart.cell (isCell_half hκ hε (J₂ := J₂)) fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.cell (isCell_flat (J₁ := J₁) (J₂ := J₂)) fun _ : Fin 1 => 0 := by
    refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
    rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero, Circle.frame_at]
    have hb : basis κ (1, p) = Snake.turnBasis (1, p) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [basis, slope, Snake.turnBasis]
    refine ⟨congrArg (extendZeroProd 1 3) (Prod.ext (funext fun _ => ?_) rfl), fun i => ?_⟩
    · show height κ m (1, p) = p 0 - 1 / 2
      simp [height]
    refine congrArg (extendZeroProd 1 3) ?_
    show (chart κ m).deriv (1, p) (basis κ (1, p) i) =
      Snake.turnChart.deriv (1, p) (Snake.turnBasis (1, p) i)
    rw [hb, show (chart κ m).deriv (1, p) _ = _ from deriv_graphOf (hasDerivAt_height κ m) 1 p _,
      show Snake.turnChart.deriv (1, p) _ = _ from deriv_graphOf (g := fun _ _ => ![1, 0, 0])
        (fun τ p v => by
          simpa [Fin.sum_univ_three] using
            (((hasDerivAt_mul_const (v 0)).const_add (p 0)).sub_const (1 / 2) :
              HasDerivAt (fun ε : ℝ => p 0 + ε * v 0 - 1 / 2) (v 0) 0)) 1 p _]
    simp [grad, slope]
  exact (π₀_mk_cell_eq _).trans ((congrArg SSet.π₀.mk e).trans
    ((π₀_mk_cell_eq _).trans (congrArg SSet.π₀.mk halfInterval_eq_cell.symm)))

end HigherFusion.FingerArc

end
