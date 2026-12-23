import Canon.Lemmas.HigherFusion.GappedBoundary.FingerArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A disc with free boundary cut along a chord

For `|t₂ - m| ≤ κ / 16` the part at positive height of the sheet
`κ (1/4 - (t₀ - 1)² - (t₁ - 1)²) + t₂ - m` is a thickened disc whose edge is free.  Over
`3/4 ≤ t₁ ≤ 5/4` it is joined to the standard arc with two free ends; below that chord it has
empty source.

## Main definitions

* `HigherFusion.FingerDisc.chart`: the family from the disc to the arc.
* `HigherFusion.FingerDisc.discInts`, `HigherFusion.FingerDisc.cutInts`: the intervals.

## Main results

* `HigherFusion.FingerDisc.isCell_disc`, `HigherFusion.FingerDisc.isCell_cut`: the disc.
* `HigherFusion.FingerDisc.π₀_mk_chord`: over the chord it is joined to the arc.
-/

open CategoryTheory Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion.FingerDisc

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram BdryChart
open FingerArc (profile profileDeriv)

/-- The family of functions, from the disc to the arc. -/
def height (κ m : ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  (1 - q.1) * (κ * (profile (q.2 0) - (q.2 1 - 1) ^ 2) + (q.2 2 - m)) +
    q.1 * (4 * profile (q.2 0) + (q.2 1 - 1))

/-- The component of the gradient in the direction `0`. -/
def slopeFst (κ τ x : ℝ) : ℝ := ((1 - τ) * κ + 4 * τ) * profileDeriv x

/-- The component of the gradient in the direction `1`. -/
def slopeSnd (κ τ y : ℝ) : ℝ := (1 - τ) * -(2 * κ * (y - 1)) + τ

/-- Its gradient. -/
def grad (κ τ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![slopeFst κ τ (p 0), slopeSnd κ τ (p 1), 1 - τ]

/-- The family is smooth. -/
theorem contDiff_height (κ m : ℝ) : ContDiff ℝ ∞ (height κ m) := by
  unfold height profile
  fun_prop

/-- Its derivative along lines. -/
theorem hasDerivAt_height (κ m τ : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => height κ m (τ, p + ε • v)) (∑ i, grad κ τ p i * v i) 0 := by
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hq := ((e 0).sub_const 1).pow 2 |>.const_sub (1 / 4)
  have h := (((hq.sub (((e 1).sub_const 1).pow 2)).const_mul κ).add
    ((e 2).sub_const m)).const_mul (1 - τ) |>.add (((hq.const_mul 4).add
      ((e 1).sub_const 1)).const_mul τ)
  refine (h.congr_of_eventuallyEq (.of_forall fun ε => ?_)).congr_deriv ?_
  · simp [height, profile]
  · simp [grad, slopeFst, slopeSnd, profileDeriv, Fin.sum_univ_three]
    ring

/-- The square of the gradient beside the direction `0`, weighted. -/
def weight (κ τ y : ℝ) : ℝ := (1 - τ) ^ 2 + τ * slopeSnd κ τ y ^ 2

/-- It is positive at times in `[0, 1]`. -/
theorem weight_pos (κ y : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 < weight κ τ y := by
  rcases hτ.2.eq_or_lt with rfl | h
  · simp [weight, slopeSnd]
  · have := pow_pos (sub_pos.2 h) 2
    have := mul_nonneg hτ.1 (sq_nonneg (slopeSnd κ τ y))
    simp only [weight]
    linarith

/-- The basis at the nearest time in `[0, 1]`, turning half around. -/
def basis (κ : ℝ) (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → Fin 3 → ℝ :=
  let τ : ℝ := Set.projIcc 0 1 zero_le_one q.1
  let A := slopeFst κ τ (q.2 0)
  let B := slopeSnd κ τ (q.2 1)
  let c := Real.cos (Real.pi * τ)
  let s := Real.sin (Real.pi * τ)
  ![![c * weight κ τ (q.2 1), -(c * (τ * A * B)) + s * (1 - τ), -(c * (A * (1 - τ))) - s * B],
    ![-(s * weight κ τ (q.2 1)), s * (τ * A * B) + c * (1 - τ), s * (A * (1 - τ)) - c * B],
    ![0, τ * B, 1 - τ]]

/-- The basis is continuous. -/
theorem continuous_basis (κ : ℝ) : Continuous (basis κ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp [basis, weight, slopeFst, slopeSnd, profileDeriv]; fun_prop)

/-- The basis is independent. -/
theorem linearIndependent_basis (κ : ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    LinearIndependent ℝ (basis κ q) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h₀ := congrFun ha 0
  have h₁ := congrFun ha 1
  have h₂ := congrFun ha 2
  simp [basis, Fin.sum_univ_three] at h₀ h₁ h₂
  obtain ⟨τ, hτ, hq⟩ : ∃ τ ∈ Set.Icc (0 : ℝ) 1, (Set.projIcc 0 1 zero_le_one q.1 : ℝ) = τ :=
    ⟨_, Subtype.prop _, rfl⟩
  rw [hq] at h₀ h₁ h₂
  have hW := weight_pos κ (q.2 1) hτ
  set A := slopeFst κ τ (q.2 0)
  set B := slopeSnd κ τ (q.2 1)
  set c := Real.cos (Real.pi * τ)
  set s := Real.sin (Real.pi * τ)
  set W := weight κ τ (q.2 1) with hWdef
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hx : a 0 * c - a 1 * s = 0 := by
    have e : (a 0 * c - a 1 * s) * W = 0 := by linear_combination h₀
    simpa [hW.ne'] using e
  have hy : a 0 * s + a 1 * c = 0 := by
    have e : (a 0 * s + a 1 * c) * W = 0 := by
      rw [hWdef, weight]
      linear_combination (1 - τ) * h₁ - τ * B * h₂
    simpa [hW.ne'] using e
  have hz : a 2 = 0 := by
    have e : a 2 * W = 0 := by
      rw [hWdef, weight]
      linear_combination B * h₁ + (1 - τ) * h₂ + (τ * A * B ^ 2 + A * (1 - τ) ^ 2) * hx
    simpa [hW.ne'] using e
  intro i
  fin_cases i
  · show a 0 = 0
    linear_combination -a 0 * hcs + c * hx + s * hy
  · show a 1 = 0
    linear_combination -a 1 * hcs - s * hx + c * hy
  · exact hz

/-- The chart of the family. -/
def chart (κ m : ℝ) : BdryChart 2 0 :=
  graphOf (height κ m) (contDiff_height κ m) (basis κ) (continuous_basis κ)
    (linearIndependent_basis κ)

/-- The frame is adapted at all times in `[0, 1]`. -/
theorem inward (κ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (p : Fin 3 → ℝ) :
    ∑ i, grad κ τ p i * basis κ (τ, p) 0 i = 0 ∧ ∑ i, grad κ τ p i * basis κ (τ, p) 1 i = 0 ∧
      0 < ∑ i, grad κ τ p i * basis κ (τ, p) 2 i := by
  have h : (Set.projIcc 0 1 zero_le_one τ : ℝ) = τ := by rw [Set.projIcc_of_mem _ hτ]
  have hW := weight_pos κ (p 1) hτ
  simp [grad, basis, h, weight, Fin.sum_univ_three] at hW ⊢
  refine ⟨by ring, by ring, ?_⟩
  linear_combination hW

/-- The level with two steps in the direction `1`. -/
abbrev cutLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1))

/-- The interval around the chord. -/
def chordInt : IntSimplex 0 0 :=
  IntSimplex.ofEnds ![3 / 4] ![5 / 4] (fun j => by fin_cases j; norm_num)
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])

/-- The intervals of the disc. -/
def discInts (J₂ : IntSimplex 0 0) : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len 0 :=
  Snake.ints (Snake.pairInt 0 (1 / 4) (7 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (Snake.pairInt 0 (1 / 4) (7 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) J₂

/-- The intervals of the disc with the chord. -/
def cutInts (J₂ : IntSimplex 0 0) : ∀ i, IntSimplex (cutLevel i).len 0 :=
  Snake.ints (Snake.pairInt 0 (1 / 4) (7 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) FingerArc.middleTriple J₂

/-- The selection of both steps at once. -/
def longCut : (loopIndex 2 (zeroIndex 1) : Fin 3 → SimplexCategory) ⟶ cutLevel :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 _) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))

variable {κ m : ℝ} {J₂ : IntSimplex 0 0}

/-- On the outer intervals of either direction the disc is negative. -/
theorem height_neg_of_outer (hκ : 0 < κ) {p : Fin 3 → ℝ} (h₂ : p 2 - m ≤ κ / 16)
    (h : 9 / 16 ≤ (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2) : height κ m (0, p) < 0 := by
  simp only [height, profile]
  nlinarith [mul_nonneg hκ.le (sub_nonneg.2 h)]

/-- Near the chord the height is positive in the middle of the direction `0`. -/
theorem height_pos_of_middle (hκ : 0 < κ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (h₂ : -(κ / 16) ≤ p 2 - m) (h₀ : p 0 = 1) (h₁ : (p 1 - 1) ^ 2 ≤ 1 / 16) :
    0 < height κ m (τ, p) := by
  have ha : κ / 8 ≤ κ * (1 / 4 - (p 1 - 1) ^ 2) + (p 2 - m) := by
    nlinarith [mul_nonneg hκ.le (sub_nonneg.2 h₁)]
  have hb : 3 / 4 ≤ 1 + (p 1 - 1) := by nlinarith
  simp only [height, profile, h₀, sub_self]
  norm_num
  rcases hτ.1.eq_or_lt with rfl | hp
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left hb hp.le, mul_nonneg (sub_nonneg.2 hτ.2) hκ.le]

variable (hκ : 0 < κ) (hε : ∀ y ∈ Set.Icc (J₂.a 0 (ExtSimplex.vertex 0))
  (J₂.b 0 (ExtSimplex.vertex 0)), |y - m| ≤ κ / 16)

include hκ hε

/-- The disc with its chord. -/
theorem isCell_cut : ((chart κ m).at_ 0).IsCell (cutInts J₂) (cutInts J₂) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb₂ : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, p ∈ box (cutInts J₂) (cutInts J₂) τ →
      -(κ / 16) ≤ p 2 - m ∧ p 2 - m ≤ κ / 16 := fun {τ p} hp => by
    have h := hp 2
    rw [intA_self, intB_self] at h
    exact abs_le.1 (hε _ ⟨h.1.le, h.2.le⟩)
  have hout : ∀ {x : ℝ}, x ≤ 1 / 4 ∨ 7 / 4 ≤ x → 9 / 16 ≤ (x - 1) ^ 2 := fun {x} h => by
    rcases h with h | h <;> nlinarith
  have hne : ∀ {p : Fin 3 → ℝ}, slopeFst κ 0 (p 0) = 0 → p 0 = 1 := fun {p} h => by
    simp [slopeFst, hκ.ne', profileDeriv] at h
    linarith
  refine isCell_graphOf (h := fun q => height κ m (0, q.2))
    (hh := (contDiff_height κ m).comp (contDiff_const.prodMk contDiff_snd))
    (g := fun _ => grad κ 0)
    (fun _ p v => hasDerivAt_height κ m 0 p v) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => ?_) (fun j τ ht p hp hz ha hb => ?_)
    fun τ ht p _ _ => inward κ h0 p
  · rw [intA_self] at ha
    rw [intB_self] at hb
    refine (height_neg_of_outer hκ (hb₂ hp).2 (le_add_of_le_of_nonneg (hout ?_) (sq_nonneg _))).ne
    fin_cases j
    · exact Or.inl hb
    · exact Or.inr ha
  · rw [intA_self] at ha
    rw [intB_self] at hb
    intro hg
    fin_cases j
    · exact (height_neg_of_outer hκ (hb₂ hp).2
        (le_add_of_nonneg_of_le (sq_nonneg _) (hout (Or.inl hb)))).ne hz
    · have ha' : (3 : ℝ) / 4 ≤ p 1 := ha
      have hb' : p 1 ≤ (5 : ℝ) / 4 := hb
      exact (height_pos_of_middle hκ h0 (hb₂ hp).1 (hne hg) (by nlinarith)).ne' hz
    · exact (height_neg_of_outer hκ (hb₂ hp).2
        (le_add_of_nonneg_of_le (sq_nonneg _) (hout (Or.inr ha)))).ne hz
  · by_contra hg
    push Not at hg
    have h1 : p 1 = 1 := by
      have h := hg.2
      simp [grad, slopeSnd, hκ.ne'] at h
      linarith
    exact (height_pos_of_middle hκ h0 (hb₂ hp).1 (hne hg.1) (by rw [h1]; norm_num)).ne' hz

omit hκ hε in
/-- The intervals of the disc are those with the chord, without the chord. -/
theorem reindex_longCut :
    (fun i => (cutInts J₂ i).reindex (longCut i).toOrderHom) = discInts J₂ := by
  funext i
  fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The disc. -/
theorem isCell_disc : ((chart κ m).at_ 0).IsCell (discInts J₂) (discInts J₂) := by
  have h := (isCell_cut hκ hε).reindex fun i => (longCut i).toOrderHom
  rwa [show (fun i => (cutInts J₂ i).reindex (longCut i).toOrderHom) = discInts J₂ from
    reindex_longCut] at h

/-- Over the chord the family is a cell. -/
theorem isCell_chord : (chart κ m).IsCell (FingerArc.pairInts chordInt J₂)
    (FingerArc.pairInts chordInt J₂) := by
  have hbd : ∀ {τ : ℝ} {p : Fin 3 → ℝ},
      p ∈ box (FingerArc.pairInts chordInt J₂) (FingerArc.pairInts chordInt J₂) τ →
      (3 / 4 ≤ p 1 ∧ p 1 ≤ 5 / 4) ∧ -(κ / 16) ≤ p 2 - m ∧ p 2 - m ≤ κ / 16 := fun {τ p} hp => by
    have h₁ := hp 1
    have h₂ := hp 2
    rw [intA_self, intB_self] at h₁ h₂
    exact ⟨⟨h₁.1.le, h₁.2.le⟩, abs_le.1 (hε _ ⟨h₂.1.le, h₂.2.le⟩)⟩
  have hzero : ∀ {τ : ℝ} {p : Fin 3 → ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ box (FingerArc.pairInts chordInt J₂) (FingerArc.pairInts chordInt J₂) τ →
      height κ m (τ, p) = 0 → slopeFst κ τ (p 0) ≠ 0 := fun {τ p} hτ hp hz hg => by
    obtain ⟨⟨h₁, h₁'⟩, h₂, -⟩ := hbd hp
    have hne : (1 - τ) * κ + 4 * τ ≠ 0 := by
      rcases hτ.1.eq_or_lt with rfl | hp
      · simpa using hκ.ne'
      · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hκ.le]
    simp [slopeFst, hne, profileDeriv] at hg
    exact (height_pos_of_middle hκ hτ h₂ (by linarith) (by nlinarith)).ne' hz
  refine isCell_graphOf (g := grad κ) (hasDerivAt_height κ m) (fun j τ ht p hp ha hb => ?_)
    (fun j τ ht p hp hz ha hb => hzero ht hp hz)
    (fun j τ ht p hp hz ha hb => Or.inl (hzero ht hp hz))
    fun τ ht p _ _ => inward κ ht p
  rw [intA_self] at ha
  rw [intB_self] at hb
  obtain ⟨⟨h₁, h₁'⟩, -, h₂⟩ := hbd hp
  have hx : 9 / 16 ≤ (p 0 - 1) ^ 2 := by
    fin_cases j
    · have : p 0 ≤ (1 : ℝ) / 4 := hb
      nlinarith
    · have : (7 : ℝ) / 4 ≤ p 0 := ha
      nlinarith
  have e₁ : κ * (profile (p 0) - (p 1 - 1) ^ 2) + (p 2 - m) ≤ -(κ / 4) := by
    simp only [profile]
    nlinarith [mul_nonneg hκ.le (add_nonneg (sub_nonneg.2 hx) (sq_nonneg (p 1 - 1)))]
  have e₂ : 4 * profile (p 0) + (p 1 - 1) ≤ -1 := by
    simp only [profile]
    linarith
  refine ne_of_lt ?_
  simp only [height]
  rcases ht.1.eq_or_lt with rfl | hτ
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left e₁ (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left e₂ hτ.le, mul_nonneg (sub_nonneg.2 ht.2) hκ.le]

omit hκ hε in
/-- The interval around the chord fits the arc of steepness `4`. -/
theorem abs_sub_le_chord : ∀ y ∈ Set.Icc (chordInt.a 0 (ExtSimplex.vertex 0))
    (chordInt.b 0 (ExtSimplex.vertex 0)), |y - 1| ≤ (4 : ℝ) / 16 := fun y hy => by
  have h₁ : (3 : ℝ) / 4 ≤ y := hy.1
  have h₂ : y ≤ (5 : ℝ) / 4 := hy.2
  rw [abs_le]
  constructor <;> linarith

/-- **Over the chord the disc is joined to the arc.** -/
theorem π₀_mk_chord :
    SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (arrowIndex 2)))
        (BdryChart.cell (isCell_chord hκ hε) fun _ : Fin 1 => 0) =
      SSet.π₀.mk (BdryChart.cell (FingerArc.isCell_pair (four_pos : (0 : ℝ) < 4) abs_sub_le_chord
        (J₂ := J₂)) fun _ : Fin 1 => 0) := by
  refine (π₀_mk_cell_eq _).trans (congrArg SSet.π₀.mk ?_)
  refine cell_eq_cell _ _ _ _ (by rw [moving_one, moving_zero]) fun s p _ => ?_
  rw [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero, Circle.frame_at]
  have hb : basis κ (1, p) = FingerArc.basis 4 (0, p) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [basis, weight, slopeFst, slopeSnd, FingerArc.basis, FingerArc.slope]
  refine ⟨congrArg (extendZeroProd 1 3) (Prod.ext (funext fun _ => ?_) rfl), fun i => ?_⟩
  · show height κ m (1, p) = FingerArc.height 4 1 (0, p)
    simp [height, FingerArc.height]
  refine congrArg (extendZeroProd 1 3) ?_
  show (chart κ m).deriv (1, p) (basis κ (1, p) i) =
    (FingerArc.chart 4 1).deriv (0, p) (FingerArc.basis 4 (0, p) i)
  rw [hb, show (chart κ m).deriv (1, p) _ = _ from deriv_graphOf (hasDerivAt_height κ m) 1 p _,
    show (FingerArc.chart 4 1).deriv (0, p) _ = _ from
      deriv_graphOf (FingerArc.hasDerivAt_height 4 1) 0 p _]
  simp [grad, slopeFst, slopeSnd, FingerArc.grad, FingerArc.slope]

end HigherFusion.FingerDisc

end
