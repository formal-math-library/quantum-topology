/-
A vertex and its probe after the rings are cut.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Star
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.TowerShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Turn
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape

/-!
# A vertex and its probe joined by turns

After all rings are cut, a vertex of the state and the vertex of the probe above it are joined by
three turns, one in the column of each leg. Straightening the bulges of the turns is a family of
loose data in the vertex chart extended along the columns.

## Main definitions

* `LatticeConjectures.Skein.legColumn`: the first coordinate of a leg.
* `LatticeConjectures.Skein.turnParam`, `LatticeConjectures.Skein.turnPlaceOnBase`: the parameter
  of a turn and the attachments of the turns on the bases.
* `LatticeConjectures.Skein.turnSquare`: the squares of a vertex and of its probe.
* `LatticeConjectures.Skein.turnShape`: the stages of the straightening.

## Main results

* `LatticeConjectures.Skein.turnShape_isLoose`: the stages are loose.
* `LatticeConjectures.Skein.shapePoints_turnShape_subset`: they lie in the domain.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB Real
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The first coordinate of a leg, counted from the left. -/
def legColumn (i : Fin 3) : ℝ :=
  ((i : ℕ) : ℝ) - 1

/-- A point of a column is in the extended chart. -/
theorem mem_starDom_column {p : ℝ × ℝ × ℝ} (i : Fin 3) (hx : |p.1 - legColumn i| < 1 / 4)
    (hy : p.2.1 ∈ Ioo (-1 : ℝ) 3) (hz : p.2.2 ∈ Ioo (-1 : ℝ) 1) : p ∈ starDom := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  rcases le_or_gt p.2.1 1 with hy1 | hy1
  · refine Or.inl ⟨⟨?_, ?_⟩, ⟨hy.1, by linarith⟩, hz⟩ <;>
      fin_cases i <;> simp [legColumn] at hx₁ hx₂ <;> linarith
  · have key : ∀ L : ℝ, |p.1 - L| < 1 / 4 → p ∈ starColumn L := fun L h =>
      ⟨⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩, ⟨hy1, hy.2⟩, hz⟩
    refine Or.inr ?_
    fin_cases i
    · exact Or.inl (Or.inl (key _ (by simpa [legColumn] using hx)))
    · exact Or.inl (Or.inr (key _ (by simpa [legColumn] using hx)))
    · refine Or.inr (key _ ?_)
      norm_num [legColumn] at hx ⊢
      exact hx

/-- The parameter of a turn, from the top base of one coupon to the base of the other. -/
def turnParam (s : ℝ) : ℝ :=
  1 / 2 + 15 / 2 * bend (2 * s - 1)

/-- The parameter of a turn is smooth. -/
theorem contDiff_turnParam : ContDiff ℝ ∞ turnParam :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_bend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The parameter runs from `-7` to `8` and keeps within `(-9, 10)`. -/
theorem turnParam_values (s : ℝ) :
    turnParam 0 = -7 ∧ turnParam 1 = 8 ∧ turnParam s ∈ Ioo (-9 : ℝ) 10 := by
  obtain ⟨h1, h2⟩ := bend_mem (2 * s - 1)
  refine ⟨by norm_num [turnParam, bend], by norm_num [turnParam, bend], ?_, ?_⟩ <;>
    rw [turnParam] <;> linarith

/-- The speed of the parameter is positive inside the interval. -/
theorem exists_hasDerivAt_turnParam {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, HasDerivAt turnParam δ s := by
  obtain ⟨δ, hδ, h⟩ := exists_hasDerivAt_bend_affine hs
  exact ⟨_, by positivity, (h.const_mul (15 / 2)).const_add (1 / 2)⟩

/-- The parameter increases on the interval. -/
theorem strictMonoOn_turnParam : StrictMonoOn turnParam (Icc 0 1) := fun x hx y hy hxy => by
  have h := strictMonoOn_bend (a := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (b := 2 * y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  rw [turnParam, turnParam]
  linarith

/-- Up to `1 / 3` a turn runs straight in the layer of the state. -/
theorem turn_state_layer (σ L l : ℝ) {p : ℝ} (hp : p ≤ 1 / 3) :
    turnProfile p = (5 / 2 + p / 4, 0) ∧ turnCurve σ L l p = (L, 5 / 2 + p / 4, 0) ∧
      turnFraming σ l p = (0, -(l * (2 + p / 4)), 1 - 5 / 8 * l) := by
  have ha : turnAngle p = -(π / 2) := by
    rw [turnAngle, turnPlace, smoothStep_of_le (by norm_num) hp, zero_div, add_zero,
      foldAngle_quarter.1]
  simp [turnCurve, turnFraming, turnProfile, ha, arcHeight_of_le hp]

/-- From `2 / 3` on a turn runs straight in the layer of the probe. -/
theorem turn_probe_layer (σ L l : ℝ) {p : ℝ} (hp : 2 / 3 ≤ p) :
    turnProfile p = (5 / 2 + (1 - p) / 4, 3 / 4) ∧
      turnCurve σ L l p = (L, 5 / 2 + (1 - p) / 4, 3 / 4) ∧
      turnFraming σ l p = (0, -(l * (2 + (1 - p) / 4)), -(1 - 5 / 8 * l)) := by
  have ha : turnAngle p = π / 2 := by
    rw [turnAngle, turnPlace, smoothStep_of_ge (by norm_num) hp,
      show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num, foldAngle_quarter.2]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [turnCurve, turnFraming, turnProfile, ha, arcHeight_of_ge hp, Prod.ext_iff] <;> norm_num

/-- The height of a turn at a parameter of a leg. -/
theorem turnProfile_bounds {p : ℝ} (hp : p ∈ Icc (-9 : ℝ) 10) :
    (turnProfile p).1 ∈ Icc (1 / 4 : ℝ) (21 / 8) ∧ (turnProfile p).2 ∈ Icc (0 : ℝ) (3 / 4) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [turnProfile]
  · rcases le_or_gt p (1 / 3) with h | h
    · rw [arcHeight_of_le h]; linarith [hp.1]
    rcases le_or_gt (2 / 3) p with h' | h'
    · rw [arcHeight_of_ge h']; linarith [hp.2]
    · linarith [arcHeight_nonneg (s := p) ⟨by linarith, by linarith⟩]
  · linarith [arcHeight_le_half p]
  · linarith [neg_one_le_sin (turnAngle p)]
  · linarith [sin_le_one (turnAngle p)]

/-- A turn of a leg comes down to the height `3 / 4` at its ends alone. -/
theorem eq_end_of_turn_low {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (turnProfile (turnParam s)).1 ≤ 3 / 4) : s = 0 ∨ s = 1 := by
  obtain ⟨h0, h1, -⟩ := turnParam_values s
  have hlo := strictMonoOn_turnParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have hhi := strictMonoOn_turnParam.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  simp only [turnProfile] at h
  rcases le_or_gt (turnParam s) (1 / 3) with hp | hp
  · rw [arcHeight_of_le hp] at h
    exact Or.inl (strictMonoOn_turnParam.injOn hs (left_mem_Icc.2 zero_le_one) (by linarith))
  rcases le_or_gt (2 / 3) (turnParam s) with hp' | hp'
  · rw [arcHeight_of_ge hp'] at h
    exact Or.inr (strictMonoOn_turnParam.injOn hs (right_mem_Icc.2 zero_le_one) (by linarith))
  · linarith [arcHeight_nonneg (s := turnParam s) ⟨by linarith, by linarith⟩]

/-- The squares of the state and of the probe at a vertex; the probe faces downwards. -/
def turnSquare : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ :=
  ![couponSquare,
    fun q => (29 / 25 * bend (2 * q.1 - 1), 1 / 2 - 1 / 4 * bend (2 * q.2 - 1), 3 / 4)]

/-- The squares are smooth. -/
theorem contDiff_turnSquare (c : Fin 2) : ContDiff ℝ ∞ (turnSquare c) := by
  have := contDiff_bend
  fin_cases c
  · change ContDiff ℝ ∞ couponSquare
    unfold couponSquare
    fun_prop
  · change ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((29 / 25 : ℝ) * bend (2 * q.1 - 1), 1 / 2 - 1 / 4 * bend (2 * q.2 - 1), (3 / 4 : ℝ))
    fun_prop

/-- The squares lie in the vertex chart. -/
theorem turnSquare_mem (c : Fin 2) (q : ℝ × ℝ) : turnSquare c q ∈ starDom := by
  refine Or.inl ?_
  obtain ⟨h1, h2⟩ := bend_mem (2 * q.1 - 1)
  obtain ⟨h3, h4⟩ := bend_mem (2 * q.2 - 1)
  fin_cases c
  · exact couponSquare_mem q
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [turnSquare] <;> linarith

/-- The differential of a square. -/
theorem fderiv_turnSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ v : ℝ × ℝ, fderiv ℝ (turnSquare c) q v =
      (δ₁ * v.1, ![δ₂, -δ₂] c * v.2, 0) := by
  obtain ⟨d₁, hd₁, h₁⟩ := exists_hasDerivAt_bend_affine hq.1
  obtain ⟨d₂, hd₂, h₂⟩ := exists_hasDerivAt_bend_affine hq.2
  refine ⟨29 / 25 * d₁, by positivity, 1 / 4 * d₂, by positivity, fun v => ?_⟩
  have hx := (h₁.const_mul (29 / 25)).comp_hasFDerivAt (f := Prod.fst) q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  match c with
  | 0 =>
    have hy := ((h₂.const_mul (1 / 4)).const_add (1 / 2)).comp_hasFDerivAt (f := Prod.snd) q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    rw [show fderiv ℝ (turnSquare 0) q = _ from
      (hx.prodMk (hy.prodMk (hasFDerivAt_const (0 : ℝ) q))).fderiv]
    simp
  | 1 =>
    have hy := ((h₂.const_mul (1 / 4)).const_sub (1 / 2)).comp_hasFDerivAt (f := Prod.snd) q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    rw [show fderiv ℝ (turnSquare 1) q = _ from
      (hx.prodMk (hy.prodMk (hasFDerivAt_const (3 / 4 : ℝ) q))).fderiv]
    simp

/-- The attachments of the turns on the bases. -/
def turnPlaceOnBase : Fin 3 → ℝ :=
  ![1 / 10, 1 / 2, 9 / 10]

/-- The attachments are at the columns of the legs. -/
theorem bend_turnPlaceOnBase (i : Fin 3) :
    29 / 25 * bend (2 * turnPlaceOnBase i - 1) = legColumn i ∧
      turnPlaceOnBase i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [turnPlaceOnBase, legColumn, bend]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (col : Fin 3 → C) (up : Fin 3 → Bool) (σ : Fin 3 → ℝ)
  (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow col up)))
  (g : tensorList (endObjs (threeRow col up)) ⟶ 𝟙_ C)

/-- The data of a vertex and its probe joined by turns, straightened by the share `l`. -/
abbrev turnShape (l : ℝ) : Shape C :=
  towerShape e g (fun i s => turnCurve (σ i) (legColumn i) l (turnParam s))
    (fun i s => turnFraming (σ i) l (turnParam s)) turnSquare

variable {σ}

/-- A turn lies in the column of its leg. -/
theorem turnCurve_mem (hσ : ∀ i, |σ i| ≤ 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin 3) (s : ℝ) :
    turnCurve (σ i) (legColumn i) l (turnParam s) ∈ starDom ∧
      |(turnCurve (σ i) (legColumn i) l (turnParam s)).1 - legColumn i| ≤ 3 / 32 := by
  obtain ⟨-, -, hp⟩ := turnParam_values s
  obtain ⟨hy, hz⟩ := turnProfile_bounds (Ioo_subset_Icc_self hp)
  have hx : |(turnCurve (σ i) (legColumn i) l (turnParam s)).1 - legColumn i| ≤ 3 / 32 := by
    simp only [turnCurve, add_sub_cancel_left]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hl.2)]
    have hc := abs_cos_le_one (turnAngle (turnParam s))
    have h1 : (1 - l) * |σ i| ≤ 1 := mul_le_one₀ (by linarith [hl.1]) (abs_nonneg _) (hσ i)
    rw [abs_of_pos (show (0 : ℝ) < 3 / 32 by norm_num)]
    nlinarith [mul_le_mul h1 hc (abs_nonneg _) zero_le_one]
  refine ⟨mem_starDom_column i (hx.trans_lt (by norm_num)) ⟨?_, ?_⟩ ⟨?_, ?_⟩, hx⟩ <;>
    simp only [turnCurve] <;> linarith [hy.1, hy.2, hz.1, hz.2]

/-- The two ends of a turn are legs on the two squares. -/
theorem isLegAt_turnSquare (i : Fin 3) (σ₀ : ℝ) {l : ℝ} (hl : l ≤ 1) :
    IsLegAt (fun s => turnCurve σ₀ (legColumn i) l (turnParam s))
        (fun s => turnFraming σ₀ l (turnParam s)) (turnSquare 0) false true (turnPlaceOnBase i) ∧
      IsLegAt (fun s => turnCurve σ₀ (legColumn i) l (turnParam s))
        (fun s => turnFraming σ₀ l (turnParam s)) (turnSquare 1) true false
        (turnPlaceOnBase i) := by
  obtain ⟨hp0, hp1, -⟩ := turnParam_values 0
  have hl' : 0 < 1 - 5 / 8 * l := by linarith
  obtain ⟨hb, hx⟩ := bend_turnPlaceOnBase i
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ _)
  obtain ⟨δ', hδ', hd'⟩ := exists_hasDerivAt_turnParam (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ _)
  have hcont := contDiff_turnParam.continuous
  have e0 : (fun s => turnCurve σ₀ (legColumn i) l (turnParam s)) =ᶠ[𝓝 0]
      fun s => (legColumn i, 5 / 2 + turnParam s / 4, (0 : ℝ)) := by
    filter_upwards [(hcont.tendsto 0).eventually (Iio_mem_nhds (show turnParam 0 < 1 / 3 by
      rw [hp0]; norm_num))] with s hs
    exact (turn_state_layer _ _ _ (le_of_lt hs)).2.1
  have e1 : (fun s => turnCurve σ₀ (legColumn i) l (turnParam s)) =ᶠ[𝓝 1]
      fun s => (legColumn i, 5 / 2 + (1 - turnParam s) / 4, (3 / 4 : ℝ)) := by
    filter_upwards [(hcont.tendsto 1).eventually (Ioi_mem_nhds (show 2 / 3 < turnParam 1 by
      rw [hp1]; norm_num))] with s hs
    exact (turn_probe_layer _ _ _ (le_of_lt hs)).2.1
  have d0 : deriv (fun s => turnCurve σ₀ (legColumn i) l (turnParam s)) 0 = (0, δ / 4, 0) :=
    (((hasDerivAt_const (0 : ℝ) (legColumn i)).prodMk (((hd.div_const 4).const_add (5 / 2)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).congr_of_eventuallyEq e0).deriv
  have d1 : deriv (fun s => turnCurve σ₀ (legColumn i) l (turnParam s)) 1 = (0, -δ' / 4, 0) :=
    (((hasDerivAt_const (1 : ℝ) (legColumn i)).prodMk
      ((((hd'.const_sub 1).div_const 4).const_add (5 / 2)).prodMk
        (hasDerivAt_const (1 : ℝ) (3 / 4 : ℝ)))).congr_of_eventuallyEq e1).deriv
  constructor
  · obtain ⟨δ₁, h₁, δ₂, h₂, hf⟩ := fderiv_turnSquare 0 (q := (turnPlaceOnBase i, 1))
      ⟨Ioo_subset_Icc_self hx, by simp⟩
    refine ⟨?_, ⟨0, δ / 4 / δ₂, by positivity, ?_⟩, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false, if_true]
      refine e0.self_of_nhds.trans ?_
      simp only [hp0]
      simp [turnSquare, couponSquare, hb]
      norm_num [bend]
    · simp only [level, outward, Bool.false_eq_true, if_false, if_true, hf]
      rw [d0]
      simp [h₂.ne']
    · simp only [level, Bool.false_eq_true, if_false, if_true, hf]
      rw [hp0, (turn_state_layer _ (legColumn i) _ (by norm_num)).2.2]
      simp only [det3, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val_zero, mul_neg, zero_mul, neg_zero, sub_zero, mul_zero, sub_self, add_zero]
      positivity
  · obtain ⟨δ₁, h₁, δ₂, h₂, hf⟩ := fderiv_turnSquare 1 (q := (turnPlaceOnBase i, 0))
      ⟨Ioo_subset_Icc_self hx, by simp⟩
    refine ⟨?_, ⟨0, δ' / 4 / δ₂, by positivity, ?_⟩, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false, if_true]
      refine e1.self_of_nhds.trans ?_
      simp only [hp1]
      simp [turnSquare, hb]
      norm_num [bend]
    · simp only [level, outward, Bool.false_eq_true, if_false, if_true, hf]
      rw [d1]
      simp [h₂.ne']
      ring
    · simp only [level, Bool.false_eq_true, if_false, if_true, hf]
      rw [hp1, (turn_probe_layer _ (legColumn i) _ (by norm_num)).2.2]
      simp only [det3, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub, neg_mul, mul_neg, zero_mul, neg_zero,
        sub_zero, mul_zero, sub_self, add_zero, Left.neg_pos_iff]
      exact mul_neg_of_pos_of_neg h₁ (mul_neg_of_pos_of_neg h₂ (by linarith))

/-- **The stages of the straightening are loose.** -/
theorem turnShape_isLoose (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (turnShape col up σ e g l).IsLoose := by
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> simp [h]
  have hσ1 : ∀ i, |σ i| ≤ 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  obtain ⟨hp0, hp1, -⟩ := turnParam_values 0
  refine towerShape_isLoose ?_ ?_ contDiff_turnSquare ?_ ?_ ?_ ?_ ?_ turnPlaceOnBase ?_
    (fun i => (bend_turnPlaceOnBase i).2) ?_
  · exact fun i => (contDiff_turnCurve (σ i) (legColumn i)).comp
      (contDiff_const.prodMk contDiff_turnParam)
  · exact fun i => (contDiff_turnFraming (σ i)).comp (contDiff_const.prodMk contDiff_turnParam)
  · intro i s hs
    obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam hs
    have hc : DifferentiableAt ℝ (turnCurve (σ i) (legColumn i) l) (turnParam s) :=
      (((contDiff_turnCurve (σ i) (legColumn i)).comp (contDiff_const.prodMk contDiff_id))
        |>.differentiable (by simp)).differentiableAt
    change LinearIndependent ℝ ![deriv (turnCurve (σ i) (legColumn i) l ∘ turnParam) s, _]
    rw [(hc.hasDerivAt.scomp s hd).deriv]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
      (linearIndependent_turn (hσ0 i) hl (legColumn i) (turnParam s)) _ _ hab
    exact ⟨(mul_eq_zero.1 h1).resolve_right hδ.ne', h2⟩
  · intro c q hq v w hvw
    obtain ⟨δ₁, h₁, δ₂, h₂, hf⟩ := fderiv_turnSquare c hq
    rw [hf, hf] at hvw
    simp only [Prod.mk.injEq, and_true] at hvw
    refine Prod.ext (mul_left_cancel₀ h₁.ne' hvw.1) ?_
    fin_cases c <;> simpa [h₂.ne'] using hvw.2
  · intro i j s hs s' hs' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hi := (turnCurve_mem hσ1 hl i s).2
    have hj := (turnCurve_mem hσ1 hl j s').2
    simp only [turnCurve, add_sub_cancel_left] at hi hj h1
    refine ⟨?_, strictMonoOn_turnParam.injOn hs hs' (turnProfile_injective h2)⟩
    by_contra hne
    have : 1 ≤ |legColumn i - legColumn j| := by
      fin_cases i <;> fin_cases j <;> simp_all [legColumn] <;> norm_num
    rcases le_abs.1 this with h' | h' <;>
      linarith [abs_le.1 hi, abs_le.1 hj, (abs_le.1 hi).1, (abs_le.1 hi).2, (abs_le.1 hj).1,
        (abs_le.1 hj).2]
  · intro c c' q hq q' hq' h
    fin_cases c <;> fin_cases c' <;> simp [turnSquare, couponSquare] at h ⊢
    all_goals
      first
      | exact absurd h.2.2 (by norm_num)
      | exact Prod.ext (injOn_bend_affine hq.1 hq'.1 h.1) (injOn_bend_affine hq.2 hq'.2 h.2)
  · intro i s hs q hq
    obtain ⟨h0, h1⟩ := hq.2
    obtain ⟨hb0, hb1⟩ := bend_mem (2 * q.2 - 1)
    have hb : bend (2 * q.2 - 1) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by simpa [bend] using (show bend (-1) ≤ bend (2 * q.2 - 1) from
          strictMonoOn_bend.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩
            (by linarith)) |>.trans' (by norm_num [bend]),
        le_trans (strictMonoOn_bend.monotoneOn (a := 2 * q.2 - 1) ⟨by linarith, by linarith⟩
          (b := 1) ⟨by norm_num, le_rfl⟩ (by linarith)) (by norm_num [bend])⟩
    have key : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → bend (2 * q.2 - 1) = bend (2 * x - 1) → q.2 = x :=
      fun {x} hx hx' => by
        have := strictMonoOn_bend.injOn (x₁ := 2 * q.2 - 1) ⟨by linarith, by linarith⟩
          (x₂ := 2 * x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
        linarith
    constructor <;> intro h <;> obtain ⟨-, hp⟩ := Prod.mk.inj h <;>
      obtain ⟨hy', hz'⟩ := Prod.mk.inj hp <;>
      have hy : (turnProfile (turnParam s)).1 = _ := hy' <;>
      have hz : (turnProfile (turnParam s)).2 = _ := hz'
    · rcases eq_end_of_turn_low hs (by rw [hy]; linarith [hb.2]) with rfl | rfl
      · rw [hp0, (turn_state_layer 0 0 0 (by norm_num)).1] at hy
        exact ⟨rfl, key (right_mem_Icc.2 zero_le_one) (by norm_num [bend] at hy ⊢; linarith)⟩
      · rw [hp1, (turn_probe_layer 0 0 0 (by norm_num)).1] at hz
        norm_num at hz
    · rcases eq_end_of_turn_low hs (by rw [hy]; linarith [hb.1]) with rfl | rfl
      · rw [hp0, (turn_state_layer 0 0 0 (by norm_num)).1] at hz
        norm_num at hz
      · rw [hp1, (turn_probe_layer 0 0 0 (by norm_num)).1] at hy
        exact ⟨rfl, key (left_mem_Icc.2 zero_le_one) (by norm_num [bend] at hy ⊢; linarith)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [turnPlaceOnBase] <;> norm_num
  · exact fun i => isLegAt_turnSquare i (σ i) hl.2

/-- The stages lie in the extended chart, also outside their parameter intervals. -/
theorem shapePoints_turnShape_subset (hσ : ∀ i, |σ i| ≤ 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    shapePoints (turnShape col up σ e g l) ⊆ starDom := by
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp <;>
    obtain ⟨i, s, -, rfl⟩ := hp
  exacts [(turnCurve_mem hσ hl i s).1, turnSquare_mem i s]

end LatticeConjectures.Skein
