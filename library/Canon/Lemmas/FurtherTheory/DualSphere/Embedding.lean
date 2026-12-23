/-
The curves and squares of weights, drawn in space.
-/
import Canon.Lemmas.FurtherTheory.DualSphere.Drawing
import Canon.Lemmas.FurtherTheory.DualSphere.Weights

/-!
# The curves and squares of weights, drawn in space

The curves `leg m o` and the squares `square m` are drawn inside the open cube, as immersions
without double points; a curve meets a square only where it starts on its side.
-/

open scoped ContDiff
open RibbonGraphB Set

noncomputable section

namespace FurtherTheory.DualSphere

theorem sq_sub_le (w : Fin 5 → ℝ) : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → (w i - w j) ^ 2 ≤
    2 * ((w 1 - w 0) ^ 2 + (w 2 - w 0) ^ 2 + (w 3 - w 0) ^ 2) := by
  intro i j hi hj
  have a := sq_nonneg (w 1 - w 0)
  have b := sq_nonneg (w 2 - w 0)
  have c := sq_nonneg (w 3 - w 0)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj | skip
  all_goals
    simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    nlinarith [sq_nonneg (w 1 - w 0 + (w 2 - w 0)), sq_nonneg (w 1 - w 0 + (w 3 - w 0)),
      sq_nonneg (w 2 - w 0 + (w 3 - w 0))]

/-- Weights of a point away from the edges of the 4-simplex are drawn inside the cube. -/
theorem isDrawn_of_least {w : Fin 5 → ℝ} {m o : Fin 5} (hmo : m ≠ o) (ho : w m ≤ w o)
    (h : ∀ j, j ≠ m → j ≠ o → w m + 1 ≤ w j) (hb : ∀ i j, w i - w j ≤ 5) :
    IsDrawn w ∧ draw w ∈ openCube := by
  have hq : sqDist w = (w 1 - w 0) ^ 2 + (w 2 - w 0) ^ 2 + (w 3 - w 0) ^ 2 + (w 4 - w 0) ^ 2 := by
    rw [sqDist, Fin.sum_univ_four]
    rfl
  obtain ⟨h1, h2⟩ : 1 / 50 < sqDist w ∧
      (w 4 - w 0) / 15 + 1 / 900 ≤ (w 1 - w 0) ^ 2 + (w 2 - w 0) ^ 2 + (w 3 - w 0) ^ 2 := by
    have a := sq_nonneg (w 1 - w 0)
    have b := sq_nonneg (w 2 - w 0)
    have c := sq_nonneg (w 3 - w 0)
    have d := sq_nonneg (w 4 - w 0)
    rw [hq]
    by_cases hm : m = 4
    · subst hm
      by_cases h0 : o = 0
      · subst h0
        have e := h 1 (by decide) (by decide)
        rcases le_total (1 / 2) (w 0 - w 4) with h' | h' <;> constructor <;> nlinarith
      · have e := h 0 (by decide) (Ne.symm h0)
        constructor <;> nlinarith
    · obtain ⟨j, hj, hjm, hjo⟩ := (by decide : ∀ m o : Fin 5, ∃ j, j ≠ 4 ∧ j ≠ m ∧ j ≠ o) m o
      have e := sq_sub_le w j m hj hm
      have f := h j hjm hjo
      have g := hb 4 0
      constructor <;> nlinarith
  have h3 : 1 / 30 ≤ √(sqDist w) - (w 4 - w 0) := by
    have := (le_abs_self _).trans (Real.abs_le_sqrt (x := w 4 - w 0 + 1 / 30) (y := sqDist w)
      (by rw [hq]; linarith))
    linarith
  have hd : IsDrawn w := ⟨h1, by linarith⟩
  refine ⟨hd, ?_⟩
  have hg : 1 / 30 ≤ gap w := by rwa [gap_eq hd]
  have hp := gap_pos w
  have hk : ∀ c, |c| ≤ 30 → |c / (3000 * gap w)| ≤ 3 / 10 := fun c hc => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3000 * gap w), div_le_iff₀ (by positivity)]
    linarith
  have hz : ∀ i j, |w i - w j| ≤ 5 := fun i j => abs_le.2 ⟨by linarith [hb j i], hb i j⟩
  have a1 := abs_le.1 (hk (w 2 - w 0) ((hz _ _).trans (by norm_num)))
  have a2 := abs_le.1 (hk (w 1 - w 0) ((hz _ _).trans (by norm_num)))
  have a3 := abs_le.1 (hk (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) (abs_le.2 (by
    have b1 := abs_le.1 (hz 1 0)
    have b2 := abs_le.1 (hz 2 0)
    have b3 := abs_le.1 (hz 3 0)
    constructor <;> linarith)))
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [draw] <;> linarith

/-- The curves of weights are drawn inside the cube. -/
theorem isDrawn_leg {m o : Fin 5} (h : m ≠ o) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDrawn (leg m o v) ∧ draw (leg m o v) ∈ openCube := by
  have key : ∀ {m o : Fin 5} (_ : m ≠ o) {v : ℝ} (_ : 0 ≤ v) (_ : v ≤ 1 / 2),
      IsDrawn (leg m o v) ∧ draw (leg m o v) ∈ openCube := fun h _ h0 h1 =>
    isDrawn_of_least h (leg_self_le_other h h0 h1)
      (fun j hm ho => leg_self_add_one_le h hm ho h0 h1) (leg_sub_le h h0 (h1.trans (by norm_num)))
  rcases le_total v (1 / 2) with h1 | h1
  · exact key h hv.1 h1
  · rw [← leg_one_sub o m]
    exact key h.symm (sub_nonneg.2 hv.2) (by linarith)

/-- The squares are drawn inside the cube. -/
theorem isDrawn_square (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsDrawn (square m q) ∧ draw (square m q) ∈ openCube :=
  have h : ∀ m : Fin 5, m ≠ m + 1 := by decide
  isDrawn_of_least (h m) (by linarith [square_self_add_one_le m hq (h m).symm])
    (fun _ hm _ => square_self_add_one_le m hq hm) (square_sub_le m hq)

variable {m o : Fin 5} {v : ℝ}

/-- The drawing of the curve and of the direction across it is an immersion. -/
theorem eq_zero_of_fderiv_draw_leg (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (h0 : fderiv ℝ draw (leg m o v) (a • legVelocity m o v + b • fun j => (tilt m o j : ℝ)) = 0) :
    a = 0 ∧ b = 0 := by
  have key : ∀ {m o : Fin 5} (_ : m ≠ o) {v : ℝ} (_ : 0 ≤ v) (_ : v ≤ 1 / 2) {a b : ℝ},
      fderiv ℝ draw (leg m o v) (a • legVelocity m o v + b • fun j => (tilt m o j : ℝ)) = 0 →
        a = 0 ∧ b = 0 := by
    intro m o h v hv0 hv a b h0
    obtain ⟨α, β, hαβ⟩ := eq_of_fderiv_draw_eq_zero (isDrawn_leg h ⟨hv0, by linarith⟩).1 h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hαβ
    have ht : ∑ j, (tilt m o j : ℝ) = 0 := by
      exact_mod_cast (by decide : ∀ m o, m ≠ o → ∑ j, tilt m o j = 0) m o h
    have hs : α * -4 + 5 * β = 0 := by
      have e := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hαβ j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_legVelocity, ht, sum_leg] at e
      simp at e
      linarith
    have hm := hαβ m
    have ho := hαβ o
    simp only [tilt, true_or, or_true, if_true, Int.cast_zero, mul_zero, add_zero] at hm ho
    have hf := legVelocity_falls h hv0 hv
    have ha : a = 0 := by
      have e : a * ((legVelocity m o v o - legVelocity m o v m) * (-4 - 5 * leg m o v m) +
          5 * legVelocity m o v m * (leg m o v o - leg m o v m)) = 0 := by
        linear_combination (-4 - 5 * leg m o v m) * ho +
          (5 * leg m o v o + 4) * hm + (leg m o v o - leg m o v m) * hs
      exact (mul_eq_zero.1 e).resolve_right hf.ne
    subst ha
    have hα : α = 0 := by
      by_contra hα
      have e1 : leg m o v m = -4 / 5 := mul_left_cancel₀ hα (by linarith)
      have e2 : leg m o v o = -4 / 5 := mul_left_cancel₀ hα (by linarith)
      have hb : ∀ j, -4 / 5 ≤ leg m o v j := fun j => by
        by_cases h1 : j = m
        · rw [h1, e1]
        by_cases h2 : j = o
        · rw [h2, e2]
        linarith [leg_self_add_one_le h h1 h2 hv0 hv]
      obtain ⟨j, h1, h2⟩ := (by decide : ∀ m o : Fin 5, ∃ j, j ≠ m ∧ j ≠ o) m o
      have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hb j)
        ⟨j, Finset.mem_univ _, by linarith [leg_self_add_one_le h h1 h2 hv0 hv]⟩
      rw [sum_leg] at this
      simp at this
      linarith
    obtain ⟨j, hj⟩ := (by decide : ∀ m o, m ≠ o → ∃ j, tilt m o j = 1) m o h
    have := hαβ j
    rw [hj, hα] at this
    refine ⟨rfl, ?_⟩
    have hβ : β = 0 := by rw [hα] at hs; linarith
    rw [hβ] at this
    simpa using this
  rcases le_total v (1 / 2) with h1 | h1
  · exact key h hv.1 h1 h0
  · rw [← leg_one_sub o m, tilt_comm, ← sub_sub_cancel 1 v] at h0
    have e : legVelocity m o (1 - (1 - v)) = -legVelocity o m (1 - v) :=
      funext (legVelocity_one_sub m o (1 - v))
    rw [e, smul_neg, ← neg_smul, sub_sub_cancel] at h0
    obtain ⟨e1, e2⟩ := key h.symm (sub_nonneg.2 hv.2) (by linarith) h0
    exact ⟨neg_eq_zero.1 e1, e2⟩

theorem fderiv_draw_square (m : Fin 5) (q z : ℝ × ℝ) :
    fderiv ℝ (fun q => draw (square m q)) q z = fderiv ℝ draw (square m q) (side m z) := by
  have h1 : fderiv ℝ (square m) q z = side m z := by
    have hγ : HasDerivAt (fun t : ℝ => q + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add q
    have h := ((contDiff_square m).differentiable (by simp)
      (q + (0 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    rw [zero_smul, add_zero] at h
    have e : square m ∘ (fun t : ℝ => q + t • z) = fun t => square m q + t • side m z := by
      funext t j
      simp only [Function.comp, square, side, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e] at h
    exact h.unique (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (side m z)).const_add (square m q))
  rw [← h1]
  exact DFunLike.congr_fun (fderiv_comp q (contDiff_draw.differentiable (by simp) _)
    ((contDiff_square m).differentiable (by simp) q)) z

/-- The drawing of the square is an immersion. -/
theorem injective_fderiv_draw_square (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (fun q => draw (square m q)) q) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [fderiv_draw_square] at hz
  obtain ⟨α, β, h⟩ := eq_of_fderiv_draw_eq_zero (isDrawn_square m hq).1 hz
  have hm := h m
  rw [side_self, square_eq, side_self, if_pos rfl] at hm
  have hs : (0 : ℝ) = α * -4 + 5 * β := by
    rw [← sum_side m z, ← sum_square m q, Finset.mul_sum]
    simp only [h, Finset.sum_add_distrib]
    simp
  have hα : α = 0 := by linarith
  refine side_eq_zero (m := m) (funext fun j => ?_)
  rw [h j, hα]
  simp
  linarith

/-- The condition for growing height on weights close to those of the middle of a tetrahedron. -/
theorem height_condition (m : Fin 5) {ε : Fin 5 → ℝ} (hε : ∀ j, |ε j| ≤ 1 / 100) {w ξ : Fin 5 → ℝ}
    (hw : ∀ j, w j = ε j - if j = m then 4 else 0)
    (hξ : ∀ j, ξ j = (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ)) :
    (2 * (ξ 1 - ξ 0) + (ξ 2 - ξ 0) + 3 * (ξ 3 - ξ 0)) * (√(sqDist w) - (w 4 - w 0)) *
        √(sqDist w) < (2 * (w 1 - w 0) + (w 2 - w 0) + 3 * (w 3 - w 0)) *
        (∑ k : Fin 4, (w k.succ - w 0) * (ξ k.succ - ξ 0) - √(sqDist w) * (ξ 4 - ξ 0)) := by
  have hb : ∀ j, |ε j - ε 0| ≤ 1 / 50 := fun j => by
    have a := abs_le.1 (hε j)
    have b := abs_le.1 (hε 0)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hprod : ∀ {x y : ℝ}, |x| ≤ 1 / 20 → |y| ≤ 1 / 20 → |x * y| ≤ 1 / 400 := fun {x y} hx hy => by
    rw [abs_mul]
    linarith [mul_le_mul hx hy (abs_nonneg _) (by norm_num)]
  obtain ⟨e, he, hwe⟩ : ∃ e : Fin 5 → ℝ, (∀ k, |e k| ≤ 1 / 50) ∧ ∀ k, w k - w 0 =
      e k + ((if (0 : Fin 5) = m then 4 else 0) - if k = m then 4 else 0) :=
    ⟨fun k => ε k - ε 0, hb, fun k => by rw [hw, hw]; ring⟩
  have hq : sqDist w = (w 1 - w 0) ^ 2 + (w 2 - w 0) ^ 2 + (w 3 - w 0) ^ 2 + (w 4 - w 0) ^ 2 := by
    rw [sqDist, Fin.sum_univ_four]
    rfl
  have he' : ∀ k, |e k| ≤ 1 / 20 := fun k => (he k).trans (by norm_num)
  have hsq := fun i j => abs_le.1 (hprod (he' i) (he' j))
  have hlin := fun i => abs_le.1 (he i)
  obtain ⟨n, hn, hN⟩ : ∃ n : ℝ, |n| ≤ 1 / 20 ∧ √(sqDist w) = n + if m = 0 then 8 else 4 := by
    refine ⟨√(sqDist w) - if m = 0 then 8 else 4, abs_le.2 ⟨?_, ?_⟩, by ring⟩
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      rw [hq, hwe, hwe, hwe, hwe]
      fin_cases m <;> simp (decide := true) <;>
        nlinarith [hlin 1, hlin 2, hlin 3, hlin 4, sq_nonneg (e 1), sq_nonneg (e 2),
          sq_nonneg (e 3), sq_nonneg (e 4)]
    · rw [sub_le_iff_le_add, Real.sqrt_le_left (by split_ifs <;> norm_num), hq, hwe, hwe, hwe, hwe]
      fin_cases m <;> simp (decide := true) <;>
        nlinarith [hlin 1, hlin 2, hlin 3, hlin 4, hsq 1 1, hsq 2 2, hsq 3 3, hsq 4 4]
  have hen := fun i => abs_le.1 (hprod (he' i) hn)
  have hnn := abs_le.1 (hprod hn hn)
  have hn' := abs_le.1 hn
  rw [hN, Fin.sum_univ_four]
  have s1 : (0 : Fin 4).succ = 1 := rfl
  have s2 : (1 : Fin 4).succ = 2 := rfl
  have s3 : (2 : Fin 4).succ = 3 := rfl
  have s4 : (3 : Fin 4).succ = 4 := rfl
  rw [s1, s2, s3, s4, hwe 1, hwe 2, hwe 3, hwe 4]
  simp only [hξ]
  fin_cases m <;> simp (decide := true) [upSign] <;> norm_num
  all_goals
    linarith [hsq 1 1, hsq 1 2, hsq 1 3, hsq 1 4, hsq 2 2, hsq 2 3, hsq 2 4, hsq 3 3, hsq 3 4,
      hsq 4 4, hen 1, hen 2, hen 3, hen 4, hlin 1, hlin 2, hlin 3, hlin 4]

/-- The height of the drawing grows along the squares. -/
theorem square_upward (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => draw (square m q)) q (0, 1)).2.2 := by
  have h := fderiv_draw_height_pos (isDrawn_square m hq).1 (height_condition m
    (fun j => abs_square_add_le m hq j) (fun j => by ring) fun j => rfl)
  have e : side m (0, 1) =
      (1 / 200 : ℝ) • fun j => (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ) := funext fun j => by
    simp [side]
    ring
  rw [fderiv_draw_square, e, map_smul]
  exact mul_pos (by norm_num) h

/-- On the halves at their starting points the curves meet only in the middle of two opposite
curves. -/
theorem eq_of_draw_leg_eq {m' o' : Fin 5} (h : m ≠ o) (h' : m' ≠ o') {v v' : ℝ}
    (hv : v ∈ Icc (0 : ℝ) (1 / 2)) (hv' : v' ∈ Icc (0 : ℝ) (1 / 2))
    (e : draw (leg m o v) = draw (leg m' o' v')) :
    m = m' ∧ o = o' ∧ v = v' ∨ v = 1 / 2 ∧ v' = 1 / 2 ∧ m = o' ∧ o = m' := by
  obtain ⟨r, hr, hs⟩ := exists_sub_eq_of_draw_eq (isDrawn_leg h ⟨hv.1, by linarith [hv.2]⟩).1
    (isDrawn_leg h' ⟨hv'.1, by linarith [hv'.2]⟩).1 e
  have a1 := leg_self_le_other h hv.1 hv.2
  have b1 := leg_self_le_other h' hv'.1 hv'.2
  have a2 : ∀ j, j ≠ m → j ≠ o → leg m o v m + 1 ≤ leg m o v j := fun j h1 h2 =>
    leg_self_add_one_le h h1 h2 hv.1 hv.2
  have b2 : ∀ j, j ≠ m' → j ≠ o' → leg m' o' v' m' + 1 ≤ leg m' o' v' j := fun j h1 h2 =>
    leg_self_add_one_le h' h1 h2 hv'.1 hv'.2
  have hle : ∀ i j, leg m o v i ≤ leg m o v j ↔ leg m' o' v' i ≤ leg m' o' v' j := fun i j => by
    rw [← sub_nonneg, hs, mul_nonneg_iff_of_pos_left hr, sub_nonneg]
  have half : ∀ {m o : Fin 5}, m ≠ o → ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) (1 / 2) →
      leg m o v o ≤ leg m o v m → v = 1 / 2 := by
    intro m o h v hv hle
    have := leg_other_sub h v
    have hp : 0 < 4 + v * (1 - v) - 1 / 200 := by nlinarith [hv.1, hv.2]
    have h0 : (1 - 2 * v) * (4 + v * (1 - v) - 1 / 200) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_left h0 hp, hv.2]
  by_cases hm : m = m'
  · subst hm
    left
    have hsum : ∀ σ σ' : Fin 5 → ℤ, ∑ j, σ j = 0 → (∀ j, σ' j = -σ j) →
        ∑ j, (σ j : ℝ) * leg m o v j = -r * ∑ j, (σ' j : ℝ) * leg m o' v' j := fun σ σ' hσ hσ' => by
      have hz : ∑ j, (σ j : ℝ) = 0 := by exact_mod_cast hσ
      have e1 : ∑ j, (σ j : ℝ) * (leg m o v j - leg m o v 0) =
          r * ∑ j, (σ j : ℝ) * (leg m o' v' j - leg m o' v' 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hs]; ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero] at e1
      rw [e1]
      simp [hσ']
    have hneg : ∀ {x y a b : ℝ}, x = -r * y → 0 ≤ a → 0 ≤ b → x ≤ -(1 / 100) - 2 * a →
        y ≤ -(1 / 100) - 2 * b → False := fun e ha hb hx hy => by
      nlinarith
    have ho : o = o' := (by decide : ∀ m o o' : Fin 5, m ≠ o → m ≠ o' →
      rightSign m o * rightSign m o' ≠ -1 → upSign m o * upSign m o' ≠ -1 → o = o') m o o' h h'
      (fun hc => hneg (hsum _ _ ((by decide : ∀ m o, ∑ j, rightSign m o * rightSign m j = 0) m o)
        ((by decide : ∀ m o o', rightSign m o * rightSign m o' = -1 → ∀ j, rightSign m o' *
          rightSign m j = -(rightSign m o * rightSign m j)) m o o' hc)) hv.1 hv'.1
        (sum_rightSign_leg_le h hv.1 hv.2) (sum_rightSign_leg_le h' hv'.1 hv'.2))
      fun hc => hneg (hsum _ _ ((by decide : ∀ m o, ∑ j, upSign m o * upSign m j = 0) m o)
        ((by decide : ∀ m o o', upSign m o * upSign m o' = -1 → ∀ j, upSign m o' *
          upSign m j = -(upSign m o * upSign m j)) m o o' hc)) hv.1 hv'.1
        (sum_upSign_leg_le h hv.1 hv.2) (sum_upSign_leg_le h' hv'.1 hv'.2)
    subst ho
    refine ⟨rfl, rfl, (strictAntiOn_share h).injOn hv hv' ?_⟩
    have hS : -4 - 5 * leg m o v m = r * (-4 - 5 * leg m o v' m) := by
      have e1 : ∑ j, (leg m o v j - leg m o v m) = r * ∑ j, (leg m o v' j - leg m o v' m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hs j m
      simpa [Finset.sum_sub_distrib, sum_leg] using e1
    rw [share, share, hs, hS, mul_div_mul_left _ _ hr.ne']
  · right
    have h1 : m = o' := by
      by_contra hc
      have := b2 m hm hc
      have c : leg m o v m ≤ leg m o v m' := by
        by_cases hx : m' = o
        · rw [hx]
          exact a1
        · linarith [a2 m' (Ne.symm hm) hx]
      linarith [(hle m m').1 c]
    have h2 : o = m' := by
      by_contra hc
      have := a2 m' (Ne.symm hm) (Ne.symm hc)
      linarith [(hle m' m).2 (h1 ▸ b1)]
    subst h1 h2
    exact ⟨half h hv ((hle _ _).2 b1), half h' hv' ((hle _ _).1 a1), rfl, rfl⟩

/-- The squares are drawn without double points. -/
theorem eq_of_draw_square_eq {m m' : Fin 5} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (e : draw (square m q) = draw (square m' q')) : m = m' ∧ q = q' := by
  obtain ⟨r, hr, hs, hS, -⟩ := exists_sum_eq (isDrawn_square m hq).1 (isDrawn_square m' hq').1 e
    (sum_square _ _) (sum_square _ _)
  have hm : m = m' := by
    by_contra hm
    have h1 := square_self_add_one_le m hq (Ne.symm hm)
    have h2 := square_self_add_one_le m' hq' hm
    have h3 := hs m' m
    nlinarith
  subst hm
  have h1 := hS m
  rw [square_self, square_self] at h1
  have hr1 : r = 1 := by linarith
  refine ⟨rfl, sub_eq_zero.1 (side_eq_zero (m := m) (funext fun j => ?_))⟩
  have h2 := hs j m
  rw [square_self, square_self, hr1, square_eq, square_eq, side_sub, side_sub] at h2
  rw [side_sub]
  simp only [Pi.zero_apply]
  linarith

/-- The curves meet the squares only at their ends. -/
theorem eq_of_draw_leg_eq_square {m' : Fin 5} (h : m ≠ o) (hv : v ∈ Icc (0 : ℝ) (1 / 2))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (e : draw (leg m o v) = draw (square m' q)) :
    m' = m ∧ v = 0 ∧ q.2 = 1 / 2 - (-1) ^ (m : ℕ) * upSign m o / 2 := by
  obtain ⟨r, hr, hs, hS, hσ⟩ := exists_sum_eq (isDrawn_leg h ⟨hv.1, by linarith [hv.2]⟩).1
    (isDrawn_square m' hq).1 e (sum_leg _ _ _) (sum_square _ _)
  have hm : m' = m := by
    by_contra hm
    have h1 := square_self_add_one_le m' hq (Ne.symm hm)
    have h2 : leg m o v m ≤ leg m o v m' := by
      by_cases hx : m' = o
      · rw [hx]
        exact leg_self_le_other h hv.1 hv.2
      · linarith [leg_self_add_one_le h hm hx hv.1 hv.2]
    have h3 := hs m m'
    nlinarith
  subst hm
  have h1 := hS m'
  rw [square_self, leg_self h] at h1
  have hr1 : r ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - v - 1 / 200 by
    linarith [hv.2]), hv.1]
  have h2 := hσ (fun j => upSign m' o * upSign m' j)
    ((by decide : ∀ m o, ∑ j, upSign m o * upSign m j = 0) m' o)
  have h3 : ∑ j, ((upSign m' o * upSign m' j : ℤ) : ℝ) * square m' q j =
      upSign m' o * (-1) ^ (m' : ℕ) * (q.2 - 1 / 2) / 50 := by
    have i1 : ∑ j, ((upSign m' o * upSign m' j * rightSign m' j : ℤ) : ℝ) = 0 := by
      exact_mod_cast (by decide : ∀ m o, ∑ j, upSign m o * upSign m j * rightSign m j = 0) m' o
    have i2 : ∑ j, ((upSign m' o * upSign m' j * upSign m' j : ℤ) : ℝ) = 4 * upSign m' o := by
      exact_mod_cast (by decide : ∀ m o, ∑ j, upSign m o * upSign m j * upSign m j =
        4 * upSign m o) m' o
    have i3 := (by decide : ∀ m, upSign m m = 0) m'
    calc _ = (∑ j, ((upSign m' o * upSign m' j * rightSign m' j : ℤ) : ℝ)) * ((q.1 - 1 / 2) / 100) +
        (-1) ^ (m' : ℕ) * (∑ j, ((upSign m' o * upSign m' j * upSign m' j : ℤ) : ℝ)) *
          ((q.2 - 1 / 2) / 200) - ∑ j, ((upSign m' o * upSign m' j : ℤ) : ℝ) *
            (if j = m' then 4 else 0) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [square]
          push_cast
          ring
      _ = _ := by
          rw [i1, i2]
          simp [i3]
          ring
  have h4 := sum_upSign_leg_le h hv.1 hv.2
  rw [h2, h3] at h4
  obtain ⟨-, hy0, hy1⟩ : _ ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := hq
  have hκ : (-1 : ℝ) ^ (m' : ℕ) * upSign m' o = 1 ∨ (-1 : ℝ) ^ (m' : ℕ) * upSign m' o = -1 := by
    exact_mod_cast (by decide : ∀ m o : Fin 5, m ≠ o → (-1 : ℤ) ^ (m : ℕ) * upSign m o = 1 ∨
      (-1 : ℤ) ^ (m : ℕ) * upSign m o = -1) m' o h
  rw [mul_comm (upSign m' o : ℝ)] at h4
  rcases hκ with hκ | hκ <;> rw [hκ] at h4 ⊢
  · exact ⟨rfl, by nlinarith [hv.1], by nlinarith [hv.1]⟩
  · exact ⟨rfl, by nlinarith [hv.1], by nlinarith [hv.1]⟩

theorem volume_signs (h : m ≠ o) : volume (fun j => ((if j = m then -4 else 0 : ℤ) : ℝ))
    (fun j => rightSign m j) (fun j => (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ))
    (fun j => tilt m o j) = 32 := by
  simp only [volume, det3]
  norm_cast
  revert m o
  decide

/-- The square and the direction across a curve from it are seen as a right-handed basis. -/
theorem volume_square_pos (h : m ≠ o) (q : ℝ × ℝ) :
    0 < volume (square m q) (side m (1, 0)) (side m (0, 1)) fun j => tilt m o j := by
  have key : ∀ (c x y t : Fin 5 → ℝ) (a b r s : ℝ), volume (fun j => a * x j + b * y j + c j)
      (fun j => r * x j) (fun j => s * y j) t = r * s * volume c x y t := fun c x y t a b r s => by
    simp only [volume, det3]
    ring
  have e := key (fun j => ((if j = m then -4 else 0 : ℤ) : ℝ)) (fun j => rightSign m j)
    (fun j => (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ)) (fun j => tilt m o j)
    ((q.1 - 1 / 2) / 100) ((q.2 - 1 / 2) / 200) (1 / 100) (1 / 200)
  rw [volume_signs h] at e
  have e1 : square m q = fun j => (q.1 - 1 / 2) / 100 * (rightSign m j : ℝ) +
      (q.2 - 1 / 2) / 200 * (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ) +
        ((if j = m then -4 else 0 : ℤ) : ℝ) := funext fun j => by
    rw [square]
    split_ifs <;> push_cast <;> ring
  have e2 : side m (1, 0) = fun j => 1 / 100 * (rightSign m j : ℝ) := funext fun j => by
    simp [side]
    ring
  have e3 : side m (0, 1) = fun j => 1 / 200 * (((-1) ^ (m : ℕ) * upSign m j : ℤ) : ℝ) :=
    funext fun j => by
      simp [side]
      ring
  rw [e1, e2, e3, e]
  norm_num

/-- The curves leave the squares as legs of a coupon. -/
theorem isLegAt_draw (h : m ≠ o) {e top : Bool} {γ ν : ℝ → ℝ × ℝ × ℝ} {x : ℝ}
    (hγ : γ = fun u => draw (leg m o (if e then 1 - u else u)))
    (hν : ν (level e) = fderiv ℝ draw (leg m o 0) fun j => tilt m o j)
    (hx : x = 1 / 2 - rightSign m o / 4)
    (ht : outward top = -((-1) ^ (m : ℕ) * upSign m o)) :
    IsLegAt γ ν (fun q => draw (square m q)) e top x := by
  have hl : level top = 1 / 2 - (-1) ^ (m : ℕ) * upSign m o / 2 := by
    have : level top = (1 + outward top) / 2 := by
      cases top <;> norm_num [level, outward]
    rw [this, ht]
    ring
  have hq : square m (x, level top) = leg m o 0 := by rw [hx, hl, leg_zero]
  have h0 : (if e then 1 - level e else level e) = 0 := by cases e <;> simp [level]
  have hd := (isDrawn_leg h (v := 0) (by simp)).1
  have hder : -outward e • deriv γ (level e) =
      fderiv ℝ draw (leg m o 0) (legVelocity m o 0) := by
    have h1 : HasDerivAt (fun u : ℝ => if e then 1 - u else u) (-outward e) (level e) := by
      cases e
      · simpa [outward] using hasDerivAt_id' (level false)
      · simpa [outward] using (hasDerivAt_id (level true)).const_sub 1
    have h3 := HasDerivAt.scomp (h := fun u : ℝ => if e then 1 - u else u) (level e)
      (hasDerivAt_leg_pi m o (if e then 1 - level e else level e)) h1
    have h4 := (contDiff_draw.differentiable (by simp)
      (leg m o (if e then 1 - level e else level e))).hasFDerivAt.comp_hasDerivAt (level e) h3
    rw [hγ]
    refine (congrArg (_ • ·) h4.deriv).trans ?_
    rw [h0, map_smul, smul_smul]
    cases e <;> simp [outward]
  refine ⟨by simp only [hγ, hq, h0], ⟨-(1597 / 16) * rightSign m o, 1597 / 8, by norm_num, ?_⟩, ?_⟩
  · rw [hder, fderiv_draw_square, fderiv_draw_square, hq, ht]
    have hs : ((-1 : ℝ) ^ (m : ℕ)) * (-1) ^ (m : ℕ) = 1 := by
      rw [← mul_pow]
      norm_num
    have e : legVelocity m o 0 = (-(1597 / 16) * rightSign m o : ℝ) • side m (1, 0) +
        (1597 / 8 * -((-1) ^ (m : ℕ) * upSign m o) : ℝ) • side m (0, 1) +
          fun j => -(5 / 4) * leg m o 0 j + -1 := funext fun j => by
      rw [legVelocity_zero h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, side, start]
      push_cast
      linear_combination (1597 / 1600 * upSign m o * upSign m j : ℝ) * hs
    rw [e, map_add, map_add, map_smul, map_smul, fderiv_draw_eq_zero hd (fun j => rfl), add_zero]
  · rw [fderiv_draw_square, fderiv_draw_square, hν, hq]
    refine det3_fderiv_draw_pos hd ?_
    rw [← hq]
    exact volume_square_pos h _

end FurtherTheory.DualSphere
