/-
Monomial coordinates on the configurations with a given order of closest pairs.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Lemmas.Jacobi.Convergence.Chord
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Coordinates of a sector

A sector lists the vertices, gives each one after the first a partner among the earlier ones, a
direction and the number of vertices of large scale.  The coordinates are the ratios of
successive scales and the directions of the differences to the partners; in them every
configuration of the sector lies in a bounded set.

## Main definitions

* `Jacobi.Convergence.Sector`: the combinatorial data.
* `Jacobi.Convergence.Sector.chart`: the coordinates, as a map to configurations.
* `Jacobi.Convergence.Sector.coordinates`: its inverse.

## Main results

* `Jacobi.Convergence.Sector.chart_coordinates`, `Jacobi.Convergence.Sector.coordinates_chart`:
  the two maps are inverse to one another.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Convergence

variable {t s : ℕ}

/-- The parameters of the legs and the points of the trivalent vertices. -/
abbrev Config (t s : ℕ) : Type := (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))

/-- The data of a sector of configurations. -/
structure Sector (t s : ℕ) where
  /-- The order of the vertices. -/
  order : Fin (t + s) ≃ Fin t ⊕ Fin s
  /-- The partner of each vertex. -/
  par : Fin (t + s) → Fin (t + s)
  /-- The largest coordinate of the difference of a trivalent vertex to its partner. -/
  face : Fin t → Fin 3
  /-- The sign of that coordinate, or of the difference of the parameters. -/
  positive : Fin t ⊕ Fin s → Bool
  /-- The period subtracted from the difference of the parameters, plus one. -/
  shift : Fin s → Fin 3
  /-- The first place of small scale. -/
  cut : Fin (t + s + 1)

instance : Finite (Sector t s) :=
  Finite.of_injective (fun S => (S.order, S.par, S.face, S.positive, S.shift, S.cut))
    fun S S' h => by
      cases S
      cases S'
      simp_all

namespace Sector

variable (S : Sector t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))

/-- The first vertex is a leg, partners are earlier, those of legs are legs, and legs after the
first have small scale. -/
structure Valid : Prop where
  one_le_cut : 1 ≤ (S.cut : ℕ)
  root : ∀ k : Fin (t + s), (k : ℕ) = 0 → (S.order k).isRight = true
  par_lt : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → S.par k < k
  leg : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.order k).isRight = true →
    (S.order (S.par k)).isRight = true ∧ (S.cut : ℕ) ≤ k

/-- The sign `1` or `-1` of a vertex. -/
def sign (v : Fin t ⊕ Fin s) : ℝ := if S.positive v then 1 else -1

theorem sign_mul_sign (v : Fin t ⊕ Fin s) : S.sign v * S.sign v = 1 := by
  unfold sign
  split <;> norm_num

theorem abs_sign (v : Fin t ⊕ Fin s) : |S.sign v| = 1 := by
  unfold sign
  split <;> simp

/-- The multiple of the period of a leg. -/
def period (l : Fin s) : ℤ := (S.shift l : ℕ) - 1

/-! ### The chart -/

/-- The coordinate that carries the scale of a vertex. -/
def coord (p : Config t s) : Fin t ⊕ Fin s → ℝ :=
  Sum.elim (fun v => p.2 v (S.face v)) p.1

/-- The ratio of successive scales at a place. -/
def ratioAt (p : Config t s) (k : ℕ) : ℝ :=
  if h : k < t + s then S.coord p (S.order ⟨k, h⟩) else 1

/-- A small scale: a product of ratios. -/
def small (p : Config t s) (k : ℕ) : ℝ := ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.ratioAt p l

/-- The inverse of a large scale: a product of ratios. -/
def large (p : Config t s) (k : ℕ) : ℝ := ∏ l ∈ Finset.Ico k (S.cut : ℕ), S.ratioAt p l

/-- The scale at a place. -/
def scale (p : Config t s) (k : ℕ) : ℝ :=
  if k < (S.cut : ℕ) then (S.large p k)⁻¹ else S.small p k

/-- The ratio of the scale at `k` to that at an earlier place `i`. -/
def ratio (p : Config t s) (i k : ℕ) : ℝ :=
  if (S.cut : ℕ) ≤ i then ∏ l ∈ Finset.Ico (i + 1) (k + 1), S.ratioAt p l
  else if k < (S.cut : ℕ) then ∏ l ∈ Finset.Ico i k, S.ratioAt p l
  else S.large p i * S.small p k

/-- The parameters with positive ratios. -/
def positiveSet : Set (Config t s) :=
  {p | ∀ l ∈ Finset.Ico 1 (t + s), 0 < S.ratioAt p l}

/-- The scales are positive. -/
theorem scale_pos {p : Config t s} (hp : p ∈ S.positiveSet) (hS : S.Valid) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < t + s) : 0 < S.scale p k := by
  have hcut := S.cut.is_le
  have := hS.one_le_cut
  unfold scale
  split
  · refine inv_pos.2 (Finset.prod_pos fun l hl => hp l ?_)
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  · refine Finset.prod_pos fun l hl => hp l ?_
    simp only [Finset.mem_Ico] at hl ⊢
    omega

/-- The scale at `k` is that at `i ≤ k` times the ratio. -/
theorem scale_eq_mul_ratio {p : Config t s} (hp : p ∈ S.positiveSet) {i k : ℕ} (h1 : 1 ≤ i)
    (hik : i ≤ k) : S.scale p k = S.scale p i * S.ratio p i k := by
  have hcut := S.cut.is_le
  have hne : ∀ j, 1 ≤ j → S.large p j ≠ 0 := fun j hj =>
    (Finset.prod_pos fun l hl => hp l (by simp only [Finset.mem_Ico] at hl ⊢; omega)).ne'
  unfold scale ratio
  by_cases hi : (S.cut : ℕ) ≤ i
  · rw [if_neg (by omega), if_neg (by omega), if_pos hi]
    exact (Finset.prod_Ico_consecutive _ (by omega) (by omega)).symm
  · rw [if_pos (by omega : i < _), if_neg hi]
    by_cases hk : k < (S.cut : ℕ)
    · rw [if_pos hk, if_pos hk]
      have h : S.large p i = (∏ l ∈ Finset.Ico i k, S.ratioAt p l) * S.large p k :=
        (Finset.prod_Ico_consecutive _ hik hk.le).symm
      have h' := hne i h1
      rw [h] at h' ⊢
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul h'), one_mul]
    · rw [if_neg hk, if_neg hk, inv_mul_cancel_left₀ (hne i h1)]

/-- The parameter of a leg in the chart. -/
def chartAngle (p : Config t s) (k : Fin (t + s)) : ℝ :=
  if _h : S.par k < k then
    chartAngle p (S.par k) + S.sign (S.order k) * S.small p k +
      Sum.elim (fun _ => 0) (fun l => (S.period l : ℝ) * (2 * Real.pi)) (S.order k)
  else S.coord p (S.order k)
termination_by k.val
decreasing_by assumption

/-- The direction of the difference of a trivalent vertex to its partner, of largest coordinate
`± 1`. -/
def direction (p : Config t s) (v : Fin t) : EuclideanSpace ℝ (Fin 3) :=
  p.2 v + (S.sign (Sum.inl v) - p.2 v (S.face v)) • EuclideanSpace.single (S.face v) (1 : ℝ)

/-- The point of a vertex in the chart. -/
def chartPoint (p : Config t s) (k : Fin (t + s)) : EuclideanSpace ℝ (Fin 3) :=
  if _h : S.par k < k then
    Sum.elim (fun v => chartPoint p (S.par k) + S.scale p k • S.direction p v)
      (fun _ => γ (S.chartAngle p k)) (S.order k)
  else Sum.elim p.2 (fun _ => γ (S.chartAngle p k)) (S.order k)
termination_by k.val
decreasing_by assumption

/-- The configuration with given coordinates. -/
def chart (p : Config t s) : Config t s :=
  (fun l => S.chartAngle p (S.order.symm (Sum.inr l)),
    fun v => S.chartPoint γ p (S.order.symm (Sum.inl v)))

theorem chartPoint_inr {p : Config t s} {k : Fin (t + s)} {l : Fin s}
    (h : S.order k = Sum.inr l) : S.chartPoint γ p k = γ (S.chartAngle p k) := by
  rw [chartPoint]
  split <;> simp [h]

/-- The chart places the vertices at the points of the chart. -/
theorem knotPosition_chart (p : Config t s) (k : Fin (t + s)) :
    Diagram.knotPosition γ (S.chart γ p) (S.order k) = S.chartPoint γ p k := by
  cases h : S.order k with
  | inl v =>
    change S.chartPoint γ p (S.order.symm (Sum.inl v)) = _
    rw [← h, Equiv.symm_apply_apply]
  | inr l =>
    change γ (S.chartAngle p (S.order.symm (Sum.inr l))) = _
    rw [← h, Equiv.symm_apply_apply, S.chartPoint_inr γ h]

/-! ### The coordinates of a configuration -/

/-- The point of the vertex at a place. -/
def point (c : Config t s) (k : Fin (t + s)) : EuclideanSpace ℝ (Fin 3) :=
  Diagram.knotPosition γ c (S.order k)

/-- The parameter of the leg at a place. -/
def angle (c : Config t s) (k : Fin (t + s)) : ℝ :=
  Sum.elim (fun _ => 0) c.1 (S.order k)

/-- The scale of the vertex at a place: the signed largest coordinate of its difference to its
partner, or the signed difference of the parameters. -/
def width (c : Config t s) (k : Fin (t + s)) : ℝ :=
  Sum.elim (fun v => S.sign (Sum.inl v) * (S.point γ c k - S.point γ c (S.par k)) (S.face v))
    (fun l => S.sign (Sum.inr l) *
      (c.1 l - S.angle c (S.par k) - (S.period l : ℝ) * (2 * Real.pi)))
    (S.order k)

/-- The scale at a natural number. -/
def widthAt (c : Config t s) (k : ℕ) : ℝ :=
  if h : k < t + s then S.width γ c ⟨k, h⟩ else 1

/-- The ratio of successive scales of a configuration. -/
def widthRatio (c : Config t s) (k : ℕ) : ℝ :=
  if (S.cut : ℕ) < k then S.widthAt γ c k / S.widthAt γ c (k - 1)
  else if k = (S.cut : ℕ) then S.widthAt γ c k
  else if k + 1 = (S.cut : ℕ) then (S.widthAt γ c k)⁻¹
  else S.widthAt γ c (k + 1) / S.widthAt γ c k

/-- The coordinates of a configuration. -/
def coordinates (c : Config t s) : Config t s :=
  (fun l => if (S.order.symm (Sum.inr l) : ℕ) = 0 then c.1 l
    else S.widthRatio γ c (S.order.symm (Sum.inr l)),
  fun v =>
    (S.width γ c (S.order.symm (Sum.inl v)))⁻¹ •
        (S.point γ c (S.order.symm (Sum.inl v)) -
          S.point γ c (S.par (S.order.symm (Sum.inl v)))) +
      (S.widthRatio γ c (S.order.symm (Sum.inl v)) -
        (S.width γ c (S.order.symm (Sum.inl v)))⁻¹ *
          (S.point γ c (S.order.symm (Sum.inl v)) -
            S.point γ c (S.par (S.order.symm (Sum.inl v)))) (S.face v)) •
        EuclideanSpace.single (S.face v) (1 : ℝ))

theorem ratioAt_coordinates (c : Config t s) {k : ℕ} (h1 : 1 ≤ k) (hk : k < t + s) :
    S.ratioAt (S.coordinates γ c) k = S.widthRatio γ c k := by
  rw [ratioAt, dif_pos hk]
  cases h : S.order ⟨k, hk⟩ with
  | inl v =>
    have e : S.order.symm (Sum.inl v) = ⟨k, hk⟩ := by rw [← h, Equiv.symm_apply_apply]
    simp [coord, coordinates, e]
  | inr l =>
    have e : S.order.symm (Sum.inr l) = ⟨k, hk⟩ := by rw [← h, Equiv.symm_apply_apply]
    simp only [coord, Sum.elim_inr, coordinates, e]
    rw [if_neg (by omega)]

/-- The coordinates have the scales of the configuration. -/
theorem scale_coordinates (c : Config t s) (hS : S.Valid)
    (hw : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.width γ c k) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < t + s) : S.scale (S.coordinates γ c) k = S.widthAt γ c k := by
  have hcut := S.cut.is_le
  have := hS.one_le_cut
  have hne : ∀ j, 1 ≤ j → j < t + s → S.widthAt γ c j ≠ 0 := fun j hj hj' => by
    rw [widthAt, dif_pos hj']
    exact (hw ⟨j, hj'⟩ (by simp; omega)).ne'
  have hsmall : ∀ j, (S.cut : ℕ) ≤ j → j < t + s →
      S.small (S.coordinates γ c) j = S.widthAt γ c j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hj'
      rw [small, Nat.Ico_succ_singleton, Finset.prod_singleton, S.ratioAt_coordinates γ c this hj',
        widthRatio, if_neg (lt_irrefl _), if_pos rfl]
    | succ j hj ih =>
      intro hj'
      rw [small, Finset.prod_Ico_succ_top (by omega), ← small, ih (by omega),
        S.ratioAt_coordinates γ c (by omega) hj', widthRatio, if_pos (by omega),
        Nat.add_sub_cancel, mul_div_cancel₀ _ (hne j (by omega) (by omega))]
  have hlarge : ∀ d j, 1 ≤ j → j + d + 1 = (S.cut : ℕ) →
      S.large (S.coordinates γ c) j = (S.widthAt γ c j)⁻¹ := by
    intro d
    induction d with
    | zero =>
      intro j hj e
      rw [large, show (S.cut : ℕ) = j + 1 by omega, Nat.Ico_succ_singleton, Finset.prod_singleton,
        S.ratioAt_coordinates γ c hj (by omega), widthRatio, if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    | succ d ih =>
      intro j hj e
      rw [large, Finset.prod_eq_prod_Ico_succ_bot (by omega : j < (S.cut : ℕ)), ← large,
        ih (j + 1) (by omega) (by omega), S.ratioAt_coordinates γ c hj (by omega), widthRatio,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), div_eq_mul_inv, mul_right_comm,
        mul_inv_cancel₀ (hne (j + 1) (by omega) (by omega)), one_mul]
  unfold scale
  split
  · rw [hlarge ((S.cut : ℕ) - k - 1) k h1 (by omega), inv_inv]
  · exact hsmall k (by omega) hk

/-- The chart sends the coordinates of a configuration to the configuration. -/
theorem chart_coordinates (hS : S.Valid) (c : Config t s)
    (hw : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.width γ c k) :
    S.chart γ (S.coordinates γ c) = c := by
  have hangle : ∀ (n : ℕ) (k : Fin (t + s)), (k : ℕ) = n → (S.order k).isRight = true →
      S.chartAngle (S.coordinates γ c) k = S.angle c k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hr
      obtain ⟨l, hl⟩ := Sum.isRight_iff.1 hr
      rw [chartAngle]
      split
      · next hlt =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simp [Fin.lt_def, h] at hlt
        obtain ⟨hpr, hcut⟩ := hS.leg k hk0 hr
        rw [ih _ (hk ▸ hlt) _ rfl hpr]
        have hs : S.small (S.coordinates γ c) k = S.width γ c k := by
          have h := S.scale_coordinates γ c hS hw (Nat.one_le_iff_ne_zero.2 hk0) k.isLt
          rw [scale, if_neg (by omega), widthAt, dif_pos k.isLt] at h
          exact h
        rw [hs, width, hl]
        simp only [Sum.elim_inr, ← mul_assoc, S.sign_mul_sign, one_mul]
        simp only [angle, hl, Sum.elim_inr]
        ring
      · next hlt =>
        have hk0 : (k : ℕ) = 0 := by_contra fun h => hlt (hS.par_lt k h)
        have e : S.order.symm (Sum.inr l) = k := by rw [← hl, Equiv.symm_apply_apply]
        simp [coord, coordinates, angle, hl, e, hk0]
  have hpoint : ∀ (n : ℕ) (k : Fin (t + s)), (k : ℕ) = n →
      S.chartPoint γ (S.coordinates γ c) k = S.point γ c k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      cases hv : S.order k with
      | inr l =>
        rw [S.chartPoint_inr γ hv, hangle n k hk (by simp [hv]), point, angle, hv]
        rfl
      | inl v =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simpa [hv] using hS.root k h
        have hlt := hS.par_lt k hk0
        rw [chartPoint, dif_pos hlt, hv, Sum.elim_inl, ih _ (hk ▸ hlt) _ rfl,
          S.scale_coordinates γ c hS hw (Nat.one_le_iff_ne_zero.2 hk0) k.isLt, widthAt,
          dif_pos k.isLt]
        have e : S.order.symm (Sum.inl v) = k := by rw [← hv, Equiv.symm_apply_apply]
        have hW := (hw k hk0).ne'
        have hface : (S.width γ c k)⁻¹ * (S.point γ c k - S.point γ c (S.par k)) (S.face v) =
            S.sign (Sum.inl v) := by
          have h : S.width γ c k =
              S.sign (Sum.inl v) * (S.point γ c k - S.point γ c (S.par k)) (S.face v) := by
            rw [width, hv, Sum.elim_inl]
          rw [inv_mul_eq_iff_eq_mul₀ hW]
          linear_combination (S.point γ c k - S.point γ c (S.par k)) (S.face v) *
            (S.sign_mul_sign (Sum.inl v)).symm - S.sign (Sum.inl v) * h
        have hdir : S.direction (S.coordinates γ c) v =
            (S.width γ c k)⁻¹ • (S.point γ c k - S.point γ c (S.par k)) := by
          simp only [direction, coordinates, e]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true,
            mul_one, hface]
          rw [add_assoc, ← add_smul]
          simp
        rw [hdir, smul_inv_smul₀ hW, add_sub_cancel]
  refine Prod.ext (funext fun l => ?_) (funext fun v => ?_)
  · change S.chartAngle _ (S.order.symm (Sum.inr l)) = _
    rw [hangle _ _ rfl (by simp), angle, Equiv.apply_symm_apply]
    rfl
  · change S.chartPoint γ _ (S.order.symm (Sum.inl v)) = _
    rw [hpoint _ _ rfl, point, Equiv.apply_symm_apply]
    rfl

/-- The widths of a configuration in the image of the chart are the scales. -/
theorem width_chart (hS : S.Valid) (p : Config t s) {k : Fin (t + s)} (hk : (k : ℕ) ≠ 0) :
    S.width γ (S.chart γ p) k = S.scale p k := by
  have hpt : ∀ j, S.point γ (S.chart γ p) j = S.chartPoint γ p j := S.knotPosition_chart γ p
  have hlt := hS.par_lt k hk
  cases hv : S.order k with
  | inl v =>
    rw [width, hv, Sum.elim_inl, hpt, hpt, chartPoint, dif_pos hlt, hv, Sum.elim_inl,
      add_sub_cancel_left]
    simp only [direction, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, if_true,
      smul_eq_mul, mul_one]
    linear_combination S.scale p k * S.sign_mul_sign (Sum.inl v)
  | inr l =>
    obtain ⟨hpr, hcut⟩ := hS.leg k hk (by simp [hv])
    obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 hpr
    have e : S.order.symm (Sum.inr l) = k := by rw [← hv, Equiv.symm_apply_apply]
    have e' : S.order.symm (Sum.inr l') = S.par k := by rw [← hl', Equiv.symm_apply_apply]
    rw [width, hv, Sum.elim_inr, angle, hl', Sum.elim_inr]
    simp only [chart, e, e']
    conv_lhs => rw [chartAngle, dif_pos hlt, hv, Sum.elim_inr]
    rw [scale, if_neg (by omega)]
    linear_combination S.small p k * S.sign_mul_sign (Sum.inr l)

/-- The coordinates of a configuration in the image of the chart. -/
theorem coordinates_chart (hS : S.Valid) {p : Config t s} (hp : p ∈ S.positiveSet) :
    S.coordinates γ (S.chart γ p) = p := by
  have hcut := S.cut.is_le
  have := hS.one_le_cut
  have hW : ∀ j, 1 ≤ j → j < t + s → S.widthAt γ (S.chart γ p) j = S.scale p j := fun j hj hj' => by
    rw [widthAt, dif_pos hj']
    exact S.width_chart γ hS p (by simp; omega)
  have hne : ∀ j, 1 ≤ j → S.large p j ≠ 0 := fun j hj =>
    (Finset.prod_pos fun l hl => hp l (by simp only [Finset.mem_Ico] at hl ⊢; omega)).ne'
  have hsne : ∀ j, 1 ≤ j → j < t + s → S.small p j ≠ 0 := fun j hj hj' =>
    (Finset.prod_pos fun l hl => hp l (by simp only [Finset.mem_Ico] at hl ⊢; omega)).ne'
  have hratio : ∀ j, 1 ≤ j → j < t + s → S.widthRatio γ (S.chart γ p) j = S.ratioAt p j := by
    intro j hj hj'
    unfold widthRatio
    split_ifs with h1 h2 h3
    · rw [hW j hj hj', hW (j - 1) (by omega) (by omega), scale, scale, if_neg (by omega),
        if_neg (by omega), small, Finset.prod_Ico_succ_top (by omega), small,
        show j - 1 + 1 = j by omega, mul_div_cancel_left₀]
      have h := hsne (j - 1) (by omega) (by omega)
      rwa [small, show j - 1 + 1 = j by omega] at h
    · rw [hW j hj hj', scale, if_neg (by omega), small, h2, Nat.Ico_succ_singleton,
        Finset.prod_singleton]
    · rw [hW j hj hj', scale, if_pos (by omega), inv_inv, large, ← h3, Nat.Ico_succ_singleton,
        Finset.prod_singleton]
    · rw [hW j hj hj', hW (j + 1) (by omega) (by omega), scale, scale, if_pos (by omega),
        if_pos (by omega), large, large,
        Finset.prod_eq_prod_Ico_succ_bot (by omega : j < (S.cut : ℕ)), div_inv_eq_mul]
      have h := hne (j + 1) (by omega)
      rw [large] at h
      field_simp
  refine Prod.ext (funext fun l => ?_) (funext fun v => ?_)
  · have hv : S.order (S.order.symm (Sum.inr l)) = Sum.inr l := Equiv.apply_symm_apply _ _
    simp only [coordinates]
    split_ifs with h0
    · change S.chartAngle p (S.order.symm (Sum.inr l)) = _
      rw [chartAngle, dif_neg (by simp [Fin.lt_def, h0]), hv]
      rfl
    · rw [hratio _ (Nat.one_le_iff_ne_zero.2 h0) (Fin.is_lt _), ratioAt, dif_pos (Fin.is_lt _),
        Fin.eta, hv]
      rfl
  · have hv : S.order (S.order.symm (Sum.inl v)) = Sum.inl v := Equiv.apply_symm_apply _ _
    have hk0 : (S.order.symm (Sum.inl v) : ℕ) ≠ 0 := fun h => by simpa using hS.root _ h
    have hpt : ∀ j, S.point γ (S.chart γ p) j = S.chartPoint γ p j := S.knotPosition_chart γ p
    simp only [coordinates]
    rw [hratio _ (Nat.one_le_iff_ne_zero.2 hk0) (Fin.is_lt _), S.width_chart γ hS p hk0, hpt, hpt,
      chartPoint, dif_pos (hS.par_lt _ hk0), hv, Sum.elim_inl, add_sub_cancel_left,
      inv_smul_smul₀ (S.scale_pos hp hS (Nat.one_le_iff_ne_zero.2 hk0) (Fin.is_lt _)).ne',
      PiLp.smul_apply, smul_eq_mul,
      inv_mul_cancel_left₀ (S.scale_pos hp hS (Nat.one_le_iff_ne_zero.2 hk0) (Fin.is_lt _)).ne',
      ratioAt, dif_pos (Fin.is_lt _), Fin.eta, hv]
    simp only [direction, coord, Sum.elim_inl, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      if_true, smul_eq_mul, mul_one]
    rw [add_assoc, ← add_smul]
    simp

end Sector

end Jacobi.Convergence
