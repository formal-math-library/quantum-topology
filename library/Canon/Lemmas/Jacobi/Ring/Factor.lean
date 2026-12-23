/-
The differences of vertices in the coordinates of a sector of a thin ring.
-/
import Canon.Lemmas.Jacobi.Ring.Chart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Factorisation of the differences on a thin ring

In the coordinates of a sector of a thin ring, the distance of the ring among them, the difference
of two vertices is a scale times a function that is continuously differentiable everywhere and, on
the configurations of the sector, bounded away from zero.

## Main definitions

* `Jacobi.ThinRing.Sector.Region`: the configurations of a sector.

## Main results

* `Jacobi.ThinRing.Sector.size_comparable`
* `Jacobi.ThinRing.Sector.exists_coordinates_bound`
* `Jacobi.ThinRing.Sector.exists_factor`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config chord smul_chord contDiff_chord)

variable {R : RingData} {t s : ℕ}

namespace Sector

variable (S : Sector t s R.laps) (ε : ℝ)

/-- The configurations of the sector: the first parameter in one period, every vertex with its
partner a closest pair so far, and the recorded directions and scales of the differences. -/
structure Region (c : Config t s) : Prop where
  root_angle : ∀ k : Fin (t + s), (k : ℕ) = 0 → S.angle c k ∈ Icc 0 (2 * Real.pi)
  width_nonneg : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 ≤ S.width R ε c k
  size_pos : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.size R ε c k
  face_max : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ∀ v, S.order k = Sum.inl v →
    ∀ i, |(S.point R ε c k - S.point R ε c (S.par k)) i| ≤ S.width R ε c k
  leg_short : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.order k).isRight = true →
    S.width R ε c k ≤ Real.pi / R.laps
  large_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) < S.cut → 4 < S.size R ε c k
  cut_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) = S.cut → S.size R ε c k ≤ 4
  middle_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.cut : ℕ) ≤ k → (k : ℕ) < S.pinFrom →
    ε < S.size R ε c k
  pin_start : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) = S.pinFrom → S.size R ε c k ≤ ε
  pin_end : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) + 1 = S.pinTo →
    (S.pinFrom : ℕ) ≤ k → ε ≤ S.size R ε c k
  small_scale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.pinTo : ℕ) ≤ k → S.size R ε c k < ε
  nearest : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ∀ i j, i < j → j ≤ k →
    ‖S.point R ε c k - S.point R ε c (S.par k)‖ ≤ ‖S.point R ε c i - S.point R ε c j‖

variable {S ε}

/-- Away from the pinned places the scale of a step is its width. -/
theorem Region.size_eq_width (hS : S.Valid) {c : Config t s} (hc : S.Region ε c)
    (k : Fin (t + s)) (hk : (k : ℕ) ≠ 0) (hp : ¬ S.Pinned k) :
    S.size R ε c k = S.width R ε c k := by
  cases hv : S.order k with
  | inl v => simp [size, hv]
  | inr l =>
    simp only [size, hv, Sum.elim_inr]
    split_ifs with hd
    · rfl
    · have hcut := (hS.leg k hk (by simp [hv])).2
      have hlt : (k : ℕ) < S.pinFrom := by
        by_contra h
        exact hd (hS.same_lap k (not_lt.1 fun h' => hp ⟨not_lt.1 h, h'⟩) l hv)
      have h := hc.middle_scale k hk hcut hlt
      simp only [size, hv, Sum.elim_inr, if_neg hd] at h
      exact max_eq_left ((lt_max_iff.1 h).resolve_right (lt_irrefl ε)).le

/-- The coordinates of a configuration of the sector have positive ratios. -/
theorem coordinates_mem_positiveSet (hS : S.Valid) (hε : 0 < ε) {c : Config t s}
    (hc : S.Region ε c) : S.coordinates R ε c ∈ S.positiveSet := by
  have h1 := hS.one_le_cut
  have h2 := hS.cut_le
  have := S.pinFrom.is_le
  have := S.cut.is_le
  have hpos : ∀ j, 1 ≤ j → j < t + s → 0 < S.sizeAt R ε c j := fun j hj hj' => by
    rw [sizeAt, dif_pos hj']
    exact hc.size_pos ⟨j, hj'⟩ (by simp; omega)
  refine ⟨?_, fun l hl hp => ?_⟩
  · simp only [coordinates]
    split_ifs
    · simpa using hε
    · exact div_pos hε (hpos _ (by omega) (by omega))
  rw [Finset.mem_Ico] at hl
  rw [S.ratioAt_coordinates c hl.1 hl.2 hp, sizeRatio]
  split_ifs
  · refine div_pos (hpos l hl.1 hl.2) ?_
    unfold previous
    split_ifs
    exacts [hε, one_pos, hpos _ (by omega) (by omega)]
  · exact inv_pos.2 (hpos l hl.1 hl.2)
  · exact div_pos (hpos _ (by omega) (by omega)) (hpos l hl.1 hl.2)

section Smooth

variable (S)

theorem contDiff_coord (v : Fin t ⊕ Fin s) : ContDiff ℝ 1 fun y : Coord t s => S.coord y.1 v := by
  cases v with
  | inl v =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) (S.face v)).contDiff.comp
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) v).comp (contDiff_snd.comp contDiff_fst))
  | inr l => exact (contDiff_apply ℝ ℝ l).comp (contDiff_fst.comp contDiff_fst)

theorem contDiff_ratioAt (k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.ratioAt y.1 k := by
  unfold ratioAt
  split
  · exact S.contDiff_coord _
  · exact contDiff_const

theorem contDiff_factor (k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.factor y k := by
  unfold factor
  split_ifs
  · exact contDiff_snd.mul contDiff_const
  · exact contDiff_snd.mul (S.contDiff_ratioAt k)
  · exact contDiff_const
  · exact contDiff_const.mul (S.contDiff_ratioAt k)

theorem contDiff_small (k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.small y k :=
  contDiff_prod fun l _ => S.contDiff_factor l

theorem contDiff_large (k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.large y k :=
  contDiff_prod fun l _ => S.contDiff_ratioAt l

theorem contDiff_eps : ContDiff ℝ 1 fun y : Coord t s => S.eps y :=
  contDiff_snd.mul (contDiff_prod fun l _ => S.contDiff_ratioAt l)

theorem contDiff_ratioEps (k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.ratioEps y k :=
  contDiff_snd.mul (contDiff_prod fun l _ => S.contDiff_ratioAt l)

theorem contDiff_ratio (i k : ℕ) : ContDiff ℝ 1 fun y : Coord t s => S.ratio y i k := by
  unfold ratio
  split_ifs
  · exact contDiff_prod fun l _ => S.contDiff_factor l
  · exact contDiff_prod fun l _ => S.contDiff_ratioAt l
  · exact (S.contDiff_large i).mul (S.contDiff_small k)

theorem contDiff_chartOffset (k : Fin (t + s)) :
    ContDiff ℝ 1 fun y : Coord t s => S.chartOffset y k := by
  unfold chartOffset
  split_ifs
  · exact S.contDiff_eps.mul (S.contDiff_coord _)
  · exact contDiff_const.mul (S.contDiff_small k)

theorem contDiff_chartAngle (k : Fin (t + s)) :
    ContDiff ℝ 1 fun y : Coord t s => S.chartAngle y k := by
  obtain ⟨m, hm⟩ : ∃ m, m = (k : ℕ) := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    by_cases h : S.par k < k
    · rw [show (fun y => S.chartAngle y k) = fun y => S.chartAngle y (S.par k) +
          Sum.elim (fun _ => 0) (fun l => (S.winding l : ℝ) * (2 * Real.pi / R.laps)) (S.order k) +
          S.chartOffset y k from funext fun y => by rw [chartAngle, dif_pos h]]
      exact ((ih _ (hm ▸ h) _ rfl).add contDiff_const).add (S.contDiff_chartOffset k)
    · rw [show (fun y => S.chartAngle y k) = fun y => S.coord y.1 (S.order k) from
        funext fun y => by rw [chartAngle, dif_neg h]]
      exact S.contDiff_coord _

theorem contDiff_direction (k : Fin (t + s)) (v : Fin t) :
    ContDiff ℝ 1 fun y : Coord t s => S.direction y k v := by
  have h : ContDiff ℝ 1 fun y : Coord t s => y.1.2 v :=
    (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) v).comp (contDiff_snd.comp contDiff_fst)
  unfold direction
  split_ifs
  · exact h
  · exact h.add ((contDiff_const.sub (S.contDiff_coord (Sum.inl v))).smul contDiff_const)

theorem isOpen_positiveSet : IsOpen S.positiveSet := by
  rw [show S.positiveSet = {y : Coord t s | 0 < y.2} ∩
      ⋂ l ∈ Finset.Ico 1 (t + s), {y | ¬ S.Pinned l → 0 < S.ratioAt y.1 l} by
    ext y; simp [positiveSet]]
  refine (isOpen_lt continuous_const continuous_snd).inter (isOpen_biInter_finset fun l _ => ?_)
  by_cases hp : S.Pinned l
  · simp [hp]
  · simpa [hp] using isOpen_lt continuous_const (S.contDiff_ratioAt l).continuous

variable {S}

theorem differentiableAt_scale (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) {k : ℕ}
    (h1 : 1 ≤ k) : DifferentiableAt ℝ (fun q => S.scale q k) y := by
  unfold scale
  split_ifs
  · exact ((S.contDiff_large k).differentiable one_ne_zero y).fun_inv
      (Sector.large_pos hS hy h1).ne'
  · exact (S.contDiff_small k).differentiable one_ne_zero y

theorem differentiableAt_chart (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) :
    DifferentiableAt ℝ (S.chart R) y := by
  have hU : ∀ k, DifferentiableAt ℝ (fun q => S.chartAngle q k) y := fun k =>
    (S.contDiff_chartAngle k).differentiable one_ne_zero y
  have hP : ∀ (m : ℕ) (k : Fin (t + s)), (k : ℕ) = m →
      DifferentiableAt ℝ (fun q => S.chartPoint R q k) y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      cases hv : S.order k with
      | inr l =>
        simp only [S.chartPoint_inr R hv, ringCurve]
        exact (((R.base_smooth.differentiable (by simp)).differentiableAt).comp y
          ((hU k).const_mul _)).add (((S.contDiff_eps).differentiable one_ne_zero y).smul
            (((R.shift_smooth.differentiable (by simp)).differentiableAt).comp y (hU k)))
      | inl v =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simpa [hv] using hS.root k h
        have hlt := hS.par_lt k hk0
        rw [show (fun q => S.chartPoint R q k) = fun q => S.chartPoint R q (S.par k) +
            S.scale q k • S.direction q k v from
          funext fun q => by rw [chartPoint, dif_pos hlt, hv, Sum.elim_inl]]
        exact (ih _ (hk ▸ hlt) _ rfl).add
          ((differentiableAt_scale hS hy (Nat.one_le_iff_ne_zero.2 hk0)).smul
            ((S.contDiff_direction k v).differentiable one_ne_zero y))
  exact DifferentiableAt.prodMk (differentiableAt_pi.2 fun l => hU _)
    (differentiableAt_pi.2 fun v => hP _ _ rfl)

end Smooth

/-! ### Bounds on a region -/

variable {a : ℝ}
  (hb : ∀ (j : ℤ) (θ δ : ℝ), |j| ≤ R.laps → |δ| ≤ Real.pi / R.laps →
    a * (if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε) ≤ ‖stepDifference R j θ δ δ ε‖ ∧
    a * ‖stepDifference R j θ δ δ ε‖ ≤ if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε)
  (ha : 0 < a) (ha2 : a ≤ 1 / 2)

include hb ha ha2 in
/-- The size of the difference of a vertex to its partner. -/
theorem size_comparable (hS : S.Valid) {c : Config t s} (hc : S.Region ε c) {k : Fin (t + s)}
    (hk : (k : ℕ) ≠ 0) :
    a * S.size R ε c k ≤ ‖S.point R ε c k - S.point R ε c (S.par k)‖ ∧
      a * ‖S.point R ε c k - S.point R ε c (S.par k)‖ ≤ S.size R ε c k := by
  have hW := hc.size_pos k hk
  cases hv : S.order k with
  | inl v =>
    have hmax := hc.face_max k hk v hv
    have hsw : S.size R ε c k = S.width R ε c k := by simp [size, hv]
    rw [hsw] at hW ⊢
    set z := S.point R ε c k - S.point R ε c (S.par k) with hz
    have h1 : S.width R ε c k ≤ ‖z‖ := by
      rw [width, hv, Sum.elim_inl]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, S.abs_sign, one_mul, ← hz, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le z _
    have h2 : ‖z‖ ≤ 2 * S.width R ε c k := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
      have h : ∀ i, ‖z i‖ ^ 2 ≤ S.width R ε c k ^ 2 := fun i =>
        pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2
      nlinarith [h 0, h 1, h 2]
    exact ⟨(mul_le_of_le_one_left hW.le (by linarith)).trans h1,
      by nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]⟩
  | inr l =>
    obtain ⟨hpr, -⟩ := hS.leg k hk (by simp [hv])
    obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 hpr
    set δ := c.1 l - c.1 l' - (S.winding l : ℝ) * (2 * Real.pi / R.laps) with hδ
    have hwidth : S.width R ε c k = S.sign (Sum.inr l) * δ := by
      rw [width, hv, Sum.elim_inr, angle, hl', Sum.elim_inr]
    have habs : |δ| = S.width R ε c k := by
      rw [← abs_of_nonneg (hc.width_nonneg k hk), hwidth, abs_mul, S.abs_sign, one_mul]
    have hz : S.point R ε c k - S.point R ε c (S.par k) =
        stepDifference R (S.winding l) (c.1 l') δ δ ε := by
      rw [← ringCurve_sub, point, point, hv, hl']
      change ringCurve R ε (c.1 l) - ringCurve R ε (c.1 l') = _
      rw [hδ]
      ring_nf
    have hsize : S.size R ε c k =
        if (R.laps : ℤ) ∣ S.winding l then |δ| else max |δ| ε := by
      simp [size, hv, habs]
    rw [hz, hsize]
    exact hb _ _ _ (S.abs_winding_le l) (habs.le.trans (hc.leg_short k hk (by simp [hv])))

include hb ha ha2 in
/-- A later step is not much larger than an earlier one. -/
theorem size_le_mul (hS : S.Valid) {c : Config t s} (hc : S.Region ε c) {i k : Fin (t + s)}
    (hi : (i : ℕ) ≠ 0) (hik : i ≤ k) : S.size R ε c k ≤ a⁻¹ * a⁻¹ * S.size R ε c i := by
  have hk : (k : ℕ) ≠ 0 := fun h => hi (by have := Fin.le_def.1 hik; omega)
  obtain ⟨hzk, -⟩ := size_comparable hb ha ha2 hS hc hk
  obtain ⟨-, hzi⟩ := size_comparable hb ha ha2 hS hc hi
  have h := hc.nearest k hk _ _ (hS.par_lt i hi) hik
  rw [norm_sub_rev (S.point R ε c (S.par i))] at h
  have h' : a * (a * S.size R ε c k) ≤ S.size R ε c i :=
    (mul_le_mul_of_nonneg_left (hzk.trans h) ha.le).trans hzi
  calc S.size R ε c k = a⁻¹ * a⁻¹ * (a * (a * S.size R ε c k)) := by field_simp
    _ ≤ a⁻¹ * a⁻¹ * S.size R ε c i := mul_le_mul_of_nonneg_left h' (by positivity)

include hb ha ha2 in
/-- The pinned steps are comparable to the distance of the ring. -/
theorem size_pinned (hS : S.Valid) {c : Config t s} (hc : S.Region ε c)
    {k : Fin (t + s)} (hp : S.Pinned k) :
    S.size R ε c k ≤ a⁻¹ * a⁻¹ * ε ∧ ε ≤ a⁻¹ * a⁻¹ * S.size R ε c k := by
  have h1 := hS.one_le_cut
  have h2 := hS.cut_le
  have h4 := S.pinTo.is_le
  have hf := hp.1
  have ht := hp.2
  constructor
  · refine (size_le_mul hb ha ha2 hS hc (i := ⟨S.pinFrom, by omega⟩) (by dsimp only; omega)
      (Fin.le_def.2 hf)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hc.pin_start _ (by dsimp only; omega) rfl
  · exact (hc.pin_end ⟨(S.pinTo : ℕ) - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)).trans (size_le_mul hb ha ha2 hS hc (by omega)
        (Fin.le_def.2 (by dsimp only; omega)))

variable (R a) in
/-- A bound for the coordinates of a sector. -/
def coordinateBound : ℝ :=
  a⁻¹ * a⁻¹ * a⁻¹ + 4 + 2 * Real.pi

include ha in
theorem coordinateBound_ge : 4 ≤ coordinateBound a ∧ a⁻¹ * a⁻¹ * a⁻¹ ≤ coordinateBound a ∧
    2 * Real.pi ≤ coordinateBound a := by
  have : 0 ≤ a⁻¹ * a⁻¹ * a⁻¹ := by positivity
  have := Real.pi_pos
  unfold coordinateBound
  refine ⟨?_, ?_, ?_⟩ <;> linarith

include hb ha ha2 in
/-- The ratios of a configuration of the sector are bounded. -/
theorem sizeRatio_le (hS : S.Valid) (hε : 0 < ε) {c : Config t s} (hc : S.Region ε c) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j < t + s) (hp : ¬ S.Pinned j) :
    0 ≤ S.sizeRatio R ε c j ∧ S.sizeRatio R ε c j ≤ coordinateBound a := by
  obtain ⟨hB4, hBa, -⟩ := coordinateBound_ge ha
  have ha1 : (1 : ℝ) ≤ a⁻¹ := one_le_inv_iff₀.2 ⟨ha, by linarith⟩
  have hB : a⁻¹ * a⁻¹ ≤ coordinateBound a :=
    (le_mul_of_one_le_right (by positivity) ha1).trans hBa
  have hcut := hS.one_le_cut
  refine ⟨le_of_lt ?_, ?_⟩
  · have := (coordinates_mem_positiveSet hS hε hc).2 j (Finset.mem_Ico.2 ⟨h1, hj⟩) hp
    rwa [S.ratioAt_coordinates c h1 hj hp] at this
  have hstep : ∀ i, 1 ≤ i → i + 1 < t + s →
      S.sizeAt R ε c (i + 1) / S.sizeAt R ε c i ≤ coordinateBound a := fun i hi hi' => by
    rw [sizeAt, dif_pos hi', sizeAt, dif_pos (by omega : i < t + s),
      div_le_iff₀ (hc.size_pos _ (by simp; omega))]
    exact (size_le_mul hb ha ha2 hS hc (by simp; omega) (Fin.le_def.2 (by simp))).trans
      (mul_le_mul_of_nonneg_right hB (hc.size_pos _ (by simp; omega)).le)
  unfold sizeRatio
  split_ifs with hge heq
  · unfold previous
    split_ifs with ht hcj
    · rw [div_le_iff₀ hε, sizeAt, dif_pos hj]
      exact (hc.small_scale _ (by simp; omega) (by simp [ht])).le.trans
        (le_mul_of_one_le_left hε.le (by linarith))
    · rw [div_one, sizeAt, dif_pos hj]
      exact (hc.cut_scale _ (by simp; omega) hcj).trans hB4
    · have := hstep (j - 1) (by omega) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  · have h4 := hc.large_scale ⟨j, hj⟩ (by simp; omega) (by simp; omega)
    rw [sizeAt, dif_pos hj]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
  · exact hstep j h1 (by have := S.cut.is_le; omega)

include hb ha ha2 in
/-- The coordinates of the configurations of a sector are bounded. -/
theorem exists_coordinates_bound (hS : S.Valid) (hε : 0 < ε) (hε1 : ε ≤ 1) {c : Config t s}
    (hc : S.Region ε c) : ‖S.coordinates R ε c‖ ≤ 4 * coordinateBound a + 4 := by
  obtain ⟨hB4, hBa, hBπ⟩ := coordinateBound_ge ha
  set B := coordinateBound a
  have hcut := hS.one_le_cut
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by linarith)).2
    fun l => ?_, (pi_norm_le_iff_of_nonneg (by linarith)).2 fun v => ?_⟩, ?_⟩
  · have hv : S.order (S.order.symm (Sum.inr l)) = Sum.inr l := Equiv.apply_symm_apply _ _
    simp only [coordinates]
    split_ifs with h0 hp
    · have h := hc.root_angle _ h0
      rw [angle, hv, Sum.elim_inr] at h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      linarith [h.2]
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, S.abs_sign, one_mul, abs_inv, abs_of_pos hε,
        abs_of_nonneg (hc.width_nonneg _ h0), inv_mul_le_iff₀ hε]
      refine le_trans ?_ ((size_pinned hb ha ha2 hS hc hp).1.trans ?_)
      · simp only [size, hv, Sum.elim_inr]
        split_ifs
        exacts [le_rfl, le_max_left _ _]
      · rw [mul_comm ε]
        refine mul_le_mul_of_nonneg_right ?_ hε.le
        have : a⁻¹ * a⁻¹ ≤ B := (le_mul_of_one_le_right (by positivity)
          (one_le_inv_iff₀.2 ⟨ha, by linarith⟩)).trans hBa
        linarith
    · obtain ⟨h1, h2⟩ :=
        sizeRatio_le hb ha ha2 hS hε hc (Nat.one_le_iff_ne_zero.2 h0) (Fin.is_lt _) hp
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      linarith
  · have hv : S.order (S.order.symm (Sum.inl v)) = Sum.inl v := Equiv.apply_symm_apply _ _
    have hk0 : (S.order.symm (Sum.inl v) : ℕ) ≠ 0 := fun h => by simpa using hS.root _ h
    have hWp := hc.size_pos _ hk0
    simp only [size, hv, Sum.elim_inl] at hWp
    have hmax := hc.face_max _ hk0 v hv
    simp only [coordinates]
    split_ifs with hp
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε]
      have h1 := (size_comparable hb ha ha2 hS hc hk0).2
      have h2 := (size_pinned hb ha ha2 hS hc hp).1
      generalize ‖S.point R ε c _ - S.point R ε c _‖ = z at h1 ⊢
      have h3 : z ≤ a⁻¹ * (a⁻¹ * a⁻¹ * ε) := by
        rw [le_inv_mul_iff₀ ha]
        exact h1.trans h2
      calc z ≤ a⁻¹ * (a⁻¹ * a⁻¹ * ε) := h3
        _ = a⁻¹ * a⁻¹ * a⁻¹ * ε := by ring
        _ ≤ (4 * B + 4) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ = ε * (4 * B + 4) := mul_comm _ _
    obtain ⟨h1, h2⟩ :=
      sizeRatio_le hb ha ha2 hS hε hc (Nat.one_le_iff_ne_zero.2 hk0) (Fin.is_lt _) hp
    generalize S.order.symm (Sum.inl v) = k at h1 h2 hWp hmax hk0
    set z := S.point R ε c k - S.point R ε c (S.par k)
    have hcomp : ∀ i, |(S.width R ε c k)⁻¹ * z i| ≤ 1 := fun i => by
      rw [abs_mul, abs_inv, abs_of_pos hWp, inv_mul_le_iff₀ hWp, mul_one]
      exact hmax i
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
    have hi : ∀ i, ‖((S.width R ε c k)⁻¹ • z + (S.sizeRatio R ε c k - (S.width R ε c k)⁻¹ *
        z (S.face v)) • EuclideanSpace.single (S.face v) (1 : ℝ)) i‖ ^ 2 ≤ (B + 1) ^ 2 := by
      intro i
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        smul_eq_mul, Real.norm_eq_abs]
      split_ifs with hi
      · subst hi
        rw [mul_one, add_sub_cancel, abs_of_nonneg h1]
        linarith
      · rw [mul_zero, add_zero]
        linarith [hcomp i]
    rw [Fin.sum_univ_three]
    nlinarith [hi 0, hi 1, hi 2]
  · have h2 := hS.cut_le
    simp only [coordinates]
    split_ifs with he
    · rw [div_one, Real.norm_of_nonneg hε.le]
      linarith
    · have := S.pinFrom.is_le
      have hj : (S.pinFrom : ℕ) - 1 < t + s := by omega
      have h := hc.middle_scale ⟨_, hj⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
      rw [sizeAt, dif_pos hj, Real.norm_of_nonneg (div_nonneg hε.le (hε.le.trans h.le))]
      exact ((div_le_one (hε.trans h)).2 h.le).trans (by linarith)

variable (R) in
/-- **Factorisation.**  In the coordinates of a sector the difference of two vertices is a scale
times a continuously differentiable function, bounded below on the sector. -/
theorem exists_factor {a ε₀ : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb : ∀ (j : ℤ) (θ δ ε : ℝ), |j| ≤ R.laps → |δ| ≤ Real.pi / R.laps → 0 < ε → ε ≤ ε₀ →
      a * (if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε) ≤ ‖stepDifference R j θ δ δ ε‖ ∧
      a * ‖stepDifference R j θ δ δ ε‖ ≤ if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε)
    (hS : S.Valid) (i j : Fin (t + s)) (hij : i ≠ j) :
    ∃ (G : Coord t s → Space) (σ : Fin (t + s)) (b : ℝ),
      (σ : ℕ) ≠ 0 ∧ σ ≤ max i j ∧ ContDiff ℝ 1 G ∧ 0 < b ∧
      (∀ y ∈ S.positiveSet, S.chartPoint R y i - S.chartPoint R y j = S.scale y σ • G y) ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ c, S.Region ε c → b ≤ ‖G (S.coordinates R ε c)‖ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ((max i j : Fin (t + s)) : ℕ) := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing i j with
  | _ m ih =>
    wlog hlt : j < i generalizing i j
    · obtain ⟨G, σ, b, h1, h2, h3, h4, h5, h6⟩ := this j i hij.symm (by rw [hm, max_comm])
        (lt_of_le_of_ne (not_lt.1 hlt) hij)
      exact ⟨fun y => -G y, σ, b, h1, by rwa [max_comm], h3.neg, h4,
        fun y hy => by rw [smul_neg, ← h5 y hy, neg_sub],
        fun ε h h' c hc => by simpa using h6 ε h h' c hc⟩
    rw [max_eq_left hlt.le] at hm ⊢
    have hi : (i : ℕ) ≠ 0 := fun h => by simp [Fin.lt_def, h] at hlt
    have hpar := hS.par_lt i hi
    -- the difference to the partner
    obtain ⟨Θ, hΘc, hΘ⟩ : ∃ Θ : Coord t s → Space, ContDiff ℝ 1 Θ ∧
        ∀ y, S.chartPoint R y i - S.chartPoint R y (S.par i) = S.scale y i • Θ y := by
      cases hv : S.order i with
      | inl v =>
        refine ⟨fun y => S.direction y i v, S.contDiff_direction i v, fun y => ?_⟩
        rw [chartPoint, dif_pos hpar, hv, Sum.elim_inl, add_sub_cancel_left]
      | inr l =>
        obtain ⟨hpr, hcut⟩ := hS.leg i hi (by simp [hv])
        obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 hpr
        have hval : ∀ y, S.chartPoint R y i - S.chartPoint R y (S.par i) =
            stepDifference R (S.winding l) (S.chartAngle y (S.par i)) (S.chartOffset y i)
              (S.chartOffset y i) (S.eps y) := fun y => by
          rw [S.chartPoint_inr R hv, S.chartPoint_inr R hl', ← ringCurve_sub]
          conv_lhs => rw [chartAngle, dif_pos hpar, hv, Sum.elim_inr]
        have hangle := S.contDiff_chartAngle (S.par i)
        have hsd := contDiff_stepDifference R (S.winding l)
        by_cases hp : S.Pinned i
        · refine ⟨fun y => stepDifference R (S.winding l) (S.chartAngle y (S.par i))
            (S.chartOffset y i) (S.coord y.1 (Sum.inr l)) 1,
            hsd.comp (hangle.prodMk ((S.contDiff_chartOffset i).prodMk
              ((S.contDiff_coord (Sum.inr l)).prodMk contDiff_const))), fun y => ?_⟩
          rw [hval, scale, if_neg (by omega), small_of_pinned hS hp, ← stepDifference_smul,
            mul_one]
          congr 1
          rw [chartOffset, if_pos hp, hv]
        by_cases hmid : (i : ℕ) < S.pinFrom
        · refine ⟨fun y => stepDifference R (S.winding l) (S.chartAngle y (S.par i))
            (S.chartOffset y i) (S.sign (Sum.inr l)) (S.ratioEps y i),
            hsd.comp (hangle.prodMk ((S.contDiff_chartOffset i).prodMk
              (contDiff_const.prodMk (S.contDiff_ratioEps i)))), fun y => ?_⟩
          rw [hval, scale, if_neg (by omega), ← stepDifference_smul,
            small_mul_ratioEps hcut hmid]
          congr 1
          rw [chartOffset, if_neg hp, hv, mul_comm]
        · have hd := hS.same_lap i (not_lt.1 fun h => hp ⟨not_lt.1 hmid, h⟩) l hv
          refine ⟨fun y => (S.sign (Sum.inr l) * R.laps) •
              chord R.base (R.laps * S.chartAngle y (S.par i), R.laps * S.chartOffset y i) +
            (S.sign (Sum.inr l) * S.eps y) •
              chord R.shift (S.chartAngle y (S.par i), S.chartOffset y i),
            (ContDiff.smul (f := fun _ => S.sign (Sum.inr l) * (R.laps : ℝ)) contDiff_const
              ((contDiff_chord R.base_smooth).comp ((contDiff_const.mul hangle).prodMk
                (contDiff_const.mul (S.contDiff_chartOffset i))))).add
              ((contDiff_const.mul S.contDiff_eps).smul ((contDiff_chord R.shift_smooth).comp
                (hangle.prodMk (S.contDiff_chartOffset i)))), fun y => ?_⟩
          have h := stepDifference_sameLap R hd (S.chartAngle y (S.par i)) (S.chartOffset y i) 1
            (S.eps y)
          rw [mul_one] at h
          rw [hval, h, scale, if_neg (by omega), smul_add, smul_smul, smul_smul]
          congr 2
          · rw [chartOffset, if_neg hp, hv]
            ring
          · rw [chartOffset, if_neg hp, hv]
            ring
    have hval : ∀ ε, 0 < ε → ∀ c, S.Region ε c → ∀ k,
        S.chartPoint R (S.coordinates R ε c) k = S.point R ε c k := fun ε hε c hc k => by
      rw [← S.knotPosition_chart, S.chart_coordinates hS c hε.ne' hc.size_pos
        (hc.size_eq_width hS), S.eps_coordinates hS c hc.size_pos]
      rfl
    have hscale : ∀ ε, 0 < ε → ∀ c, S.Region ε c → ∀ k : Fin (t + s), (k : ℕ) ≠ 0 →
        S.scale (S.coordinates R ε c) k = if S.Pinned k then ε else S.size R ε c k :=
      fun ε hε c hc k hk => by
        rw [S.scale_coordinates hS c hε.ne' hc.size_pos (Nat.one_le_iff_ne_zero.2 hk) k.isLt,
          sizeAt, dif_pos k.isLt]
    by_cases hj : S.par i = j
    · subst hj
      refine ⟨Θ, i, a * (a * a), hi, le_rfl, hΘc, by positivity, fun y _ => hΘ y,
        fun ε hε hle c hc => ?_⟩
      have hb' := fun j θ δ h h' => hb j θ δ ε h h' hε hle
      have h := congrArg norm (hΘ (S.coordinates R ε c))
      rw [hval ε hε c hc, hval ε hε c hc, hscale ε hε c hc i hi, norm_smul] at h
      have h' := (size_comparable hb' ha ha2 hS hc hi).1
      rw [h] at h'
      split_ifs at h' with hp
      · rw [Real.norm_of_nonneg hε.le] at h'
        have h'' := (size_pinned hb' ha ha2 hS hc hp).2
        refine le_of_mul_le_mul_left ?_ hε
        calc ε * (a * (a * a)) ≤ a⁻¹ * a⁻¹ * S.size R ε c i * (a * (a * a)) :=
              mul_le_mul_of_nonneg_right h'' (by positivity)
          _ = a * S.size R ε c i := by field_simp
          _ ≤ _ := h'
      · have hW := hc.size_pos i hi
        rw [Real.norm_of_nonneg hW.le, mul_comm a] at h'
        refine le_trans ?_ (le_of_mul_le_mul_left h' hW)
        exact mul_le_of_le_one_right ha.le (by nlinarith)
    · obtain ⟨G, σ, b, hσ0, hσ, hGc, hb0, hG, hGb⟩ := ih _ (by
          rw [hm, Fin.val_fin_lt]; exact max_lt hpar hlt) (S.par i) j hj rfl
      have hσi : (σ : ℕ) ≤ i := (Fin.le_def.1 hσ).trans (Fin.le_def.1 (max_lt hpar hlt).le)
      refine ⟨fun y => S.ratio y σ i • Θ y + G y, σ, b / 2, hσ0,
        hσ.trans (max_lt hpar hlt).le, ((S.contDiff_ratio σ i).smul hΘc).add hGc, half_pos hb0,
        fun y hy => ?_, fun ε hε hle c hc => ?_⟩
      · rw [smul_add, smul_smul, ← scale_eq_mul_ratio hS hy (Nat.one_le_iff_ne_zero.2 hσ0) hσi,
          ← hΘ, ← hG y hy, sub_add_sub_cancel]
      · have hy := coordinates_mem_positiveSet hS hε hc
        set y := S.coordinates R ε c
        have hW := scale_pos hS hy (Nat.one_le_iff_ne_zero.2 hσ0) σ.isLt
        have e1 : S.point R ε c i - S.point R ε c j = S.scale y σ •
            (S.ratio y σ i • Θ y + G y) := by
          rw [smul_add, smul_smul, ← scale_eq_mul_ratio hS hy (Nat.one_le_iff_ne_zero.2 hσ0) hσi,
            ← hΘ, ← hG _ hy, sub_add_sub_cancel, hval ε hε c hc, hval ε hε c hc]
        have e2 : S.point R ε c (S.par i) - S.point R ε c j = S.scale y σ • G y := by
          rw [← hG _ hy, hval ε hε c hc, hval ε hε c hc]
        have h1 := hc.nearest i hi j i hlt le_rfl
        rw [norm_sub_rev (S.point R ε c j)] at h1
        have h2 : ‖S.point R ε c (S.par i) - S.point R ε c j‖ ≤
            ‖S.point R ε c i - S.point R ε c (S.par i)‖ +
              ‖S.point R ε c i - S.point R ε c j‖ := by
          rw [norm_sub_rev (S.point R ε c i) (S.point R ε c (S.par i))]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [e1, norm_smul, Real.norm_of_nonneg hW.le] at h1 h2
        rw [e2, norm_smul, Real.norm_of_nonneg hW.le] at h2
        have h3 := mul_le_mul_of_nonneg_left (hGb ε hε hle c hc) hW.le
        refine le_of_mul_le_mul_left ?_ hW
        linarith

end Sector

end Jacobi.ThinRing

end
