/-
The switches of the level curves near a joint.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Joint
import Canon.Lemmas.Knot.RectSurface.Surface.Local

/-!
# Level curves near a joint

Where a map of the model has the exact form at a joint of levelled, sign framed rectilinear data,
the small level curves are switched, with one switch on each side of the joint
(`Knot.SpineModel.exists_isLocallySwitched_joint`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology ComplexConjugate

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ} {k : ℕ}

/-- The direction of the time along the position at a joint. -/
def jointDir (τ : ℝ) : ℝ := if 0 < Real.sin τ then 1 else -1

theorem exists_deriv_jointTime {τ β : ℝ} (hβ : β ∈ Ioo 0 π)
    (h : |mid a k - Real.cos β| < rad a k) :
    ∃ D : ℝ, HasDerivAt (jointTime a k τ) D β ∧ jointDir τ * D < 0 := by
  have hr : 0 < rad a k := (abs_nonneg _).trans_lt h
  set y : ℝ := (mid a k - Real.cos β) / rad a k with hy
  have hv : |y| < 1 := by rw [hy, abs_div, abs_of_pos hr, div_lt_one hr]; exact h
  rw [abs_lt] at hv
  have h1 : HasDerivAt (fun x => (mid a k - Real.cos x) / rad a k) (Real.sin β / rad a k) β := by
    have := ((Real.hasDerivAt_cos β).const_sub (mid a k)).div_const (rad a k)
    rwa [neg_neg] at this
  have h2 := (Real.hasDerivAt_arccos (x := y) hv.1.ne' hv.2.ne).comp β h1
  refine ⟨_, ((h2.sub_const (Real.arccos (Real.cos τ))).const_mul (jointDir τ)).const_add τ, ?_⟩
  have hd : jointDir τ * jointDir τ = 1 := by rw [jointDir]; split_ifs <;> norm_num
  rw [← mul_assoc, hd, one_mul, neg_mul, neg_lt_zero]
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])))
    (div_pos (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2) hr)

theorem jointTime_injOn (hr : 0 < rad a k) (τ : ℝ) :
    InjOn (jointTime a k τ) {β | β ∈ Ioo 0 π ∧ |mid a k - Real.cos β| < rad a k} := by
  rintro β ⟨hβ, h⟩ β' ⟨hβ', h'⟩ he
  simp only [jointTime, add_right_inj] at he
  have hne : (if 0 < Real.sin τ then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have e1 := congrArg Real.cos (sub_left_inj.1 (mul_left_cancel₀ hne he))
  have hmem : ∀ x : ℝ, |mid a k - Real.cos x| < rad a k →
      -1 ≤ (mid a k - Real.cos x) / rad a k ∧ (mid a k - Real.cos x) / rad a k ≤ 1 := fun x hx => by
    rw [abs_lt] at hx
    rw [le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> linarith
  rw [Real.cos_arccos (hmem β h).1 (hmem β h).2, Real.cos_arccos (hmem β' h').1 (hmem β' h').2,
    div_left_inj' hr.ne', sub_right_inj] at e1
  exact Real.injOn_cos (Ioo_subset_Icc_self hβ) (Ioo_subset_Icc_self hβ') e1

theorem decide_lt_eq_of_mul_pos {p y c : ℝ} [Decidable (p < y)] [Decidable (p < c)]
    (h : 0 < (y - p) * (c - p)) : decide (p < y) = decide (p < c) :=
  decide_eq_decide.2 ⟨fun h1 => sub_pos.1 (pos_of_mul_pos_right h (sub_pos.2 h1).le),
    fun h1 => sub_pos.1 (pos_of_mul_pos_left h (sub_pos.2 h1).le)⟩

/-- A joint lies in its vertical and in its horizontal interval. -/
theorem Rail.IsRailOf.mem_vertI_horI {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : r.IsRailOf c) (i : ℤ) :
    r.τ i ∈ r.vertI (vertOf i) ∧ r.τ i ∈ r.horI (horOf i) := by
  have hm := h.strictMono.monotone
  rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
  · rw [show vertOf (2 * q) = q by unfold vertOf; omega,
      show horOf (2 * q) = q - 1 by unfold horOf; omega]
    exact ⟨⟨le_rfl, hm (by omega)⟩, ⟨hm (by omega), hm (by omega)⟩⟩
  · rw [show vertOf (2 * q + 1) = q by unfold vertOf; omega,
      show horOf (2 * q + 1) = q by unfold horOf; omega]
    exact ⟨⟨hm (by omega), le_rfl⟩, ⟨le_rfl, hm (by omega)⟩⟩

/-- Near a joint the curve is over the plane exactly on the side of the vertical interval. -/
theorem Rail.IsRailOf.exists_side {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : r.IsRailOf c) (hc : ContDiff ℝ ∞ c) {i : ℤ} (h0 : c (r.τ i) 2 = 0) :
    ∃ e > 0, ∀ T ∈ Ioo (r.τ i - e) (r.τ i + e),
      0 < deriv c T 2 * deriv c (r.τ i) 2 ∧ (c T 2 = 0 → T = r.τ i) ∧
      (0 ≤ c T 2 → T ∈ r.vertI (vertOf i)) ∧
      (c T 2 ≤ 0 → T ∈ r.horI (horOf i)) ∧
      (0 < c T 2 → T ∈ Ioo (r.τ (2 * vertOf i)) (r.τ (2 * vertOf i + 1))) ∧
      (c T 2 < 0 → T ∈ Ioo (r.τ (2 * horOf i + 1)) (r.τ (2 * horOf i + 2))) := by
  have hne : deriv c (r.τ i) 2 ≠ 0 := by
    rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
    exacts [(h.up q).ne', (h.down q).ne]
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  have hdc : Continuous fun s => deriv c s 2 * deriv c (r.τ i) 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (hc.continuous_deriv (by simp))).mul continuous_const
  obtain ⟨e, he, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hdc.tendsto _).eventually (eventually_gt_nhds (mul_self_pos.2 hne)))
  set e' := min e (min (r.τ i - r.τ (i - 1)) (r.τ (i + 1) - r.τ i))
  have he1 : e' ≤ r.τ i - r.τ (i - 1) := (min_le_right _ _).trans (min_le_left _ _)
  have he2 : e' ≤ r.τ (i + 1) - r.τ i := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e', lt_min he (lt_min (sub_pos.2 (h.strictMono (sub_one_lt i)))
    (sub_pos.2 (h.strictMono (lt_add_one i)))), fun T hT => ?_⟩
  have hmem : ∀ s ∈ Ioo (r.τ i - e') (r.τ i + e'), 0 < deriv c s 2 * deriv c (r.τ i) 2 :=
    fun s hs => hpos (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left e
        (min (r.τ i - r.τ (i - 1)) (r.τ (i + 1) - r.τ i))])
  have hi0 : r.τ i ∈ Ioo (r.τ i - e') (r.τ i + e') := ⟨by linarith [hT.1, hT.2], by
    linarith [hT.1, hT.2]⟩
  have hmono : StrictMonoOn (fun s => c s 2 * deriv c (r.τ i) 2)
      (Ioo (r.τ i - e') (r.τ i + e')) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc.continuous).mul
        continuous_const).continuousOn fun s hs => ?_
    rw [((Rail.hasDerivAt_coord (hd s) 2).mul_const _).deriv]
    exact hmem s (interior_subset hs)
  have hlt : r.τ i < T → 0 < c T 2 * deriv c (r.τ i) 2 := fun h1 => by
    simpa [h0] using hmono hi0 hT h1
  have hgt : T < r.τ i → c T 2 * deriv c (r.τ i) 2 < 0 := fun h1 => by
    simpa [h0] using hmono hT hi0 h1
  refine ⟨hmem T hT, fun hz => ?_, ?_⟩
  · rcases lt_trichotomy T (r.τ i) with h1 | h1 | h1
    · simpa [hz] using hgt h1
    · exact h1
    · simpa [hz] using hlt h1
  have hm := h.strictMono.monotone
  rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
  · rw [show vertOf (2 * q) = q by unfold vertOf; omega,
      show horOf (2 * q) = q - 1 by unfold horOf; omega,
      show 2 * (q - 1) + 1 = 2 * q - 1 by ring]
    have hu := h.up q
    have e3 : r.horI (q - 1) = Icc (r.τ (2 * q - 1)) (r.τ (2 * q)) := by
      rw [Rail.horI, show 2 * (q - 1) + 1 = 2 * q - 1 by ring,
        show 2 * (q - 1) + 2 = 2 * q by ring]
    have e4 : r.τ (2 * (q - 1) + 2) = r.τ (2 * q) := by
      rw [show 2 * (q - 1) + 2 = 2 * q by ring]
    rw [e3, e4]
    refine ⟨fun hz => ⟨le_of_not_gt fun h1 => ?_, ?_⟩, fun hz => ⟨?_, le_of_not_gt fun h1 => ?_⟩,
      fun hz => ⟨lt_of_not_ge fun h1 => ?_, ?_⟩, fun hz => ⟨?_, lt_of_not_ge fun h1 => ?_⟩⟩
    · nlinarith [hgt h1, mul_nonneg hz hu.le]
    · linarith [hT.2]
    · linarith [hT.1]
    · nlinarith [hlt h1, mul_nonneg (neg_nonneg.2 hz) hu.le]
    · rcases h1.lt_or_eq with h2 | h2
      · nlinarith [hgt h2, mul_pos hz hu]
      · rw [h2] at hz; linarith
    · linarith [hT.2]
    · linarith [hT.1]
    · rcases h1.lt_or_eq with h2 | h2
      · nlinarith [hlt h2, mul_pos (neg_pos.2 hz) hu]
      · rw [← h2] at hz; linarith
  · rw [show vertOf (2 * q + 1) = q by unfold vertOf; omega,
      show horOf (2 * q + 1) = q by unfold horOf; omega]
    have hu := h.down q
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring] at he2
    rw [show 2 * q + 1 - 1 = 2 * q by ring] at he1
    refine ⟨fun hz => ⟨?_, le_of_not_gt fun h1 => ?_⟩, fun hz => ⟨le_of_not_gt fun h1 => ?_, ?_⟩,
      fun hz => ⟨?_, lt_of_not_ge fun h1 => ?_⟩, fun hz => ⟨lt_of_not_ge fun h1 => ?_, ?_⟩⟩
    · linarith [hT.1]
    · nlinarith [hlt h1, mul_nonneg hz (neg_nonneg.2 hu.le)]
    · nlinarith [hgt h1, mul_nonneg (neg_nonneg.2 hz) (neg_nonneg.2 hu.le)]
    · linarith [hT.2]
    · linarith [hT.1]
    · rcases h1.lt_or_eq with h2 | h2
      · nlinarith [hlt h2, mul_pos hz (neg_pos.2 hu)]
      · rw [← h2] at hz; linarith
    · rcases h1.lt_or_eq with h2 | h2
      · nlinarith [hgt h2, mul_pos (neg_pos.2 hz) (neg_pos.2 hu)]
      · rw [h2] at hz; linarith
    · linarith [hT.2]

/-- The point of the exact form at the level `z.1` and the position `z.2`. -/
def jointPoint (a : ℕ → ℝ) (k : ℕ) (τ : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (N : EuclideanSpace ℝ (Fin 3)) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c (jointTime a k τ z.2) + (-z.1) • N

/-- The level and the position over a first coordinate. -/
def jointCoord (x : ℂ) : ℝ × ℝ := (Real.log ‖edgeExp x‖, (edgeExp x).arg)

theorem jointExact_eq_jointPoint (a : ℕ → ℝ) (k : ℕ) (τ : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (N : EuclideanSpace ℝ (Fin 3)) (x : ℂ) :
    jointExact a k τ c N x = jointPoint a k τ c N (jointCoord x) := rfl

theorem jointCoord_cosh {v β : ℝ} (hβ : β ∈ Ioo 0 π) :
    jointCoord (cosh ((v : ℂ) + β * I)) = (v, β) := by
  have hab : |β| < π := by rw [abs_of_pos hβ.1]; exact hβ.2
  refine Prod.ext ?_ ?_
  · show Real.log _ = _
    rw [log_norm_edgeExp_cosh hab hβ.1.ne', if_pos hβ.1]
  · show (edgeExp _).arg = _
    rw [arg_edgeExp_cosh hab hβ.1.ne', abs_of_pos hβ.1]

/-- A joint avoids the vertex on its vertical line. -/
theorem IsRectilinear.joint_ne_vertex_fst (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (i : ℤ)
    (hv : HasVertexV r k (vertOf i)) : d.c k ((r k).τ i) 1 ≠ d.p (k - 1) 1 := by
  have hR := h.rail k hk
  have hc : Differentiable ℝ (d.c k) := (h.data.smooth_c k).differentiable (by simp)
  obtain ⟨hmV, -⟩ := hR.mem_vertI_horI i
  intro he
  obtain ⟨h0, n, hn⟩ := hv
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hcn : d.c (j + 1) (n * (2 * π)) = d.p j := by
    have := (h.data.periodic_c (j + 1)).int_mul n 0
    rw [zero_add] at this
    obtain ⟨-, -, -, -, -, -, hc0, -⟩ := h.exists_vertex_lines hδ hk
    rw [this, hc0]
  have := (hR.strictMonoOn_vertI hc _).injOn hmV (Ioo_subset_Icc_self hn) (by
    rw [Nat.add_sub_cancel] at he
    simp only [hcn, he])
  rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
  · rw [show vertOf (2 * q) = q by unfold vertOf; omega] at hn
    exact (this ▸ hn.1).ne rfl
  · rw [show vertOf (2 * q + 1) = q by unfold vertOf; omega] at hn
    exact (this ▸ hn.2).ne rfl

/-- A joint avoids the vertex on its horizontal line. -/
theorem IsRectilinear.joint_ne_vertex_snd (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (i : ℤ)
    (hv : HasVertexH g r k (horOf i)) : d.c k ((r k).τ i) 0 ≠ d.p k 0 := by
  have hR := h.rail k hk
  have hc : Differentiable ℝ (d.c k) := (h.data.smooth_c k).differentiable (by simp)
  obtain ⟨-, hmH⟩ := hR.mem_vertI_horI i
  intro he
  obtain ⟨h0, n, hn⟩ := hv
  have hcn : d.c k (π + n * (2 * π)) = d.p k := by
    obtain ⟨-, -, -, -, -, -, -, hc1, -⟩ := h.exists_vertex_lines hδ h0
    rw [(h.data.periodic_c k).int_mul n π, hc1]
  have := (hR.strictMonoOn_horI hc _).injOn hmH (Ioo_subset_Icc_self hn) (by
    simp only [hcn, he])
  rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
  · rw [show horOf (2 * q) = q - 1 by unfold horOf; omega,
      show 2 * (q - 1) + 2 = 2 * q by ring] at hn
    exact (this ▸ hn.2).ne rfl
  · rw [show horOf (2 * q + 1) = q by unfold horOf; omega] at hn
    exact (this ▸ hn.1).ne rfl

/-- Near the joint a point has the column, or the row, of the mark of its side. -/
theorem IsRectilinear.isColumn_jointPoint (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (i : ℤ)
    {N : EuclideanSpace ℝ (Fin 3)} (hN0 : N 0 ≠ 0) {z : ℝ × ℝ} (hv : z.1 ≠ 0)
    (hT : jointTime a k ((r k).τ i) z.2 ∈ (r k).vertI (vertOf i))
    (hX : |jointPoint a k ((r k).τ i) (d.c k) N z 0 - (r k).X (vertOf i)| < η)
    (hp : HasVertexV r k (vertOf i) →
      0 < (jointPoint a k ((r k).τ i) (d.c k) N z 1 - d.p (k - 1) 1) *
        (d.c k ((r k).τ i) 1 - d.p (k - 1) 1)) :
    IsColumn g d r η (jointPoint a k ((r k).τ i) (d.c k) N z)
      (jointMark g d r η k i (decide (z.1 * N 0 < 0))).1 := by
  classical
  set P := jointPoint a k ((r k).τ i) (d.c k) N z
  have hx0 : P 0 = (r k).X (vertOf i) - z.1 * N 0 := by
    rw [← (h.rail k hk).vertical _ _ hT]
    simp [P, jointPoint]
    ring
  refine ⟨k, hk, vertOf i, hX, by rw [hx0]; simp [hv, hN0], fun hv' he => ?_, ?_⟩
  · simpa [he] using hp hv'
  simp only [jointMark]
  have e1 : decide ((r k).X (vertOf i) < P 0) = decide (z.1 * N 0 < 0) :=
    decide_eq_decide.2 (by rw [hx0]; constructor <;> intro h' <;> linarith)
  rw [e1]
  by_cases hv' : HasVertexV r k (vertOf i)
  · rw [decide_lt_eq_of_mul_pos (hp hv')]
  · simp only [offsetX, if_neg hv']

/-- Near the joint a point has the row of the mark of its side. -/
theorem IsRectilinear.isRow_jointPoint (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (i : ℤ)
    {N : EuclideanSpace ℝ (Fin 3)} (hN0 : N 0 ≠ 0) (hN1 : N 1 ≠ 0)
    (hν : 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 ↔ 0 < N 0 * N 1)
    {z : ℝ × ℝ} (hv : z.1 ≠ 0)
    (hT : jointTime a k ((r k).τ i) z.2 ∈ (r k).horI (horOf i))
    (hY : |jointPoint a k ((r k).τ i) (d.c k) N z 1 - (r k).Y (horOf i)| < η)
    (hp : HasVertexH g r k (horOf i) →
      0 < (jointPoint a k ((r k).τ i) (d.c k) N z 0 - d.p k 0) *
        (d.c k ((r k).τ i) 0 - d.p k 0)) :
    IsRow g d r η (jointPoint a k ((r k).τ i) (d.c k) N z)
      (jointMark g d r η k i (decide (z.1 * N 0 < 0))).2 := by
  classical
  set P := jointPoint a k ((r k).τ i) (d.c k) N z
  have hy0 : P 1 = (r k).Y (horOf i) - z.1 * N 1 := by
    rw [← (h.rail k hk).horizontal _ _ hT]
    simp [P, jointPoint]
    ring
  refine ⟨k, hk, horOf i, hY, by rw [hy0]; simp [hv, hN1], fun hv' he => ?_, ?_⟩
  · simpa [he] using hp hv'
  simp only [jointMark]
  have e1 : decide ((r k).Y (horOf i) < P 1) = jointSide d r k i (decide (z.1 * N 0 < 0)) := by
    have hiff : (r k).Y (horOf i) < P 1 ↔ z.1 * N 1 < 0 := by
      rw [hy0]; constructor <;> intro h' <;> linarith
    rw [jointSide]
    split_ifs with h01
    · refine decide_eq_decide.2 (hiff.trans ?_)
      have h2 : 0 < (z.1 * N 0) * (z.1 * N 1) := by
        rw [show z.1 * N 0 * (z.1 * N 1) = z.1 * z.1 * (N 0 * N 1) by ring]
        exact mul_pos (mul_self_pos.2 hv) (hν.1 h01)
      constructor <;> intro h' <;> nlinarith
    · rw [← decide_not]
      refine decide_eq_decide.2 (hiff.trans ?_)
      have h2 : (z.1 * N 0) * (z.1 * N 1) < 0 := by
        rw [show z.1 * N 0 * (z.1 * N 1) = z.1 * z.1 * (N 0 * N 1) by ring]
        exact mul_neg_of_pos_of_neg (mul_self_pos.2 hv)
          (lt_of_le_of_ne (not_lt.1 fun hh => h01 (hν.2 hh)) (mul_ne_zero hN0 hN1))
      constructor <;> intro h' <;> nlinarith
  rw [e1]
  by_cases hv' : HasVertexH g r k (horOf i)
  · rw [decide_lt_eq_of_mul_pos (hp hv')]
  · simp only [offsetY, if_neg hv']

/-- The sides of a joint have different columns. -/
theorem jointMark_fst_injective (hη : η ≠ 0) (k : ℕ) (i : ℤ) :
    Injective fun s => (jointMark g d r η k i s).1 := by
  intro s s' he
  simp only [jointMark, add_right_inj, mul_eq_mul_left_iff, hη, or_false] at he
  cases s <;> cases s' <;>
    first
      | rfl
      | (exfalso; revert he; simp only [offsetX]; split_ifs <;> first | contradiction | norm_num)

/-- The neighbourhood of a joint on which a map exact there is read off. -/
theorem exists_joint_nhd (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hη : IsGap g r η) (hk : k < 2 * g) (i : ℤ) (N : EuclideanSpace ℝ (Fin 3)) {e : ℝ} (he : 0 < e)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hfe : ∀ᶠ q in 𝓝 (loop g a k ((r k).τ i)),
      f q = jointExact a k ((r k).τ i) (d.c k) N q.1) :
    ∃ β₀ ∈ Ioo 0 π, (loop g a k ((r k).τ i)).1 = (Real.cos β₀ : ℂ) ∧
      |mid a k - Real.cos β₀| < rad a k ∧ jointTime a k ((r k).τ i) β₀ = (r k).τ i ∧
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ loop g a k ((r k).τ i) ∈ U ∧ ∀ q ∈ U,
        f q = jointPoint a k ((r k).τ i) (d.c k) N (jointCoord q.1) ∧ |q.1.re| < 1 ∧
        0 < (q.2 * conj (loop g a k ((r k).τ i)).2).re ∧
        |mid a k - Real.cos (jointCoord q.1).2| < rad a k ∧
        jointTime a k ((r k).τ i) (jointCoord q.1).2 ∈ Ioo ((r k).τ i - e) ((r k).τ i + e) ∧
        |f q 0 - (r k).X (vertOf i)| < η ∧ |f q 1 - (r k).Y (horOf i)| < η ∧
        (HasVertexV r k (vertOf i) →
          0 < (f q 1 - d.p (k - 1) 1) * (d.c k ((r k).τ i) 1 - d.p (k - 1) 1)) ∧
        (HasVertexH g r k (horOf i) →
          0 < (f q 0 - d.p k 0) * (d.c k ((r k).τ i) 0 - d.p k 0)) := by
  set τ := (r k).τ i with hτ
  have hR := h.rail k hk
  have hsin : Real.sin τ ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    exact h.joint_ne k hk i n hn.symm
  obtain ⟨hdom, htime, hx⟩ := (eventually_jointTime hr hk hsin).self_of_nhds
  set x₀ : ℝ := mid a k - rad a k * Real.cos τ with hx₀
  set p := loop g a k (τ : ℂ) with hp
  have hp1 : p.1 = (x₀ : ℂ) := loopX_ofReal a k τ
  set β₀ := Real.arccos x₀
  have hcos : Real.cos β₀ = x₀ := Real.cos_arccos hx.1.le hx.2.le
  have hβ₀ : β₀ ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.2 hx.2, lt_of_le_of_ne (Real.arccos_le_pi _) fun he' => by
      rw [he', Real.cos_pi] at hcos; linarith [hx.1]⟩
  have hxc : jointCoord (x₀ : ℂ) = ((0 : ℝ), β₀) := by
    rw [← jointCoord_cosh hβ₀, ofReal_zero, zero_add, cosh_mul_I, ← ofReal_cos, hcos]
  have hT₀ : jointTime a k τ β₀ = τ := by
    have e2 : (edgeExp (x₀ : ℂ)).arg = β₀ := congrArg Prod.snd hxc
    rw [← e2, ← hp1]
    exact htime
  have hB₀ : |mid a k - Real.cos β₀| < rad a k := by
    have e2 : (edgeExp (x₀ : ℂ)).arg = β₀ := congrArg Prod.snd hxc
    rw [← e2, ← hp1]
    exact hdom.2.2
  have hw₀ : p.2 ≠ 0 := mul_ne_zero (mul_ne_zero (ofReal_rad_ne_zero hr hk)
    (by rw [← ofReal_sin]; exact ofReal_ne_zero.2 hsin)) (sheet_ne_zero _ _ _ _)
  have hd0 : (x₀ : ℂ) ∈ jointDomain a k := hp1 ▸ hdom
  have hΦc : ContinuousAt jointCoord (x₀ : ℂ) := by
    have he' := (contDiffAt_edgeExp (Or.inl hd0.1)).continuousAt
    have hne : edgeExp (x₀ : ℂ) ≠ 0 := fun h0 => by simpa [h0] using hd0.2.1
    exact (ContinuousAt.log he'.norm (norm_ne_zero_iff.2 hne)).prodMk
      (ContinuousAt.comp (g := arg) (continuousAt_arg (Or.inr hd0.2.1.ne')) he')
  have hΦq : Tendsto (fun q : ℂ × ℂ => jointCoord q.1) (𝓝 p) (𝓝 ((0 : ℝ), β₀)) := by
    rw [← hxc]
    exact hΦc.tendsto.comp (hp1 ▸ continuous_fst.tendsto p)
  have hβt : Tendsto (fun q : ℂ × ℂ => (jointCoord q.1).2) (𝓝 p) (𝓝 β₀) :=
    (continuous_snd.tendsto _).comp hΦq
  have hTt : Tendsto (fun q : ℂ × ℂ => jointTime a k τ (jointCoord q.1).2) (𝓝 p) (𝓝 τ) := by
    have h1 := (contDiffAt_jointTime τ hB₀).continuousAt.tendsto.comp hβt
    rwa [hT₀] at h1
  have hft : Tendsto f (𝓝 p) (𝓝 (d.c k τ)) := by
    refine Tendsto.congr' (EventuallyEq.symm hfe) ?_
    have h1 := (((h.data.smooth_c k).continuous.tendsto _).comp hTt).add
      ((((continuous_fst.tendsto _).comp hΦq).neg).smul_const N)
    simpa [jointExact_eq_jointPoint, jointPoint, Function.comp_def] using h1
  have hco : ∀ l : Fin 3, Tendsto (fun q => f q l) (𝓝 p) (𝓝 (d.c k τ l)) := fun l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.tendsto _).comp hft
  obtain ⟨hmV, hmH⟩ := hR.mem_vertI_horI i
  have hev : ∀ᶠ q in 𝓝 p, f q = jointPoint a k τ (d.c k) N (jointCoord q.1) ∧ |q.1.re| < 1 ∧
      0 < (q.2 * conj p.2).re ∧ |mid a k - Real.cos (jointCoord q.1).2| < rad a k ∧
      jointTime a k τ (jointCoord q.1).2 ∈ Ioo (τ - e) (τ + e) ∧
      |f q 0 - (r k).X (vertOf i)| < η ∧ |f q 1 - (r k).Y (horOf i)| < η ∧
      (HasVertexV r k (vertOf i) →
        0 < (f q 1 - d.p (k - 1) 1) * (d.c k τ 1 - d.p (k - 1) 1)) ∧
      (HasVertexH g r k (horOf i) → 0 < (f q 0 - d.p k 0) * (d.c k τ 0 - d.p k 0)) := by
    refine hfe.and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ ?_)))))))
    · exact ((continuous_re.comp continuous_fst).abs.tendsto p).eventually
        (eventually_lt_nhds (by
          simp only [Function.comp_apply, hp1, ofReal_re]; exact abs_lt.2 hx))
    · refine (((continuous_re.comp (continuous_snd.mul
        (continuous_const (y := conj p.2))))).tendsto p).eventually (eventually_gt_nhds ?_)
      simp only [Function.comp_apply, Pi.mul_apply, mul_conj, ofReal_re]
      exact normSq_pos.2 hw₀
    · exact (((continuous_const.sub Real.continuous_cos).abs.tendsto β₀).comp hβt).eventually
        (eventually_lt_nhds hB₀)
    · exact hTt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    · exact (((hco 0).sub_const _).abs).eventually (eventually_lt_nhds (by
        rw [hR.vertical _ τ hmV, sub_self, abs_zero]; exact hη.pos))
    · exact (((hco 1).sub_const _).abs).eventually (eventually_lt_nhds (by
        rw [hR.horizontal _ τ hmH, sub_self, abs_zero]; exact hη.pos))
    · exact eventually_all.2 fun hv => (((hco 1).sub_const _).mul_const _).eventually
        (eventually_gt_nhds (mul_self_pos.2 (sub_ne_zero.2 (h.joint_ne_vertex_fst hδ hk i hv))))
    · exact eventually_all.2 fun hv => (((hco 0).sub_const _).mul_const _).eventually
        (eventually_gt_nhds (mul_self_pos.2 (sub_ne_zero.2 (h.joint_ne_vertex_snd hδ hk i hv))))
  obtain ⟨U, hU, hUo, hUp⟩ := eventually_nhds_iff.1 hev
  exact ⟨β₀, hβ₀, by rw [hcos, hp1], hB₀, hT₀, U, hUo, hUp, hU⟩

/-- **The level curves near a joint.**  The map `f` is exact near the joint `i` of the circle `k`,
with a horizontal vector `N` that is the normal field there divided by the speed. -/
theorem exists_isLocallySwitched_joint (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (hf : IsSignFramed g d r)
    (hη : IsGap g r η) (hk : k < 2 * g) (i : ℤ) {N : EuclideanSpace ℝ (Fin 3)} (hN2 : N 2 = 0)
    (hN : ∀ l : Fin 3, l ≠ 2 → d.ν k ((r k).τ i) l = jointSpeed a k ((r k).τ i) * N l)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hfe : ∀ᶠ q in 𝓝 (loop g a k ((r k).τ i)),
      f q = jointExact a k ((r k).τ i) (d.c k) N q.1) :
    ∃ U ∈ 𝓝 (loop g a k ((r k).τ i)),
      IsLocallySwitched g a d r η f U (fun s : Bool => jointMark g d r η k i s)
        (fun s => IsJointX d r k i s) := by
  classical
  set τ := (r k).τ i with hτ
  have hR := h.rail k hk
  have hc : Differentiable ℝ (d.c k) := (h.data.smooth_c k).differentiable (by simp)
  obtain ⟨hmV, hmH⟩ := hR.mem_vertI_horI i
  have hν0 : d.ν k τ 0 ≠ 0 := hf.vertical k hk _ τ hmV
  have hν1 : d.ν k τ 1 ≠ 0 := hf.horizontal k hk _ τ hmH
  have hN0 : N 0 ≠ 0 := fun h0 => hν0 (by rw [hN 0 (by decide), h0, mul_zero])
  have hN1 : N 1 ≠ 0 := fun h0 => hν1 (by rw [hN 1 (by decide), h0, mul_zero])
  have hs2 : 0 < jointSpeed a k τ * jointSpeed a k τ :=
    mul_self_pos.2 fun h0 => hν0 (by rw [hN 0 (by decide), h0, zero_mul])
  have hν : 0 < d.ν k τ 0 * d.ν k τ 1 ↔ 0 < N 0 * N 1 := by
    rw [hN 0 (by decide), hN 1 (by decide), show jointSpeed a k τ * N 0 * (jointSpeed a k τ * N 1) =
      jointSpeed a k τ * jointSpeed a k τ * (N 0 * N 1) by ring, mul_pos_iff_of_pos_left hs2]
  have hsin : Real.sin τ ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    exact h.joint_ne k hk i n hn.symm
  have hsd : jointSpeed a k τ * jointDir τ < 0 := by
    have hx := (eventually_jointTime hr hk hsin).self_of_nhds.2.2
    have hpos : 0 < rad a k / Real.sqrt (1 - (mid a k - rad a k * Real.cos τ) *
        (mid a k - rad a k * Real.cos τ)) :=
      div_pos (rad_pos hr hk) (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2]))
    rw [jointSpeed, jointDir, neg_div, mul_div_right_comm]
    rcases hsin.lt_or_gt with hs | hs
    · rw [if_neg hs.not_gt]; nlinarith
    · rw [if_pos hs]; nlinarith
  obtain ⟨e, he, hside⟩ := hR.exists_side (h.data.smooth_c k) (i := i) (hl.joint k hk i)
  obtain ⟨β₀, hβ₀, hp1, -, hT₀, U, hUo, hUp, hU⟩ := exists_joint_nhd hr hδ h hη hk i N he hfe
  rw [← hτ] at hside hp1 hT₀ hUp hU
  -- a level curve in the neighbourhood
  have hP : ∀ u > 0, ∀ θ, level g a u θ ∈ U → ∃ σ β : ℝ, (σ = 1 ∨ σ = -1) ∧ β ∈ Ioo 0 π ∧
      (level g a u θ).1 = cosh ((σ * u : ℝ) + β * I) ∧
      jointCoord (level g a u θ).1 = (σ * u, β) ∧
      f (level g a u θ) 2 = d.c k (jointTime a k τ β) 2 ∧
      (0 ≤ f (level g a u θ) 2 → IsColumn g d r η (f (level g a u θ))
        (jointMark g d r η k i (decide (σ * u * N 0 < 0))).1) ∧
      (f (level g a u θ) 2 ≤ 0 → IsRow g d r η (f (level g a u θ))
        (jointMark g d r η k i (decide (σ * u * N 0 < 0))).2) ∧
      ∃ D, jointDir τ * D < 0 ∧ ∀ l, deriv (fun t => f (level g a u t)) θ l =
        2 * σ * D * deriv (d.c k) (jointTime a k τ β) l := by
    intro u hu θ hθ
    obtain ⟨hfq, hre, -, hb2, hT, hXn, hYn, hV, hH⟩ := hU _ hθ
    obtain ⟨σ, β, hσ, hβ, hev⟩ := exists_polar g a hu θ hre
    obtain ⟨h1, h2, h3⟩ := hev.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at h1 h2
    have hΦq : jointCoord (level g a u θ).1 = (σ * u, β) := Prod.ext h3 h2
    rw [hΦq] at hfq hb2 hT
    have hne : σ * u ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hu.ne'
    obtain ⟨-, -, hV', hH', -⟩ := hside _ hT
    have hz : f (level g a u θ) 2 = d.c k (jointTime a k τ β) 2 := by
      rw [hfq]; simp [jointPoint, hN2]
    refine ⟨σ, β, hσ, hβ, h1, hΦq, hz, fun h0 => ?_, fun h0 => ?_, ?_⟩
    · rw [hfq] at hXn hV ⊢
      exact h.isColumn_jointPoint hk i hN0 (z := (σ * u, β)) hne (hV' (hz ▸ h0)) hXn hV
    · rw [hfq] at hYn hH ⊢
      exact h.isRow_jointPoint hk i hN0 hN1 hν (z := (σ * u, β)) hne (hH' (hz ▸ h0)) hYn hH
    obtain ⟨D, hD1, hD2⟩ := exists_deriv_jointTime (τ := τ) hβ hb2
    refine ⟨D, hD2, fun l => ?_⟩
    have heq : (fun t => f (level g a u t)) =ᶠ[𝓝 θ]
        fun t => d.c k (jointTime a k τ (β + 2 * σ * (t - θ))) + (-(σ * u)) • N := by
      filter_upwards [(contDiff_level hu).continuous.continuousAt.preimage_mem_nhds
        (hUo.mem_nhds hθ), hev] with t ht htp
      show f (level g a u t) = _
      rw [(hU _ ht).1, jointPoint, jointCoord, htp.2.1, htp.2.2]
    have hlin : HasDerivAt (fun t => β + 2 * σ * (t - θ)) (2 * σ) θ := by
      simpa using (((hasDerivAt_id θ).sub_const θ).const_mul (2 * σ)).const_add β
    have hD' : HasDerivAt (jointTime a k τ) D (β + 2 * σ * (θ - θ)) := by simpa using hD1
    have hd := ((hc (jointTime a k τ (β + 2 * σ * (θ - θ)))).hasDerivAt.scomp θ
      (hD'.comp θ hlin)).add_const ((-(σ * u)) • N)
    have hd' : HasDerivAt
        (fun t => d.c k (jointTime a k τ (β + 2 * σ * (t - θ))) + (-(σ * u)) • N) _ θ := hd
    rw [heq.deriv_eq, hd'.deriv]
    simp [mul_comm D]
  refine ⟨U, hUo.mem_nhds hUp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu θ hθ h0
    obtain ⟨σ, β, -, -, -, -, -, hcol, -⟩ := hP u hu θ hθ
    exact ⟨_, hcol h0⟩
  · intro u hu θ hθ h0
    obtain ⟨σ, β, -, -, -, -, -, -, hrow, -⟩ := hP u hu θ hθ
    exact ⟨_, hrow h0⟩
  · intro u hu θ hθ h0
    obtain ⟨σ, β, hσ, -, -, hΦq, hz, -, -, D, hD, hder⟩ := hP u hu θ hθ
    obtain ⟨-, -, -, -, hT, -⟩ := hU _ hθ
    rw [hΦq] at hT
    obtain ⟨-, -, -, -, hV', -⟩ := hside _ hT
    rw [hder]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (by rcases hσ with rfl | rfl <;> norm_num)) (right_ne_zero_of_mul hD.ne))
      (right_ne_zero_of_mul (hR.deriv_vertical _ _ (hV' (hz ▸ h0))).ne')
  · intro u hu θ hθ h0
    obtain ⟨σ, β, hσ, -, -, hΦq, hz, -, -, D, hD, hder⟩ := hP u hu θ hθ
    obtain ⟨-, -, -, -, hT, -⟩ := hU _ hθ
    rw [hΦq] at hT
    obtain ⟨-, -, -, -, -, hH'⟩ := hside _ hT
    rw [hder]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (by rcases hσ with rfl | rfl <;> norm_num)) (right_ne_zero_of_mul hD.ne))
      (right_ne_zero_of_mul (hR.deriv_horizontal _ _ (hH' (hz ▸ h0))).ne')
  · intro u hu θ hθ h0
    obtain ⟨σ, β, hσ, -, -, hΦq, hz, hcol, hrow, D, hD, hder⟩ := hP u hu θ hθ
    obtain ⟨-, -, -, -, hT, -⟩ := hU _ hθ
    rw [hΦq] at hT
    have hTτ := (hside _ hT).2.1 (hz ▸ h0)
    refine ⟨_, hcol h0.ge, hrow h0.le, ?_⟩
    rw [hder, hTτ]
    have hσD : σ * D ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
      (right_ne_zero_of_mul hD.ne)
    have hfwd : jointForward d r k i (decide (σ * u * N 0 < 0)) = true ↔ 0 < σ * D := by
      simp only [jointForward, beq_iff_eq, ← hτ, hN 0 (by decide), decide_eq_decide]
      have key : 0 < (σ * D) * ((jointSpeed a k τ * N 0) * (σ * u * N 0)) := by
        rw [show (σ * D) * ((jointSpeed a k τ * N 0) * (σ * u * N 0)) =
          σ * σ * (N 0 * N 0) * u * (jointSpeed a k τ * D) by ring]
        refine mul_pos (mul_pos (mul_pos (mul_self_pos.2 (left_ne_zero_of_mul hσD))
          (mul_self_pos.2 hN0)) hu) ?_
        nlinarith [mul_pos (neg_pos.2 hsd) (neg_pos.2 hD),
          show jointDir τ * jointDir τ = 1 by rw [jointDir]; split_ifs <;> norm_num]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · refine iff_of_true ?_ k1
        constructor <;> intro h' <;> nlinarith
      · refine iff_of_false (fun h' => ?_) k1.not_gt
        rcases mul_neg_iff.1 k2 with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · exact m1.not_gt (h'.2 m2)
        · exact m2.not_gt (h'.1 m1)
    simp only [IsJointX, hfwd]
    rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
    · have hcz : 0 < deriv (d.c k) τ 2 := hR.up q
      rw [iff_true_left (even_two_mul q)]
      rcases hσD.lt_or_gt with h1 | h1
      · exact Or.inr ⟨by nlinarith, h1.not_gt⟩
      · exact Or.inl ⟨by nlinarith, h1⟩
    · have hcz : deriv (d.c k) τ 2 < 0 := hR.down q
      rw [iff_false_left (Int.not_even_two_mul_add_one q)]
      rcases hσD.lt_or_gt with h1 | h1
      · exact Or.inl ⟨by nlinarith, h1.not_gt⟩
      · exact Or.inr ⟨by nlinarith, not_not_intro h1⟩
  · intro u hu θ φ j hθ hφ h0 h0' hc1 _ hc2 _
    obtain ⟨σ, β, hσ, hβ, hx1, hΦq, hz, hcol, -⟩ := hP u hu θ hθ
    obtain ⟨σ', β', hσ', hβ', hx1', hΦq', hz', hcol', -⟩ := hP u hu φ hφ
    obtain ⟨-, -, hw, hb, hT, -⟩ := hU _ hθ
    obtain ⟨-, -, hw', hb', hT', -⟩ := hU _ hφ
    rw [hΦq] at hT hb
    rw [hΦq'] at hT' hb'
    have e1 := jointMark_fst_injective hη.pos.ne' k i ((hcol h0.ge).unique hη h hc1)
    have e2 := jointMark_fst_injective hη.pos.ne' k i ((hcol' h0'.ge).unique hη h hc2)
    have hσσ : σ = σ' := by
      have e3 := decide_eq_decide.1 (e1.trans e2.symm)
      have hu0 : u * N 0 ≠ 0 := mul_ne_zero hu.ne' hN0
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
        first
          | rfl
          | (exfalso; rcases hu0.lt_or_gt with hn | hn <;>
              first | linarith [e3.1 (by linarith)] | linarith [e3.2 (by linarith)])
    have hββ : β = β' := jointTime_injOn (rad_pos hr hk) τ ⟨hβ, hb⟩ ⟨hβ', hb'⟩
      (((hside _ hT).2.1 (hz ▸ h0)).trans ((hside _ hT').2.1 (hz' ▸ h0')).symm)
    have hxx : (level g a u θ).1 = (level g a u φ).1 := by rw [hx1, hx1', hσσ, hββ]
    refine Prod.ext hxx ((mul_self_eq_mul_self_iff.1 ?_).resolve_right fun hn => ?_)
    · rw [mem_curve.1 (level_mem_curve hr hu θ), mem_curve.1 (level_mem_curve hr hu φ), hxx]
    · rw [hn, neg_mul, neg_re] at hw
      linarith
  · intro s
    obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u > 0, decide (σ * u * N 0 < 0) = s := by
      cases s <;> rcases hN0.lt_or_gt with hn | hn
      · exact ⟨-1, Or.inr rfl, fun u hu => decide_eq_false (by nlinarith)⟩
      · exact ⟨1, Or.inl rfl, fun u hu => decide_eq_false (by nlinarith)⟩
      · exact ⟨1, Or.inl rfl, fun u hu => decide_eq_true (by nlinarith)⟩
      · exact ⟨-1, Or.inr rfl, fun u hu => decide_eq_true (by nlinarith)⟩
    have hw : (loop g a k τ).2 * (loop g a k τ).2 = poly g a (Real.cos β₀) := by
      rw [← hp1]
      exact mem_curve.1 (loop_mem_curve hk (ofReal_mem_loopDomain hr hk τ))
    have hev := eventually_exists_level hr hw (V := U) (by rw [← hp1]; exact hUo.mem_nhds hUp) hσ
    have htd : Tendsto (fun u : ℝ => (u, β₀)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 β₀) :=
      tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [htd.eventually hev, self_mem_nhdsWithin] with u hu' hu
    obtain ⟨hx1, hUl, -⟩ := hu'
    obtain ⟨θ, hx1', hθ⟩ : ∃ θ, (level g a u θ).1 = cosh ((σ * u : ℝ) + β₀ * I) ∧
        level g a u θ ∈ U := by
      rcases hUl with hUl | hUl
      · exact ⟨_, hx1, hUl⟩
      · exact ⟨_, by rw [level_add_pi]; exact hx1, hUl⟩
    obtain ⟨σ', β, -, -, -, hΦq, hz, hcol, hrow, -⟩ := hP u hu θ hθ
    rw [hx1', jointCoord_cosh hβ₀, Prod.ext_iff] at hΦq
    simp only at hΦq
    obtain ⟨e1, rfl⟩ := hΦq
    rw [← e1, hs u hu] at hcol hrow
    have h0 : f (level g a u θ) 2 = 0 := by rw [hz, hT₀, hl.joint k hk i]
    exact ⟨θ, hθ, h0, hcol h0.ge, hrow h0.le⟩

end Knot.SpineModel

end
