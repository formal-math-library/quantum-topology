import Canon.Lemmas.FurtherProofs.PLTopology.HalfBicollar
import Canon.Lemmas.StatementNotions.PLPolytope.Cone

/-!
# Squeezing boxes

For a coordinate `i` and a level `β` in the lower half of a box, the part of its boundary below the
level has a half bicollar such that pushing moves the box above the level.  It fixes the points
above twice the level, and what becomes free is the part of the box below the level.

In the standard box `[0, T] × [-1, 1]ᵐ` with level `1`, one first shrinks the part below the level
horizontally, so that the bottom and the lower halves of the side faces become the graph of a
function `floor`.  Then the intervals are vertical.

## Main definitions

* `PLTopology.box a b`: the box with corners `a` and `b`, as a manifold.
* `PLTopology.boxBicollar`: the half bicollar.

## Main results

* `PLTopology.isAbove_boxBicollar`: the two parts of the box, and the points that pushing fixes.
-/

open Set Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLTopology

/-- The box with corners `a` and `b`. -/
abbrev box {k : ℕ} (a b : Fin k → ℝ) (h : ∀ i, a i < b i) : Manifold k where
  ambientDim := k
  carrier := Icc a b
  isCompact := isCompact_Icc
  isLocallyCube _ _ := ⟨Icc a b, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube h⟩⟩

theorem isBall_box {k : ℕ} {a b : Fin k → ℝ} (h : ∀ i, a i < b i) : (box a b h).IsBall :=
  ⟨boxToCube h⟩

theorem mem_rim_box_iff : ∀ {k : ℕ} {a b : Fin k → ℝ} {h : ∀ i, a i < b i} {x : box a b h},
    x ∈ (box a b h).rim ↔ ∃ i, x.1 i = a i ∨ x.1 i = b i
  | 0, _, _, _, _ => by simp [Manifold.rim]
  | k + 1, a, b, h, x => mem_rim_iff.trans (mem_boundarySet_Icc_iff h x.2)

/-! ### Piecewise affine functions -/

section PiecewiseAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {m : ℕ}

theorem isPiecewiseAffine_abs (hf : IsPiecewiseAffine f) : IsPiecewiseAffine fun x ↦ |f x| :=
  hf.max hf.neg

theorem isPiecewiseAffine_norm : IsPiecewiseAffine (norm : (Fin m → ℝ) → ℝ) := by
  classical
  let p (j : Fin m) : (Fin m → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj j
  refine ⟨continuous_norm, insert 0 (Finset.univ.image p ∪ Finset.univ.image (-p)), fun z ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin m) with h | h
  · exact ⟨0, by simp, by simp [Subsingleton.elim z 0]⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j ↦ ‖z j‖₊
  have hz : ‖z‖ = |z j| := (Pi.norm_def z).trans (congrArg NNReal.toReal hj)
  rcases abs_choice (z j) with h | h
  · exact ⟨p j, by simp, hz.trans h⟩
  · exact ⟨-p j, by simp, hz.trans h⟩

theorem isPiecewiseAffine_cons {g : E → Fin m → ℝ} (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x ↦ (Fin.cons (f x) (g x) : Fin (m + 1) → ℝ) :=
  .pi fun i ↦ Fin.cases (by simpa using hf) (fun j ↦ by simpa using hg.apply j) i

/-- The map of the line that halves the distances from the origin up to `2 δ` and moves the other
points by `δ` towards the origin. -/
def narrow (δ y : ℝ) : ℝ := max (min (y * 2⁻¹) (y + δ)) (y - δ)

/-- The inverse of `narrow δ`. -/
def widen (δ z : ℝ) : ℝ := min (max (2 * z) (z - δ)) (z + δ)

theorem isPiecewiseAffine_narrow (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x ↦ narrow (f x) (g x) :=
  ((hg.mul_const 2⁻¹).min (hg.add hf)).max (hg.sub hf)

theorem isPiecewiseAffine_widen (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine fun x ↦ widen (f x) (g x) :=
  ((hg.const_mul 2).max (hg.sub hf)).min (hg.add hf)

end PiecewiseAffine

section Narrow

variable {δ y : ℝ}

theorem narrow_zero (y : ℝ) : narrow 0 y = y := by
  simp only [narrow, max_def, min_def]
  split_ifs <;> linarith

theorem widen_narrow (hδ : 0 ≤ δ) (y : ℝ) : widen δ (narrow δ y) = y := by
  simp only [widen, narrow, max_def, min_def]
  split_ifs <;> linarith

theorem narrow_widen (hδ : 0 ≤ δ) (z : ℝ) : narrow δ (widen δ z) = z := by
  simp only [widen, narrow, max_def, min_def]
  split_ifs <;> linarith

theorem strictMono_narrow (hδ : 0 ≤ δ) : StrictMono (narrow δ) :=
  Monotone.strictMono_of_injective (fun y y' h ↦ by unfold narrow; gcongr)
    (Function.LeftInverse.injective (widen_narrow hδ))

theorem narrow_one (hδ : δ ≤ 1 / 2) (h0 : 0 ≤ δ) : narrow δ 1 = 1 - δ := by
  simp only [narrow, max_def, min_def]
  split_ifs <;> linarith

theorem narrow_neg_one (hδ : δ ≤ 1 / 2) (h0 : 0 ≤ δ) : narrow δ (-1) = -(1 - δ) := by
  simp only [narrow, max_def, min_def]
  split_ifs <;> linarith

theorem abs_narrow_le_iff (hδ : δ ≤ 1 / 2) (h0 : 0 ≤ δ) : |narrow δ y| ≤ 1 - δ ↔ |y| ≤ 1 := by
  rw [abs_le, abs_le, ← narrow_neg_one hδ h0, ← narrow_one hδ h0, (strictMono_narrow h0).le_iff_le,
    (strictMono_narrow h0).le_iff_le]

theorem abs_narrow_lt_iff (hδ : δ ≤ 1 / 2) (h0 : 0 ≤ δ) : |narrow δ y| < 1 - δ ↔ |y| < 1 := by
  rw [abs_lt, abs_lt, ← narrow_neg_one hδ h0, ← narrow_one hδ h0, (strictMono_narrow h0).lt_iff_lt,
    (strictMono_narrow h0).lt_iff_lt]

end Narrow

/-! ### The standard box -/

variable {m : ℕ}

/-- The corners of the standard box of height `T`: `corner (-1) 0` and `corner 1 T`. -/
def corner (c T : ℝ) : Fin (m + 1) → ℝ := Fin.cons T fun _ ↦ c

/-- The function whose graph consists of the bottom and the lower halves of the side faces of the
standard box, after shrinking. -/
def floor (z : Fin m → ℝ) : ℝ := max 0 (2 * ‖z‖ - 1)

/-- The coordinates of the standard box of height `2` in which the intervals are vertical. -/
def stdChart (u : Fin (m + 1) → ℝ) : (Fin m → ℝ) × ℝ :=
  (fun j ↦ narrow (|1 - u 0| * 2⁻¹) (u j.succ),
    u 0 - floor fun j : Fin m ↦ narrow (|1 - u 0| * 2⁻¹) (u j.succ))

/-- The inverse of `stdChart`. -/
def stdChartInv (p : (Fin m → ℝ) × ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (p.2 + floor p.1) fun j ↦ widen (|1 - (p.2 + floor p.1)| * 2⁻¹) (p.1 j)

/-- The embedding of the standard box of height `2` as the fibred part of a higher one. -/
def stdIncl (u : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (u 0) fun j ↦ narrow (max 0 (u 0 - 1) * 2⁻¹) (u j.succ)

/-- The horizontal coordinates of the standard box after shrinking. -/
def flat (x : Fin (m + 1) → ℝ) (j : Fin m) : ℝ := narrow (max 0 (1 - x 0) * 2⁻¹) (x j.succ)

theorem isPiecewiseAffine_floor : IsPiecewiseAffine (floor : (Fin m → ℝ) → ℝ) :=
  (IsPiecewiseAffine.const 0).max ((isPiecewiseAffine_norm.const_mul 2).sub (.const 1))

theorem isPiecewiseAffine_stdChart : IsPiecewiseAffine (stdChart (m := m)) := by
  have h : IsPiecewiseAffine fun u : Fin (m + 1) → ℝ ↦
      fun j : Fin m ↦ narrow (|1 - u 0| * 2⁻¹) (u j.succ) :=
    .pi fun j ↦ isPiecewiseAffine_narrow ((isPiecewiseAffine_abs ((IsPiecewiseAffine.const 1).sub
      (IsPiecewiseAffine.id.apply 0))).mul_const _) (IsPiecewiseAffine.id.apply _)
  exact h.prodMk ((IsPiecewiseAffine.id.apply 0).sub (isPiecewiseAffine_floor.comp h))

theorem isPiecewiseAffine_stdChartInv : IsPiecewiseAffine (stdChartInv (m := m)) := by
  have h : IsPiecewiseAffine fun p : (Fin m → ℝ) × ℝ ↦ p.2 + floor p.1 :=
    IsPiecewiseAffine.snd.add (isPiecewiseAffine_floor.comp .fst)
  exact isPiecewiseAffine_cons h (.pi fun j ↦ isPiecewiseAffine_widen
    ((isPiecewiseAffine_abs ((IsPiecewiseAffine.const 1).sub h)).mul_const _)
      (IsPiecewiseAffine.fst.apply _))

theorem isPiecewiseAffine_stdIncl : IsPiecewiseAffine (stdIncl (m := m)) :=
  isPiecewiseAffine_cons (IsPiecewiseAffine.id.apply 0) (.pi fun _ ↦ isPiecewiseAffine_narrow
    (((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.id.apply 0).sub (.const 1))).mul_const _)
      (IsPiecewiseAffine.id.apply _))

theorem continuous_floor_flat : Continuous fun x : Fin (m + 1) → ℝ ↦ floor (flat x) :=
  isPiecewiseAffine_floor.continuous.comp (continuous_pi fun j ↦ (isPiecewiseAffine_narrow
    (((IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).sub
      (IsPiecewiseAffine.id.apply 0))).mul_const _) (IsPiecewiseAffine.id.apply j.succ)).continuous)

theorem floor_lt_one_iff {z : Fin m → ℝ} : floor z < 1 ↔ ∀ j, |z j| < 1 := by
  have h := pi_norm_lt_iff (x := z) one_pos
  simp only [Real.norm_eq_abs] at h
  rw [floor, max_lt_iff, ← h]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨one_pos, by linarith⟩⟩

theorem floor_le_one_iff {z : Fin m → ℝ} : floor z ≤ 1 ↔ ∀ j, |z j| ≤ 1 := by
  have h := pi_norm_le_iff_of_nonneg (x := z) zero_le_one
  simp only [Real.norm_eq_abs] at h
  rw [floor, max_le_iff, ← h]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨zero_le_one, by linarith⟩⟩

theorem stdChartInv_stdChart (u : Fin (m + 1) → ℝ) : stdChartInv (stdChart u) = u := by
  refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · simp [stdChart, stdChartInv]
  · simp [stdChart, stdChartInv, widen_narrow]

theorem stdChart_stdChartInv (p : (Fin m → ℝ) × ℝ) : stdChart (stdChartInv p) = p := by
  simp [stdChart, stdChartInv, narrow_widen]

theorem stdIncl_injective : Function.Injective (stdIncl (m := m)) := fun u v h ↦ by
  have h0 : u 0 = v 0 := congrFun h 0
  refine funext fun i ↦ Fin.cases h0 (fun j ↦ ?_) i
  have hj := congrFun h j.succ
  simp only [stdIncl, Fin.cons_succ, h0] at hj
  have h1 : 0 ≤ max 0 (v 0 - 1) := le_max_left _ _
  exact (strictMono_narrow (by linarith)).injective hj

theorem stdIncl_of_le {u : Fin (m + 1) → ℝ} (h : u 0 ≤ 1) : stdIncl u = u := by
  refine funext fun i ↦ Fin.cases rfl (fun j ↦ ?_) i
  rw [stdIncl, Fin.cons_succ, max_eq_left (by linarith), zero_mul, narrow_zero]

theorem flat_stdIncl (u : Fin (m + 1) → ℝ) : flat (stdIncl u) = (stdChart u).1 := by
  refine funext fun j ↦ ?_
  rcases le_total (u 0) 1 with h | h
  · rw [stdIncl_of_le h, flat, max_eq_right (by linarith),
      ← abs_of_nonneg (by linarith : 0 ≤ 1 - u 0)]
    rfl
  · change narrow (max 0 (1 - u 0) * 2⁻¹) (narrow (max 0 (u 0 - 1) * 2⁻¹) (u j.succ)) =
      narrow (|1 - u 0| * 2⁻¹) (u j.succ)
    rw [max_eq_left (by linarith), zero_mul, narrow_zero, max_eq_right (by linarith),
      abs_of_nonpos (by linarith), neg_sub]

theorem stdIncl_stdChartInv (x : Fin (m + 1) → ℝ) :
    stdIncl (stdChartInv (flat x, x 0 - floor (flat x))) = x := by
  refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · simp [stdIncl, stdChartInv]
  · simp only [stdIncl, stdChartInv, Fin.cons_succ, Fin.cons_zero, sub_add_cancel]
    rcases le_total (x 0) 1 with h | h
    · rw [max_eq_left (by linarith), zero_mul, narrow_zero, flat, max_eq_right (by linarith),
        abs_of_nonneg (by linarith), widen_narrow (by linarith)]
    · rw [max_eq_right (by linarith), flat, max_eq_left (by linarith), zero_mul, narrow_zero,
        abs_of_nonpos (by linarith), neg_sub, narrow_widen (by linarith)]

theorem mem_Icc_corner {T : ℝ} {u : Fin (m + 1) → ℝ} :
    u ∈ Icc (corner (-1) 0) (corner 1 T) ↔ (0 ≤ u 0 ∧ u 0 ≤ T) ∧ ∀ j : Fin m, |u j.succ| ≤ 1 := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, corner, Fin.cons_zero, Fin.cons_succ, abs_le,
    forall_and]
  tauto

theorem corner_lt {T : ℝ} (hT : 0 < T) (i : Fin (m + 1)) : corner (-1) 0 i < corner 1 T i :=
  Fin.cases (by simpa [corner]) (fun j ↦ by simp [corner]) i

theorem exists_eq_corner_iff {T : ℝ} {x : Fin (m + 1) → ℝ} :
    (∃ i, x i = corner (-1) 0 i ∨ x i = corner 1 T i) ↔
      x 0 = 0 ∨ x 0 = T ∨ ∃ j : Fin m, |x j.succ| = 1 := by
  simp only [Fin.exists_fin_succ, corner, Fin.cons_zero, Fin.cons_succ, abs_eq zero_le_one,
    or_assoc]
  exact or_congr_right (or_congr_right (exists_congr fun j ↦ or_comm))

theorem stdChart_mem {u : Fin (m + 1) → ℝ} (hu : u ∈ Icc (corner (-1) 0) (corner 1 2)) :
    (stdChart u).1 ∈ Icc (-1 : Fin m → ℝ) 1 ∧
      (stdChart u).2 ∈ Icc 0 (2 * (1 - floor (stdChart u).1)) := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := mem_Icc_corner.1 hu
  have ht : |1 - u 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hz (j : Fin m) : |(stdChart u).1 j| ≤ 1 - |1 - u 0| * 2⁻¹ :=
    (abs_narrow_le_iff (by linarith) (by positivity)).2 (h1 j)
  have hn : ‖(stdChart u).1‖ ≤ 1 - |1 - u 0| * 2⁻¹ :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 hz
  have hf : floor (stdChart u).1 ≤ 1 - |1 - u 0| := max_le (by linarith) (by linarith)
  have h3 := le_abs_self (1 - u 0)
  have h4 := neg_abs_le (1 - u 0)
  have h5 := abs_nonneg (1 - u 0)
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_, ?_⟩
  · change -1 ≤ (stdChart u).1 j
    linarith [(abs_le.1 (hz j)).1]
  · change (stdChart u).1 j ≤ 1
    linarith [(abs_le.1 (hz j)).2]
  · change 0 ≤ u 0 - floor (stdChart u).1
    linarith
  · change u 0 - floor (stdChart u).1 ≤ _
    linarith

theorem stdChartInv_mem {p : (Fin m → ℝ) × ℝ} (h2 : p.2 ∈ Icc 0 (2 * (1 - floor p.1))) :
    stdChartInv p ∈ Icc (corner (-1) 0) (corner 1 2) := by
  have h0 : 0 ≤ floor p.1 := le_max_left _ _
  have hn : 2 * ‖p.1‖ - 1 ≤ floor p.1 := le_max_right _ _
  have ht : |1 - (p.2 + floor p.1)| ≤ 1 - floor p.1 :=
    abs_le.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
  refine mem_Icc_corner.2 ⟨⟨add_nonneg h2.1 h0, ?_⟩, fun j ↦ ?_⟩
  · change p.2 + floor p.1 ≤ 2
    linarith [h2.2]
  · refine (abs_narrow_le_iff (δ := |1 - (p.2 + floor p.1)| * 2⁻¹) (by linarith)
      (by positivity)).1 ?_
    rw [stdChartInv, Fin.cons_succ, narrow_widen (by positivity)]
    have := norm_le_pi_norm p.1 j
    rw [Real.norm_eq_abs] at this
    linarith

theorem stdIncl_mem {T : ℝ} (hT : 2 ≤ T) {u : Fin (m + 1) → ℝ}
    (hu : u ∈ Icc (corner (-1) 0) (corner 1 2)) :
    stdIncl u ∈ Icc (corner (-1) 0) (corner 1 T) := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := mem_Icc_corner.1 hu
  have h3 : max 0 (u 0 - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have h4 : 0 ≤ max 0 (u 0 - 1) := le_max_left _ _
  exact mem_Icc_corner.2 ⟨⟨h0, h2.trans hT⟩, fun j ↦
    ((abs_narrow_le_iff (by linarith) (by linarith)).2 (h1 j)).trans (by linarith)⟩

/-- The points of the standard box lie above the graph. -/
theorem floor_flat_le {T : ℝ} {x : Fin (m + 1) → ℝ} (hx : x ∈ Icc (corner (-1) 0) (corner 1 T)) :
    floor (flat x) ≤ x 0 := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := mem_Icc_corner.1 hx
  have h3 : max 0 (1 - x 0) ≤ 1 := max_le zero_le_one (by linarith)
  have h4 : 0 ≤ max 0 (1 - x 0) := le_max_left _ _
  have h5 : 1 - x 0 ≤ max 0 (1 - x 0) := le_max_right _ _
  have hn : ‖flat x‖ ≤ 1 - max 0 (1 - x 0) * 2⁻¹ := (pi_norm_le_iff_of_nonneg (by linarith)).2
    fun j ↦ (abs_narrow_le_iff (by linarith) (by linarith)).2 (h1 j)
  exact max_le h0 (by linarith)

/-- The graph lies in the boundary. -/
theorem eq_zero_or_of_stdChart_snd_eq_zero {u : Fin (m + 1) → ℝ}
    (hu : u ∈ Icc (corner (-1) 0) (corner 1 2)) (h : (stdChart u).2 = 0) :
    u 0 = 0 ∨ u 0 ≤ 1 ∧ ∃ j : Fin m, |u j.succ| = 1 := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := mem_Icc_corner.1 hu
  rcases h0.eq_or_lt with h0 | h0
  · exact .inl h0.symm
  have ht : |1 - u 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn : ‖(stdChart u).1‖ ≤ 1 - |1 - u 0| * 2⁻¹ := (pi_norm_le_iff_of_nonneg (by linarith)).2
    fun j ↦ (abs_narrow_le_iff (by linarith) (by positivity)).2 (h1 j)
  have h3 : u 0 = floor (stdChart u).1 := sub_eq_zero.1 h
  have h4 : u 0 = 2 * ‖(stdChart u).1‖ - 1 := h3.trans (max_eq_right (by
    by_contra! h5
    exact h0.ne' (h3.trans (max_eq_left h5.le))))
  have h5 := le_abs_self (1 - u 0)
  have h6 := abs_nonneg (1 - u 0)
  have h7 : u 0 ≤ 1 := by linarith
  refine .inr ⟨h7, ?_⟩
  by_contra! h8
  have hn' : ‖(stdChart u).1‖ < 1 - |1 - u 0| * 2⁻¹ := (pi_norm_lt_iff (by linarith)).2 fun j ↦
    (abs_narrow_lt_iff (by linarith) (by positivity)).2 ((h1 j).lt_of_ne (h8 j))
  rw [abs_of_nonneg (by linarith)] at hn'
  linarith

/-- The side faces in the fibred part belong to the graph. -/
theorem stdChart_snd_le_zero {u : Fin (m + 1) → ℝ} (hu : u ∈ Icc (corner (-1) 0) (corner 1 2))
    {j : Fin m} (h : |stdIncl u j.succ| = 1) : (stdChart u).2 ≤ 0 := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := mem_Icc_corner.1 hu
  have h3 : max 0 (u 0 - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have h4 : 0 ≤ max 0 (u 0 - 1) := le_max_left _ _
  have h5 : |stdIncl u j.succ| ≤ _ :=
    (abs_narrow_le_iff (δ := max 0 (u 0 - 1) * 2⁻¹) (by linarith) (by linarith)).2 (h1 j)
  have h6 : u 0 ≤ 1 := by linarith [le_max_right 0 (u 0 - 1)]
  rw [stdIncl_of_le h6] at h
  have h7 : ¬|(stdChart u).1 j| < 1 - |1 - u 0| * 2⁻¹ := fun h' ↦
    ((abs_narrow_lt_iff (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity)).1 h').ne h
  have h8 : |(stdChart u).1 j| ≤ ‖(stdChart u).1‖ := norm_le_pi_norm (stdChart u).1 j
  have h9 : 2 * ‖(stdChart u).1‖ - 1 ≤ floor (stdChart u).1 := le_max_right _ _
  change u 0 - floor (stdChart u).1 ≤ 0
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - u 0)] at h7
  linarith [not_lt.1 h7]

section Standard

variable {T : ℝ} (hT : 2 ≤ T)

/-- The half bicollar of the bottom and the lower halves of the side faces of the standard box. -/
def stdBicollar :
    HalfBicollar (box (corner (-1) 0) (corner 1 T) (corner_lt (m := m) (by linarith))) where
  seam := box (-1) 1 fun _ ↦ by norm_num
  height z := 2 * (1 - floor z.1)
  isPL_height := by
    have h : IsPiecewiseAffine fun z : Fin m → ℝ ↦ 2 * (1 - floor z) :=
      ((IsPiecewiseAffine.const 1).sub isPiecewiseAffine_floor).const_mul 2
    exact isPL_of_isPiecewiseAffine (Q := univ) h (mapsTo_univ _ _)
  height_eq_zero z hz := by
    obtain ⟨j, hj⟩ := mem_rim_box_iff.1 hz
    have h1 : floor z.1 ≤ 1 := floor_le_one_iff.2 fun j ↦ abs_le.2 ⟨z.2.1 j, z.2.2 j⟩
    have h2 : ¬floor z.1 < 1 := fun h ↦ (floor_lt_one_iff.1 h j).ne
      ((abs_eq zero_le_one).2 hj.symm)
    rw [h1.eq_of_not_lt h2, sub_self, mul_zero]
  height_pos z hz := by
    refine mul_pos two_pos (sub_pos.2 (floor_lt_one_iff.2 fun j ↦
      (abs_le.2 ⟨z.2.1 j, z.2.2 j⟩).lt_of_ne fun h ↦ hz (mem_rim_box_iff.2 ⟨j, ?_⟩)))
    exact ((abs_eq zero_le_one).1 h).symm
  body := box (corner (-1) 0) (corner 1 2) (corner_lt two_pos)
  incl u := ⟨stdIncl u, stdIncl_mem hT u.2⟩
  isPL_incl := isPL_of_isPiecewiseAffine isPiecewiseAffine_stdIncl fun u hu ↦ stdIncl_mem hT hu
  incl_injective u v h := Subtype.ext (stdIncl_injective (congrArg Subtype.val h))
  proj u := ⟨(stdChart u.1).1, (stdChart_mem u.2).1⟩
  chart := .ofPiecewiseAffine isPiecewiseAffine_stdChart isPiecewiseAffine_stdChartInv
    (fun u hu ↦ ⟨(stdChart_mem hu).1, (stdChart_mem hu).2⟩) (fun p ⟨_, h⟩ ↦ stdChartInv_mem h)
    (fun u _ ↦ stdChartInv_stdChart u) (fun p _ ↦ stdChart_stdChartInv p)
  chart_fst u := rfl
  mem_rim u hu := by
    rw [mem_rim_box_iff, exists_eq_corner_iff]
    exact (eq_zero_or_of_stdChart_snd_eq_zero u.2 hu).imp_right fun h ↦ .inr h.2
  incl_mem_rim u hu := by
    rw [mem_rim_box_iff, exists_eq_corner_iff]
    rcases eq_zero_or_of_stdChart_snd_eq_zero u.2 hu with h | ⟨h, j, hj⟩
    · exact .inl h
    · exact .inr (.inr ⟨j, (congrArg abs (congrFun (stdIncl_of_le h) _)).trans hj⟩)
  eq_of_incl_mem_rim u hu h0 := by
    rw [mem_rim_box_iff, exists_eq_corner_iff] at hu
    have hf := (stdChart_mem u.2).2
    have hf0 : 0 ≤ floor (stdChart u.1).1 := le_max_left _ _
    obtain ⟨⟨ht0, ht2⟩, h1⟩ := mem_Icc_corner.1 u.2
    change u.1 0 - floor (stdChart u.1).1 = 2 * (1 - floor (stdChart u.1).1)
    change u.1 0 - floor (stdChart u.1).1 ∈ _ at hf
    change u.1 0 - floor (stdChart u.1).1 ≠ 0 at h0
    rcases hu with (h : u.1 0 = 0) | (h : u.1 0 = T) | ⟨j, hj⟩
    · exact absurd (by linarith [hf.1]) h0
    · linarith [hf.2]
    · exact absurd ((stdChart_snd_le_zero u.2 hj).antisymm hf.1) h0
  isClosed_top := by
    have hc : IsClosed {x : box (corner (-1) 0) (corner 1 T) (corner_lt (m := m) (by linarith)) |
        2 - floor (flat x.1) ≤ x.1 0} := isClosed_le
      (continuous_const.sub (continuous_floor_flat.comp continuous_subtype_val))
        ((continuous_apply 0).comp continuous_subtype_val)
    convert hc using 1
    ext x
    constructor
    · intro h
      by_contra h'
      replace h' : x.1 0 < 2 - floor (flat x.1) := not_le.1 h'
      have h1 := floor_flat_le x.2
      have h2 := h ⟨stdChartInv (flat x.1, x.1 0 - floor (flat x.1)),
        stdChartInv_mem ⟨sub_nonneg.2 h1, by linarith⟩⟩ (Subtype.ext (stdIncl_stdChartInv x.1))
      change (stdChart _).2 = 2 * (1 - floor (stdChart _).1) at h2
      rw [stdChart_stdChartInv] at h2
      linarith
    · rintro h u rfl
      have hf := (stdChart_mem u.2).2
      change 2 - floor (flat (stdIncl u.1)) ≤ u.1 0 at h
      rw [flat_stdIncl] at h
      change u.1 0 - floor (stdChart u.1).1 ∈ _ at hf
      change u.1 0 - floor (stdChart u.1).1 = 2 * (1 - floor (stdChart u.1).1)
      linarith [hf.2]

variable {x : box (corner (-1) 0) (corner 1 T) (corner_lt (m := m) (by linarith))}

theorem stdBicollar_incl_apply_le (d : (stdBicollar (m := m) hT).body) :
    ((stdBicollar hT).incl d).1 0 ≤ 2 :=
  (mem_Icc_corner.1 d.2).1.2

theorem exists_incl_stdBicollar_eq (hx : x.1 0 ≤ 1) : ∃ d, (stdBicollar hT).incl d = x :=
  ⟨⟨x.1, mem_Icc_corner.2 ⟨⟨(mem_Icc_corner.1 x.2).1.1, by linarith⟩, (mem_Icc_corner.1 x.2).2⟩⟩,
    Subtype.ext (stdIncl_of_le hx)⟩

theorem height_le_two_mul_level_iff (d : (stdBicollar (m := m) hT).body) :
    (stdBicollar hT).height ((stdBicollar hT).proj d) ≤ 2 * (stdBicollar hT).level d ↔
      1 ≤ ((stdBicollar hT).incl d).1 0 := by
  let u : Fin (m + 1) → ℝ := d.1
  change 2 * (1 - floor (stdChart u).1) ≤ 2 * (u 0 - floor (stdChart u).1) ↔ 1 ≤ u 0
  constructor <;> intro <;> linarith

theorem two_mul_level_le_height_iff (d : (stdBicollar (m := m) hT).body) :
    2 * (stdBicollar hT).level d ≤ (stdBicollar hT).height ((stdBicollar hT).proj d) ↔
      ((stdBicollar hT).incl d).1 0 ≤ 1 := by
  let u : Fin (m + 1) → ℝ := d.1
  change 2 * (u 0 - floor (stdChart u).1) ≤ 2 * (1 - floor (stdChart u).1) ↔ u 0 ≤ 1
  constructor <;> intro <;> linarith

theorem mem_range_push_stdBicollar_iff : x ∈ range (stdBicollar hT).push ↔ 1 ≤ x.1 0 := by
  refine (stdBicollar hT).mem_range_push_iff.trans ⟨fun h ↦ ?_, fun h d hd ↦
    (height_le_two_mul_level_iff hT d).2 (hd ▸ h)⟩
  by_contra! hx
  obtain ⟨d, hd⟩ := exists_incl_stdBicollar_eq hT hx.le
  exact hx.not_ge (hd ▸ (height_le_two_mul_level_iff hT d).1 (h d hd))

theorem mem_range_collar_stdBicollar_iff : x ∈ range (stdBicollar hT).collar ↔ x.1 0 ≤ 1 := by
  refine (stdBicollar hT).mem_range_collar_iff.trans ⟨fun ⟨d, hd, h⟩ ↦
    hd ▸ (two_mul_level_le_height_iff hT d).1 h, fun h ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_incl_stdBicollar_eq hT h
  exact ⟨d, hd, (two_mul_level_le_height_iff hT d).2 (hd ▸ h)⟩

theorem push_stdBicollar_of_le (hx : 2 ≤ x.1 0) : (stdBicollar hT).push x = x := by
  by_cases h : x ∈ range (stdBicollar hT).incl
  · obtain ⟨d, rfl⟩ := h
    refine (stdBicollar hT).push_of_eq (((stdBicollar hT).level_mem d).2.antisymm ?_)
    let u : Fin (m + 1) → ℝ := d.1
    have hf : 0 ≤ floor (stdChart u).1 := le_max_left _ _
    change 2 ≤ u 0 at hx
    change 2 * (1 - floor (stdChart u).1) ≤ u 0 - floor (stdChart u).1
    linarith
  · exact (stdBicollar hT).push_of_notMem h

end Standard

/-! ### Boxes -/

section Box

variable {a b : Fin (m + 1) → ℝ} (hab : ∀ l, a l < b l) (i : Fin (m + 1)) {β : ℝ}

/-- A box as a standard box, with the coordinate `i` as the vertical one. -/
def stdHomeo {T : ℝ} (hT : 0 < T) :
    (box (corner (-1) 0) (corner 1 T) (corner_lt hT)).Homeo (box a b hab) :=
  let r : PLHomeo (Icc (corner (-1) 0) (corner 1 T))
      (Icc (corner (-1) 0 ∘ i.cycleRange) (corner 1 T ∘ i.cycleRange)) :=
    .ofAffine (LinearMap.funLeft ℝ ℝ i.cycleRange).toAffineMap
      (LinearMap.funLeft ℝ ℝ i.cycleRange.symm).toAffineMap
      (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
      (fun x hx ↦ ⟨fun _ ↦ hx.1 _, fun _ ↦ hx.2 _⟩)
      (fun x hx ↦ ⟨fun l ↦ by simpa using hx.1 (i.cycleRange.symm l),
        fun l ↦ by simpa using hx.2 (i.cycleRange.symm l)⟩)
      (fun x _ ↦ by ext; simp [LinearMap.funLeft]) (fun x _ ↦ by ext; simp [LinearMap.funLeft])
  r.trans (boxHomeo (fun l ↦ corner_lt hT _) hab)

theorem stdHomeo_apply {T : ℝ} (hT : 0 < T) (u : Icc (corner (-1) 0) (corner 1 T)) :
    (stdHomeo hab i hT u).1 i = a i + T⁻¹ * u.1 0 * (b i - a i) := by
  refine (boxMap_apply _ _ _ _ _ i).trans ?_
  change a i + (corner 1 T (i.cycleRange i) - corner (-1) 0 (i.cycleRange i))⁻¹ *
    (u.1 (i.cycleRange i) - corner (-1) 0 (i.cycleRange i)) * (b i - a i) = _
  simp [corner]

/-- **The half bicollar of a box** for a coordinate `i` and a level `β`: the seam is the part of the
boundary below the level, and pushing moves the box above the level. -/
def boxBicollar (hβ : a i < β) (h2 : 2 * (β - a i) ≤ b i - a i) : HalfBicollar (box a b hab) :=
  (stdBicollar ((le_div_iff₀ (sub_pos.2 hβ)).2 h2)).map
    (stdHomeo hab i (div_pos (sub_pos.2 (hab i)) (sub_pos.2 hβ)))

variable {hab i} {hβ : a i < β} {h2 : 2 * (β - a i) ≤ b i - a i}

theorem stdHomeo_div_apply (hβ : a i < β)
    (u : Icc (corner (-1) 0) (corner 1 ((b i - a i) / (β - a i)))) :
    (stdHomeo hab i (div_pos (sub_pos.2 (hab i)) (sub_pos.2 hβ)) u).1 i =
      a i + u.1 0 * (β - a i) := by
  have := (sub_pos.2 (hab i)).ne'
  rw [stdHomeo_apply]
  field_simp

/-- Pushing moves the box above the level, the part below the level becomes free, and the points
above twice the level are fixed. -/
theorem isAbove_boxBicollar :
    (boxBicollar hab i hβ h2).IsAbove (fun x ↦ x.1 i) β (β + (β - a i)) where
  mem_range_push_iff {x} := by
    obtain ⟨u, rfl⟩ := EquivLike.surjective
      (stdHomeo hab i (div_pos (sub_pos.2 (hab i)) (sub_pos.2 hβ))) x
    refine (HalfBicollar.mem_range_push_map_iff _ _).trans
      ((mem_range_push_stdBicollar_iff _).trans ?_)
    rw [stdHomeo_div_apply hβ]
    have := sub_pos.2 hβ
    constructor <;> intro <;> nlinarith
  mem_range_collar_iff {x} := by
    obtain ⟨u, rfl⟩ := EquivLike.surjective
      (stdHomeo hab i (div_pos (sub_pos.2 (hab i)) (sub_pos.2 hβ))) x
    refine (HalfBicollar.mem_range_collar_map_iff _ _).trans
      ((mem_range_collar_stdBicollar_iff _).trans ?_)
    rw [stdHomeo_div_apply hβ]
    have := sub_pos.2 hβ
    constructor <;> intro <;> nlinarith
  push_eq {x} hx := by
    obtain ⟨u, rfl⟩ := EquivLike.surjective
      (stdHomeo hab i (div_pos (sub_pos.2 (hab i)) (sub_pos.2 hβ))) x
    refine (HalfBicollar.push_map _ _ _).trans (congrArg _ (push_stdBicollar_of_le _ ?_))
    rw [stdHomeo_div_apply hβ] at hx
    have := sub_pos.2 hβ
    nlinarith
  incl_le d := by
    refine (stdHomeo_div_apply hβ _).trans_le ?_
    have := stdBicollar_incl_apply_le ((le_div_iff₀ (sub_pos.2 hβ)).2 h2) d
    have := sub_pos.2 hβ
    nlinarith

end Box

end PLTopology

end
