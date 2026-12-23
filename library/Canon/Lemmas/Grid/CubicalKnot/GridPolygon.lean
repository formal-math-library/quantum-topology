/-
Lemmas only: a grid diagram presents the knot near a join polygon with its orders.
-/
import Canon.Lemmas.Grid.CubicalKnot.JoinPolygon
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.Reparam

/-!
# From the bent join polygon to the curve of the grid

The bent polygon and the standard curve of the grid, started a quarter of a column later, lie
over the same lines, move monotonically along them and are on the same sides of the plane at the
same times.  Hence the straight segment between them consists of simple loops, and a diagram with
one component presents every knot near a join polygon with its orders.

## Main results

* `Grid.Diagram.nearIso_bendSeq_gridCurve`: a quarter turn of the standard knot is near the bent
  polygon in class.
* `Grid.Diagram.presents_toSphere_of_nearIso_joinSeq`: the diagram presents the knot of the join
  polygon.
-/

open Set

open scoped Manifold ContDiff RealInnerProductSpace

namespace Grid

namespace Diagram


variable {n : ℕ}

/-- The difference of two middles. -/
theorem squareMiddle_sub (c d : Fin n) : squareMiddle c - squareMiddle d = ((c : ℕ) : ℝ) - (d : ℕ) := by
  unfold squareMiddle
  ring

/-- Different squares have different middles. -/
theorem squareMiddle_injective : Function.Injective (squareMiddle (n := n)) := fun c d h => by
  unfold squareMiddle at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-- The time `t` of the bent polygon as a parameter of the standard curve. -/
noncomputable def bentParameter (G : Diagram n) (i : Fin n) (t : ℝ) : ℝ :=
  (t + 1) * (Real.pi / Function.minimalPeriod G.next i / 2)

/-- The segment, at the time `a`, from the bent polygon to the standard curve. -/
noncomputable def bentSegment (G : Diagram n) (i : Fin n) (m : ℕ) (a t : ℝ) : EuclideanSpace ℝ
    (Fin 3) :=
  (1 - a) • Diagram.polygonRun (fun r : Fin (m + 1) =>
      bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) t +
    a • G.gridCurve i (bentParameter G i t)

variable (G : Diagram n) (i : Fin n) {m : ℕ}

/-- The parameters of the even part number `2 q`. -/
theorem bentParameter_mem_upper {q : ℤ} {t : ℝ} :
    (t ∈ Icc (4 * (q : ℝ) - 1) (4 * q + 1) →
      bentParameter G i t ∈ Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) ∧
    (t ∈ Ioo (4 * (q : ℝ) - 1) (4 * q + 1) →
      bentParameter G i t ∈ Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) := by
  have he := partLength_pos G i
  unfold bentParameter
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- The parameters of the odd part number `2 q + 1`. -/
theorem bentParameter_mem_lower {q : ℤ} {t : ℝ} :
    (t ∈ Icc (4 * (q : ℝ) + 1) (4 * q + 3) →
      bentParameter G i t ∈ Icc ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) ∧
    (t ∈ Ioo (4 * (q : ℝ) + 1) (4 * q + 3) →
      bentParameter G i t ∈ Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) := by
  have he := partLength_pos G i
  unfold bentParameter
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

variable (hm : (m : ℤ) + 1 = 4 * Function.minimalPeriod G.next i)
include hm

/-- The bent polygon over a column. -/
theorem polygonRun_bendSeq_upper (q : ℤ) {t : ℝ} (ht : t ∈ Icc (4 * (q : ℝ) - 1) (4 * q + 1)) :
    Diagram.polygonRun (fun r : Fin (m + 1) =>
        bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) t =
      !₂[squareMiddle ((G.next ^ q) i),
        squareMiddle (G.X ((G.next ^ q) i)) +
          (squareMiddle (G.O ((G.next ^ q) i)) - squareMiddle (G.X ((G.next ^ q) i))) *
            ((t - (4 * q - 1)) / 2),
        min (t - (4 * q - 1)) (4 * q + 1 - t)] := by
  have hper := hm ▸ periodic_bendSeq G i squareMiddle squareMiddle 1
  obtain ⟨e₀, e₁, -⟩ := bendSeq_eq G i squareMiddle squareMiddle 1 q
  obtain ⟨-, -, -, e₃, -⟩ := bendSeq_eq G i squareMiddle squareMiddle 1 (q - 1)
  rw [sub_add_cancel, ← X_zpow, show 4 * (q - 1) + 3 = 4 * q - 1 by ring] at e₃
  rcases le_total t (4 * (q : ℝ)) with h | h
  · rw [Knot.polygonRun_of_periodic_of_mem hper (4 * q - 1)
      ⟨by push_cast; exact ht.1, by push_cast; linarith⟩, sub_add_cancel, e₀, e₃,
      min_eq_left (by linarith), AffineMap.lineMap_apply_module]
    ext j
    fin_cases j <;> simp <;> ring
  · rw [Knot.polygonRun_of_periodic_of_mem hper (4 * q)
      ⟨by push_cast; exact h, by push_cast; linarith [ht.2]⟩, e₀, e₁,
      min_eq_right (by linarith), AffineMap.lineMap_apply_module]
    ext j
    fin_cases j <;> simp <;> ring

/-- The bent polygon under a row. -/
theorem polygonRun_bendSeq_lower (q : ℤ) {t : ℝ} (ht : t ∈ Icc (4 * (q : ℝ) + 1) (4 * q + 3)) :
    Diagram.polygonRun (fun r : Fin (m + 1) =>
        bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) t =
      !₂[squareMiddle ((G.next ^ q) i) +
          (squareMiddle ((G.next ^ (q + 1)) i) - squareMiddle ((G.next ^ q) i)) *
            ((t - (4 * q + 1)) / 2),
        squareMiddle (G.O ((G.next ^ q) i)),
        -min (t - (4 * q + 1)) (4 * q + 3 - t)] := by
  have hper := hm ▸ periodic_bendSeq G i squareMiddle squareMiddle 1
  obtain ⟨-, e₁, e₂, e₃, -⟩ := bendSeq_eq G i squareMiddle squareMiddle 1 q
  rcases le_total t (4 * (q : ℝ) + 2) with h | h
  · rw [Knot.polygonRun_of_periodic_of_mem hper (4 * q + 1)
      ⟨by push_cast; exact ht.1, by push_cast; linarith⟩,
      show 4 * q + 1 + 1 = 4 * q + 2 by ring, e₁, e₂,
      min_eq_left (by linarith), AffineMap.lineMap_apply_module]
    ext j
    fin_cases j <;> simp <;> ring
  · rw [Knot.polygonRun_of_periodic_of_mem hper (4 * q + 2)
      ⟨by push_cast; exact h, by push_cast; linarith [ht.2]⟩,
      show 4 * q + 2 + 1 = 4 * q + 3 by ring, e₂, e₃,
      min_eq_right (by linarith), AffineMap.lineMap_apply_module]
    ext j
    fin_cases j <;> simp <;> ring

/-- Over a column the segment keeps the first coordinate and the upper side, and its second
coordinate moves monotonically. -/
theorem bentSegment_upper {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (q : ℤ) :
    (∀ t ∈ Icc (4 * (q : ℝ) - 1) (4 * q + 1),
      bentSegment G i m a t 0 = squareMiddle ((G.next ^ q) i)) ∧
    (∀ t ∈ Ioo (4 * (q : ℝ) - 1) (4 * q + 1), 0 < bentSegment G i m a t 2) ∧
    StrictMonoOn (fun t => (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
      bentSegment G i m a t 1) (Icc (4 * (q : ℝ) - 1) (4 * q + 1)) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · simp [bentSegment, polygonRun_bendSeq_upper G i hm q ht,
      gridCurve_apply_zero G i q ((bentParameter_mem_upper G i).1 ht), squareMiddle]
    ring
  · have h1 : 0 < min (t - (4 * q - 1)) (4 * q + 1 - t) :=
      lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have h2 := gridCurve_apply_two_pos G i q ((bentParameter_mem_upper G i).2 ht)
    simp [bentSegment, polygonRun_bendSeq_upper G i hm q (Ioo_subset_Icc_self ht)]
    rcases ha1.eq_or_lt with rfl | ha1'
    · simpa using h2
    · linarith [mul_pos (sub_pos.2 ha1') h1, mul_nonneg ha0 h2.le]
  · set σ := ((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ) with hσ
    have hσ0 : σ ≠ 0 := by
      rw [hσ, sub_ne_zero, ne_eq, Nat.cast_inj]
      exact fun h => G.O_ne_X _ (Fin.ext h)
    have hg : StrictMonoOn (fun s => σ * G.gridCurve i s 1)
        (Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
          ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_const.mul (continuous_coord (contDiff_gridCurve G i).continuous 1).continuousOn)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [deriv_const_mul_field]
      exact gridCurve_deriv_one_pos G i q hx
    have h2 := hg ((bentParameter_mem_upper G i).1 hs) ((bentParameter_mem_upper G i).1 ht)
      (mul_lt_mul_of_pos_right (by linarith) (half_pos (partLength_pos G i)))
    have hd := squareMiddle_sub (G.O ((G.next ^ q) i)) (G.X ((G.next ^ q) i))
    simp [bentSegment, polygonRun_bendSeq_upper G i hm q hs, polygonRun_bendSeq_upper G i hm q ht,
      hd, ← hσ] at h2 ⊢
    have h1 : σ * σ * ((s - (4 * q - 1)) / 2) < σ * σ * ((t - (4 * q - 1)) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_self_pos.2 hσ0)
    rcases ha1.eq_or_lt with rfl | ha1'
    · linarith
    · linarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 ha1'), mul_le_mul_of_nonneg_left h2.le ha0]

/-- Under a row the segment keeps the second coordinate and the lower side, and its first
coordinate moves monotonically. -/
theorem bentSegment_lower {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (q : ℤ) :
    (∀ t ∈ Icc (4 * (q : ℝ) + 1) (4 * q + 3),
      bentSegment G i m a t 1 = squareMiddle (G.O ((G.next ^ q) i))) ∧
    (∀ t ∈ Ioo (4 * (q : ℝ) + 1) (4 * q + 3), bentSegment G i m a t 2 < 0) ∧
    StrictMonoOn (fun t => ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
      bentSegment G i m a t 0) (Icc (4 * (q : ℝ) + 1) (4 * q + 3)) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun s hs t ht hst => ?_⟩
  · simp [bentSegment, polygonRun_bendSeq_lower G i hm q ht,
      gridCurve_apply_one G i q ((bentParameter_mem_lower G i).1 ht), squareMiddle]
    ring
  · have h1 : 0 < min (t - (4 * q + 1)) (4 * q + 3 - t) :=
      lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have h2 := gridCurve_apply_two_neg G i q ((bentParameter_mem_lower G i).2 ht)
    simp [bentSegment, polygonRun_bendSeq_lower G i hm q (Ioo_subset_Icc_self ht)]
    rcases ha1.eq_or_lt with rfl | ha1'
    · simpa using h2
    · linarith [mul_pos (sub_pos.2 ha1') h1, mul_nonpos_of_nonneg_of_nonpos ha0 h2.le]
  · set σ := (((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ) with hσ
    have hσ0 : σ ≠ 0 := by
      rw [hσ, sub_ne_zero, ne_eq, Nat.cast_inj]
      exact fun h => zpow_add_one_ne G q i (Fin.ext h)
    have hg : StrictMonoOn (fun s => σ * G.gridCurve i s 0)
        (Icc ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
          ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_const.mul (continuous_coord (contDiff_gridCurve G i).continuous 0).continuousOn)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [deriv_const_mul_field]
      exact gridCurve_deriv_zero_pos G i q hx
    have h2 := hg ((bentParameter_mem_lower G i).1 hs) ((bentParameter_mem_lower G i).1 ht)
      (mul_lt_mul_of_pos_right (by linarith) (half_pos (partLength_pos G i)))
    have hd := squareMiddle_sub ((G.next ^ (q + 1)) i) ((G.next ^ q) i)
    simp [bentSegment, polygonRun_bendSeq_lower G i hm q hs, polygonRun_bendSeq_lower G i hm q ht,
      hd, ← hσ] at h2 ⊢
    have h1 : σ * σ * ((s - (4 * q + 1)) / 2) < σ * σ * ((t - (4 * q + 1)) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_self_pos.2 hσ0)
    rcases ha1.eq_or_lt with rfl | ha1'
    · linarith
    · linarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 ha1'), mul_le_mul_of_nonneg_left h2.le ha0]

/-- The segment passes through the middles of the marked squares, in the plane. -/
theorem bentSegment_square (a : ℝ) (q : ℤ) :
    bentSegment G i m a (4 * q - 1) =
        !₂[squareMiddle ((G.next ^ q) i), squareMiddle (G.X ((G.next ^ q) i)), 0] ∧
      bentSegment G i m a (4 * q + 1) =
        !₂[squareMiddle ((G.next ^ q) i), squareMiddle (G.O ((G.next ^ q) i)), 0] := by
  have hc := (contDiff_gridCurve G i).continuous
  obtain ⟨x₀, y₀⟩ := (isGridCurve_gridCurve G i).apply_even q
  have z₀ := (isGridCurve_gridCurve G i).apply_two_even hc q
  obtain ⟨x₁, y₁⟩ := (isGridCurve_gridCurve G i).apply_odd q
  have z₁ := (isGridCurve_gridCurve G i).apply_two_odd hc q
  have e₀ : bentParameter G i (4 * q - 1) = 2 * q * (Real.pi / Function.minimalPeriod G.next i) := by
    unfold bentParameter
    ring
  have e₁ : bentParameter G i (4 * q + 1) =
      (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i) := by
    unfold bentParameter
    ring
  constructor
  · ext j
    fin_cases j <;> simp [bentSegment, e₀, x₀, y₀, z₀, squareMiddle,
      polygonRun_bendSeq_upper G i hm q (left_mem_Icc.2 (by linarith))] <;> ring
  · ext j
    fin_cases j <;> simp [bentSegment, e₁, x₁, y₁, z₁, squareMiddle,
      polygonRun_bendSeq_upper G i hm q (right_mem_Icc.2 (by linarith))] <;> ring

omit hm in
/-- Whole turns of a component in bent times. -/
theorem exists_int_of_zpow_eq {q q' : ℤ} (h : (G.next ^ q) i = (G.next ^ q') i) :
    ∃ z : ℤ, (4 * q : ℝ) - 4 * q' = z * (4 * (Function.minimalPeriod G.next i : ℝ)) := by
  obtain ⟨z, hz⟩ := (zpow_apply_eq_iff G.next i q q').1 h
  refine ⟨z, ?_⟩
  have : ((q : ℝ) - q') = (Function.minimalPeriod G.next i : ℝ) * z := by exact_mod_cast hz
  linarith

/-- The segment closes up after a whole turn. -/
theorem periodic_bentSegment (a : ℝ) :
    Function.Periodic (bentSegment G i m a) (4 * (Function.minimalPeriod G.next i : ℝ)) := by
  intro t
  have hm' : (m : ℝ) + 1 = 4 * (Function.minimalPeriod G.next i : ℝ) := by exact_mod_cast hm
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have e : bentParameter G i (t + 4 * Function.minimalPeriod G.next i) =
      bentParameter G i t + 2 * Real.pi := by
    unfold bentParameter
    field_simp
    ring
  unfold bentSegment
  rw [e, periodic_gridCurve G i (bentParameter G i t), ← hm', Diagram.polygonRun_periodic]

/-- **The segment consists of simple loops.** -/
theorem bentSegment_eq {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : bentSegment G i m a t = bentSegment G i m a t') :
    ∃ z : ℤ, t - t' = z * (4 * (Function.minimalPeriod G.next i : ℝ)) := by
  have split : ∀ t : ℝ, ∃ q : ℤ, t = 4 * q - 1 ∨ t ∈ Ioo (4 * (q : ℝ) - 1) (4 * q + 1) ∨
      t = 4 * q + 1 ∨ t ∈ Ioo (4 * (q : ℝ) + 1) (4 * q + 3) := by
    intro t
    refine ⟨⌊(t + 1) / 4⌋, ?_⟩
    have h1 := Int.floor_le ((t + 1) / 4)
    have h2 := Int.lt_floor_add_one ((t + 1) / 4)
    rcases lt_trichotomy t (4 * (⌊(t + 1) / 4⌋ : ℝ) + 1) with h3 | h3 | h3
    · rcases (show 4 * (⌊(t + 1) / 4⌋ : ℝ) - 1 ≤ t by linarith).eq_or_lt with h4 | h4
      · exact Or.inl h4.symm
      · exact Or.inr (Or.inl ⟨h4, h3⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨h3, by linarith⟩))
  have inj : ∀ {u v : Fin n}, squareMiddle u = squareMiddle v → u = v :=
    fun e => squareMiddle_injective e
  obtain ⟨q, hq⟩ := split t
  obtain ⟨q', hq'⟩ := split t'
  obtain ⟨hx, hz, hy⟩ := bentSegment_upper G i hm ha q
  obtain ⟨hy', hz', hx'⟩ := bentSegment_lower G i hm ha q
  obtain ⟨kx, kz, -⟩ := bentSegment_upper G i hm ha q'
  obtain ⟨ky', kz', -⟩ := bentSegment_lower G i hm ha q'
  obtain ⟨eX, eO⟩ := bentSegment_square G i hm a q
  obtain ⟨fX, fO⟩ := bentSegment_square G i hm a q'
  have hz₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  have hx₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have hy₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  rcases hq with rfl | hq | rfl | hq <;> rcases hq' with rfl | hq' | rfl | hq'
  · rw [eX, fX] at hx₀
    obtain ⟨z, hz⟩ := exists_int_of_zpow_eq G i (inj (by simpa using hx₀))
    exact ⟨z, by linarith⟩
  · have := kz t' hq'
    simp [eX] at hz₀
    linarith
  · rw [eX, fO] at hx₀ hy₀
    have e := inj (show squareMiddle ((G.next ^ q) i) = squareMiddle ((G.next ^ q') i) by
      simpa using hx₀)
    rw [e] at hy₀
    exact absurd (inj (by simpa using hy₀)).symm (G.O_ne_X _)
  · have := kz' t' hq'
    simp [eX] at hz₀
    linarith
  · have := hz t hq
    simp [fX] at hz₀
    linarith
  · have e₁ := hx t (Ioo_subset_Icc_self hq)
    have e₂ := kx t' (Ioo_subset_Icc_self hq')
    obtain ⟨z, hz⟩ := exists_int_of_zpow_eq G i (inj (e₁.symm.trans (hx₀.trans e₂)))
    have hmem : t' + z * (4 * (Function.minimalPeriod G.next i : ℝ)) ∈
        Icc (4 * (q : ℝ) - 1) (4 * q + 1) := ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    refine ⟨z, ?_⟩
    have hp := (periodic_bentSegment G i hm a).int_mul z t'
    have := hy.injOn (Ioo_subset_Icc_self hq) hmem (by simp only [hp, ← h])
    linarith
  · have := hz t hq
    simp [fO] at hz₀
    linarith
  · linarith [hz t hq, kz' t' hq', hz₀]
  · rw [eO, fX] at hx₀ hy₀
    have e := inj (show squareMiddle ((G.next ^ q) i) = squareMiddle ((G.next ^ q') i) by
      simpa using hx₀)
    rw [e] at hy₀
    exact absurd (inj (by simpa using hy₀)) (G.O_ne_X _)
  · have := kz t' hq'
    simp [eO] at hz₀
    linarith
  · rw [eO, fO] at hx₀
    obtain ⟨z, hz⟩ := exists_int_of_zpow_eq G i (inj (by simpa using hx₀))
    exact ⟨z, by linarith⟩
  · have := kz' t' hq'
    simp [eO] at hz₀
    linarith
  · have := hz' t hq
    simp [fX] at hz₀
    linarith
  · linarith [hz' t hq, kz t' hq', hz₀]
  · have := hz' t hq
    simp [fO] at hz₀
    linarith
  · have e₁ := hy' t (Ioo_subset_Icc_self hq)
    have e₂ := ky' t' (Ioo_subset_Icc_self hq')
    obtain ⟨z, hz⟩ := exists_int_of_zpow_eq G i
      (G.O.injective (inj (e₁.symm.trans (hy₀.trans e₂))))
    have hmem : t' + z * (4 * (Function.minimalPeriod G.next i : ℝ)) ∈
        Icc (4 * (q : ℝ) + 1) (4 * q + 3) := ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    refine ⟨z, ?_⟩
    have hp := (periodic_bentSegment G i hm a).int_mul z t'
    have := hx'.injOn (Ioo_subset_Icc_self hq) hmem (by simp only [hp, ← h])
    linarith

/-- Near every parameter one direction serves the bent polygon and the standard curve. -/
theorem exists_direction_bendSeq (x : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ∃ μ > 0, ∃ r > 0,
      Knot.MonoRate (Diagram.polygonLoop fun r : Fin (m + 1) =>
        bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) w μ (x - r) (x + r) ∧
      0 < ⟪deriv (G.gridCurve i) (x + Real.pi / Function.minimalPeriod G.next i / 2), w⟫ := by
  have hper := hm ▸ periodic_bendSeq G i squareMiddle squareMiddle 1
  have hm' : (m : ℝ) + 1 = 4 * (Function.minimalPeriod G.next i : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < Function.minimalPeriod G.next i := Nat.cast_pos.2 (minimalPeriod_pos G.next i)
  set t := x * ((m : ℝ) + 1) / (2 * Real.pi) with ht
  have hxt : Diagram.polygonAngle m t = x := Diagram.polygonAngle_mul_div m x
  have hs : x + Real.pi / Function.minimalPeriod G.next i / 2 = bentParameter G i t := by
    rw [← hxt, bentParameter, Diagram.polygonAngle, hm']
    field_simp
    ring
  rw [hs]
  have hd := (contDiff_gridCurve G i).differentiable (by simp) (bentParameter G i t)
  -- enough: a coordinate that grows along two edges around the time and along the curve
  suffices ∃ (j : ℤ) (k : Fin 3) (σ : ℝ), (j : ℝ) < t ∧ t < j + 2 ∧
      0 < σ * (bendSeq G i squareMiddle squareMiddle 1 (j + 1) k -
        bendSeq G i squareMiddle squareMiddle 1 j k) ∧
      0 < σ * (bendSeq G i squareMiddle squareMiddle 1 (j + 2) k -
        bendSeq G i squareMiddle squareMiddle 1 (j + 1) k) ∧
      0 < σ * deriv (fun s => G.gridCurve i s k) (bentParameter G i t) by
    obtain ⟨j, k, σ, hj, hj', h₁, h₂, h₃⟩ := this
    obtain ⟨μ, hμ, hmono⟩ := Knot.exists_monoRate_polygonLoop_pair hper j
      (w := EuclideanSpace.single k σ) (by simpa [EuclideanSpace.inner_single_right] using h₁)
      (by simpa [EuclideanSpace.inner_single_right] using h₂)
    have l₁ := Diagram.polygonAngle_strictMono m hj
    have l₂ := Diagram.polygonAngle_strictMono m hj'
    rw [hxt] at l₁ l₂
    refine ⟨EuclideanSpace.single k σ, μ, hμ, min (x - Diagram.polygonAngle m j)
      (Diagram.polygonAngle m (j + 2) - x), lt_min (by linarith) (by linarith),
      hmono.mono ?_ ?_, ?_⟩
    · linarith [min_le_left (x - Diagram.polygonAngle m j) (Diagram.polygonAngle m (j + 2) - x)]
    · linarith [min_le_right (x - Diagram.polygonAngle m j) (Diagram.polygonAngle m (j + 2) - x)]
    · simpa [EuclideanSpace.inner_single_right, deriv_euclidean_apply hd] using h₃
  have hcos : ∀ k : ℤ, bentParameter G i t = k * (Real.pi / Function.minimalPeriod G.next i) →
      deriv (fun s => G.gridCurve i s 2) (bentParameter G i t) =
        Function.minimalPeriod G.next i * (-1 : ℝ) ^ k := by
    intro k hk
    rw [hk, (hasDerivAt_gridCurve_two G i _).deriv]
    congr 1
    rw [show (Function.minimalPeriod G.next i : ℝ) * (k * (Real.pi / Function.minimalPeriod G.next i))
      = k * Real.pi by field_simp, Real.cos_int_mul_pi]
  set q := ⌊(t + 1) / 4⌋ with hq
  have hq1 := Int.floor_le ((t + 1) / 4)
  have hq2 := Int.lt_floor_add_one ((t + 1) / 4)
  rw [← hq] at hq1 hq2
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := bendSeq_eq G i squareMiddle squareMiddle 1 q
  obtain ⟨-, -, g₂, g₃, g₄⟩ := bendSeq_eq G i squareMiddle squareMiddle 1 (q - 1)
  rw [sub_add_cancel] at g₂ g₃ g₄
  rw [← X_zpow] at g₃ g₄
  rw [show 4 * (q - 1) + 2 = 4 * q - 2 by ring] at g₂
  rw [show 4 * (q - 1) + 3 = 4 * q - 1 by ring] at g₃
  rcases lt_trichotomy t (4 * (q : ℝ) + 1) with h | h | h
  · rcases (show 4 * (q : ℝ) - 1 ≤ t by linarith).eq_or_lt with h' | h'
    · -- at an `X`
      refine ⟨4 * q - 2, 2, 1, by push_cast; linarith, by push_cast; linarith, ?_, ?_, ?_⟩
      · simp [show 4 * q - 2 + 1 = 4 * q - 1 by ring, g₂, g₃]
      · simp [show 4 * q - 2 + 1 = 4 * q - 1 by ring, show 4 * q - 2 + 2 = 4 * q by ring, g₃, e₀]
      · rw [hcos (2 * q) (by rw [← h', bentParameter]; push_cast; ring),
          Even.neg_one_zpow ⟨q, by ring⟩]
        simpa using hp
    · -- over a column
      have hσ : ((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ) ≠ 0 := by
        rw [sub_ne_zero, ne_eq, Nat.cast_inj]
        exact fun h => G.O_ne_X _ (Fin.ext h)
      refine ⟨4 * q - 1, 1, ((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ),
        by push_cast; linarith, by push_cast; linarith, ?_, ?_,
        gridCurve_deriv_one_pos G i q ((bentParameter_mem_upper G i).2 ⟨h', h⟩)⟩
      · simp [g₃, e₀, squareMiddle]
        linarith [mul_self_pos.2 hσ]
      · simp [show 4 * q - 1 + 2 = 4 * q + 1 by ring, e₀, e₁, squareMiddle]
        linarith [mul_self_pos.2 hσ]
  · -- at an `O`
    refine ⟨4 * q, 2, -1, by push_cast; linarith, by push_cast; linarith, ?_, ?_, ?_⟩
    · simp [e₀, e₁]
    · simp [e₁, e₂]
    · rw [hcos (2 * q + 1) (by rw [h, bentParameter]; push_cast; ring),
        Odd.neg_one_zpow ⟨q, by ring⟩]
      simpa using hp
  · -- under a row
    have hσ : (((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, Nat.cast_inj]
      exact fun h => zpow_add_one_ne G q i (Fin.ext h)
    refine ⟨4 * q + 1, 0, (((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ),
      by push_cast; linarith, by push_cast; linarith, ?_, ?_,
      gridCurve_deriv_zero_pos G i q ((bentParameter_mem_lower G i).2 ⟨h, by linarith⟩)⟩
    · simp [show 4 * q + 1 + 1 = 4 * q + 2 by ring, e₁, e₂, squareMiddle]
      linarith [mul_self_pos.2 hσ]
    · simp [show 4 * q + 1 + 1 = 4 * q + 2 by ring, show 4 * q + 1 + 2 = 4 * q + 3 by ring, e₂, e₃,
        squareMiddle]
      linarith [mul_self_pos.2 hσ]

/-- **The standard knot is in the class of the bent polygon.** -/
theorem nearIso_bendSeq_gridCurve
    {K : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ θ, K 0 θ = G.gridCurve i (θ + Real.pi / Function.minimalPeriod G.next i / 2)) :
    Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r : Fin (m + 1) =>
      bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) K := by
  have hm' : (m : ℝ) + 1 = 4 * (Function.minimalPeriod G.next i : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < Function.minimalPeriod G.next i := Nat.cast_pos.2 (minimalPeriod_pos G.next i)
  have e : ∀ a θ, (1 - a) • Diagram.polygonLoop (fun r : Fin (m + 1) =>
        bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) θ + a • K 0 θ =
      bentSegment G i m a (θ * ((m : ℝ) + 1) / (2 * Real.pi)) := fun a θ => by
    rw [bentSegment, hK]
    congr 3
    rw [bentParameter, hm']
    field_simp
    ring
  refine Knot.nearIso_polygonLoop_of_segment (fun a ha s t h => ?_) (fun x => ?_)
  · rw [e, e] at h
    obtain ⟨z, hz⟩ := bentSegment_eq G i hm ha h
    refine ⟨z, ?_⟩
    rw [← hm', div_sub_div_same, div_eq_iff Real.two_pi_pos.ne'] at hz
    exact mul_right_cancel₀ (show (m : ℝ) + 1 ≠ 0 by positivity) (by linarith)
  · obtain ⟨w, μ, hμ, r, hr, h₁, h₂⟩ := exists_direction_bendSeq G i hm x
    refine ⟨w, μ, hμ, r, hr, h₁, ?_⟩
    rw [funext hK, deriv_comp_add_const]
    exact h₂

omit hm in
/-- **A grid diagram with one component presents the knot of a join polygon** with increasing
positions of its columns and of its rows. -/
theorem presents_toSphere_of_nearIso_joinSeq (hone : ∀ c, G.next.SameCycle i c)
    {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (hm : (m : ℤ) + 1 = 2 * Function.minimalPeriod G.next i)
    {L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r : Fin (m + 1) =>
      joinSeq G i a b ((r : ℕ) : ℤ)) L) :
    G.Presents L.toSphere := by
  have hm₂ : ((2 * m + 1 : ℕ) : ℤ) + 1 = 4 * Function.minimalPeriod G.next i := by
    push_cast
    linarith
  have hL' := (nearIso_joinSeq_iff_bendSeq G i ha hb hm hm₂).1 hL
  have hstart : Function.Bijective (G.comp ∘ fun _ : Fin 1 => i) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun C => ?_⟩
    obtain ⟨c, rfl⟩ := G.comp_surjective C
    exact ⟨0, G.comp_eq_comp_iff.2 (hone c)⟩
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) / 2 with he
  set K := (G.gridLink (fun _ => i) hstart.1).reparam (fun _ θ => θ + e)
    (fun _ => contDiff_id.add contDiff_const)
    (fun _ θ => by rw [deriv_add_const, deriv_id'']; exact one_pos) (fun _ θ => by ring) with hK
  have hKL : K.IsotopicB L :=
    Knot.isotopic_of_nearIso_polygonLoop
      (injOn_bendSeq G i squareMiddle_injective squareMiddle_injective ⟨zero_le_one, le_rfl⟩ hm₂)
      (nearIso_bendSeq_gridCurve G i hm₂ fun θ => rfl) hL'
  exact ((presentsAt_toSphere hstart (isGridCurve_gridLink G _ hstart.1)).of_isotopic
    ((Knot.Link.isotopic_reparam _ _ _ _ _).trans hKL).toSphere).presents

end Diagram

end Grid
