/-
The Betti numbers of a window of a surgery cone in high degrees.
-/
import Canon.Lemmas.KnotFloer.PlusCone.WindowParts

/-!
# Counting the classes of a window

Let the shifts of a window be `2 σ`.  In a high even degree `2 R` the boundaries of the window are
those of its copies, since the classes of `B⁺` have even degree.  So the alternating sum of the
Betti numbers up to `2 R` is that of the copies, and only one parity occurs above: for the step
`1` the tower classes of the `B⁺` are hit, for the step `-1` those of the `A⁺` are no cycles.

## Main results

* `KnotFloer.PlusCone.sum_gradedBetti_window`: the alternating sum.
* `KnotFloer.PlusCone.gradedBetti_window_odd`, `gradedBetti_window_even`: the empty parities.
-/

noncomputable section

open Finsupp Module FloerAnalysis.ConeTails

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) {s : ℤ → ℤ} {step M N : ℤ}
  {σ : ℤ → ℤ} {b : ℤ → (bComplex C).Chain}

/-- The labels of both kinds of copies of a window. -/
abbrev winLabels (step M N : ℤ) : Finset ℤ :=
  Finset.Ico M N ∪ Finset.Ico (M + step) N

/-- The degree `d` is above the bound for all copies of a window with half shifts `σ`. -/
def IsHighDegree (C : KnotComplex G) (s σ : ℤ → ℤ) (step M N K d : ℤ) : Prop :=
  IsDegreeBound C K ∧ ∀ n ∈ winLabels step M N, K + 2 * max 0 (s n) + 3 ≤ d - 2 * σ n

/-- The degree `L` is below all the basis elements of a window with half shifts `σ`. -/
def IsLowDegree (C : KnotComplex G) (s σ : ℤ → ℤ) (step M N L : ℤ) : Prop :=
  ∀ n ∈ winLabels step M N, L - 2 * σ n + 1 ≤ 0 ∧
    (∀ p, L - 2 * σ n + 1 ≤ (aTower C (s n)).gr p) ∧
    (∀ p, L - 2 * σ n + 1 ≤ (columnTower C).gr p) ∧
    (∀ x, L - 2 * σ n + 1 ≤ C.maslov x + 2 * min 0 (s n - C.alexander x)) ∧
    ∀ x, L - 2 * σ n + 1 ≤ C.maslov x + 2 * 0

variable (C s σ step M N) in
/-- Bounds on both sides exist. -/
theorem exists_isLowDegree_isHighDegree :
    ∃ L K D, IsLowDegree C s σ step M N L ∧ ∀ d ≥ D, IsHighDegree C s σ step M N K d := by
  obtain ⟨K, hK⟩ := exists_degreeBound C
  choose L₀ h0 h1 h2 h3 h4 using fun n => exists_chainBound (C := C) (s n)
  obtain ⟨L, hL⟩ := ((winLabels step M N).finite_toSet.image fun n => L₀ n + 2 * σ n).bddBelow
  obtain ⟨D, hD⟩ := ((winLabels step M N).finite_toSet.image
    fun n => K + 2 * max 0 (s n) + 3 + 2 * σ n).bddAbove
  refine ⟨L - 1, K, D, fun n hn => ?_, fun d hd => ⟨hK, fun n hn => ?_⟩⟩
  · have h : L ≤ L₀ n + 2 * σ n := hL ⟨n, hn, rfl⟩
    have := h0 n
    refine ⟨by omega, fun p => ?_, fun p => ?_, fun x => ?_, fun x => ?_⟩
    · have := h1 n p
      omega
    · have := h2 n p
      omega
    · have := h3 n x
      omega
    · have := h4 n x
      omega
  · have h : K + 2 * max 0 (s n) + 3 + 2 * σ n ≤ D := hD ⟨n, hn, rfl⟩
    omega

/-- An included chain of `B⁺` with a label outside the window is zero. -/
theorem winInclB_eq_zero {n : ℤ} (hn : n ∉ Finset.Ico (M + step) N) (v : (bComplex C).Chain) :
    winInclB (s := s) (step := step) (M := M) (N := N) n v = 0 :=
  win_ext (fun m hm => by rw [winA_winInclB hm, map_zero]) fun m hm => by
    rw [winB_winInclB_ne hm (fun h : n = m => hn (h ▸ hm)), map_zero]

/-- The differential of the window on a copy of `A⁺`. -/
theorem winD_winInclA {n : ℤ} (hn : n ∈ Finset.Ico M N) (v : (aComplex C (s n)).Chain) :
    winD hC (winInclA (step := step) (M := M) (N := N) n v) =
      winInclA n ((aTower C (s n)).d v) + winInclB n ((verticalMap C (s n)).1 v) +
        winInclB (n + step) ((horizontalMap C (s n) hC).1 v) := by
  classical
  show windowRestrict _ (coneDifferential C hC s step
    (windowExtend _ (windowRestrict _ (coneInclA C s n v)))) = _
  rw [windowExtend_restrict fun x hx => ?_, coneDifferential_inclA, map_add, map_add]
  · rfl
  · refine mapDomain_of_notMem_range _ _ ?_
    rintro ⟨p, rfl⟩
    exact hx (show M ≤ n ∧ n < N from Finset.mem_Ico.1 hn)

/-- The differential of the window on a copy of `B⁺`. -/
theorem winD_winInclB (n : ℤ) (v : (bComplex C).Chain) :
    winD hC (winInclB (s := s) (step := step) (M := M) (N := N) n v) =
      winInclB n ((columnTower C).d v) := by
  classical
  by_cases hn : n ∈ Finset.Ico (M + step) N
  · show windowRestrict _ (coneDifferential C hC s step
      (windowExtend _ (windowRestrict _ (coneInclB C s n v)))) = _
    rw [windowExtend_restrict fun x hx => ?_, coneDifferential_inclB]
    · rfl
    · refine mapDomain_of_notMem_range _ _ ?_
      rintro ⟨p, rfl⟩
      exact hx (show M + step ≤ n ∧ n < N from Finset.mem_Ico.1 hn)
  · rw [winInclB_eq_zero hn, winInclB_eq_zero hn, map_zero]

/-- The boundaries of one degree of the window. -/
abbrev winBoundaries (C : KnotComplex G) (hC : HasFlipEquivalence C) (s σ : ℤ → ℤ) (step M N k : ℤ) :
    Submodule (ZMod 2) (WinChain C s step M N) :=
  gradedBoundaries (winD hC) (winGrading C s step M N fun n => 2 * σ n) k

/-- An included boundary of `B⁺` is a boundary of the window. -/
theorem winInclB_mem_winBoundaries {k n j : ℤ} (hj : j + 2 * σ n - 1 = k)
    {v : (bComplex C).Chain} (hv : v ∈ (columnTower C).deg j)
    (h : v ∈ LinearMap.range (columnTower C).d) :
    winInclB n v ∈ winBoundaries C hC s σ step M N k := by
  obtain ⟨w, hw, rfl⟩ := (columnTower C).exists_preimage_deg hv h
  exact ⟨winInclB n w, winInclB_mem_deg hw (by omega), winD_winInclB hC n w⟩

variable (hσ : ∀ n, σ (n + step) = σ n + s n)
include hσ

/-- The image by `h` of a cycle in a copy has the degree of the next copy. -/
theorem horizontal_mem_deg {k n : ℤ} {v : (aComplex C (s n)).Chain}
    (hv : v ∈ (aTower C (s n)).deg (k - 2 * σ n)) :
    (horizontalMap C (s n) hC).1 v ∈ (columnTower C).deg (k - 2 * σ (n + step)) := by
  convert apply_mem_supported (isChainMap_horizontal hC).hom hv using 4
  rw [hσ]
  ring

/-- The differential of the window has degree `-1`. -/
theorem winD_homogeneous :
    IsHomogeneous (winGrading C s step M N fun n => 2 * σ n)
      (winGrading C s step M N fun n => 2 * σ n) (-1) (winD hC) :=
  isHomogeneous_windowEnd (isHomogeneous_shiftGrading hC fun n => by rw [hσ]; ring)

/-- In even degree the boundaries of the window are those of its copies. -/
theorem finrank_winBoundaries (hb : (columnTower C).IsSphereSeq b) (R : ℤ) :
    finrank (ZMod 2) (winBoundaries C hC s σ step M N (2 * R)) =
      ∑ n ∈ Finset.Ico M N,
          finrank (ZMod 2) (gradedBoundaries (aTower C (s n)).d (aTower C (s n)).gr
            (2 * R - 2 * σ n)) +
        ∑ n ∈ Finset.Ico (M + step) N,
          finrank (ZMod 2) (gradedBoundaries (columnTower C).d (columnTower C).gr
            (2 * R + 1 - 2 * σ n)) := by
  have hfinA : ∀ n j, Module.Finite (ZMod 2) (gradedBoundaries (aTower C (s n)).d
      (aTower C (s n)).gr j) := fun n j =>
    have := finite_gradedChains (gr := (aTower C (s n)).gr) (finite_setOf_infinityGrading _ (j + 1))
    Module.Finite.map _ _
  have hfinB : ∀ j, Module.Finite (ZMod 2) (gradedBoundaries (columnTower C).d
      (columnTower C).gr j) := fun j =>
    have := finite_gradedChains (gr := (columnTower C).gr) (finite_setOf_infinityGrading _ (j + 1))
    Module.Finite.map _ _
  have hfinT : Module.Finite (ZMod 2) (winBoundaries C hC s σ step M N (2 * R)) :=
    have := finite_gradedChains
      (finite_winGrading (C := C) (s := s) (step := step) (M := M) (N := N)
        (sh := fun n => 2 * σ n) (2 * R + 1))
    Module.Finite.map _ _
  refine finrank_of_parts _ _ (fun n => gradedBoundaries (columnTower C).d (columnTower C).gr
    (2 * R + 1 - 2 * σ n)) ?_ ?_ ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩ n hn
    refine ⟨winA n w, ?_, (winA_differential hC hn w).symm⟩
    rw [show 2 * R - 2 * σ n + 1 = 2 * R + 1 - 2 * σ n by ring]
    exact winA_mem_deg hw n
  · rintro n hn _ ⟨v, hv, rfl⟩
    refine ⟨_, ⟨winInclA n v, winInclA_mem_deg hv (by ring), rfl⟩, ?_, fun m hm hne => ?_⟩
    · rw [winA_differential hC hn, winA_winInclA hn]
    · rw [winA_differential hC hm, winA_winInclA_ne hm (Ne.symm hne), map_zero]
  · rintro _ ⟨w, hw, rfl⟩ hA m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + step := ⟨m - step, by ring⟩
    have hcyc : ∀ n, (aTower C (s n)).d (winA n w) = 0 := fun n => by
      by_cases hn : n ∈ Finset.Ico M N
      · rw [← winA_differential hC hn, hA n hn]
      · rw [winA_eq_zero hn, map_zero]
    have hdegA : ∀ n, winA n w ∈ (aTower C (s n)).deg (2 * R + 1 - 2 * σ n) := fun n =>
      winA_mem_deg hw n
    have hodd : ∀ v, ∀ j, v ∈ (columnTower C).deg (2 * j + 1) → (columnTower C).d v = 0 →
        v ∈ LinearMap.range (columnTower C).d := fun v j hv hd => by
      rcases hb.span _ v hv hd with h | ⟨i, hi, -⟩
      · exact h
      · omega
    have hdw : winD hC w ∈ gradedChains (winGrading C s step M N fun n => 2 * σ n) (2 * R) := by
      rw [show 2 * R = 2 * R + 1 + -1 by ring]
      exact apply_mem_supported (winD_homogeneous hC hσ) hw
    have hmem : winB (m + step) (winD hC w) ∈ (columnTower C).deg (2 * R + 1 - 2 * σ (m + step)) :=
      winB_mem_deg (sh := fun n => 2 * σ n) hdw hm
    obtain ⟨z, hz, hzw⟩ := (columnTower C).exists_preimage_deg hmem (by
      rw [winB_differential hC hm]
      refine add_mem (add_mem (LinearMap.mem_range_self _ _) ?_) ?_
      · refine hodd _ (R - σ (m + step)) ?_ ?_
        · rw [show 2 * (R - σ (m + step)) + 1 = 2 * R + 1 - 2 * σ (m + step) + 0 by ring]
          exact apply_mem_supported isChainMap_vertical.hom (hdegA (m + step))
        · rw [← isChainMap_vertical.map_d, hcyc, map_zero]
      · refine hodd _ (R - σ (m + step)) ?_ ?_
        · rw [show 2 * (R - σ (m + step)) + 1 = 2 * R + 1 - 2 * σ (m + step) by ring]
          exact horizontal_mem_deg hC hσ (hdegA m)
        · rw [← (isChainMap_horizontal hC).map_d, hcyc, map_zero])
    exact ⟨z, hz, hzw⟩
  · rintro n - _ ⟨v, hv, rfl⟩
    exact ⟨winInclB n v, winInclB_mem_deg hv (by ring), winD_winInclB hC n v⟩

omit hσ in
/-- The basis elements of one degree of the window are those of its copies. -/
theorem ncard_winGrading (k : ℤ) :
    {x | winGrading C s step M N (fun n => 2 * σ n) x = k}.ncard =
      ∑ n ∈ Finset.Ico M N, {p | (aTower C (s n)).gr p = k - 2 * σ n}.ncard +
        ∑ n ∈ Finset.Ico (M + step) N, {p | (columnTower C).gr p = k + 1 - 2 * σ n}.ncard := by
  have hfinA : ∀ n j, Module.Finite (ZMod 2) (gradedChains (aTower C (s n)).gr j) :=
    fun n j => finite_gradedChains (finite_setOf_infinityGrading _ j)
  have hfinB : ∀ j, Module.Finite (ZMod 2) (gradedChains (columnTower C).gr j) :=
    fun j => finite_gradedChains (finite_setOf_infinityGrading _ j)
  have hfinT := finite_gradedChains (finite_winGrading (C := C) (s := s) (step := step) (M := M)
    (N := N) (sh := fun n => 2 * σ n) k)
  rw [← finrank_gradedChains (finite_winGrading k),
    Finset.sum_congr rfl fun n _ =>
      (finrank_gradedChains (gr := (aTower C (s n)).gr) (k := k - 2 * σ n)
        (finite_setOf_infinityGrading _ _)).symm,
    Finset.sum_congr rfl fun n _ =>
      (finrank_gradedChains (gr := (columnTower C).gr) (k := k + 1 - 2 * σ n)
        (finite_setOf_infinityGrading _ _)).symm]
  exact finrank_of_parts _ _ (fun n => gradedChains (columnTower C).gr (k + 1 - 2 * σ n))
    (fun u hu n _ => winA_mem_deg hu n)
    (fun n hn t ht => ⟨winInclA n t, winInclA_mem_deg ht (by ring), winA_winInclA hn t,
      fun m hm hne => winA_winInclA_ne hm (Ne.symm hne) t⟩)
    (fun u hu _ n hn => winB_mem_deg hu hn) (fun n _ t ht => winInclB_mem_deg ht (by ring))

omit hσ in
/-- A sum over an interval of degrees, moved by an even amount. -/
theorem sum_negOnePow_shift (f : ℤ → ℤ) (L m a : ℤ) :
    ∑ k ∈ Finset.Icc L m, (k.negOnePow : ℤ) * f (k - 2 * a) =
      ∑ j ∈ Finset.Icc (L - 2 * a) (m - 2 * a), (j.negOnePow : ℤ) * f j := by
  rw [show Finset.Icc L m = Finset.Icc (L - 2 * a + 2 * a) (m - 2 * a + 2 * a) by
    rw [sub_add_cancel, sub_add_cancel], ← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [addRightEmbedding_apply, add_sub_cancel_right, Int.negOnePow_add, Int.negOnePow_two_mul,
    mul_one]

/-- **The alternating sum of the Betti numbers of a window up to a high even degree.** -/
theorem sum_gradedBetti_window (hb : (columnTower C).IsSphereSeq b) {L K R : ℤ}
    (hL : IsLowDegree C s σ step M N L) (hR : IsHighDegree C s σ step M N K (2 * R))
    (hLR : L ≤ 2 * R) (hlow : ∀ x, L ≤ winGrading C s step M N (fun n => 2 * σ n) x) :
    ∑ k ∈ Finset.Icc L (2 * R), (k.negOnePow : ℤ) *
        gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k =
      ∑ n ∈ Finset.Ico M N, (R - σ n + 1 + torsionSum C (s n)) -
        ∑ n ∈ Finset.Ico (M + step) N, (R - σ n + 1) := by
  classical
  have := C.finite_generator
  rw [sum_gradedBetti (winD_homogeneous hC hσ) finite_winGrading hlow (by omega),
    finrank_winBoundaries hC hσ hb]
  simp only [ncard_winGrading]
  push_cast
  conv_lhs => simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (γ := ℤ) (t := Finset.Ico (M + step) N)]
  have hA : ∀ n ∈ Finset.Ico M N,
      ∑ k ∈ Finset.Icc L (2 * R),
          (k.negOnePow : ℤ) * ({p | (aTower C (s n)).gr p = k - 2 * σ n}.ncard : ℤ) -
        ((2 * R).negOnePow : ℤ) * (finrank (ZMod 2) (gradedBoundaries (aTower C (s n)).d
          (aTower C (s n)).gr (2 * R - 2 * σ n)) : ℤ) = R - σ n + 1 + torsionSum C (s n) := by
    intro n hn
    obtain ⟨l0, l1, l2, l3, l4⟩ := hL n (Finset.mem_union_left _ hn)
    have hK := hR.2 n (Finset.mem_union_left _ hn)
    have h := sum_gradedBetti_aTower hb (L := L - 2 * σ n) (Q := R - σ n) (s := s n) hR.1
      (by omega) (fun p => by have := l1 p; omega) (fun p => by have := l2 p; omega)
      (fun x => by have := l3 x; omega) (fun x => by have := l4 x; omega) (by omega)
    rw [sum_gradedBetti (aTower C (s n)).d_hom (finite_setOf_infinityGrading _)
      (fun p => by have := l1 p; omega) (by have := hR.1.1; omega)] at h
    rw [sum_negOnePow_shift (fun j => ({p | (aTower C (s n)).gr p = j}.ncard : ℤ)), ← h,
      mul_sub, Int.negOnePow_two_mul, ← mul_sub, Int.negOnePow_two_mul]
  have hB : ∀ n ∈ Finset.Ico (M + step) N,
      ∑ k ∈ Finset.Icc L (2 * R),
          (k.negOnePow : ℤ) * ({p | (columnTower C).gr p = k + 1 - 2 * σ n}.ncard : ℤ) -
        ((2 * R).negOnePow : ℤ) * (finrank (ZMod 2) (gradedBoundaries (columnTower C).d
          (columnTower C).gr (2 * R + 1 - 2 * σ n)) : ℤ) = -(R - σ n + 1) := by
    intro n hn
    obtain ⟨l0, l1, l2, l3, l4⟩ := hL n (Finset.mem_union_right _ hn)
    have hK := hR.2 n (Finset.mem_union_right _ hn)
    have h0 := hR.1.1
    have h := sum_gradedBetti_column hb (L := L - 2 * σ n + 1) (Q := R - σ n) (by omega) (by omega)
    rw [sum_gradedBetti (columnTower C).d_hom (finite_setOf_infinityGrading _)
      (fun p => by have := l2 p; omega) (by omega)] at h
    rw [← h, show 2 * (R - σ n) + 1 = 2 * R + 1 - 2 * σ n by ring, neg_sub,
      show L - 2 * σ n + 1 = L + 1 - 2 * σ n by ring,
      ← sum_negOnePow_shift (fun j => ({p | (columnTower C).gr p = j}.ncard : ℤ)),
      ← Finset.map_add_right_Icc, Finset.sum_map,
      show 2 * R + 1 - 2 * σ n = 2 * (R - σ n) + 1 by ring]
    simp only [addRightEmbedding_apply, Int.negOnePow_add, Int.negOnePow_two_mul,
      Int.negOnePow_one]
    push_cast
    simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  rw [← Finset.sum_congr rfl hA, ← neg_neg (∑ n ∈ Finset.Ico (M + step) N, (R - σ n + 1)),
    ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl hB, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  ring

/-- A cycle whose components in the `A⁺` are boundaries is homologous, in its degree, to one
without such components, whose components in the `B⁺` are cycles. -/
theorem exists_winA_eq_zero (hsq : ∀ v : WinChain C s step M N, winD hC (winD hC v) = 0) {k : ℤ} {u : WinChain C s step M N}
    (hu : u ∈ gradedCycles (winD hC) (winGrading C s step M N fun n => 2 * σ n) k)
    (hA : ∀ n ∈ Finset.Ico M N, winA n u ∈ LinearMap.range (aTower C (s n)).d) :
    ∃ u', u - u' ∈ winBoundaries C hC s σ step M N k ∧
      u' = ∑ n ∈ Finset.Ico (M + step) N, winInclB n (winB n u') ∧
      ∀ n ∈ Finset.Ico (M + step) N, winB n u' ∈ (columnTower C).deg (k + 1 - 2 * σ n) ∧
        (columnTower C).d (winB n u') = 0 := by
  classical
  choose w hw hwu using fun n : Finset.Ico M N =>
    (aTower C (s n.1)).exists_preimage_deg (winA_mem_deg hu.1 n.1) (hA n.1 n.2)
  set z := ∑ n : Finset.Ico M N, winInclA (step := step) (M := M) (N := N) n.1 (w n)
  have hz : z ∈ gradedChains (winGrading C s step M N fun n => 2 * σ n) (k + 1) :=
    sum_mem fun n _ => winInclA_mem_deg (hw n) (by ring)
  have hzA : ∀ n (hn : n ∈ Finset.Ico M N), winA n (winD hC z) = winA n u := fun n hn => by
    rw [winA_differential hC hn, map_sum, map_sum, Finset.sum_eq_single ⟨n, hn⟩
      (fun m _ hm => by rw [winA_winInclA_ne hn (fun h => hm (Subtype.ext h)), map_zero]) (by simp),
      winA_winInclA hn]
    exact hwu ⟨n, hn⟩
  set u' := u - winD hC z
  have hA0 : ∀ n, winA n u' = 0 := fun n => by
    by_cases hn : n ∈ Finset.Ico M N
    · rw [map_sub, hzA n hn, sub_self]
    · exact winA_eq_zero hn u'
  have hzz : winD hC z ∈ winBoundaries C hC s σ step M N k := ⟨z, hz, rfl⟩
  have hu' : u' ∈ gradedChains (winGrading C s step M N fun n => 2 * σ n) k := by
    refine sub_mem hu.1 ?_
    have h := apply_mem_supported (winD_homogeneous hC hσ) hz
    rwa [add_neg_cancel_right] at h
  have hd : winD hC u' = winD hC u - winD hC (winD hC z) := map_sub _ _ _
  refine ⟨u', by rw [sub_sub_cancel]; exact hzz, win_ext (fun n hn => ?_) fun n hn => ?_,
    fun n hn => ⟨winB_mem_deg hu' hn, ?_⟩⟩
  · rw [hA0, map_sum]
    exact (Finset.sum_eq_zero fun m _ => winA_winInclB hn _).symm
  · rw [map_sum, Finset.sum_eq_single n (fun m _ hm => winB_winInclB_ne hn hm _) fun h =>
      absurd hn h, winB_winInclB hn]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + step := ⟨n - step, by ring⟩
    have h := winB_differential hC hn u'
    rw [hA0, hA0, map_zero, map_zero, add_zero, add_zero, hd,
      show winD hC u = 0 from hu.2] at h
    rw [← h, hsq, sub_zero, map_zero]

omit hσ in
/-- A degree in which every cycle is a boundary has no classes. -/
theorem gradedBetti_eq_zero {k : ℤ}
    (hle : gradedBoundaries (winD hC) (winGrading C s step M N fun n => 2 * σ n) k ≤
      gradedCycles (winD hC) (winGrading C s step M N fun n => 2 * σ n) k)
    (h : gradedCycles (winD hC) (winGrading C s step M N fun n => 2 * σ n) k ≤
      winBoundaries C hC s σ step M N k) :
    gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k = 0 := by
  rw [gradedBetti, sub_eq_zero]
  exact congrArg (fun S : Submodule (ZMod 2) (WinChain C s step M N) =>
    (finrank (ZMod 2) S : ℤ)) (le_antisymm h hle)

/-- A degree has no classes when all components of its cycles in the `A⁺` are boundaries and
every cycle of the right degree in a copy of `B⁺` is a boundary of the window. -/
theorem gradedBetti_eq_zero_of_parts
    (hsq : ∀ v : WinChain C s step M N, winD hC (winD hC v) = 0) {k : ℤ}
    (hA : ∀ u ∈ gradedCycles (winD hC) (winGrading C s step M N fun n => 2 * σ n) k,
      ∀ n ∈ Finset.Ico M N, winA n u ∈ LinearMap.range (aTower C (s n)).d)
    (hB : ∀ n ∈ Finset.Ico (M + step) N, ∀ v ∈ (columnTower C).deg (k + 1 - 2 * σ n),
      (columnTower C).d v = 0 → winInclB n v ∈ winBoundaries C hC s σ step M N k) :
    gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k = 0 := by
  refine gradedBetti_eq_zero hC (gradedBoundaries_le hsq (winD_homogeneous hC hσ) k) fun u hu => ?_
  obtain ⟨u', huu, hsum, hu'⟩ := exists_winA_eq_zero hC hσ hsq hu (hA u hu)
  rw [← sub_add_cancel u u']
  refine add_mem huu ?_
  rw [hsum]
  exact sum_mem fun n hn => hB n hn _ (hu' n hn).1 (hu' n hn).2

omit hσ in
/-- **For the step `1` no classes of high odd degree.** -/
theorem gradedBetti_window_odd {σ : ℤ → ℤ} (hσ₁ : ∀ n, σ (n + 1) = σ n + s n)
    (hb : (columnTower C).IsSphereSeq b)
    (hsq : ∀ v : WinChain C s 1 M N, winD hC (winD hC v) = 0) {K R : ℤ}
    (hR : IsHighDegree C s σ 1 M N K (2 * R + 1)) :
    gradedBetti (winD hC) (winGrading C s 1 M N fun n => 2 * σ n) (2 * R + 1) = 0 := by
  classical
  choose t ht using fun n => exists_towerLift hb (s n)
  refine gradedBetti_eq_zero_of_parts hC hσ₁ hsq (fun u hu n hn => ?_) ?_
  · have hK := hR.2 n (Finset.mem_union_left _ hn)
    rcases (ht n).span_high hb hR.1 (by omega) (winA_mem_deg hu.1 n)
      (by rw [← winA_differential hC hn, show winD hC u = 0 from hu.2, map_zero]) with h | ⟨j, hj, -⟩
    · exact h
    · omega
  suffices ∀ d : ℕ, ∀ n ∈ Finset.Ico (M + 1) N, N ≤ n + d + 1 →
      ∀ v ∈ (columnTower C).deg (2 * R + 1 + 1 - 2 * σ n), (columnTower C).d v = 0 →
        winInclB n v ∈ winBoundaries C hC s σ 1 M N (2 * R + 1) from
    fun n hn => this (N - n).toNat n hn (by omega)
  intro d
  induction d with
  | zero =>
    intro n hn hnd v hv hd
    rcases hb.span _ v hv hd with h | ⟨j, hj, h⟩
    · exact winInclB_mem_winBoundaries hC (by ring) hv h
    have hnA : n ∈ Finset.Ico M N := Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 hn; omega,
      (Finset.mem_Ico.1 hn).2⟩
    have h1 : winInclB n (b j) ∈ winBoundaries C hC s σ 1 M N (2 * R + 1) := by
      refine ⟨winInclA n (t n j), winInclA_mem_deg ((ht n).mem_deg j) (by omega), ?_⟩
      rw [winD_winInclA hC hnA, (ht n).d_eq, map_zero, zero_add, (ht n).map_v,
        winInclB_eq_zero (n := n + 1) (by simp only [Finset.mem_Ico]; omega), add_zero]
    rw [show v = v - b j + b j by rw [sub_add_cancel], map_add]
    refine add_mem (winInclB_mem_winBoundaries hC (by ring) (sub_mem hv ?_) h) h1
    rw [hj]
    exact hb.mem_deg j
  | succ d ih =>
    intro n hn hnd v hv hd
    rcases hb.span _ v hv hd with h | ⟨j, hj, h⟩
    · exact winInclB_mem_winBoundaries hC (by ring) hv h
    have hnA : n ∈ Finset.Ico M N := Finset.mem_Ico.2 ⟨by have := Finset.mem_Ico.1 hn; omega,
      (Finset.mem_Ico.1 hn).2⟩
    have hh : winInclB (n + 1) ((horizontalMap C (s n) hC).1 (t n j)) ∈
        winBoundaries C hC s σ 1 M N (2 * R + 1) := by
      by_cases hn1 : n + 1 ∈ Finset.Ico (M + 1) N
      · refine ih (n + 1) hn1 (by push_cast at hnd; omega) _ ?_ ?_
        · refine horizontal_mem_deg hC hσ₁ ?_
          rw [hj]
          exact (ht n).mem_deg j
        · rw [← (isChainMap_horizontal hC).map_d, (ht n).d_eq, map_zero]
      · rw [winInclB_eq_zero hn1]
        exact zero_mem _
    have h1 : winInclB n (b j) + winInclB (n + 1) ((horizontalMap C (s n) hC).1 (t n j)) ∈
        winBoundaries C hC s σ 1 M N (2 * R + 1) := by
      refine ⟨winInclA n (t n j), winInclA_mem_deg ((ht n).mem_deg j) (by omega), ?_⟩
      rw [winD_winInclA hC hnA, (ht n).d_eq, map_zero, zero_add, (ht n).map_v]
    have h2 := sub_mem h1 hh
    rw [add_sub_cancel_right] at h2
    rw [show v = v - b j + b j by rw [sub_add_cancel], map_add]
    refine add_mem (winInclB_mem_winBoundaries hC (by ring) (sub_mem hv ?_) h) h2
    rw [hj]
    exact hb.mem_deg j

omit hσ in
/-- **For the step `-1` no classes of high even degree.** -/
theorem gradedBetti_window_even {σ : ℤ → ℤ} (hσ₁ : ∀ n, σ (n + -1) = σ n + s n)
    (hb : (columnTower C).IsSphereSeq b)
    (hsq : ∀ v : WinChain C s (-1) M N, winD hC (winD hC v) = 0) {K R : ℤ}
    (hR : IsHighDegree C s σ (-1) M N K (2 * R)) :
    gradedBetti (winD hC) (winGrading C s (-1) M N fun n => 2 * σ n) (2 * R) = 0 := by
  classical
  choose t ht using fun n => exists_towerLift hb (s n)
  have h0 := hR.1.1
  refine gradedBetti_eq_zero_of_parts hC hσ₁ hsq (fun u hu => ?_) fun n _ v hv hd => ?_
  · suffices ∀ d : ℕ, ∀ n, N ≤ n + d → winA n u ∈ LinearMap.range (aTower C (s n)).d from
      fun n _ => this (N - n).toNat n (by omega)
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [winA_eq_zero (by simp only [Finset.mem_Ico]; omega)]
      exact zero_mem _
    | succ d ih =>
      intro n hn
      by_cases hnA : n ∈ Finset.Ico M N
      swap
      · rw [winA_eq_zero hnA]
        exact zero_mem _
      have hK := hR.2 n (Finset.mem_union_left _ hnA)
      have hcyc : (aTower C (s n)).d (winA n u) = 0 := by
        rw [← winA_differential hC hnA, show winD hC u = 0 from hu.2, map_zero]
      rcases (ht n).span_high hb hR.1 (by omega) (winA_mem_deg hu.1 n) hcyc with h | ⟨j, hj, h⟩
      · exact h
      obtain ⟨w, hw⟩ := ih (n + 1) (by push_cast at hn; omega)
      have hnB : n + 1 + -1 ∈ Finset.Ico (M + -1) N := by
        simp only [Finset.mem_Ico] at hnA ⊢
        omega
      have hB := winB_differential hC hnB u
      rw [show winD hC u = 0 from hu.2, map_zero, ← hw, (isChainMap_horizontal hC).map_d,
        show n + 1 + -1 = n by ring] at hB
      have hv : (verticalMap C (s n)).1 (winA n u) ∈ LinearMap.range (columnTower C).d :=
        ⟨winB n u + (horizontalMap C (s (n + 1)) hC).1 w, by
          rw [map_add]
          have h' := congrArg (· + (verticalMap C (s n)).1 (winA n u)) hB
          simp only [zero_add] at h'
          rw [h', add_right_comm ((columnTower C).d (winB n u)), add_assoc _ _
            ((verticalMap C (s n)).1 (winA n u)), ZModModule.add_self, add_zero]⟩
      obtain ⟨z, hz⟩ := h
      have hbj := sub_mem hv (LinearMap.mem_range_self (columnTower C).d
        ((verticalMap C (s n)).1 z))
      rw [← isChainMap_vertical.map_d, hz, map_sub, (ht n).map_v, sub_sub_cancel] at hbj
      exact absurd hbj (hb.notMem_range j (by omega))
  · rcases hb.span _ v hv hd with h | ⟨j, hj, -⟩
    · exact winInclB_mem_winBoundaries hC (by ring) hv h
    · omega

end KnotFloer.PlusCone
