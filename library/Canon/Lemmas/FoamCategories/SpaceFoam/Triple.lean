/-
A seam passes over the crossing of two others.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Graphs

/-!
# A seam passes over the crossing of two others

* `FoamCat.SpaceFoam.areIsotopic_triple`: the pictures before and after are read from isotopic
  foams, when some open cut separates the three seams.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ} {i j k l : ℕ} {s t : ℝ}

/-- The paths of three seams, one of which passes over the crossing of the others. -/
noncomputable def triplePath (i j : ℕ) (s : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  if l = i then t - 1 / 2 else if l = j then (2 * s - 1) * (3 / 4 * (t - t ^ 2)) else 1 / 2 - t

theorem contDiff_triplePath : ContDiff ℝ ∞ fun q : ℝ × ℝ => triplePath i j q.1 l q.2 := by
  simp only [triplePath]
  split_ifs <;> fun_prop

theorem abs_triplePath_lt (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : |triplePath i j s l t| < 1 := by
  have h₁ : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h₂ : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  rw [triplePath, abs_lt]
  split_ifs
  · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · constructor <;> nlinarith [hs.1, hs.2]
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem deriv_triplePath (s t : ℝ) : deriv (triplePath i j s l) t =
    if l = i then 1 else if l = j then (2 * s - 1) * (3 / 4 * (1 - 2 * t)) else -1 := by
  refine HasDerivAt.deriv ?_
  by_cases hi : l = i
  · have e : triplePath i j s l = fun t => t - 1 / 2 := funext fun t => if_pos hi
    rw [e, if_pos hi]
    exact (hasDerivAt_id t).sub_const (1 / 2)
  by_cases hj : l = j
  · have e : triplePath i j s l = fun t => (2 * s - 1) * (3 / 4 * (t - t ^ 2)) :=
      funext fun t => (if_neg hi).trans (if_pos hj)
    rw [e, if_neg hi, if_pos hj]
    simpa using (((hasDerivAt_id t).sub ((hasDerivAt_id t).fun_pow 2)).const_mul (3 / 4)).const_mul
      (2 * s - 1)
  · have e : triplePath i j s l = fun t => 1 / 2 - t :=
      funext fun t => (if_neg hi).trans (if_neg hj)
    rw [e, if_neg hi, if_neg hj]
    exact (hasDerivAt_id t).const_sub (1 / 2)

theorem triplePath_left : triplePath i j s i t = t - 1 / 2 := if_pos rfl

theorem triplePath_middle (h : i ≠ j) :
    triplePath i j s j t = (2 * s - 1) * (3 / 4 * (t - t ^ 2)) :=
  (if_neg h.symm).trans (if_pos rfl)

theorem triplePath_right (h : i ≠ k) (h' : j ≠ k) : triplePath i j s k t = 1 / 2 - t :=
  (if_neg h.symm).trans (if_neg h'.symm)

/-- Three seams, one of which passes over the crossing of the others. -/
noncomputable def tripleFoam (i j k : ℕ) (s : ℝ) : SpaceFoam Empty :=
  graphs {i, j, k} (triplePath i j s) Empty.elim

theorem contDiff_triplePath_right : ContDiff ℝ ∞ (triplePath i j s l) :=
  contDiff_triplePath.comp (contDiff_const.prodMk contDiff_id)

theorem mem_triple : l ∈ ({i, j, k} : Finset ℕ) ↔ l = i ∨ l = j ∨ l = k := by simp

/-- The crossing lies to the right of the seam. -/
theorem reads_tripleFoam_zero (κ : Empty → ℕ × ℕ × ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (tripleFoam i j k 0).Reads κ 0 [i, j, k]
      [([], .cross i j, [k]), ([j], .cross i k, []), ([], .cross j k, [i])] 1 [k, j, i] := by
  have hf : ∀ l, ContDiff ℝ ∞ (triplePath i j 0 l) := fun _ => contDiff_triplePath_right
  have hE : ∀ t : ℝ, ∀ i : Empty, (Empty.elim i : ℂ).im ≠ t := fun _ i => i.elim
  have hS₁ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = j ∨ l = i ∨ l = k := by simp [or_left_comm]
  have hS₂ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = j ∨ l = k ∨ l = i := by simp; tauto
  have hS₃ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = k ∨ l = j ∨ l = i := by simp; tauto
  refine .cons (u := []) (v := [k]) (g := .cross i j) (t := 1 / 3) (t' := 2 / 5) (by norm_num)
    (by norm_num) (fun t ht => isSlice_graphs_three hf (fun _ => mem_triple) (hE t) ?_ ?_)
    (isLayerAt_graphs_left hf (fun _ => mem_triple) (hE _) ?_ ?_ ?_)
    (fun t ht => isSlice_graphs_three hf hS₁ (hE t) ?_ ?_)
    (.cons (u := [j]) (v := []) (g := .cross i k) (t := 1 / 2) (t' := 3 / 5) (by norm_num)
      (by norm_num) (fun t ht => isSlice_graphs_three hf hS₁ (hE t) ?_ ?_)
      (isLayerAt_graphs_right hf hS₁ (hE _) ?_ ?_ ?_)
      (fun t ht => isSlice_graphs_three hf hS₂ (hE t) ?_ ?_)
      (.cons (u := []) (v := [i]) (g := .cross j k) (t := 2 / 3) (t' := 1) (by norm_num)
        (by norm_num) (fun t ht => isSlice_graphs_three hf hS₂ (hE t) ?_ ?_)
        (isLayerAt_graphs_left hf hS₂ (hE _) ?_ ?_ ?_)
        (fun t ht => isSlice_graphs_three hf hS₃ (hE t) ?_ ?_)
        (.nil le_rfl fun t ht => isSlice_graphs_three hf hS₃ (hE t) ?_ ?_)))
  all_goals simp only [triplePath_left, triplePath_middle hij, triplePath_right hik hjk,
    deriv_triplePath, hij.symm, hik.symm, hjk.symm, if_true, if_false]
  all_goals first | (norm_num; done) | nlinarith [ht.1, ht.2]

/-- The crossing lies to the left of the seam. -/
theorem reads_tripleFoam_one (κ : Empty → ℕ × ℕ × ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (tripleFoam i j k 1).Reads κ 0 [i, j, k]
      [([i], .cross j k, []), ([], .cross i k, [j]), ([k], .cross i j, [])] 1 [k, j, i] := by
  have hf : ∀ l, ContDiff ℝ ∞ (triplePath i j 1 l) := fun _ => contDiff_triplePath_right
  have hE : ∀ t : ℝ, ∀ i : Empty, (Empty.elim i : ℂ).im ≠ t := fun _ i => i.elim
  have hS₁ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = i ∨ l = k ∨ l = j := by simp; tauto
  have hS₂ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = k ∨ l = i ∨ l = j := by simp; tauto
  have hS₃ : ∀ l, l ∈ ({i, j, k} : Finset ℕ) ↔ l = k ∨ l = j ∨ l = i := by simp; tauto
  refine .cons (u := [i]) (v := []) (g := .cross j k) (t := 1 / 3) (t' := 2 / 5) (by norm_num)
    (by norm_num) (fun t ht => isSlice_graphs_three hf (fun _ => mem_triple) (hE t) ?_ ?_)
    (isLayerAt_graphs_right hf (fun _ => mem_triple) (hE _) ?_ ?_ ?_)
    (fun t ht => isSlice_graphs_three hf hS₁ (hE t) ?_ ?_)
    (.cons (u := []) (v := [j]) (g := .cross i k) (t := 1 / 2) (t' := 3 / 5) (by norm_num)
      (by norm_num) (fun t ht => isSlice_graphs_three hf hS₁ (hE t) ?_ ?_)
      (isLayerAt_graphs_left hf hS₁ (hE _) ?_ ?_ ?_)
      (fun t ht => isSlice_graphs_three hf hS₂ (hE t) ?_ ?_)
      (.cons (u := [k]) (v := []) (g := .cross i j) (t := 2 / 3) (t' := 1) (by norm_num)
        (by norm_num) (fun t ht => isSlice_graphs_three hf hS₂ (hE t) ?_ ?_)
        (isLayerAt_graphs_right hf hS₂ (hE _) ?_ ?_ ?_)
        (fun t ht => isSlice_graphs_three hf hS₃ (hE t) ?_ ?_)
        (.nil le_rfl fun t ht => isSlice_graphs_three hf hS₃ (hE t) ?_ ?_)))
  all_goals simp only [triplePath_left, triplePath_middle hij, triplePath_right hik hjk,
    deriv_triplePath, hij.symm, hik.symm, hjk.symm, if_true, if_false]
  all_goals first | (norm_num; done) | nlinarith [ht.1, ht.2]

/-- The bottom and the top of the picture. -/
theorem isPositiveRow_tripleFoam (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsPositiveRow [i, j, k] (fun l a => (tripleFoam i j k 0).gap l a) ∧
      IsPositiveRow [k, j, i] fun l a => (tripleFoam i j k 0).gap l ⟨a, 1⟩ := by
  constructor <;> refine ⟨[-1 / 2, 0, 1 / 2], rfl, by norm_num, by norm_num [abs_lt], fun l =>
      ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩ <;>
    by_cases hl : l = i ∨ l = j ∨ l = k
  · rcases hl with rfl | rfl | rfl
    · simp [tripleFoam, graphs, rowProd, triplePath_left, hij.symm, hik.symm]
      ring
    · simp [tripleFoam, graphs, rowProd, triplePath_middle hij, hij, hjk.symm]
    · simp [tripleFoam, graphs, rowProd, triplePath_right hik hjk, hik, hjk]
  · push Not at hl
    simp [tripleFoam, graphs, rowProd, hl.1, hl.2.1, hl.2.2, hl.1.symm, hl.2.1.symm, hl.2.2.symm]
  · rcases hl with rfl | rfl | rfl
    · simp [tripleFoam, graphs, rowProd, triplePath_left, hij.symm, hik.symm]
      ring
    · simp [tripleFoam, graphs, rowProd, triplePath_middle hij, hij, hjk.symm]
    · simp [tripleFoam, graphs, rowProd, triplePath_right hik hjk, hik, hjk]
      ring
  · push Not at hl
    simp [tripleFoam, graphs, rowProd, hl.1, hl.2.1, hl.2.2, hl.1.symm, hl.2.1.symm, hl.2.2.symm]

/-- **A seam passes over the crossing of two others** by an isotopy, when some open cut separates
the three seams. -/
theorem areIsotopic_triple {m : ℕ} (hi : 0 < i ∧ i < N) (hj : 0 < j ∧ j < N) (hk : 0 < k ∧ k < N)
    (hd : [i, j, k].Nodup) (hm : m ∈ O) (h : Separates m [i, j, k]) :
    AreIsotopic N O [i, j, k] [k, j, i]
      [([], .cross i j, [k]), ([j], .cross i k, []), ([], .cross j k, [i])]
      [([i], .cross j k, []), ([], .cross i k, [j]), ([k], .cross i j, [])] := by
  obtain ⟨hij, hik, hjk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [and_assoc] using hd
  refine areIsotopic_of_curves (tripleFoam i j k)
    (fun l => contDiff_graphs (fun _ => Empty.elim) contDiff_triplePath)
    (fun s l hl z => if_neg (by rw [mem_triple]; omega)) (isPositiveRow_tripleFoam hij hik hjk).1
    (fun s l a => by simp [tripleFoam, graphs, triplePath])
    (isPositiveRow_tripleFoam hij hik hjk).2
    (fun s l a => by simp [tripleFoam, graphs, triplePath])
    (fun s hs l z h₀ h₁ hz hl => ?_)
    (fun s hs l z h₀ h₁ hz => .inl ((dx_graphs (gap_graphs_eq_zero_iff.1 hz).1
      contDiff_triplePath_right _).trans_ne one_ne_zero))
    (fun s hs l n z h₀ h₁ hln hl hn => .inr ?_)
    (fun s hs l n p z h₀ h₁ hln hnp hl hn hp => ⟨m, hm, ?_⟩)
    (fun κ => reads_tripleFoam_zero κ hij hik hjk) fun κ => reads_tripleFoam_one κ hij hik hjk
  · have := abs_triplePath_lt (i := i) (j := j) (l := l) hs (t := z.im) ⟨h₀, h₁⟩
    rw [(gap_graphs_eq_zero_iff.1 hl).2] at this
    exact this.not_ge hz
  · have hl := (gap_graphs_eq_zero_iff.1 hl).1
    have hn := (gap_graphs_eq_zero_iff.1 hn).1
    rw [tripleFoam, dx_graphs hl contDiff_triplePath_right, dx_graphs hn contDiff_triplePath_right,
      dt_graphs hl contDiff_triplePath_right, dt_graphs hn contDiff_triplePath_right, one_mul,
      mul_one, Ne, neg_inj]
    have h₂ : |(2 * s - 1) * (3 / 4 * (1 - 2 * z.im))| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hs.1, hs.2]
    have h₂ := abs_lt.1 h₂
    rw [mem_triple] at hl hn
    rcases hl with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
      simp only [deriv_triplePath, hij.symm, hik.symm, hjk.symm, if_true, if_false] <;>
      first | exact absurd hln (lt_irrefl _) | intro h; linarith
  · have h₂ : (tripleFoam i j k s).gap m z = 1 := if_neg (by simpa using h.1)
    have hl := mem_triple.1 (gap_graphs_eq_zero_iff.1 hl).1
    have hn := mem_triple.1 (gap_graphs_eq_zero_iff.1 hn).1
    have hp := mem_triple.1 (gap_graphs_eq_zero_iff.1 hp).1
    simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at h
    exact ⟨by omega, by omega, h₂.trans_gt one_pos⟩

end FoamCat.SpaceFoam
