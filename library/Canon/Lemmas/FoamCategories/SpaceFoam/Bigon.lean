/-
Two crossings of seams which pass each other freely.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Curves

/-!
# Two crossings of the same seams

When an open cut separates two seams, the crossings of a detour of one of them over the other can be
removed (`FoamCat.SpaceFoam.areIsotopic_bigon`).
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {k l : ℕ} {c : ℝ}

/-- A vertical seam of the colour `l` at the place `0` and a seam of the colour `k` on its left,
which for `c = 1` goes to the right side and back. -/
noncomputable def detour (k l : ℕ) (c : ℝ) : SpaceFoam Empty where
  gap m z := if m = k then z.re - (c * (2 * (z.im * (1 - z.im))) - 3 / 8) else
    if m = l then z.re else 1
  dot := Empty.elim

theorem contDiff_detour {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (m : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => (detour k l (a q.1)).gap m q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℂ => a q.1 := ha.comp contDiff_fst
  simp only [detour]
  split_ifs <;> fun_prop

theorem differentiable_detour (m : ℕ) : Differentiable ℝ ((detour k l c).gap m) :=
  ((contDiff_detour (a := fun _ => c) contDiff_const m).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).differentiable (by simp)

theorem gap_detour_eq_zero_iff (h : k ≠ l) {m : ℕ} {z : ℂ} : (detour k l c).gap m z = 0 ↔
    m = k ∧ z.re = c * (2 * (z.im * (1 - z.im))) - 3 / 8 ∨ m = l ∧ z.re = 0 := by
  rcases eq_or_ne m k with rfl | hk
  · simp [detour, h, sub_eq_zero]
  · rcases eq_or_ne m l with rfl | hl
    · simp [detour, hk]
    · simp [detour, hk, hl]

theorem dx_detour (h : k ≠ l) {m : ℕ} (hm : m = k ∨ m = l) (z : ℂ) :
    dx ((detour k l c).gap m) z = 1 := by
  refine (hasDerivAt_dx (differentiable_detour m z)).unique ?_
  rcases hm with rfl | rfl
  · simpa [detour] using
      (hasDerivAt_id z.re).sub_const (c * (2 * (z.im * (1 - z.im))) - 3 / 8)
  · simpa [detour, h.symm] using hasDerivAt_id' z.re

theorem dt_detour_left (z : ℂ) :
    dt ((detour k l c).gap k) z = -(c * (2 * (1 - 2 * z.im))) := by
  refine (hasDerivAt_dt (differentiable_detour k z)).unique ?_
  have := ((((((hasDerivAt_id z.im).mul ((hasDerivAt_id z.im).const_sub 1)).const_mul 2).const_mul
    c).sub_const (3 / 8))).const_sub z.re
  refine (this.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp [detour]

theorem dt_detour_right (h : k ≠ l) (z : ℂ) : dt ((detour k l c).gap l) z = 0 := by
  refine (hasDerivAt_dt (differentiable_detour l z)).unique ?_
  simpa [detour, h.symm] using hasDerivAt_const z.im z.re

/-- Slices of the picture. -/
theorem isSlice_detour (h : k ≠ l) {I : Set ℝ} {t : ℝ} (L : List (ℝ × ℕ))
    (h₀ : (L.map Prod.fst).Pairwise (· < ·)) (h₁ : ∀ x m, x ∈ I ∧
      (m = k ∧ x = c * (2 * (t * (1 - t))) - 3 / 8 ∨ m = l ∧ x = 0) ↔ (x, m) ∈ L) :
    (detour k l c).IsSlice I t (L.map Prod.snd) := by
  refine isSlice_iff.2 ⟨⟨L, rfl, h₀, fun x m => by rw [gap_detour_eq_zero_iff h, h₁]⟩,
    fun x hx m hm => ?_, fun i => i.elim⟩
  rw [dx_detour h (((gap_detour_eq_zero_iff h).1 hm).imp (·.1) (·.1))]
  exact one_ne_zero

theorem isSlice_detour_left (h : k ≠ l) {t : ℝ} (ht : c * (2 * (t * (1 - t))) - 3 / 8 < 0) :
    (detour k l c).IsSlice univ t [k, l] :=
  isSlice_detour h [(c * (2 * (t * (1 - t))) - 3 / 8, k), (0, l)] (by simpa using ht)
    fun x m => by simp [and_comm]

theorem isSlice_detour_right (h : k ≠ l) {t : ℝ} (ht : 0 < c * (2 * (t * (1 - t))) - 3 / 8) :
    (detour k l c).IsSlice univ t [l, k] :=
  isSlice_detour h [(0, l), (c * (2 * (t * (1 - t))) - 3 / 8, k)] (by simpa using ht)
    fun x m => by simp [and_comm, or_comm]

theorem isLayerAt_detour (h : k ≠ l) (κ : Empty → ℕ × ℕ × ℕ) {t : ℝ}
    (ht : 1 * (2 * (t * (1 - t))) - 3 / 8 = 0) {i j : ℕ} (hij : i = k ∧ j = l ∨ i = l ∧ j = k)
    (hs : dt ((detour k l 1).gap i) ⟨0, t⟩ < dt ((detour k l 1).gap j) ⟨0, t⟩) :
    (detour k l 1).IsLayerAt κ t ([], .cross i j, []) := by
  have hg : ∀ m, m = k ∨ m = l → (detour k l 1).gap m ⟨0, t⟩ = 0 := fun m hm =>
    (gap_detour_eq_zero_iff h).2 (hm.imp (fun h => ⟨h, ht.symm⟩) fun h => ⟨h, rfl⟩)
  have hi : i = k ∨ i = l := by tauto
  have hj : j = k ∨ j = l := by tauto
  have he : ∀ I : Set ℝ, 0 ∉ I → (detour k l 1).IsSlice I t [] := fun I hI =>
    isSlice_detour h [] (by simp) fun x m => iff_of_false (by
      rintro ⟨hx, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact hI (ht ▸ hx)
      · exact hI hx) (by simp)
  refine ⟨0, ⟨hg i hi, hg j hj, ?_, ?_, ?_, fun m hm hm' h' => ?_, fun i => i.elim⟩,
    he _ (by simp), he _ (by simp)⟩
  · rw [dx_detour h hi]
    exact one_ne_zero
  · rw [dx_detour h hj]
    exact one_ne_zero
  · rwa [dx_detour h hi, dx_detour h hj, div_one, div_one]
  · have := ((gap_detour_eq_zero_iff h).1 h').imp (·.1) (·.1)
    omega

theorem reads_detour (h : k ≠ l) (κ : Empty → ℕ × ℕ × ℕ) : (detour k l 1).Reads κ 0 [k, l]
    [([], .cross k l, []), ([], .cross l k, [])] 1 [k, l] := by
  refine .cons (u := []) (g := .cross k l) (v := []) (t := 1 / 4) (t' := 1 / 2) (by norm_num)
    (by norm_num) (fun s hs => isSlice_detour_left h (by nlinarith [hs.1, hs.2]))
    (isLayerAt_detour h κ (by norm_num) (.inl ⟨rfl, rfl⟩) ?_)
    (fun s hs => isSlice_detour_right h (by nlinarith [hs.1, hs.2])) ?_
  · rw [dt_detour_left, dt_detour_right h]
    norm_num
  refine .cons (u := []) (g := .cross l k) (v := []) (t := 3 / 4) (t' := 1) (by norm_num)
    (by norm_num) (fun s hs => isSlice_detour_right h (by nlinarith [hs.1, hs.2]))
    (isLayerAt_detour h κ (by norm_num) (.inr ⟨rfl, rfl⟩) ?_)
    (fun s hs => isSlice_detour_left h (by nlinarith [hs.1, hs.2]))
    (.nil le_rfl fun s hs => isSlice_detour_left h (by nlinarith [hs.1, hs.2]))
  rw [dt_detour_left, dt_detour_right h]
  norm_num

variable {N : ℕ} {O : Finset ℕ}

theorem areIsotopic_bigon {k l m : ℕ} (hk : 0 < k ∧ k < N) (hl : 0 < l ∧ l < N) (hm : m ∈ O)
    (h : Separates m [k, l]) :
    AreIsotopic N O [k, l] [k, l] [([], .cross k l, []), ([], .cross l k, [])] [] := by
  have hkl : k ≠ l ∧ (k < m ∧ m < l ∨ l < m ∧ m < k) := by
    simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at h
    omega
  have hrow : ∀ m, ∀ a t : ℝ, t * (1 - t) = 0 → ∀ c, (detour k l c).gap m ⟨a, t⟩ =
      1 * rowProd [-(3 / 8), 0] [k, l] m a := fun m a t ht c => by
    rcases eq_or_ne m k with rfl | hk
    · simp [detour, rowProd, hkl.1.symm, ht]
    · rcases eq_or_ne m l with rfl | hl
      · simp [detour, rowProd, hk, hk.symm]
      · simp [detour, rowProd, hk, hl, hl.symm, hk.symm]
  have hx : ∀ t : ℝ, t * (1 - t) = 0 →
      IsPositiveRow [k, l] fun m a => (detour k l (1 - 0)).gap m ⟨a, t⟩ := fun t ht =>
    ⟨[-(3 / 8), 0], rfl, by simp, by simp [abs_lt]; norm_num, fun m =>
      ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => hrow m a t ht _⟩⟩
  refine areIsotopic_of_curves (fun s => detour k l (1 - s))
    (fun m => contDiff_detour (a := fun s => 1 - s) (by fun_prop) m) (fun s m hm z => ?_)
    (hx 0 (by simp)) (fun s m a => (hrow m a 0 (by simp) _).trans (hrow m a 0 (by simp) _).symm)
    (hx 1 (by simp)) (fun s m a => (hrow m a 1 (by simp) _).trans (hrow m a 1 (by simp) _).symm)
    (fun s hs m z h₀ h₁ h₂ h₃ => ?_) (fun s hs m z h₀ h₁ h₂ => .inl ?_)
    (fun s hs i j z h₀ h₁ h₂ h₃ h₄ => .inl ⟨m, hm, ?_⟩)
    (fun s hs i j m z h₀ h₁ h₂ h₃ h₄ h₅ h₆ => ?_) (by simpa using reads_detour hkl.1)
    fun κ => .nil zero_le_one fun t ht => isSlice_detour_left hkl.1 (by norm_num)
  · have : m ≠ k ∧ m ≠ l := by omega
    simp [detour, this]
  · have hs' : |z.re| < 1 := by
      rcases (gap_detour_eq_zero_iff hkl.1).1 h₃ with ⟨-, h'⟩ | ⟨-, h'⟩
      · have h₄ : 0 ≤ z.im * (1 - z.im) := by nlinarith
        have h₅ := mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) h₄
        have h₆ := mul_nonneg hs.1 h₄
        rw [h', abs_lt]
        constructor <;> nlinarith [sq_nonneg (z.im - 1 / 2)]
      · simp [h']
    exact hs'.not_ge h₂
  · rw [dx_detour hkl.1 (((gap_detour_eq_zero_iff hkl.1).1 h₂).imp (·.1) (·.1))]
    exact one_ne_zero
  · have := ((gap_detour_eq_zero_iff hkl.1).1 h₃).imp (·.1) (·.1)
    have := ((gap_detour_eq_zero_iff hkl.1).1 h₄).imp (·.1) (·.1)
    have hmk : m ≠ k ∧ m ≠ l := by omega
    exact ⟨by omega, by omega, by simp [detour, hmk]⟩
  · have := ((gap_detour_eq_zero_iff hkl.1).1 h₄).imp (·.1) (·.1)
    have := ((gap_detour_eq_zero_iff hkl.1).1 h₅).imp (·.1) (·.1)
    have := ((gap_detour_eq_zero_iff hkl.1).1 h₆).imp (·.1) (·.1)
    omega

end FoamCat.SpaceFoam
