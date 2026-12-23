/-
Families of pictures given by curves.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Model

/-!
# Families of pictures given by curves

For a move without dots it is enough to give a family of curves by functions which are positive on
the right.

## Main results

* `FoamCat.SpaceFoam.areIsotopic_of_curves`: then its two sides are read from isotopic foams.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ} {x y : List ℕ} {A B : List Layer}

/-- The sign of the gap `k` on the right of a foam, where the cuts of `O` are open. -/
noncomputable def sign (N : ℕ) (O : Finset ℕ) (k : ℕ) : ℝ :=
  if k = 0 ∨ N ≤ k ∨ k ∈ O then 1 else -1

theorem sign_ne_zero (k : ℕ) : sign N O k ≠ 0 := by
  rw [sign]
  split_ifs <;> norm_num

/-- The row of functions `h k`, which are positive on the right, has the vertices `x`. -/
def IsPositiveRow (x : List ℕ) (h : ℕ → ℝ → ℝ) : Prop :=
  ∃ xs : List ℝ, xs.length = x.length ∧ xs.Pairwise (· < ·) ∧ (∀ a ∈ xs, |a| < 1) ∧
    ∀ k, ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ a, 0 < e a) ∧ ∀ a, h k a = e a * rowProd xs x k a

theorem IsPositiveRow.isRow {h h' : ℕ → ℝ → ℝ} (hx : IsPositiveRow x h)
    (h₀ : ∀ k, k = 0 ∨ N ≤ k → ∀ a, h k a = 1) (hh : ∀ k a, h' k a = sign N O k * h k a) :
    IsRow N O x h' := by
  obtain ⟨xs, h₁, h₂, h₃, h₄⟩ := hx
  refine ⟨fun k hk => ?_, fun k hk a => ?_, xs, h₁, h₂, h₃, fun k hk hk' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
    obtain ⟨e, -, -, h₅⟩ := h₄ x[i]
    by_contra h₆
    have h₇ : (xs[i], x[i]) ∈ xs.zip x :=
      List.mem_iff_getElem.2 ⟨i, by simpa [h₁] using hi, List.getElem_zip⟩
    have h₈ := h₀ x[i] (by omega) xs[i]
    rw [h₅, rowProd_eq_zero_iff.2 h₇, mul_zero] at h₈
    exact zero_ne_one h₈
  · rw [hh, h₀ k hk, sign, if_pos (by tauto), mul_one]
  · obtain ⟨e, he, he', h₅⟩ := h₄ k
    refine ⟨e, he, he', fun a => ?_⟩
    rw [hh, h₅, sign]
    by_cases hO : k ∈ O
    · simp [hO]
    · simp [hO, hk.ne', hk'.not_ge]

/-- Families of curves in the strip `0 ≤ im ≤ 1`, without dots, given by functions which are positive
on the right. -/
theorem areIsotopic_of_curves (F : ℝ → SpaceFoam Empty)
    (gap : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℂ => (F q.1).gap k q.2)
    (outer : ∀ s k, k = 0 ∨ N ≤ k → ∀ z, (F s).gap k z = 1)
    (bottom : IsPositiveRow x fun k a => (F 0).gap k a)
    (bottom' : ∀ s k, ∀ a : ℝ, (F s).gap k a = (F 0).gap k a)
    (top : IsPositiveRow y fun k a => (F 0).gap k ⟨a, 1⟩)
    (top' : ∀ s k, ∀ a : ℝ, (F s).gap k ⟨a, 1⟩ = (F 0).gap k ⟨a, 1⟩)
    (side : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k z, 0 ≤ z.im → z.im ≤ 1 → 1 ≤ |z.re| → (F s).gap k z ≠ 0)
    (seam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k z, 0 < z.im → z.im < 1 → (F s).gap k z = 0 →
      dx ((F s).gap k) z ≠ 0 ∨ dt ((F s).gap k) z ≠ 0)
    (vertex : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l z, 0 < z.im → z.im < 1 → k < l → (F s).gap k z = 0 →
      (F s).gap l z = 0 → (∃ m ∈ O, k < m ∧ m < l ∧ 0 < (F s).gap m z) ∨
        dx ((F s).gap k) z * dt ((F s).gap l) z ≠ dt ((F s).gap k) z * dx ((F s).gap l) z)
    (corner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l m z, 0 < z.im → z.im < 1 → k < l → l < m →
      (F s).gap k z = 0 → (F s).gap l z = 0 → (F s).gap m z = 0 →
        ∃ i ∈ O, k < i ∧ i < m ∧ 0 < (F s).gap i z)
    (h₀ : ∀ κ, (F 0).Reads κ 0 x A 1 y) (h₁ : ∀ κ, (F 1).Reads κ 0 x B 1 y) :
    AreIsotopic N O x y A B := by
  have hs : ∀ k, sign N O k ≠ 0 := sign_ne_zero
  have hg : ∀ s k, ContDiff ℝ ∞ ((F s).gap k) := fun s k =>
    (gap k).comp (contDiff_const (c := s).prodMk contDiff_id)
  have hdx : ∀ s k z, dx (((F s).scale fun k _ => sign N O k).gap k) z =
      sign N O k * dx ((F s).gap k) z := fun s k z => by
    change dx (fun z => sign N O k * (F s).gap k z) z = _
    rw [dx_mul (differentiableAt_const _) ((hg s k).differentiable (by simp) z)]
    simp [dx]
  have hdt : ∀ s k z, dt (((F s).scale fun k _ => sign N O k).gap k) z =
      sign N O k * dt ((F s).gap k) z := fun s k z => by
    change dt (fun z => sign N O k * (F s).gap k z) z = _
    rw [dt_mul (differentiableAt_const _) ((hg s k).differentiable (by simp) z)]
    simp [dt]
  have hz : ∀ {s k z}, ((F s).scale fun k _ => sign N O k).gap k z = 0 → (F s).gap k z = 0 :=
    fun h => (mul_eq_zero.1 h).resolve_left (hs _)
  have hO : ∀ {s k z}, k ∈ O → 0 < (F s).gap k z →
      0 < ((F s).scale fun k _ => sign N O k).gap k z := fun hk h => by
    simpa [scale, sign, hk] using h
  have hr : ∀ {κ s A}, (F s).Reads κ 0 x A 1 y →
      ((F s).scale fun k _ => sign N O k).Reads κ 0 x A 1 y := fun h =>
    h.scale (fun _ => contDiff_const) (hg _) fun k _ => hs k
  refine IsModel.areIsotopic (κ := Empty.elim) (F := fun s => (F s).scale fun k _ => sign N O k)
    ⟨fun k => contDiff_const.mul (gap k), fun i => i.elim, fun s k hk z => ?_,
      ⟨bottom.isRow (fun k hk a => outer 0 k hk a) fun k a => rfl, fun s _ k a => ?_⟩,
      ⟨top.isRow (fun k hk a => outer 0 k hk ⟨a, 1⟩) fun k a => rfl, fun s _ k a => ?_⟩,
      fun s hs' k z h₀ h₁ h₂ => mul_ne_zero (hs k) (side s hs' k z h₀ h₁ h₂),
      fun s hs' k z h₀ h₁ h₂ => ?_, fun s hs' k l z h₀ h₁ h₂ h₃ h₄ => ?_,
      fun s hs' k l m z h₀ h₁ h₂ h₃ h₄ h₅ h₆ => ?_, fun _ _ i => i.elim⟩ (hr (h₀ _)) (hr (h₁ _))
  · change sign N O k * (F s).gap k z = 1
    rw [outer s k hk, sign, if_pos (by tauto), mul_one]
  · change sign N O k * _ = sign N O k * _
    rw [bottom']
  · change sign N O k * _ = sign N O k * _
    rw [top']
  · rw [hdx, hdt]
    exact (seam s hs' k z h₀ h₁ (hz h₂)).imp (mul_ne_zero (hs k)) (mul_ne_zero (hs k))
  · refine (vertex s hs' k l z h₀ h₁ h₂ (hz h₃) (hz h₄)).imp ?_ fun h => ?_
    · rintro ⟨m, hm, h₅, h₆, h₇⟩
      exact ⟨m, h₅, h₆, hO hm h₇⟩
    · rw [hdx, hdt, hdx, hdt]
      exact fun h' => h (mul_left_cancel₀ (mul_ne_zero (hs k) (hs l)) (by linear_combination h'))
  · obtain ⟨i, hi, h₇, h₈, h₉⟩ := corner s hs' k l m z h₀ h₁ h₂ h₃ (hz h₄) (hz h₅) (hz h₆)
    exact ⟨i, h₇, h₈, hO hi h₉⟩

end FoamCat.SpaceFoam
