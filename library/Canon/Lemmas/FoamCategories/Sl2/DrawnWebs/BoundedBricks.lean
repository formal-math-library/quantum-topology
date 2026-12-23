/-
Brick webs of words are bounded to the left and to the right.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Drawing
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BrickSegments
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderStrips

/-!
# Brick webs of words are bounded

The brick web of a word of rows lies between two vertical lines, so a shear of the plane may stop
there.

* `FoamCat.Sl2.exists_isCarried_shear`: the shear.
-/

open Filter GlFoam.Brick Set

namespace FoamCat.Sl2

open AllWebs

/-- Far on both sides the rows of a word do not change the heights. -/
theorem eventually_sum_drop_eq_zero (u : List Row) :
    ∀ᶠ i in cofinite, ∀ k, (u.drop k).sum i = 0 := by
  induction u with
  | nil => simp
  | cons r u ih =>
    filter_upwards [ih, r.hasFiniteSupport.compl_mem_cofinite] with i h h' k
    cases k with
    | zero =>
      have h₁ : r i = 0 := by simpa using h'
      simpa [h₁] using h 0
    | succ k => exact h k

/-- **The brick web of a word is bounded** to the left and to the right. -/
theorem exists_forall_abs_fst_le {m : ℕ} (ℓ : Labels m) (u : List Row) :
    ∃ M : ℝ, ∀ z ∈ (brickSegments (height (labelLevel ℓ) u)).support, |z.1| ≤ M := by
  have h := eventually_sum_drop_eq_zero u
  rw [Int.cofinite_eq, eventually_sup, eventually_atBot, eventually_atTop] at h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have h₁ (p : ℤ × ℤ) (hp : p.1 ≤ min a 0) : height (labelLevel ℓ) u p = 0 := by
    have h₀ : p.1.toNat = 0 := by omega
    simp [height, labelLevel, ha p.1 (by omega), h₀, labelSum]
  have h₂ (p : ℤ × ℤ) (hp : max b m ≤ p.1) : height (labelLevel ℓ) u p = labelSum ℓ m := by
    simp [height, labelLevel, hb p.1 (by omega), labelSum_of_le ℓ (by omega : m ≤ p.1.toNat)]
  refine ⟨max (-(min a 0 : ℤ)) ((max b m : ℤ) + 1), fun z hz => ?_⟩
  obtain ⟨e, hz⟩ := mem_iUnion.1 hz
  rw [carrier_brickSegments] at hz
  obtain ⟨⟨h₃, h₄⟩, -⟩ := mem_segment_bounds hz
  have h₅ : ((leftBrick e.1).1 = (start e.1).1 ∨ (leftBrick e.1).1 = (start e.1).1 - 1) ∧
      (rightBrick e.1).1 = (start e.1).1 ∧ (finish e.1).1 ≤ (start e.1).1 + 1 := by
    obtain ⟨⟨p, k⟩, -⟩ := e
    fin_cases k <;> simp [leftBrick, rightBrick, start, finish]
  have h₆ : min a 0 < (start e.1).1 := by
    by_contra! h
    exact e.2 (by rw [h₁ _ (by omega), h₁ _ (by omega)])
  have h₇ : (start e.1).1 ≤ max b m := by
    by_contra! h
    exact e.2 (by rw [h₂ _ (by omega), h₂ _ (by omega)])
  have h₈ : ((min a 0 : ℤ) : ℝ) ≤ (start e.1).1 := by exact_mod_cast h₆.le
  have h₉ : ((finish e.1).1 : ℝ) ≤ (max b m : ℤ) + 1 := by exact_mod_cast (by omega)
  exact abs_le.2 ⟨by linarith [le_max_left (-((min a 0 : ℤ) : ℝ)) ((max b m : ℤ) + 1)],
    by linarith [le_max_right (-((min a 0 : ℤ) : ℝ)) ((max b m : ℤ) + 1)]⟩

/-- A shear of the plane may stop beside a brick web. -/
theorem exists_isCarried_shear {m : ℕ} (ℓ : Labels m) (u : List Row) :
    ∃ (f : ℝ → ℝ) (C : ℝ) (T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Continuous f ∧ (∀ x, |f x| ≤ C) ∧
      (∀ x y, T (x, y + x) = (x, y + f x)) ∧
      IsCarried T (brickSegments (height (labelLevel ℓ) u))
        (brickSegments (height (labelLevel ℓ) u)) := by
  obtain ⟨M, hM⟩ := exists_forall_abs_fst_le ℓ u
  obtain ⟨f, hf, hfM, hf'⟩ : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ |M|) ∧
      ∀ x, |x| ≤ M → f x = x := by
    refine ⟨fun x => max (-|M|) (min |M| x), by fun_prop, fun x => abs_le.2 ⟨le_max_left _ _,
      max_le (neg_le_self (abs_nonneg M)) (min_le_left _ _)⟩, fun x hx => ?_⟩
    obtain ⟨h, h'⟩ := abs_le.1 (hx.trans (le_abs_self M))
    exact (max_eq_right (le_min (neg_le_self (abs_nonneg M)) h)).trans (min_eq_right h')
  refine ⟨f, |M|, ⟨⟨fun p => (p.1, p.2 - p.1 + f p.1), fun p => (p.1, p.2 + p.1 - f p.1),
    fun p => Prod.ext rfl (by simp; ring), fun p => Prod.ext rfl (by simp; ring)⟩, by fun_prop,
    by fun_prop⟩, hf, hfM, fun x y => by simp, isCarried_of_point (.refl _) (fun _ => rfl)
    fun e s hs => Prod.ext rfl ?_⟩
  have h := hf' _ (hM _ (mem_iUnion.2 ⟨e, ThickSegments.mem_carrier.2 ⟨s, hs, rfl⟩⟩))
  exact (congrArg (_ - _ + ·) h).trans (sub_add_cancel _ _)

end FoamCat.Sl2
