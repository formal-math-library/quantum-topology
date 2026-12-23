/-
The signed indicator of a tetrahedron over a triangle and its jumps at the walls.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Signed tetrahedra over a triangle

For a triangle `a`, `b`, `c` whose plane misses the origin, `coneSign a b c` is the indicator of the
open tetrahedron with the apex `0` over it, with the sign of the determinant of its corners.  Near a
point off the triangle and off the lines through its corners it changes only at the three walls,
the open triangles with the corners `0` and the ends of a side.  A wall depends on its side alone,
so that over a cycle of triangles the jumps at the walls cancel.

## Main results

* `GlFoam.RegionLabels.exists_eventually_coneSign`: the signed indicator near a point, by the walls.
-/

namespace GlFoam

open Set Filter Topology

namespace RegionLabels

/-- Cramer's rule. -/
theorem det3_smul_eq (a b c x : (ℝ × ℝ) × ℝ) :
    det3 a b c • x = det3 b c x • a + det3 c a x • b + det3 a b x • c := by
  ext <;> simp [det3] <;> ring

theorem continuous_det3 (a b : (ℝ × ℝ) × ℝ) : Continuous fun x => det3 a b x := by
  unfold det3
  fun_prop

/-- Cyclic symmetry. -/
theorem det3_rotate (a b c : (ℝ × ℝ) × ℝ) : det3 b c a = det3 a b c := by
  unfold det3
  ring

/-- The common sign of four numbers. -/
noncomputable def commonSign (r₁ r₂ r₃ r₄ : ℝ) : ℤ :=
  if 0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧ 0 < r₄ then 1
  else if r₁ < 0 ∧ r₂ < 0 ∧ r₃ < 0 ∧ r₄ < 0 then -1 else 0

/-- The signed indicator of the open tetrahedron over the triangle `a`, `b`, `c` with apex `0`. -/
noncomputable def coneSign (a b c x : (ℝ × ℝ) × ℝ) : ℤ :=
  commonSign (det3 b c x) (det3 c a x) (det3 a b x)
    (det3 a b c - det3 b c x - det3 c a x - det3 a b x)

/-- The point lies in the open triangle with the corners `0`, `a` and `b`. -/
def InWall (a b x : (ℝ × ℝ) × ℝ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧ x = α • a + β • b

open Classical in
/-- The jump across the open triangle with the corners `0`, `a` and `b`, near its point `x₀`. -/
noncomputable def wall (a b x₀ x : (ℝ × ℝ) × ℝ) : ℤ :=
  if InWall a b x₀ ∧ 0 < det3 a b x then 1 else 0

theorem inWall_iff {a b c x : (ℝ × ℝ) × ℝ} (hD : det3 a b c ≠ 0) :
    InWall a b x ↔ det3 a b x = 0 ∧
      (0 < det3 b c x ∧ 0 < det3 c a x ∧ 0 < det3 a b c - det3 b c x - det3 c a x ∨
        det3 b c x < 0 ∧ det3 c a x < 0 ∧ det3 a b c - det3 b c x - det3 c a x < 0) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    have h1 : det3 b c (α • a + β • b) = α * det3 a b c := by simp [det3]; ring
    have h2 : det3 c a (α • a + β • b) = β * det3 a b c := by simp [det3]; ring
    have h3 : det3 a b (α • a + β • b) = 0 := by simp [det3]; ring
    have h4 : det3 a b c - α * det3 a b c - β * det3 a b c = (1 - α - β) * det3 a b c := by ring
    rw [h1, h2, h3, h4]
    refine ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne hD with h | h
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hα h, mul_neg_of_pos_of_neg hβ h,
        mul_neg_of_pos_of_neg (by linarith) h⟩
    · exact Or.inl ⟨mul_pos hα h, mul_pos hβ h, mul_pos (by linarith) h⟩
  · rintro ⟨h0, h⟩
    have hx := det3_smul_eq a b c x
    rw [h0, zero_smul, add_zero] at hx
    refine ⟨det3 b c x / det3 a b c, det3 c a x / det3 a b c, ?_, ?_, ?_, ?_⟩
    · rcases h with h | h
      · exact div_pos h.1 (by linarith)
      · exact div_pos_of_neg_of_neg h.1 (by linarith)
    · rcases h with h | h
      · exact div_pos h.2.1 (by linarith)
      · exact div_pos_of_neg_of_neg h.2.1 (by linarith)
    · rw [← add_div]
      rcases h with h | h
      · exact (div_lt_one (by linarith)).2 (by linarith)
      · exact (div_lt_one_of_neg (by linarith)).2 (by linarith)
    · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hx, smul_smul,
        inv_mul_cancel₀ hD, one_smul]

/-- A convex combination of three points lies in their convex hull. -/
theorem mem_convexHull_triple {a b c x : (ℝ × ℝ) × ℝ} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (h : α + β + γ = 1) (hx : α • a + β • b + γ • c = x) :
    x ∈ convexHull ℝ {a, b, c} := by
  have key := (convex_convexHull ℝ ({a, b, c} : Set ((ℝ × ℝ) × ℝ))).sum_mem
    (t := Finset.univ) (w := ![α, β, γ]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  rw [Fin.sum_univ_three] at key
  rw [← hx]
  exact key

theorem commonSign_rotate (r₁ r₂ r₃ r₄ : ℝ) :
    commonSign r₂ r₃ r₁ r₄ = commonSign r₁ r₂ r₃ r₄ := by
  have h : (0 < r₂ ∧ 0 < r₃ ∧ 0 < r₁ ∧ 0 < r₄) ↔ (0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧ 0 < r₄) :=
    ⟨fun h => ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩⟩
  have h' : (r₂ < 0 ∧ r₃ < 0 ∧ r₁ < 0 ∧ r₄ < 0) ↔ (r₁ < 0 ∧ r₂ < 0 ∧ r₃ < 0 ∧ r₄ < 0) :=
    ⟨fun h => ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩⟩
  simp only [commonSign, h, h']

section Near

variable {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ f₄ : X → ℝ} {x₀ : X}

theorem eventually_pos {f : X → ℝ} (hf : Continuous f) (h : 0 < f x₀) : ∀ᶠ x in 𝓝 x₀, 0 < f x :=
  hf.continuousAt.eventually (lt_mem_nhds h)

theorem eventually_neg {f : X → ℝ} (hf : Continuous f) (h : f x₀ < 0) : ∀ᶠ x in 𝓝 x₀, f x < 0 :=
  hf.continuousAt.eventually (gt_mem_nhds h)

theorem eventually_commonSign_of_pos (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (c₄ : Continuous f₄) (h₁ : 0 < f₁ x₀) (h₂ : 0 < f₂ x₀) (h₄ : 0 < f₄ x₀) :
    ∀ᶠ x in 𝓝 x₀, commonSign (f₁ x) (f₂ x) (f₃ x) (f₄ x) = if 0 < f₃ x then 1 else 0 := by
  filter_upwards [eventually_pos c₁ h₁, eventually_pos c₂ h₂, eventually_pos c₄ h₄] with x p₁ p₂ p₄
  have h : ¬ (f₁ x < 0 ∧ f₂ x < 0 ∧ f₃ x < 0 ∧ f₄ x < 0) := fun h => lt_asymm p₁ h.1
  rw [commonSign, if_neg h]
  simp only [p₁, p₂, p₄, true_and, and_true]

theorem eventually_commonSign_of_neg (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (c₄ : Continuous f₄) (h₁ : f₁ x₀ < 0) (h₂ : f₂ x₀ < 0) (h₄ : f₄ x₀ < 0) :
    ∀ᶠ x in 𝓝 x₀, f₃ x ≠ 0 →
      commonSign (f₁ x) (f₂ x) (f₃ x) (f₄ x) = -1 + if 0 < f₃ x then 1 else 0 := by
  filter_upwards [eventually_neg c₁ h₁, eventually_neg c₂ h₂, eventually_neg c₄ h₄]
    with x p₁ p₂ p₄ h₃
  have h : ¬ (0 < f₁ x ∧ 0 < f₂ x ∧ 0 < f₃ x ∧ 0 < f₄ x) := fun h => lt_asymm p₁ h.1
  rw [commonSign, if_neg h]
  simp only [p₁, p₂, p₄, true_and, and_true]
  rcases lt_or_gt_of_ne h₃ with h | h
  · rw [if_pos h, if_neg (lt_asymm h)]; rfl
  · rw [if_neg (lt_asymm h), if_pos h]; rfl

theorem eventually_commonSign_eq_zero {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : 0 < f x₀) (hg : g x₀ < 0)
    (hfm : f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄) (hgm : g = f₁ ∨ g = f₂ ∨ g = f₃ ∨ g = f₄) :
    ∀ᶠ x in 𝓝 x₀, commonSign (f₁ x) (f₂ x) (f₃ x) (f₄ x) = 0 := by
  filter_upwards [eventually_pos cf hf, eventually_neg cg hg] with x pf pg
  have h : ¬ (0 < f₁ x ∧ 0 < f₂ x ∧ 0 < f₃ x ∧ 0 < f₄ x) := fun h => by
    rcases hgm with rfl | rfl | rfl | rfl
    · exact lt_asymm pg h.1
    · exact lt_asymm pg h.2.1
    · exact lt_asymm pg h.2.2.1
    · exact lt_asymm pg h.2.2.2
  have h' : ¬ (f₁ x < 0 ∧ f₂ x < 0 ∧ f₃ x < 0 ∧ f₄ x < 0) := fun h => by
    rcases hfm with rfl | rfl | rfl | rfl
    · exact lt_asymm pf h.1
    · exact lt_asymm pf h.2.1
    · exact lt_asymm pf h.2.2.1
    · exact lt_asymm pf h.2.2.2
  rw [commonSign, if_neg h, if_neg h']

open Classical in
theorem exists_eventually_commonSign (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (c₃ : Continuous f₃) (c₄ : Continuous f₄) {w₁ w₂ w₃ : Prop}
    (hw₁ : w₁ ↔ f₁ x₀ = 0 ∧ (0 < f₂ x₀ ∧ 0 < f₃ x₀ ∧ 0 < f₄ x₀ ∨
      f₂ x₀ < 0 ∧ f₃ x₀ < 0 ∧ f₄ x₀ < 0))
    (hw₂ : w₂ ↔ f₂ x₀ = 0 ∧ (0 < f₃ x₀ ∧ 0 < f₁ x₀ ∧ 0 < f₄ x₀ ∨
      f₃ x₀ < 0 ∧ f₁ x₀ < 0 ∧ f₄ x₀ < 0))
    (hw₃ : w₃ ↔ f₃ x₀ = 0 ∧ (0 < f₁ x₀ ∧ 0 < f₂ x₀ ∧ 0 < f₄ x₀ ∨
      f₁ x₀ < 0 ∧ f₂ x₀ < 0 ∧ f₄ x₀ < 0))
    (hp : 0 ≤ f₁ x₀ → 0 ≤ f₂ x₀ → 0 ≤ f₃ x₀ → f₄ x₀ ≠ 0)
    (hn : f₁ x₀ ≤ 0 → f₂ x₀ ≤ 0 → f₃ x₀ ≤ 0 → f₄ x₀ ≠ 0)
    (h₁₂ : f₁ x₀ = 0 → f₂ x₀ ≠ 0) (h₂₃ : f₂ x₀ = 0 → f₃ x₀ ≠ 0) (h₃₁ : f₃ x₀ = 0 → f₁ x₀ ≠ 0) :
    ∃ κ : ℤ, ∀ᶠ x in 𝓝 x₀, f₁ x ≠ 0 → f₂ x ≠ 0 → f₃ x ≠ 0 →
      commonSign (f₁ x) (f₂ x) (f₃ x) (f₄ x) = κ + (if w₃ ∧ 0 < f₃ x then 1 else 0) +
        (if w₁ ∧ 0 < f₁ x then 1 else 0) + (if w₂ ∧ 0 < f₂ x then 1 else 0) := by
  by_cases hneg : f₁ x₀ < 0 ∨ f₂ x₀ < 0 ∨ f₃ x₀ < 0 ∨ f₄ x₀ < 0
  · obtain ⟨g, cg, hg, hgm⟩ : ∃ g, Continuous g ∧ g x₀ < 0 ∧
        (g = f₁ ∨ g = f₂ ∨ g = f₃ ∨ g = f₄) := by
      rcases hneg with h | h | h | h
      · exact ⟨f₁, c₁, h, Or.inl rfl⟩
      · exact ⟨f₂, c₂, h, Or.inr (Or.inl rfl)⟩
      · exact ⟨f₃, c₃, h, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨f₄, c₄, h, Or.inr (Or.inr (Or.inr rfl))⟩
    by_cases hpos : 0 < f₁ x₀ ∨ 0 < f₂ x₀ ∨ 0 < f₃ x₀ ∨ 0 < f₄ x₀
    · obtain ⟨f, cf, hf, hfm⟩ : ∃ f, Continuous f ∧ 0 < f x₀ ∧
          (f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄) := by
        rcases hpos with h | h | h | h
        · exact ⟨f₁, c₁, h, Or.inl rfl⟩
        · exact ⟨f₂, c₂, h, Or.inr (Or.inl rfl)⟩
        · exact ⟨f₃, c₃, h, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨f₄, c₄, h, Or.inr (Or.inr (Or.inr rfl))⟩
      have n₁ : ¬ w₁ := by
        rw [hw₁]
        rintro ⟨h0, h | h⟩
        · rcases hneg with h' | h' | h' | h' <;> linarith
        · rcases hpos with h' | h' | h' | h' <;> linarith
      have n₂ : ¬ w₂ := by
        rw [hw₂]
        rintro ⟨h0, h | h⟩
        · rcases hneg with h' | h' | h' | h' <;> linarith
        · rcases hpos with h' | h' | h' | h' <;> linarith
      have n₃ : ¬ w₃ := by
        rw [hw₃]
        rintro ⟨h0, h | h⟩
        · rcases hneg with h' | h' | h' | h' <;> linarith
        · rcases hpos with h' | h' | h' | h' <;> linarith
      refine ⟨0, (eventually_commonSign_eq_zero cf cg hf hg hfm hgm).mono fun x hx _ _ _ => ?_⟩
      simp [hx, n₁, n₂, n₃]
    · push Not at hpos
      obtain ⟨p₁, p₂, p₃, p₄⟩ := hpos
      have q₄ : f₄ x₀ < 0 := lt_of_le_of_ne p₄ (hn p₁ p₂ p₃)
      refine ⟨-1, ?_⟩
      by_cases z₁ : f₁ x₀ = 0
      · have q₂ := lt_of_le_of_ne p₂ (h₁₂ z₁)
        have q₃ := lt_of_le_of_ne p₃ fun h => h₃₁ h z₁
        have t₁ : w₁ := hw₁.2 ⟨z₁, Or.inr ⟨q₂, q₃, q₄⟩⟩
        have n₂ : ¬ w₂ := fun h => q₂.ne (hw₂.1 h).1
        have n₃ : ¬ w₃ := fun h => q₃.ne (hw₃.1 h).1
        refine (eventually_commonSign_of_neg (f₃ := f₁) c₂ c₃ c₄ q₂ q₃ q₄).mono
          fun x hx h₁ _ _ => ?_
        rw [← commonSign_rotate, hx h₁]
        simp [t₁, n₂, n₃]
      have q₁ := lt_of_le_of_ne p₁ z₁
      have n₁ : ¬ w₁ := fun h => q₁.ne (hw₁.1 h).1
      by_cases z₂ : f₂ x₀ = 0
      · have q₃ := lt_of_le_of_ne p₃ (h₂₃ z₂)
        have t₂ : w₂ := hw₂.2 ⟨z₂, Or.inr ⟨q₃, q₁, q₄⟩⟩
        have n₃ : ¬ w₃ := fun h => q₃.ne (hw₃.1 h).1
        refine (eventually_commonSign_of_neg (f₃ := f₂) c₃ c₁ c₄ q₃ q₁ q₄).mono
          fun x hx _ h₂ _ => ?_
        rw [← commonSign_rotate, ← commonSign_rotate, hx h₂]
        simp [n₁, t₂, n₃]
      have q₂ := lt_of_le_of_ne p₂ z₂
      have n₂ : ¬ w₂ := fun h => q₂.ne (hw₂.1 h).1
      have e₀ := eventually_commonSign_of_neg (f₃ := f₃) c₁ c₂ c₄ q₁ q₂ q₄
      by_cases z₃ : f₃ x₀ = 0
      · have t₃ : w₃ := hw₃.2 ⟨z₃, Or.inr ⟨q₁, q₂, q₄⟩⟩
        refine e₀.mono fun x hx _ _ h₃ => ?_
        rw [hx h₃]
        simp [n₁, n₂, t₃]
      · have q₃ := lt_of_le_of_ne p₃ z₃
        have n₃ : ¬ w₃ := fun h => q₃.ne (hw₃.1 h).1
        filter_upwards [e₀, eventually_neg c₃ q₃] with x hx hx' _ _ h₃
        rw [hx h₃]
        simp [n₁, n₂, n₃, hx'.le]
  · push Not at hneg
    obtain ⟨p₁, p₂, p₃, p₄⟩ := hneg
    have q₄ : 0 < f₄ x₀ := lt_of_le_of_ne p₄ (hp p₁ p₂ p₃).symm
    by_cases z₁ : f₁ x₀ = 0
    · have q₂ := lt_of_le_of_ne p₂ (h₁₂ z₁).symm
      have q₃ := lt_of_le_of_ne p₃ fun h => h₃₁ h.symm z₁
      have t₁ : w₁ := hw₁.2 ⟨z₁, Or.inl ⟨q₂, q₃, q₄⟩⟩
      have n₂ : ¬ w₂ := fun h => q₂.ne' (hw₂.1 h).1
      have n₃ : ¬ w₃ := fun h => q₃.ne' (hw₃.1 h).1
      refine ⟨0, (eventually_commonSign_of_pos (f₃ := f₁) c₂ c₃ c₄ q₂ q₃ q₄).mono
        fun x hx h₁ _ _ => ?_⟩
      rw [← commonSign_rotate, hx]
      simp [t₁, n₂, n₃]
    have q₁ := lt_of_le_of_ne p₁ (Ne.symm z₁)
    have n₁ : ¬ w₁ := fun h => q₁.ne' (hw₁.1 h).1
    by_cases z₂ : f₂ x₀ = 0
    · have q₃ := lt_of_le_of_ne p₃ (h₂₃ z₂).symm
      have t₂ : w₂ := hw₂.2 ⟨z₂, Or.inl ⟨q₃, q₁, q₄⟩⟩
      have n₃ : ¬ w₃ := fun h => q₃.ne' (hw₃.1 h).1
      refine ⟨0, (eventually_commonSign_of_pos (f₃ := f₂) c₃ c₁ c₄ q₃ q₁ q₄).mono
        fun x hx _ h₂ _ => ?_⟩
      rw [← commonSign_rotate, ← commonSign_rotate, hx]
      simp [n₁, t₂, n₃]
    have q₂ := lt_of_le_of_ne p₂ (Ne.symm z₂)
    have n₂ : ¬ w₂ := fun h => q₂.ne' (hw₂.1 h).1
    have e₀ := eventually_commonSign_of_pos (f₃ := f₃) c₁ c₂ c₄ q₁ q₂ q₄
    by_cases z₃ : f₃ x₀ = 0
    · have t₃ : w₃ := hw₃.2 ⟨z₃, Or.inl ⟨q₁, q₂, q₄⟩⟩
      refine ⟨0, e₀.mono fun x hx _ _ h₃ => ?_⟩
      rw [hx]
      simp [n₁, n₂, t₃]
    · have q₃ := lt_of_le_of_ne p₃ (Ne.symm z₃)
      have n₃ : ¬ w₃ := fun h => q₃.ne' (hw₃.1 h).1
      refine ⟨1, ?_⟩
      filter_upwards [e₀, eventually_pos c₃ q₃] with x hx hx' _ _ h₃
      rw [hx]
      simp [n₁, n₂, n₃, hx']

end Near

/-- A point at which two of the three determinants vanish lies on the line of the common vector. -/
theorem mem_span_of_det3_eq_zero {a b c x : (ℝ × ℝ) × ℝ} (hD : det3 a b c ≠ 0)
    (h₁ : det3 b c x = 0) (h₂ : det3 c a x = 0) : x ∈ Submodule.span ℝ {c} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨(det3 a b c)⁻¹ * det3 a b x, ?_⟩
  rw [mul_smul, inv_smul_eq_iff₀ hD, det3_smul_eq a b c x, h₁, h₂, zero_smul, zero_smul, zero_add,
    zero_add]

/-- A point of the plane of a triangle with coordinates of one sign lies in the triangle. -/
theorem mem_convexHull_of_det3 {a b c x : (ℝ × ℝ) × ℝ} (hD : det3 a b c ≠ 0)
    (h : det3 b c x + det3 c a x + det3 a b x = det3 a b c)
    (h' : 0 ≤ det3 b c x ∧ 0 ≤ det3 c a x ∧ 0 ≤ det3 a b x ∨
      det3 b c x ≤ 0 ∧ det3 c a x ≤ 0 ∧ det3 a b x ≤ 0) : x ∈ convexHull ℝ {a, b, c} := by
  refine mem_convexHull_triple (α := (det3 a b c)⁻¹ * det3 b c x)
    (β := (det3 a b c)⁻¹ * det3 c a x) (γ := (det3 a b c)⁻¹ * det3 a b x) ?_ ?_ ?_ ?_ ?_
  · rcases h' with h' | h'
    · exact mul_nonneg (inv_nonneg.2 (by linarith)) h'.1
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (by linarith)) h'.1
  · rcases h' with h' | h'
    · exact mul_nonneg (inv_nonneg.2 (by linarith)) h'.2.1
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (by linarith)) h'.2.1
  · rcases h' with h' | h'
    · exact mul_nonneg (inv_nonneg.2 (by linarith)) h'.2.2
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (by linarith)) h'.2.2
  · rw [← mul_add, ← mul_add, h, inv_mul_cancel₀ hD]
  · rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, inv_smul_eq_iff₀ hD,
      det3_smul_eq a b c x]

/-- Near a point off the triangle and off the lines through its corners, the signed indicator of
the tetrahedron changes only at its walls. -/
theorem exists_eventually_coneSign {a b c x₀ : (ℝ × ℝ) × ℝ} (hD : det3 a b c ≠ 0)
    (hx : x₀ ∉ convexHull ℝ {a, b, c}) (ha : x₀ ∉ Submodule.span ℝ {a})
    (hb : x₀ ∉ Submodule.span ℝ {b}) (hc : x₀ ∉ Submodule.span ℝ {c}) :
    ∃ κ : ℤ, ∀ᶠ x in 𝓝 x₀, det3 b c x ≠ 0 → det3 c a x ≠ 0 → det3 a b x ≠ 0 →
      coneSign a b c x = κ + wall a b x₀ x + wall b c x₀ x + wall c a x₀ x := by
  have e₁ : det3 b c a = det3 a b c := det3_rotate a b c
  have e₂ : det3 c a b = det3 a b c := (det3_rotate b c a).trans e₁
  have c₄ : Continuous fun x => det3 a b c - det3 b c x - det3 c a x - det3 a b x := by
    unfold det3
    fun_prop
  refine exists_eventually_commonSign (continuous_det3 b c) (continuous_det3 c a)
    (continuous_det3 a b) c₄ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [inWall_iff (e₁ ▸ hD), e₁]
    refine and_congr_right fun h => ?_
    rw [h, sub_zero]
  · rw [inWall_iff (e₂ ▸ hD), e₂]
    refine and_congr_right fun h => ?_
    rw [h, sub_zero, sub_right_comm]
  · rw [inWall_iff hD]
    refine and_congr_right fun h => ?_
    rw [h, sub_zero]
  · exact fun h₁ h₂ h₃ h₄ => hx (mem_convexHull_of_det3 hD (by linarith) (Or.inl ⟨h₁, h₂, h₃⟩))
  · exact fun h₁ h₂ h₃ h₄ => hx (mem_convexHull_of_det3 hD (by linarith) (Or.inr ⟨h₁, h₂, h₃⟩))
  · exact fun h₁ h₂ => hc (mem_span_of_det3_eq_zero hD h₁ h₂)
  · exact fun h₁ h₂ => ha (mem_span_of_det3_eq_zero (e₁ ▸ hD) h₁ h₂)
  · exact fun h₁ h₂ => hb (mem_span_of_det3_eq_zero (e₂ ▸ hD) h₁ h₂)

theorem InWall.symm {a b x : (ℝ × ℝ) × ℝ} : InWall a b x → InWall b a x := by
  rintro ⟨α, β, hα, hβ, h, rfl⟩
  exact ⟨β, α, hβ, hα, by rwa [add_comm], add_comm _ _⟩

theorem wall_self (a x₀ x : (ℝ × ℝ) × ℝ) : wall a a x₀ x = 0 := by
  have h : det3 a a x = 0 := by
    unfold det3
    ring
  rw [wall, h]
  exact if_neg fun h => lt_irrefl _ h.2

open Classical in
/-- A wall is met from one of its two sides. -/
theorem wall_add_wall {a b x₀ x : (ℝ × ℝ) × ℝ} (h : det3 a b x ≠ 0) :
    wall a b x₀ x + wall b a x₀ x = if InWall a b x₀ then 1 else 0 := by
  have h' : det3 b a x = -det3 a b x := by
    unfold det3
    ring
  have hi : InWall b a x₀ ↔ InWall a b x₀ := ⟨InWall.symm, InWall.symm⟩
  simp only [wall, h', hi, neg_pos]
  by_cases hw : InWall a b x₀
  · rcases lt_or_gt_of_ne h with h | h
    · simp [hw, h, h.le]
    · simp [hw, h, h.le]
  · simp [hw]

end RegionLabels

end GlFoam
