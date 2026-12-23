/-
The levels and the branches of the round unknot.
-/
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.Kontsevich.RoundPairing
import Mathlib.Analysis.Convex.Topology

/-!
# The round unknot: levels and branches

The round unknot is the unit circle `s ↦ (cos s, 0, sin s)` of a vertical plane.  Its regular
levels are the heights strictly between `-1` and `1`, the decreasing sequences of regular levels
form a convex set, which is therefore its own connected component, and over the regular levels
the knot has the two continuous branches `t ↦ ± √(1 - t²)`.

## Main results

* `Kontsevich.isRegularLevel_roundUnknot_iff`, `Kontsevich.mem_levels_roundUnknot_iff`: the
  regular levels.
* `Kontsevich.connectedComponentIn_levels_roundUnknot`: the decreasing sequences of regular
  levels have one component.
* `Kontsevich.exists_roundUnknot_halfChord`, `Kontsevich.exists_roundUnknot_neg_halfChord`,
  `Kontsevich.eq_halfChord_or_of_roundUnknot`: the points of the round unknot at a level.
-/

open scoped Manifold

open Set

noncomputable section

namespace Kontsevich

open Invariance

/-- The regular levels of the round unknot are the heights strictly between `-1` and `1`. -/
theorem isRegularLevel_roundUnknot_iff (t : ℝ) :
    integral.IsRegularLevel roundUnknot t ↔ -1 < t ∧ t < 1 := by
  refine ⟨lt_of_isRegularLevel_roundUnknot, ?_⟩
  rintro ⟨h1, h2⟩
  refine ⟨⟨(0, -(Real.pi / 2)), (0, Real.pi / 2), ?_, ?_⟩, ?_⟩
  · change Real.sin (-(Real.pi / 2)) < t
    rw [Real.sin_neg, Real.sin_pi_div_two]
    exact h1
  · change t < Real.sin (Real.pi / 2)
    rw [Real.sin_pi_div_two]
    exact h2
  · intro i s hs
    rw [deriv_height_roundUnknot]
    have hs' : Real.sin s = t := hs
    intro hc
    have := Real.sin_sq_add_cos_sq s
    rw [hc, hs'] at this
    nlinarith

/-- The decreasing sequences of regular levels of the round unknot are the decreasing sequences
of heights strictly between `-1` and `1`. -/
theorem mem_levels_roundUnknot_iff {m : ℕ} (τ : Fin m → ℝ) :
    τ ∈ integral.levels roundUnknot m ↔ StrictAnti τ ∧ ∀ j, -1 < τ j ∧ τ j < 1 :=
  and_congr Iff.rfl (forall_congr' fun j => isRegularLevel_roundUnknot_iff (τ j))

/-- The decreasing sequences of regular levels of the round unknot form a convex set. -/
theorem convex_levels_roundUnknot (m : ℕ) : Convex ℝ (integral.levels roundUnknot m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_levels_roundUnknot_iff] at hx hy ⊢
  constructor
  · intro i j hij
    have h1 := hx.1 hij
    have h2 := hy.1 hij
    show a * x j + b * y j < a * x i + b * y i
    rcases eq_or_lt_of_le ha with h0 | h0
    · have hb1 : b = 1 := by linarith
      rw [← h0, hb1]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hb]
  · intro j
    obtain ⟨h1, h2⟩ := hx.2 j
    obtain ⟨h3, h4⟩ := hy.2 j
    have h := (convex_Ioo (-1 : ℝ) 1) (show x j ∈ Ioo (-1 : ℝ) 1 from ⟨h1, h2⟩)
      (show y j ∈ Ioo (-1 : ℝ) 1 from ⟨h3, h4⟩) ha hb hab
    exact h

/-- The decreasing sequences of regular levels of the round unknot have one connected component:
the component of each of them is the whole set. -/
theorem connectedComponentIn_levels_roundUnknot {m : ℕ} {τ : Fin m → ℝ}
    (hτ : τ ∈ integral.levels roundUnknot m) :
    connectedComponentIn (integral.levels roundUnknot m) τ = integral.levels roundUnknot m :=
  (convex_levels_roundUnknot m).isPreconnected.connectedComponentIn hτ

/-- A decreasing sequence of `m` regular levels of the round unknot. -/
theorem inv_add_two_mem_levels_roundUnknot (m : ℕ) :
    (fun j : Fin m => 1 / ((j : ℝ) + 2)) ∈ integral.levels roundUnknot m := by
  rw [mem_levels_roundUnknot_iff]
  constructor
  · intro i j hij
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · intro j
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    refine ⟨by linarith, ?_⟩
    rw [div_lt_one (by linarith)]
    linarith

/-- The right point of the round unknot at a regular level. -/
theorem exists_roundUnknot_halfChord {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    ∃ x : ℝ, roundUnknot.height 0 x = t ∧
      integral.planar roundUnknot 0 x = ((halfChord t : ℝ) : ℂ) :=
  ⟨upFoot t, sin_upFoot h1.le h2.le, congrArg (fun r : ℝ => (r : ℂ)) (cos_upFoot t)⟩

/-- The left point of the round unknot at a regular level. -/
theorem exists_roundUnknot_neg_halfChord {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    ∃ x : ℝ, roundUnknot.height 0 x = t ∧
      integral.planar roundUnknot 0 x = ((-halfChord t : ℝ) : ℂ) :=
  ⟨downFoot t, sin_downFoot h1.le h2.le, congrArg (fun r : ℝ => (r : ℂ)) (cos_downFoot t)⟩

/-- The heights of the component of a sequence of levels of the round unknot lie strictly
between `-1` and `1`. -/
theorem lt_of_mem_eval_image_roundUnknot {m : ℕ} {τ : Fin m → ℝ} {j : Fin m} {t : ℝ}
    (ht : t ∈ Function.eval j '' connectedComponentIn (integral.levels roundUnknot m) τ) :
    -1 < t ∧ t < 1 := by
  obtain ⟨σ, hσ, rfl⟩ := ht
  exact ((mem_levels_roundUnknot_iff σ).1 (connectedComponentIn_subset _ _ hσ)).2 j

/-- A sequence of one height strictly between `-1` and `1` is a sequence of regular levels of
the round unknot. -/
theorem const_mem_levels_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    (fun _ : Fin 1 => t) ∈ integral.levels roundUnknot 1 :=
  (mem_levels_roundUnknot_iff _).2 ⟨Subsingleton.strictAnti _, fun _ => ⟨h1, h2⟩⟩

/-- Every height strictly between `-1` and `1` is a height of the component of a sequence of one
regular level of the round unknot. -/
theorem mem_eval_image_one_roundUnknot {τ : Fin 1 → ℝ} (hτ : τ ∈ integral.levels roundUnknot 1)
    {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    t ∈ Function.eval (0 : Fin 1) '' connectedComponentIn (integral.levels roundUnknot 1) τ := by
  rw [connectedComponentIn_levels_roundUnknot hτ]
  exact ⟨fun _ => t, const_mem_levels_roundUnknot h1 h2, rfl⟩

/-- The complex coordinate of the point of parameter `s` of the round unknot is `cos s`. -/
theorem planar_roundUnknot (s : ℝ) :
    integral.planar roundUnknot 0 s = ((Real.cos s : ℝ) : ℂ) :=
  rfl

/-- A point of the round unknot at the height `t` has the complex coordinate `√(1 - t²)` or
`-√(1 - t²)`. -/
theorem eq_halfChord_or_of_roundUnknot {t : ℝ} {z : ℂ}
    (h : ∃ x : ℝ, roundUnknot.height 0 x = t ∧ integral.planar roundUnknot 0 x = z) :
    z = ((halfChord t : ℝ) : ℂ) ∨ z = ((-halfChord t : ℝ) : ℂ) := by
  obtain ⟨x, hx, rfl⟩ := h
  have hs : Real.sin x = t := hx
  have hz : integral.planar roundUnknot 0 x = ((Real.cos x : ℝ) : ℂ) := rfl
  have hsq : Real.cos x ^ 2 = halfChord t ^ 2 := by
    rw [halfChord_sq (hs ▸ Real.neg_one_le_sin x) (hs ▸ Real.sin_le_one x), ← hs]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

end Kontsevich

end
