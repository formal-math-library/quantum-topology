import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Motions of the cubes over the simplex to their vertices

The coordinates `u` of a point of a cube over a stratum of the simplex move to the vertex `1` along
the line.  On the way every point of a resolution stays in it.

## Main definitions

* `HigherFusion.Region.toVertex κ`: the part `κ` of the way.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube line IsSmooth isSmooth_fst)

variable {P : ParameterSpace} {n : ℕ}

/-- The coordinates `u` moved by `κ` towards the vertex `1` of the cube. -/
def toVertex (κ : P.Point → ℝ) {j : ℕ} (s : (P.prod (cube j)).Point) : (P.prod (cube j)).Point :=
  (s.1, fun k => (1 - κ s.1) * s.2 k + κ s.1)

/-- The coordinates move smoothly. -/
theorem isSmooth_toVertex {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ) (j : ℕ) :
    IsSmooth (P := P.prod (cube j)) (Q := P.prod (cube j)) (toVertex κ) := by
  have h : ContDiff ℝ ∞ fun v : P.Vec × (Fin j → ℝ) => κ (P.retract v.1) :=
    hκ.comp (isSmooth_fst (Q := cube j))
  exact (P.contDiff_vec_retract.comp contDiff_fst).prodMk (contDiff_pi.2 fun k =>
    ((contDiff_const.sub h).mul ((contDiff_apply ℝ ℝ k).comp contDiff_snd)).add h)

/-- The coordinates stay in the cube. -/
theorem toVertex_mem {κ : P.Point → ℝ} (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) {j : ℕ}
    {s : (P.prod (cube j)).Point} (hs : ∀ k, s.2 k ∈ Icc 0 1) (k : Fin j) :
    (toVertex κ s).2 k ∈ Icc 0 1 := by
  have h := sub_nonneg.2 (h₁ s.1)
  refine ⟨add_nonneg (mul_nonneg h (hs k).1) (h₀ _), ?_⟩
  exact (add_le_add_left (mul_le_of_le_one_right h (hs k).2) _).trans_eq (sub_add_cancel 1 _)

/-- The coordinates that are not zero stay so. -/
theorem toVertex_pos {κ : P.Point → ℝ} (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) {j : ℕ}
    {s : (P.prod (cube j)).Point} (hs : ∀ k, s.2 k ∈ Icc 0 1) (h : κ s.1 = 0 → ∀ k, 0 < s.2 k)
    (k : Fin j) : (toVertex κ s).2 k ∈ Ioc 0 1 := by
  refine ⟨?_, (toVertex_mem h₀ h₁ hs k).2⟩
  by_cases hκ : κ s.1 = 0
  · simpa [toVertex, hκ] using h hκ k
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (h₁ s.1)) (hs k).1)
      ((h₀ _).lt_of_ne' hκ)

/-- The resolutions are stable under the motion towards the vertex. -/
theorem SimplexBundle.toVertex_mem (b : SimplexBundle P n) {κ : P.Point → ℝ} (h₀ : ∀ s, 0 ≤ κ s)
    (h₁ : ∀ s, κ s ≤ 1) {j : Fin (n + 1)} {x : (P.prod (cube j)).Space} (hx : x ∈ b.U j) :
    (x.1, toVertex κ x.2) ∈ b.U j := by
  obtain ⟨hD, hu⟩ := b.subset j x hx
  by_cases hκ : κ x.2.1 = 0
  · have h : toVertex κ x.2 = x.2 := Prod.ext rfl (funext fun k => by simp [toVertex, hκ])
    exact h.symm ▸ hx
  · exact b.generic j _ hD (toVertex_pos h₀ h₁ hu fun h => absurd h hκ)

end HigherFusion.Region

end
