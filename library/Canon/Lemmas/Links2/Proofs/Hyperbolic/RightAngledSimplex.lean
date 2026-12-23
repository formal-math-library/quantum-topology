import Canon.Geometry.Hyperbolic.IdealPolyhedron
import Canon.Lemmas.Links2.Proofs.Hyperbolic.Models
import Canon.Published2.Hyperbolic.RightAngledSimplex

/-!
# Right-angled simplices

The simplex with three right dihedral angles lies above the unit hemisphere and over a triangle.
`UpperHalfSpace.rightAngledSimplex` gives the triangle by its corners, the official definition by
inequalities.  The six pieces `UpperHalfSpace.idealSimplexPiece` of an ideal simplex are numbered,
the official ones are named by two of its vertices.

## Main results

* `preimage_rightAngledSimplex_eq_iff`: the angles for which the two simplices agree.
* `preimage_rightAngledSimplex`: they agree for the angles of the source.
* `preimage_idealSimplexPiece`: the six pieces of an ideal simplex agree.
-/

open Complex Set
open Published2.Links.HyperbolicHull (toPair toPair_z toPair_t)

noncomputable section

namespace Published2.Links.RightAngledSimplex

/-- A triangle with a corner at `0`, one side on the real axis and one perpendicular to it. -/
theorem convexHull_eq {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) {w : ℂ}
    (hw : w = ⟨c, c * t⟩ ∨ t = 0 ∧ w = 0) : convexHull ℝ {0, (c : ℂ), w} =
      {z : ℂ | (0 ≤ z.re ∧ z.re ≤ c) ∧ 0 ≤ z.im ∧ z.im ≤ z.re * t} := by
  refine Subset.antisymm (convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_) fun z hz => ?_
  · rintro z (rfl | rfl | rfl)
    · simpa using hc
    · simpa [hc] using mul_nonneg hc ht
    · rcases hw with rfl | ⟨rfl, rfl⟩
      · simpa [hc] using mul_nonneg hc ht
      · simpa using hc
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hy
    simp only [mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have hS := convex_convexHull ℝ {0, (c : ℂ), w}
    have h0 := subset_convexHull ℝ {0, (c : ℂ), w}
    rcases h1.eq_or_lt with h | h
    · rw [← h, zero_mul] at h4
      obtain rfl : z = 0 := Complex.ext h.symm (le_antisymm h4 h3)
      exact h0 (by simp)
    have hc' : 0 < c := h.trans_le h2
    have hx : z.re / c ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hc').2 h2⟩
    rcases ht.eq_or_lt with rfl | ht'
    · have e : z = (z.re / c) • (c : ℂ) :=
        Complex.ext (by simp [hc'.ne']) (by simpa using le_antisymm (by simpa using h4) h3)
      exact e ▸ hS.smul_mem_of_zero_mem (h0 (by simp)) (h0 (by simp)) hx
    obtain rfl : w = ⟨c, c * t⟩ := hw.resolve_right fun h => ht'.ne' h.1
    obtain ⟨s, hs, hz⟩ : ∃ s ∈ Icc (0 : ℝ) 1, z.im = s * (z.re * t) :=
      ⟨z.im / (z.re * t), ⟨by positivity, (div_le_one (by positivity)).2 h4⟩, by field_simp⟩
    have e : z = (z.re / c) • ((1 - s) • (c : ℂ) + s • ⟨c, c * t⟩) := by
      refine Complex.ext ?_ ?_
      · simp
        field_simp
        ring
      · simp [hz]
        field_simp
    exact e ▸ hS.smul_mem_of_zero_mem (h0 (by simp))
      (hS (h0 (by simp)) (h0 (by simp)) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)) hx

/-- **The simplices agree exactly when** `cos γ` is not negative and, unless it is `0`, `tan α` is
not negative either. -/
theorem preimage_rightAngledSimplex_eq_iff (α γ : ℝ) :
    toPair ⁻¹' Published2.Hyperbolic.rightAngledSimplex α γ =
        UpperHalfSpace.rightAngledSimplex α γ ↔
      0 ≤ Real.cos γ ∧ (Real.cos γ = 0 ∨ 0 ≤ Real.tan α) := by
  set c := Real.cos γ with hc
  set t := Real.tan α with ht
  set w : ℂ := ((c / Real.cos α : ℝ) : ℂ) * Complex.exp (α * Complex.I) with hw
  have hw' : w = ⟨c, c * t⟩ ∨ t = 0 ∧ w = 0 := by
    by_cases h : Real.cos α = 0
    · exact Or.inr ⟨by rw [ht, Real.tan_eq_sin_div_cos, h, div_zero], by simp [hw, h]⟩
    · left
      refine Complex.ext ?_ ?_
      · rw [hw, re_ofReal_mul, exp_ofReal_mul_I_re, div_mul_cancel₀ _ h]
      · rw [hw, im_ofReal_mul, exp_ofReal_mul_I_im, ht, Real.tan_eq_sin_div_cos]
        ring
  have key : ∀ p : UpperHalfSpace, p ∈ UpperHalfSpace.rightAngledSimplex α γ ↔
      (toPair p).z ∈ convexHull ℝ {0, (c : ℂ), w} ∧
        1 ≤ Complex.normSq (toPair p).z + (toPair p).t ^ 2 := fun p => by
    rw [toPair_z, toPair_t, normSq_mk, ← sq, ← sq]
    rfl
  constructor
  · intro h
    have h' : ∀ z ∈ convexHull ℝ {0, (c : ℂ), w}, (0 ≤ z.re ∧ z.re ≤ c) ∧ 0 ≤ z.im := fun z hz => by
      obtain ⟨p, hp⟩ := toPair.surjective (.mk z 1 one_pos)
      have h1 := (key p).2 (by simp [hp, hz, normSq_nonneg])
      rw [← h, mem_preimage, hp] at h1
      exact ⟨h1.1, h1.2.1.1⟩
    have hs := subset_convexHull ℝ {0, (c : ℂ), w}
    refine ⟨(h' 0 (hs (by simp))).1.2, ?_⟩
    rcases hw' with e | e
    · have h1 := (h' w (hs (by simp))).2
      have h2 := (h' 0 (hs (by simp))).1.2
      rw [e] at h1
      rcases h2.eq_or_lt with h3 | h3
      exacts [Or.inl h3.symm, Or.inr (nonneg_of_mul_nonneg_right h1 h3)]
    · exact Or.inr e.1.ge
  · rintro ⟨h1, h2⟩
    have hull : convexHull ℝ {0, (c : ℂ), w} =
        {z : ℂ | (0 ≤ z.re ∧ z.re ≤ c) ∧ 0 ≤ z.im ∧ z.im ≤ z.re * t} := by
      rcases h2 with h2 | h2
      · have e : w = 0 := hw'.elim (fun e => by rw [e, h2, zero_mul]; rfl) And.right
        rw [h2, e, ofReal_zero, pair_eq_singleton, pair_eq_singleton, convexHull_singleton]
        ext z
        refine ⟨fun hz => by simp [mem_singleton_iff.1 hz], fun ⟨hr, hi⟩ => ?_⟩
        have hr' : z.re = 0 := le_antisymm hr.2 hr.1
        rw [hr', zero_mul] at hi
        exact Complex.ext hr' (le_antisymm hi.2 hi.1)
      · exact convexHull_eq h1 h2 hw'
    ext p
    rw [key, hull]
    exact and_assoc.symm

/-- **The simplices agree** for all angles of the source. -/
theorem preimage_rightAngledSimplex {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < Real.pi / 2) :
    toPair ⁻¹' Published2.Hyperbolic.rightAngledSimplex α γ =
      UpperHalfSpace.rightAngledSimplex α γ :=
  (preimage_rightAngledSimplex_eq_iff α γ).2
    ⟨Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith),
      Or.inr (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith))⟩

/-- **The pieces of an ideal simplex agree**: the piece with the indices `i` and `j` is the official
piece of the two ends of the side of the base that is opposite to the vertex `i`, `j` telling which
of them comes first. -/
theorem preimage_idealSimplexPiece (v : Fin 3 → Circle) (i : Fin 3) (j : Fin 2) :
    toPair ⁻¹' Published2.Hyperbolic.idealSimplexPiece (v (i + 1 + Fin.castSucc j))
        (v (i + 2 - Fin.castSucc j)) = UpperHalfSpace.idealSimplexPiece v i j := by
  have e : ({0, (v (i + 1 + Fin.castSucc j) : ℂ),
      midpoint ℝ (v (i + 1 + Fin.castSucc j) : ℂ) (v (i + 2 - Fin.castSucc j))} : Set ℂ) =
        {0, ((v (i + 1) : ℂ) + v (i + 2)) / 2, (v (i + 1 + Fin.castSucc j) : ℂ)} := by
    have h : midpoint ℝ (v (i + 1 + Fin.castSucc j) : ℂ) (v (i + 2 - Fin.castSucc j)) =
        ((v (i + 1) : ℂ) + v (i + 2)) / 2 := by
      have hm : ∀ x y : ℂ, midpoint ℝ x y = (x + y) / 2 := fun x y => by
        rw [midpoint_eq_smul_add, Complex.real_smul]
        simp
        ring
      rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl
      · simp [hm]
      · rw [(by revert i; decide : i + 1 + Fin.castSucc 1 = i + 2),
          (by revert i; decide : i + 2 - Fin.castSucc 1 = i + 1), hm, add_comm]
    rw [h, pair_comm]
  ext p
  rw [mem_preimage, Published2.Hyperbolic.idealSimplexPiece, mem_ofPred_eq, e, toPair_z, toPair_t,
    normSq_mk, ← sq, ← sq]
  rfl

end Published2.Links.RightAngledSimplex
