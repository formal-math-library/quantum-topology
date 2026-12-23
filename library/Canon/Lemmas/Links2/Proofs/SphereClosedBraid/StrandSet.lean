/-
Closed braids in the 3-sphere swept by strands in the unit disc.
-/
import Canon.Lemmas.BranchedCover.SphereStrands
import Canon.Published2.SphereClosedBraid

/-!
# Strands around a great circle and closed braids

The set swept in the 3-sphere by strands in the open unit disc, which are permuted after a full
turn, is the official closed braid of a geometric braid, and every closed braid is swept by such
strands.

## Main results

* `Published2.Links.SphereClosedBraid.strandSet_eq`: the set swept by arbitrary functions.
* `Published2.Links.SphereClosedBraid.strandSet_eq_closedBraid`: strands that a full turn permutes.
* `Published2.Links.SphereClosedBraid.closedBraid_eq_strandSet`: the closed braid of any strands.
-/

open Real Knot.OpenBook

namespace Published2.Links.SphereClosedBraid

variable {n : ℕ} {β : Fin n → ℝ → ℂ} {σ : Equiv.Perm (Fin n)}

/-- The point of a closed braid over `b`, after stretching the open unit disc to the plane, at the
angle `φ`. -/
private theorem smul_eq_iff {b : ℂ} (hb : ‖b‖ < 1) (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    √(1 + ‖b / √(1 - ‖b‖ ^ 2)‖ ^ 2) • x =
        !₂[cos φ, sin φ, (b / √(1 - ‖b‖ ^ 2)).re, (b / √(1 - ‖b‖ ^ 2)).im] ↔
      z₁ x = √(1 - ‖b‖ ^ 2) * Complex.exp (φ * Complex.I) ∧ z₂ x = b := by
  have hpos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hs : 0 < √(1 - ‖b‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  set s := √(1 - ‖b‖ ^ 2)
  have hn : √(1 + ‖b / s‖ ^ 2) = s⁻¹ := by
    rw [← Real.sqrt_sq (inv_pos.2 hs).le, norm_div, Complex.norm_real, norm_of_nonneg hs.le]
    congr 1
    field_simp
    linarith
  rw [hn, inv_smul_eq_iff₀ hs.ne']
  constructor
  · rintro rfl
    constructor <;> apply Complex.ext <;> simp [hs.ne', Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_div_cancel₀]
  · rintro ⟨h1, h2⟩
    rw [← pt_z₁_z₂ x, h1, h2]
    ext i
    fin_cases i <;> simp [pt, hs.ne', Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_div_cancel₀]

/-- **The set swept by arbitrary functions** `β k` is the official closed braid of the points over
the open unit disc, stretched to the plane, together with points of the axis. -/
theorem strandSet_eq (β : Fin n → ℝ → ℂ) :
    BranchedCover.strandSet β = Published2.SphereClosedBraid.closedBraid
      {p | ∃ (k : Fin n) (m : ℤ), ‖β k (2 * π * p.2 + m * (2 * π))‖ < 1 ∧
        p.1 = β k (2 * π * p.2 + m * (2 * π)) / √(1 - ‖β k (2 * π * p.2 + m * (2 * π))‖ ^ 2)} ∪
      {x | z₁ (x : EuclideanSpace ℝ (Fin 4)) = 0 ∧
        ∃ k θ, z₂ (x : EuclideanSpace ℝ (Fin 4)) = β k θ} := by
  ext x
  constructor
  · rintro ⟨k, θ, h1, h2⟩
    by_cases h0 : z₁ (x : EuclideanSpace ℝ (Fin 4)) = 0
    · exact .inr ⟨h0, k, θ, h2⟩
    have hθ : θ = 2 * π * Int.fract (θ / (2 * π)) + ⌊θ / (2 * π)⌋ * (2 * π) := by
      rw [Int.fract]
      field_simp
      ring
    have hx := sq_add_sq_of_mem_sphere x
    have hn : ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ = √(1 - ‖β k θ‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (z₁ _)), ← h2]
      congr 1
      linarith
    have hlt : ‖β k θ‖ < 1 := by
      rw [← h2]
      nlinarith [norm_pos_iff.2 h0, norm_nonneg (z₂ (x : EuclideanSpace ℝ (Fin 4)))]
    rw [hn] at h1
    refine .inl ⟨(β k θ / √(1 - ‖β k θ‖ ^ 2), ⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩), ⟨k, ⌊θ / (2 * π)⌋, by rwa [← hθ], by rw [← hθ]⟩, ?_⟩
    refine (smul_eq_iff hlt _ _).2 ⟨h1.trans (congrArg _ ?_), h2⟩
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨⌊θ / (2 * π)⌋, ?_⟩
    nth_rw 1 [hθ]
    push_cast
    ring
  · rintro (⟨⟨w, t⟩, ⟨k, m, hlt, hw⟩, h⟩ | ⟨h0, k, θ, h2⟩)
    · dsimp only at hw hlt
      subst hw
      obtain ⟨h1, h2⟩ := (smul_eq_iff hlt _ _).1 h
      refine ⟨k, 2 * π * t + m * (2 * π), ?_, h2⟩
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_of_nonneg (Real.sqrt_nonneg _)]
      refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩)
      push_cast
      ring
    · exact ⟨k, θ, by rw [h0]; simp, h2⟩

/-- **Strands around a great circle.**  Let `β k` be strands in the open unit disc, such that a full
turn permutes them.  The set that they sweep in the 3-sphere is the official closed braid of the
geometric braid whose strands are `β k` at the angle `2πt`, where the open unit disc is stretched to
the plane: the point `w` goes to `w / √(1 - |w|²)`. -/
theorem strandSet_eq_closedBraid (hσ : ∀ k θ, β k (θ + 2 * π) = β (σ k) θ)
    (hlt : ∀ k θ, ‖β k θ‖ < 1) :
    BranchedCover.strandSet β = Published2.SphereClosedBraid.closedBraid
      {p | ∃ k, p.1 = β k (2 * π * p.2) / √(1 - ‖β k (2 * π * p.2)‖ ^ 2)} := by
  have h0 : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      z₁ (x : EuclideanSpace ℝ (Fin 4)) = 0 ∧
        ∃ k θ, z₂ (x : EuclideanSpace ℝ (Fin 4)) = β k θ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨h1, k, θ, h2⟩ => ?_
    have hx := sq_add_sq_of_mem_sphere x
    rw [h1, h2, norm_zero] at hx
    nlinarith [hlt k θ, norm_nonneg (β k θ)]
  rw [strandSet_eq, h0, Set.union_empty]
  congr 1
  ext p
  simp only [BranchedCover.strand_add_int_mul hσ, hlt, true_and]
  exact ⟨fun ⟨k, m, h⟩ => ⟨(σ ^ m) k, h⟩, fun ⟨k, h⟩ => ⟨k, 0, by simpa using h⟩⟩

/-- **Every closed braid is swept by strands.**  Let `w k` be strands in the plane over the unit
interval, whose ends are permuted by `σ`.  The official closed braid of these strands is swept by
the strands `w / √(1 + |w|²)`, which go through the `w k` one after another. -/
theorem closedBraid_eq_strandSet (w : Fin n → unitInterval → ℂ) (hw : ∀ k, w k 1 = w (σ k) 0) :
    Published2.SphereClosedBraid.closedBraid {p | ∃ k, p.1 = w k p.2} =
      BranchedCover.strandSet fun k θ =>
        let z := w ((σ ^ ⌊θ / (2 * π)⌋) k)
          ⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        z / √(1 + ‖z‖ ^ 2) := by
  have hz (z : ℂ) : ‖z / √(1 + ‖z‖ ^ 2)‖ ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
    rw [norm_div, Complex.norm_real, norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity)]
  have hs (z : ℂ) : z / √(1 + ‖z‖ ^ 2) / √(1 - ‖z / √(1 + ‖z‖ ^ 2)‖ ^ 2) = z := by
    have h1 : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = (1 + ‖z‖ ^ 2)⁻¹ := by
      field_simp
      ring
    have h2 : (√(1 + ‖z‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    rw [hz, h1, Real.sqrt_inv, Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ h2]
  rw [strandSet_eq_closedBraid (σ := σ)]
  · congr 1
    ext ⟨z, t⟩
    simp only [hs]
    obtain h | h := t.2.2.lt_or_eq
    · have h0 : ⌊(t : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨t.2.1, h⟩
      simp [h0, Int.fract_eq_self.2 ⟨t.2.1, h⟩]
    · obtain rfl : t = 1 := Subtype.ext h
      simp [hw]
  · intro k θ
    have h1 : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by field_simp
    simp [h1, zpow_add]
  · intro k θ
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [hz, one_pow, div_lt_one (by positivity)]
    linarith

end Published2.Links.SphereClosedBraid
