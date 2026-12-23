/-
Positive configurations of affine flags of the split group `SL₂` over the real numbers.
-/
import Canon.Lemmas.AlgebraicGroup.SLTwoPositive
import Canon.Lemmas.Links2.AffineFlags.Configuration

/-!
# Positive configurations of affine flags of `SL₂`

For a split group with a pinning a configuration of affine flags is positive when its pairs and
triples in every triangulation of a polygon have positive parameters in the torus and in the
unipotent group (`HigherTeichmuller.IsPositiveAffineConfiguration`).  For `SL₂` over the real
numbers an affine flag is the first column of a matrix, and these are the configurations that are
positive by their determinants.

## Main statement

* `Published2.AffineFlags.SLTwo.isPositiveAffineConfiguration_iff_det`.
-/

noncomputable section

namespace Published2.AffineFlags.SLTwo

open Matrix HigherTeichmuller HopfAlgebra HopfAlgebra.SplitReductiveGroup HopfAlgebra.SLTwo
open scoped MatrixGroups

/-- The affine flag of a matrix. -/
def flag (a : SL(2, ℝ)) : AffineFlag pinning := QuotientGroup.mk (pt a)

/-- An affine flag of `SL₂` is a nonzero vector, the first column. -/
theorem smul_flag_eq_iff (g a b : SL(2, ℝ)) :
    flag b = pt g • flag a ↔ firstCol b = firstCol (g * a) := by
  rw [show pt g • flag a = flag (g * a) by rw [flag, flag, map_mul]; rfl, flag, flag,
    QuotientGroup.eq]
  refine (mem_closure_positiveRoot_iff _).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨t, ht⟩
    obtain h : g * a = b * unitri t :=
      pt_injective (by rw [map_mul pt b, ← ht, mul_inv_cancel_left])
    funext i
    simp [h, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · generalize g * a = c at h ⊢
    have hb := b.2
    have hc := c.2
    rw [det_fin_two] at hb hc
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [firstCol] at h0 h1
    refine ⟨b 1 1 * c 0 1 - b 0 1 * c 1 1, ?_⟩
    rw [inv_mul_eq_iff_eq_mul, ← map_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    · rw [← h0, ← h1] at hc
      try rw [← h0]
      linear_combination (-c 0 1) * hb + (b 0 1 : ℝ) * hc
    · rw [← h0, ← h1] at hc
      try rw [← h1]
      linear_combination (-c 1 1) * hb + (b 1 1 : ℝ) * hc

/-- The matrix that carries the standard pair to the pair of `a` and `b` up to the torus. -/
private def frame (a b : SL(2, ℝ)) (h : det2 (firstCol a) (firstCol b) ≠ 0) : SL(2, ℝ) :=
  ⟨!![-(b 0 0) / det2 (firstCol a) (firstCol b), a 0 0;
      -(b 1 0) / det2 (firstCol a) (firstCol b), a 1 0], by
    rw [det_fin_two_of]; field_simp; simp only [det2, firstCol]; ring⟩

@[local simp] private theorem coe_frame (a b : SL(2, ℝ)) (h : det2 (firstCol a) (firstCol b) ≠ 0) :
    (frame a b h : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-(b 0 0) / det2 (firstCol a) (firstCol b), a 0 0;
        -(b 1 0) / det2 (firstCol a) (firstCol b), a 1 0] := rfl

/-- A pair of affine flags of `SL₂` is positive when the determinant of its vectors is. -/
theorem isPositiveAffinePair_iff (a b : SL(2, ℝ)) :
    IsPositiveAffinePair pinning (pt weyl) (flag a) (flag b) ↔
      0 < det2 (firstCol a) (firstCol b) := by
  constructor
  · rintro ⟨g, h, hh, ea, eb⟩
    obtain ⟨g, rfl⟩ := pt_surjective g
    obtain ⟨x, hx, rfl⟩ := (mem_positiveTorus_iff _).mp hh
    rw [← map_mul, ← map_mul] at eb
    have ea := (smul_flag_eq_iff _ _ _).1 ea
    have eb := (smul_flag_eq_iff _ _ _).1 eb
    have hg := g.2
    rw [det_fin_two] at hg
    rw [ea, eb]
    convert hx using 1
    simp [det2, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination x * hg
  · intro h
    have h' := h.ne'
    refine ⟨pt (frame a b h'), pt (d2 _ h'), (mem_positiveTorus_iff _).mpr ⟨_, h, rfl⟩, ?_, ?_⟩
    on_goal 2 => rw [← map_mul, ← map_mul]
    all_goals
      refine (smul_flag_eq_iff _ _ _).2 (funext fun i => ?_)
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp

/-- A triple of affine flags of `SL₂` is positive when its three determinants are. -/
theorem isPositiveAffineTriple_of_pos (a b c : SL(2, ℝ))
    (h1 : 0 < det2 (firstCol a) (firstCol b)) (h2 : 0 < det2 (firstCol b) (firstCol c))
    (h3 : 0 < det2 (firstCol a) (firstCol c)) :
    IsPositiveAffineTriple pinning (pt weyl) (flag a) (flag b) (flag c) := by
  have h1' := h1.ne'
  have h2' := h2.ne'
  refine ⟨pt (frame a b h1'), pt (d2 _ h1'),
    (mem_positiveTorus_iff _).mpr ⟨_, h1, rfl⟩, pt (d2 _ h2'),
    (mem_positiveTorus_iff _).mpr ⟨_, h2, rfl⟩,
    pt (unitri (det2 (firstCol b) (firstCol c) * det2 (firstCol a) (firstCol c) /
      det2 (firstCol a) (firstCol b))),
    (mem_positiveUnipotent_iff _).mpr ⟨_, div_pos (mul_pos h2 h3) h1, rfl⟩, ?_, ?_, ?_⟩
  on_goal 2 => rw [← map_mul, ← map_mul]
  on_goal 3 => simp only [← map_mul, ← map_inv]
  all_goals
    refine (smul_flag_eq_iff _ _ _).2 (funext fun i => ?_)
    fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp
  all_goals
    simp only [det2, firstCol]
    ring

/-- The lift `y(1) x(-1) y(1)` of the longest element. -/
theorem weylWordLift_simple : weylWordLift pinning opposite [simple] = pt weyl := by
  refine (mul_one _).trans
    (Eq.trans ?_ (congrArg pt (?_ : lowerTri 1 * unitri (-1) * lowerTri 1 = _)))
  · rw [map_mul, map_mul, ← rootPoint_lower, ← rootPoint_upper]
    rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- A configuration of affine flags of the pinned group `SL₂` is positive exactly when the
determinants of the vectors of its pairs are. -/
theorem isPositiveAffineConfiguration_iff_det {n : ℕ} (a : Fin n → SL(2, ℝ)) :
    IsPositiveAffineConfiguration pinning opposite (fun i => flag (a i)) ↔
      ∀ i j, i < j → 0 < det2 (firstCol (a i)) (firstCol (a j)) := by
  constructor
  · intro H i j hij
    obtain ⟨T, hT, hS⟩ := exists_triangulation {(i, j)} (by
      rintro c rfl
      exact ⟨hij, by rintro d rfl h; exact h.1.false⟩)
    have h := (H [simple] ((isReducedWord_iff _).2 rfl) T hT).1 i j (hS rfl)
    rwa [weylWordLift_simple, isPositiveAffinePair_iff] at h
  · intro H w hw T hT
    obtain rfl := (isReducedWord_iff w).1 hw
    rw [weylWordLift_simple]
    exact ⟨fun i j h => (isPositiveAffinePair_iff _ _).2 (H i j (hT.1 _ h).1), fun i j k h h' h'' =>
      isPositiveAffineTriple_of_pos _ _ _ (H i j (hT.1 _ h).1) (H j k (hT.1 _ h').1)
        (H i k (hT.1 _ h'').1)⟩

end Published2.AffineFlags.SLTwo
