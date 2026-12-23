import Canon.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.HalfSpaceAux
import Canon.Published2.KleinModel

/-!
# The cone of an ideal simplex in Minkowski space

The points at infinity of hyperbolic 3-space as null vectors of Minkowski space and as null
Hermitian matrices span the same rays, so an ideal simplex is the part of the hyperboloid in the
cone of the vectors of its vertices.
-/

noncomputable section

open scoped OnePoint

namespace Published2.KleinModel

open LorentzModel

/-- The Hermitian matrix of the vector of a point of hyperbolic space. -/
theorem hermitianMatrix_hyperboloidPoint_eq_herm (p : Hyperbolic.UpperHalfSpace) :
    (hermitianMatrix (hyperboloidPoint p)).1 = Hyperbolic.HalfSpaceAux.herm p.z p.t := by
  have ht := p.t_pos.ne'
  have e₀ : hyperboloidPoint p 0 + hyperboloidPoint p 3 =
      p.t⁻¹ * (Complex.normSq p.z + p.t ^ 2) := by
    simp [hyperboloidPoint]
    field_simp
    ring
  have e₃ : hyperboloidPoint p 0 - hyperboloidPoint p 3 = p.t⁻¹ := by
    simp [hyperboloidPoint]
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [hermitianMatrix, Hyperbolic.HalfSpaceAux.herm, div_eq_inv_mul] using
      congrArg Complex.ofReal e₀
  · simp [hermitianMatrix, Hyperbolic.HalfSpaceAux.herm, hyperboloidPoint, Complex.ext_iff,
      ← Complex.ofReal_inv, div_eq_inv_mul]
  · simp [hermitianMatrix, Hyperbolic.HalfSpaceAux.herm, hyperboloidPoint, Complex.ext_iff,
      ← Complex.ofReal_inv, div_eq_inv_mul]
  · simpa [hermitianMatrix, Hyperbolic.HalfSpaceAux.herm] using congrArg Complex.ofReal e₃

/-- The Hermitian matrix of a point at infinity is a positive multiple of its null matrix. -/
theorem exists_hermitianMatrix_idealPoint (x : OnePoint ℂ) :
    ∃ c : ℝ, 0 < c ∧ (hermitianMatrix (idealPoint x)).1 = c • Hyperbolic.idealPointMatrix x := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨2, two_pos, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermitianMatrix, idealPoint, Hyperbolic.idealPointMatrix, Complex.ext_iff]
    norm_num
  | coe z =>
    have h : (hermitianMatrix ![Complex.normSq z + 1, 2 * z.re, 2 * z.im, Complex.normSq z - 1]).1 =
        (2 : ℝ) • Hyperbolic.idealPointMatrix z := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hermitianMatrix, Hyperbolic.idealPointMatrix, Complex.ext_iff] <;> ring
    refine ⟨(Complex.normSq z + 1)⁻¹ * 2, mul_pos (inv_pos.2
      (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos)) two_pos, ?_⟩
    rw [mul_smul, ← h, show idealPoint z = (Complex.normSq z + 1)⁻¹ • ![Complex.normSq z + 1,
      2 * z.re, 2 * z.im, Complex.normSq z - 1] from rfl, map_smul]
    rfl

/-- An ideal simplex consists of the points whose vectors are combinations of the vectors of its
vertices with nonnegative coefficients. -/
theorem mem_idealSimplex_iff (x : Fin 4 → OnePoint ℂ) (p : Hyperbolic.UpperHalfSpace) :
    p ∈ Hyperbolic.idealSimplex x ↔
      ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ hyperboloidPoint p = ∑ i, c i • idealPoint (x i) := by
  choose c hc e using fun i => exists_hermitianMatrix_idealPoint (x i)
  have h : ∀ a : Fin 4 → ℝ, hyperboloidPoint p = ∑ i, a i • idealPoint (x i) ↔
      Hyperbolic.HalfSpaceAux.herm p.z p.t =
        ∑ i, (a i * c i) • Hyperbolic.idealPointMatrix (x i) := by
    intro a
    rw [← hermitianMatrix.injective.eq_iff, Subtype.ext_iff,
      hermitianMatrix_hyperboloidPoint_eq_herm, map_sum]
    simp [map_smul, e, mul_smul]
  constructor
  · rintro ⟨a, ha, ha'⟩
    refine ⟨fun i => a i / c i, fun i => div_nonneg (ha i) (hc i).le, (h _).2 ?_⟩
    simpa [div_mul_cancel₀ _ (hc _).ne'] using ha'
  · rintro ⟨a, ha, ha'⟩
    exact ⟨fun i => a i * c i, fun i => mul_nonneg (ha i) (hc i).le, (h a).1 ha'⟩

/-- The points of the unit circle lie on the equator of the sphere at infinity. -/
theorem idealPoint_of_normSq_eq_one {z : ℂ} (h : Complex.normSq z = 1) :
    idealPoint z = ![1, z.re, z.im, 0] := by
  ext i
  fin_cases i <;> simp [idealPoint, centralProjection, h] <;> ring

end Published2.KleinModel

end
