import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Published2.SixjGrowth
import Canon.Published3.VolumeConjecture.SixJGrowth

/-!
# Growth rates of quantum `6j`-symbols

Three functions in the proofs about the growth of quantum invariants are the official growth rates
`Published3.trianglePhase`, `Published3.sixJPhase` and `Published2.SixjGrowth.borromeanRate`. The
rates of the triangle coefficients and of the terms for the Borromean rings agree for all arguments,
the first with halved angles. The rate of the summands is a function of four triangle sums and three
quadrilateral sums in the proofs, and of six angles officially: the two agree exactly if both kinds
of sums have the same total, and then the angles are unique.

## Main statements

* `Published2.Links.SixjGrowth.quantumSixjVolumeTerm_eq`
* `Published2.Links.SixjGrowth.quantumSixjExponent_eq`,
  `Published2.Links.SixjGrowth.existsUnique_angles`
* `Published2.Links.SixjGrowth.borromeanTermExponent_eq`
-/

namespace Published2.Links.SixjGrowth

open Published2.SixjGrowth Published3

/-- The two Lobachevsky functions agree. -/
theorem lobachevsky_eq : Real.lobachevsky = Hyperbolic.lobachevsky := rfl

/-- The rate of the triangle coefficients: the function of the proofs takes half the angles. -/
theorem quantumSixjVolumeTerm_eq (α β γ : ℝ) :
    Real.quantumSixjVolumeTerm α β γ = trianglePhase (2 * α) (2 * β) (2 * γ) := by
  rw [Real.quantumSixjVolumeTerm, trianglePhase, lobachevsky_eq]
  ring_nf

/-- The rate of the summands, for all angles. -/
theorem quantumSixjExponent_eq (θ : Fin 6 → ℝ) (Z : ℝ) :
    Real.quantumSixjExponent (triangleHalfSum θ) (quadrilateralHalfSum θ) Z = sixJPhase θ Z := by
  rw [Real.quantumSixjExponent, sixJPhase, lobachevsky_eq]

/-- Sums over triangles and over quadrilaterals come from angles exactly if they have the same
total, and then from one choice of angles only. -/
theorem existsUnique_angles (U : Fin 4 → ℝ) (V : Fin 3 → ℝ) :
    (∃! θ, triangleHalfSum θ = U ∧ quadrilateralHalfSum θ = V) ↔ ∑ i, U i = ∑ j, V j := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  constructor
  · rintro ⟨θ, ⟨rfl, rfl⟩, -⟩
    simp only [triangleHalfSum, quadrilateralHalfSum, Matrix.cons_val]
    ring
  · intro h
    refine ⟨![U 0 + U 1 - V 2, U 0 + U 2 - V 1, U 0 + U 3 - V 0, U 2 + U 3 - V 2, U 1 + U 3 - V 1,
      U 1 + U 2 - V 0], ⟨?_, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp only [triangleHalfSum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> linear_combination h / 2
    · ext i
      fin_cases i <;> simp only [quadrilateralHalfSum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> linear_combination h
    · rintro θ ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp only [triangleHalfSum, quadrilateralHalfSum, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The rate of the terms for the Borromean rings. -/
theorem borromeanTermExponent_eq : Real.borromeanTermExponent = borromeanRate := rfl

end Published2.Links.SixjGrowth
