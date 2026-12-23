/-
The algebra of the linearised operator at a constant connection with three independent components.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Complex.Basic

/-!
# The bracket and the symbol on quadruples of triples

At the connection `J₀ dx⁰ + J₁ dx¹ + J₂ dx²` of the flat three-torus, with `J` the standard basis
of `so(3)`, the part of the extended Hessian without derivatives is the map `bracketMap` of
quadruples of triples.  It satisfies `(M - 2) (M + 1) = 0`, with a four-dimensional eigenspace for
the eigenvalue `2` and an eight-dimensional one for `-1`.  The part with derivatives has on a
Fourier mode the map `symbolMap`, whose square is a scalar.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.bracketMap`, `GaugeAnalysis.WebSpectralFlow.symbolMap`.
* `GaugeAnalysis.WebSpectralFlow.risingVector`, `GaugeAnalysis.WebSpectralFlow.fallingVector`: the two
  eigenbases, with the coordinate maps `risingCoord`, `fallingCoord`.

## Main results

* `GaugeAnalysis.WebSpectralFlow.bracketMap_bracketMap`,
  `GaugeAnalysis.WebSpectralFlow.symbolMap_symbolMap`.
* `GaugeAnalysis.WebSpectralFlow.eq_sum_risingVector`, `GaugeAnalysis.WebSpectralFlow.eq_sum_fallingVector`.
-/

open Matrix

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

variable {R : Type*} [CommRing R]

/-- The bracket part: on `(γ, b)` it is `(∑ e_μ × b_μ, e_{μ+1} × b_{μ+2} - e_{μ+2} × b_{μ+1} -
e_μ × γ)`, in the coordinates of `so(3)`. -/
def bracketMap (v : Fin 4 → Fin 3 → R) : Fin 4 → Fin 3 → R :=
  Fin.cons (∑ μ : Fin 3, Pi.single μ 1 ⨯₃ v μ.succ) fun μ =>
    Pi.single (μ + 1) 1 ⨯₃ v (μ + 2).succ - Pi.single (μ + 2) 1 ⨯₃ v (μ + 1).succ -
      Pi.single μ 1 ⨯₃ v 0

/-- The derivative part on a mode: `a` stands for the gradient. -/
def symbolMap (a : Fin 3 → R) (v : Fin 4 → Fin 3 → R) : Fin 4 → Fin 3 → R :=
  Fin.cons (∑ μ : Fin 3, a μ • v μ.succ) fun μ =>
    -(a μ • v 0) + (a (μ + 1) • v (μ + 2).succ - a (μ + 2) • v (μ + 1).succ)

/-- The rows of the bracket part. -/
theorem bracketMap_eq (v : Fin 4 → Fin 3 → R) :
    bracketMap v = ![![v 2 2 - v 3 1, v 3 0 - v 1 2, v 1 1 - v 2 0],
      ![v 2 1 + v 3 2, v 0 2 - v 2 0, -v 0 1 - v 3 0],
      ![-v 0 2 - v 1 1, v 3 2 + v 1 0, v 0 0 - v 3 1],
      ![v 0 1 - v 1 2, -v 0 0 - v 2 2, v 1 0 + v 2 1]] := by
  funext k l
  refine Fin.cases ?_ (fun μ => ?_) k
  · fin_cases l <;> simp [bracketMap, cross_apply, Fin.sum_univ_three] <;> ring
  · simp only [bracketMap, Fin.cons_succ]
    fin_cases μ <;> fin_cases l <;> simp [cross_apply] <;> ring

/-- The rows of the symbol. -/
theorem symbolMap_eq (a : Fin 3 → R) (v : Fin 4 → Fin 3 → R) :
    symbolMap a v = ![a 0 • v 1 + a 1 • v 2 + a 2 • v 3,
      -(a 0 • v 0) + (a 1 • v 3 - a 2 • v 2), -(a 1 • v 0) + (a 2 • v 1 - a 0 • v 3),
      -(a 2 • v 0) + (a 0 • v 2 - a 1 • v 1)] := by
  funext k
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp [symbolMap, Fin.sum_univ_three]
  · simp only [symbolMap, Fin.cons_succ]
    fin_cases μ <;> simp

/-- The bracket part is additive. -/
theorem bracketMap_add (v w : Fin 4 → Fin 3 → R) :
    bracketMap (v + w) = bracketMap v + bracketMap w := by
  funext k
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp [bracketMap, Finset.sum_add_distrib]
  · simp [bracketMap]
    abel

/-- The bracket part commutes with multiples. -/
theorem bracketMap_smul (r : R) (v : Fin 4 → Fin 3 → R) :
    bracketMap (r • v) = r • bracketMap v := by
  funext k
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp [bracketMap, Finset.smul_sum]
  · simp [bracketMap, smul_sub]

/-- The symbol is additive. -/
theorem symbolMap_add (a : Fin 3 → R) (v w : Fin 4 → Fin 3 → R) :
    symbolMap a (v + w) = symbolMap a v + symbolMap a w := by
  funext k
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp [symbolMap, Finset.sum_add_distrib]
  · simp [symbolMap]
    abel

/-- The symbol commutes with multiples. -/
theorem symbolMap_smul (a : Fin 3 → R) (r : R) (v : Fin 4 → Fin 3 → R) :
    symbolMap a (r • v) = r • symbolMap a v := by
  funext k
  refine Fin.cases ?_ (fun μ => ?_) k
  · simp [symbolMap, Finset.smul_sum, smul_comm r]
  · simp [symbolMap, smul_sub, smul_comm r]

/-- The bracket part has the eigenvalues `2` and `-1` only. -/
theorem bracketMap_bracketMap (v : Fin 4 → Fin 3 → R) :
    bracketMap (bracketMap v) = bracketMap v + (2 : R) • v := by
  funext k l
  simp only [bracketMap_eq]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- The square of the symbol is a scalar. -/
theorem symbolMap_symbolMap (a : Fin 3 → R) (v : Fin 4 → Fin 3 → R) :
    symbolMap a (symbolMap a v) = (-∑ μ, a μ ^ 2) • v := by
  funext k l
  simp only [symbolMap_eq]
  fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring

/-- The bracket part has real coefficients. -/
theorem bracketMap_ofReal (v : Fin 4 → Fin 3 → ℝ) :
    bracketMap (fun k l => (v k l : ℂ)) = fun k l => ((bracketMap v k l : ℝ) : ℂ) := by
  funext k l
  simp only [bracketMap_eq]
  fin_cases k <;> fin_cases l <;> simp

/-- A basis of the eigenvectors of the bracket part for the eigenvalue `2`: the identity, and for
each direction a section with a skew 1-form. -/
def risingVector : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 1, 0], ![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- A basis of the eigenvectors of the bracket part for the eigenvalue `-1`: the symmetric
1-forms of trace zero, and for each direction a section with a skew 1-form. -/
def fallingVector : Fin 8 → Fin 4 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
    ![![2, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 1, 0]],
    ![![0, 2, 0], ![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
    ![![0, 0, 2], ![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

/-- The coordinates in the basis for the eigenvalue `2`. -/
def risingCoord (v : Fin 4 → Fin 3 → ℝ) : Fin 4 → ℝ := ![v 1 0, v 0 0, v 0 1, v 0 2]

/-- The coordinates in the basis for the eigenvalue `-1`. -/
def fallingCoord (v : Fin 4 → Fin 3 → ℝ) : Fin 8 → ℝ :=
  ![v 1 0, -v 3 2, (v 2 2 + v 3 1) / 2, (v 1 2 + v 3 0) / 2, (v 1 1 + v 2 0) / 2,
    v 0 0 / 2, v 0 1 / 2, v 0 2 / 2]

/-- These vectors are eigenvectors for the eigenvalue `2`. -/
theorem bracketMap_risingVector (j : Fin 4) :
    bracketMap (risingVector j) = (2 : ℝ) • risingVector j := by
  funext k l
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bracketMap_eq, risingVector] <;> norm_num

/-- These vectors are eigenvectors for the eigenvalue `-1`. -/
theorem bracketMap_fallingVector (j : Fin 8) :
    bracketMap (fallingVector j) = -fallingVector j := by
  funext k l
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bracketMap_eq, fallingVector] <;> norm_num

/-- An eigenvector for the eigenvalue `2` is the combination of the basis with its coordinates. -/
theorem eq_sum_risingVector {v : Fin 4 → Fin 3 → ℝ} (h : bracketMap v = (2 : ℝ) • v) :
    v = ∑ j, risingCoord v j • risingVector j := by
  have e := fun k l => congrFun (congrFun h k) l
  simp [bracketMap_eq, Fin.forall_fin_succ] at e
  funext k l
  fin_cases k <;> fin_cases l <;>
    simp [risingCoord, risingVector, Fin.sum_univ_four] <;> linarith [e]

/-- An eigenvector for the eigenvalue `-1` is the combination of the basis with its coordinates. -/
theorem eq_sum_fallingVector {v : Fin 4 → Fin 3 → ℝ} (h : bracketMap v = -v) :
    v = ∑ j, fallingCoord v j • fallingVector j := by
  have e := fun k l => congrFun (congrFun h k) l
  simp [bracketMap_eq, Fin.forall_fin_succ] at e
  funext k l
  fin_cases k <;> fin_cases l <;>
    simp [fallingCoord, fallingVector, Fin.sum_univ_eight] <;> linarith [e]

/-- The coordinates of a combination of the basis for the eigenvalue `2`. -/
theorem risingCoord_sum (c : Fin 4 → ℝ) : risingCoord (∑ j, c j • risingVector j) = c := by
  funext j
  fin_cases j <;> simp [risingCoord, risingVector, Fin.sum_univ_four]

/-- The coordinates of a combination of the basis for the eigenvalue `-1`. -/
theorem fallingCoord_sum (c : Fin 8 → ℝ) : fallingCoord (∑ j, c j • fallingVector j) = c := by
  funext j
  fin_cases j <;> simp [fallingCoord, fallingVector, Fin.sum_univ_eight] <;> ring

end GaugeAnalysis.WebSpectralFlow

end
