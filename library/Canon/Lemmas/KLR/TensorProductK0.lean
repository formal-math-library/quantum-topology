import Canon.KLR.TensorProductK0
import Canon.Lemmas.KLR.TensorProductBlocks

/-!
# Classes of the projective modules of Stendhal triples

Facts on the classes `[T^λ e(s)]` of the projective modules
`KLR.TensorProductAlgebra.projModule c d Q lam s` in the Grothendieck groups of Webster's
tensor product algebras (`KLR.TensorProductAlgebra.K0.projClass`): the class of a violated
triple vanishes, the classes of all triples add up to the class of `T^λ_ν`, and a graded trace
that sends `e(s)` to `1` shows that the classes of the shifts of `T^λ e(s)` are pairwise
different.
-/

universe u v

namespace KLR

namespace TensorProductAlgebra

open KTheory.GradedK0 IdemModule LaurentPolynomial

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

variable [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

namespace K0

/-- The class `[P^κ_i]`, in the Grothendieck group of the block `T^λ_ν`, of the projective
module `T^λ_ν e(i, κ)` of a Stendhal triple `s = (i, κ)`. -/
noncomputable abbrev projClass (s : StendhalTriple lam ν) :
    KTheory.GradedK0 (grading c d Q lam ν) :=
  KTheory.SplitK0.of (projModule c d Q lam s)

/-- The class of the projective module of a triple is the class of the module cut out by the
matrix of size one with entry `e(s)`, without shift. -/
theorem projClass_eq_ofIdem (s : StendhalTriple lam ν) :
    projClass c d Q lam s = ofIdem (Datum.single (idem Q lam s) (idem_mul_idem Q lam s)
      (idem_mem_grading c d Q lam s) 0) :=
  rfl

/-- The class of the projective module of a violated triple vanishes: its idempotent is `0`
in `T^λ`. -/
theorem projClass_eq_zero {s : StendhalTriple lam ν} (h : s.IsViolated) :
    projClass c d Q lam s = 0 :=
  (projClass_eq_ofIdem c d Q lam s).trans
    ((ofIdem_single_congr (idem_eq_zero_of_isViolated Q lam h) _ _ (mul_zero 0) (zero_mem _)
      0).trans (ofIdem_single_zero _ _ 0))

/-- `q ^ a [T^λ e(s)]` is the class of `T^λ e(s)` with the grading shifted up by `a`. -/
theorem T_smul_projClass (a : ℤ) (s : StendhalTriple lam ν) :
    (T a : ℤ[T;T⁻¹]) • projClass c d Q lam s =
      ofIdem (Datum.single (idem Q lam s) (idem_mul_idem Q lam s)
        (idem_mem_grading c d Q lam s) a) :=
  T_smul_ofIdem_single (idem_mul_idem Q lam s) (idem_mem_grading c d Q lam s) a

/-- The classes of the projective modules of all Stendhal triples add up to the class of
`T^λ_ν` as a module over itself: the idempotents `e(s)` are orthogonal with sum `1`. -/
theorem sum_projClass :
    ∑ s : StendhalTriple lam ν, projClass c d Q lam s =
      ofIdem (Datum.single (1 : TensorProductAlgebra Q lam ν) (one_mul 1)
        (one_mem_grading Q lam c d) 0) := by
  have h1 : (∑ s : StendhalTriple lam ν, idem Q lam s) *
      (∑ s : StendhalTriple lam ν, idem Q lam s) = ∑ s : StendhalTriple lam ν, idem Q lam s := by
    rw [sum_idem, one_mul]
  have h2 : ∑ s : StendhalTriple lam ν, idem Q lam s ∈ grading c d Q lam ν 0 :=
    sum_mem fun s _ => idem_mem_grading c d Q lam s
  refine ((ofIdem_single_sum (fun s : StendhalTriple lam ν => idem Q lam s)
    (fun s => idem_mul_idem Q lam s) (fun s t hst => idem_mul_idem_of_ne Q lam hst)
    (fun s => idem_mem_grading c d Q lam s) 0 Finset.univ h1 h2).symm).trans ?_
  exact ofIdem_single_congr (sum_idem Q lam) _ _ _ _ 0

variable {K : Type*} [CommRing K]

/-- The graded trace of `q ^ a [T^λ e(s)]` is `χ(e(s)) T ^ a`. -/
theorem gradedTrace_T_smul_projClass (χ : TensorProductAlgebra Q lam ν →+* K)
    (hχ : ∀ (m : ℤ) (x : TensorProductAlgebra Q lam ν), m ≠ 0 → x ∈ grading c d Q lam ν m →
      χ x = 0) (a : ℤ) (s : StendhalTriple lam ν) :
    gradedTrace χ hχ ((T a : ℤ[T;T⁻¹]) • projClass c d Q lam s) =
      C (χ (idem Q lam s)) * T a := by
  rw [T_smul_projClass, gradedTrace_ofIdem_single]

/-- If a ring homomorphism `χ` to a nontrivial commutative ring vanishes in nonzero degrees and
sends `e(s)` to `1`, the classes `q ^ a [T^λ e(s)]` are pairwise different. -/
theorem T_smul_projClass_injective [Nontrivial K] (χ : TensorProductAlgebra Q lam ν →+* K)
    (hχ : ∀ (m : ℤ) (x : TensorProductAlgebra Q lam ν), m ≠ 0 → x ∈ grading c d Q lam ν m →
      χ x = 0) {s : StendhalTriple lam ν} (hs : χ (idem Q lam s) = 1) {a b : ℤ}
    (h : (T a : ℤ[T;T⁻¹]) • projClass c d Q lam s = (T b : ℤ[T;T⁻¹]) • projClass c d Q lam s) :
    a = b := by
  have h1 := congrArg (gradedTrace χ hχ) h
  rw [gradedTrace_T_smul_projClass, gradedTrace_T_smul_projClass, hs, map_one, one_mul,
    one_mul] at h1
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact WithBot.coe_injective h2

end K0

end General

end TensorProductAlgebra

end KLR
