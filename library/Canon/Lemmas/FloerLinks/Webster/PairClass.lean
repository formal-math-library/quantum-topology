import Canon.FoamCategories.Webster.Coevaluation
import Canon.FoamCategories.Webster.DerivedCategory

/-!
# The classes of diagrams in the module of a pair

The module `L_λ` of a pair of labels is the quotient of the block by what is killed, shifted down
by the shift of the box. This file names the quotient map, for any second label.

## Main definitions

* `FloerLinks.Webster.pairObj`: the module as a finite-dimensional graded module.
* `FloerLinks.Webster.pairClass`: the class of a diagram in it.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open QuantumGroup KLR KLR.CupCap FoamCat.Webster

variable {I : Type u} [Fintype I] (C : CartanDatum I) (D : ℕ) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I)
  (lam mu : I → ℕ)

/-- The module of a pair as a finite-dimensional graded module. -/
abbrev pairObj : Mod C Q D ![lam, mu] (content C w lam) :=
  ⟨pairModule C Q D w lam mu, finite_pairModule C Q D w lam mu⟩

/-- The quotient map onto the module of a pair, before the shift of the degrees. -/
abbrev pairQuotient :=
  GradedModuleCatB.quotObjπ _ (GradedModuleCatB.isHomogeneous_span
    (exists_deg_of_mem_killed C Q D w lam mu))

/-- The class of a diagram in the module of a pair. -/
def pairClass : Block C Q w lam mu →ₗ[k]
    (toVector C Q D ![lam, mu]).obj (pairObj C D Q w lam mu) where
  toFun z := (pairQuotient C D Q w lam mu).1 z
  map_add' z z' := (pairQuotient C D Q w lam mu).1.map_add z z'
  map_smul' r z :=
    (congrArg (pairQuotient C D Q w lam mu).1 (Algebra.smul_def r z)).trans
      ((pairQuotient C D Q w lam mu).1.map_smul (algebraMap k (Block C Q w lam mu) r) z)

omit [Fintype I] in
/-- Every element of the module is the class of a diagram. -/
theorem pairClass_surjective : Function.Surjective (pairClass C D Q w lam mu) :=
  fun x => Submodule.mkQ_surjective _ x

omit [Fintype I] in
/-- The class of a product. -/
theorem smul_pairClass (a z : Block C Q w lam mu) :
    a • ofVector (pairClass C D Q w lam mu z) = ofVector (pairClass C D Q w lam mu (a * z)) :=
  ((pairQuotient C D Q w lam mu).1.map_smul a z).symm

omit [Fintype I] in
/-- The classes that vanish are those of the killed diagrams. -/
theorem pairClass_eq_zero {z : Block C Q w lam mu} :
    pairClass C D Q w lam mu z = 0 ↔ z ∈ Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)) :=
  Submodule.Quotient.mk_eq_zero (M := GradedModuleCatB.regular (TensorProductAlgebra.grading
    (form C D) (symmetrizer C D) Q ![lam, mu] (content C w lam))) _

omit [Fintype I] in
/-- The elements of degree `n` are the classes of the diagrams of degree `n + D σ`. -/
theorem mem_pairObj_deg {n : ℤ}
    {x : (toVector C Q D ![lam, mu]).obj (pairObj C D Q w lam mu)} :
    ofVector x ∈ (pairObj C D Q w lam mu).obj.deg n ↔
      ∃ z ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
        ![lam, mu] (content C w lam) (n + D * boxShift C w lam),
        pairClass C D Q w lam mu z = x := by
  rw [← sub_neg_eq_add]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, e⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, e⟩⟩

end FloerLinks.Webster
