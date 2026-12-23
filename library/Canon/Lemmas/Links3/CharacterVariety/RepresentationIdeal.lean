import Canon.Published3.CharacterVariety.RepresentationIdeal
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ideal of the representation scheme: evaluation and the universal representation

Evaluation of polynomials at a family of matrices of determinant one that satisfies the relators
kills the ideal of the representation scheme, and the classes of the generic matrices modulo the
ideal are such a family.
-/

noncomputable section

namespace Published3.CharacterVariety

open Matrix MvPolynomial

section eval

variable {k : Type*} [CommRing k] {n : ℕ} {σ : Type*} {B : Type*} [CommRing B] [Algebra k B]

/-- Evaluation of the indeterminates at the entries of a family of matrices. -/
def evalAt (a : σ → SpecialLinearGroup (Fin n) B) : MvPolynomial (σ × Fin n × Fin n) k →ₐ[k] B :=
  aeval fun x => (a x.1).1 x.2.1 x.2.2

/-- Evaluation carries the generic matrix of a generator to its matrix in the family. -/
theorem map_evalAt_generatorMatrix (a : σ → SpecialLinearGroup (Fin n) B) (s : σ) :
    (generatorMatrix k n s).map (evalAt (k := k) a) = (a s).1 := by
  ext i j
  simp [generatorMatrix, evalAt]

/-- Evaluation carries the value of a word at the generic matrices to the value of the element
that the word represents. -/
theorem map_evalAt_wordMatrix (a : σ → SpecialLinearGroup (Fin n) B) (w : List (σ × Bool)) :
    (wordMatrix k n w).map (evalAt (k := k) a) = (FreeGroup.lift a (FreeGroup.mk w)).1 := by
  have h : ∀ x : σ × Bool, ((evalAt (k := k) a).toRingHom.mapMatrix
      (if x.2 then generatorMatrix k n x.1 else (generatorMatrix k n x.1).adjugate)) =
        (cond x.2 (a x.1) (a x.1)⁻¹).1 := by
    rintro ⟨s, b⟩
    cases b
    · have := RingHom.map_adjugate (evalAt (k := k) a).toRingHom (generatorMatrix k n s)
      simp only [Bool.false_eq_true, if_false, this, cond_false, SpecialLinearGroup.coe_inv]
      exact congrArg Matrix.adjugate (map_evalAt_generatorMatrix a s)
    · exact map_evalAt_generatorMatrix a s
  have h2 : (evalAt (k := k) a).toRingHom.mapMatrix (wordMatrix k n w) =
      (FreeGroup.lift a (FreeGroup.mk w)).1 := by
    rw [FreeGroup.lift_mk, wordMatrix, map_list_prod]
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, h] at ih ⊢
      rw [ih]
  exact h2

/-- Evaluation at a family of matrices of determinant one at which the relators are trivial kills
the ideal of the representation scheme. -/
theorem evalAt_eq_zero {rels : Set (FreeGroup σ)} (a : σ → SpecialLinearGroup (Fin n) B)
    (ha : ∀ r ∈ rels, FreeGroup.lift a r = 1) {p : MvPolynomial (σ × Fin n × Fin n) k}
    (hp : p ∈ representationIdeal k n rels) : evalAt a p = 0 := by
  have hle : representationIdeal k n rels ≤ RingHom.ker (evalAt (k := k) a) := by
    refine Ideal.span_le.2 ?_
    rintro q (⟨s, rfl⟩ | ⟨w, hw, i, j, rfl⟩)
    · have h := RingHom.map_det (evalAt (k := k) a).toRingHom (generatorMatrix k n s)
      have h1 : (evalAt (k := k) a) (generatorMatrix k n s).det = 1 :=
        h.trans ((congrArg Matrix.det (map_evalAt_generatorMatrix a s)).trans (a s).2)
      show evalAt a ((generatorMatrix k n s).det - 1) = 0
      rw [map_sub, h1, map_one, sub_self]
    · have h1 : ((wordMatrix k n w - 1).map (evalAt (k := k) a)) i j = 0 := by
        rw [Matrix.map_sub _ (map_sub _), map_evalAt_wordMatrix, ha _ hw,
          Matrix.map_one _ (map_zero _) (map_one _)]
        exact congrFun (congrFun (sub_self (1 : Matrix (Fin n) (Fin n) B)) i) j
      exact h1
  exact hle hp

end eval

section universal

variable {k : Type*} [CommRing k] {n : ℕ} {σ : Type*} (rels : Set (FreeGroup σ))

/-- The classes of the generic matrices of the generators, modulo the ideal of the representation
scheme: matrices of determinant one. -/
def classMatrix (s : σ) :
    SpecialLinearGroup (Fin n)
      (MvPolynomial (σ × Fin n × Fin n) k ⧸ representationIdeal k n rels) :=
  ⟨(generatorMatrix k n s).map (Ideal.Quotient.mkₐ k (representationIdeal k n rels)), by
    have h := RingHom.map_det (Ideal.Quotient.mk (representationIdeal k n rels))
      (generatorMatrix k n s)
    refine h.symm.trans (sub_eq_zero.1 ?_)
    rw [← map_one (Ideal.Quotient.mk (representationIdeal k n rels)), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨s, rfl⟩))⟩

/-- Evaluation at the classes of the generic matrices is the quotient map. -/
theorem evalAt_classMatrix :
    evalAt (k := k) (classMatrix (k := k) (n := n) rels) =
      Ideal.Quotient.mkₐ k (representationIdeal k n rels) :=
  MvPolynomial.algHom_ext fun x => by
    rw [evalAt, aeval_X]
    rfl

/-- The relators are trivial at the classes of the generic matrices. -/
theorem lift_classMatrix {r : FreeGroup σ} (hr : r ∈ rels) :
    FreeGroup.lift (classMatrix (k := k) (n := n) rels) r = 1 := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep r
  refine Subtype.ext (((map_evalAt_wordMatrix (k := k) (classMatrix rels) w).symm).trans ?_)
  rw [evalAt_classMatrix]
  ext i j
  have h : Ideal.Quotient.mkₐ k (representationIdeal k n rels) ((wordMatrix k n w - 1) i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨w, hr, i, j, rfl⟩))
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
  refine h.trans ?_
  rw [← Matrix.map_apply (f := Ideal.Quotient.mkₐ k (representationIdeal k n rels)),
    Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

/-- The universal representation: the representation of the presented group by the classes of the
generic matrices of the generators. -/
def classRep : PresentedGroup rels →*
    SpecialLinearGroup (Fin n)
      (MvPolynomial (σ × Fin n × Fin n) k ⧸ representationIdeal k n rels) :=
  PresentedGroup.toGroup (f := classMatrix rels) fun _ => lift_classMatrix rels

/-- The universal representation sends a generator to the class of its generic matrix. -/
theorem classRep_of (s : σ) :
    classRep (k := k) (n := n) rels (PresentedGroup.of s) = classMatrix rels s :=
  PresentedGroup.toGroup.of _

/-- The universal representation sends a generator to the class of its generic matrix, entry by
entry. -/
theorem classRep_of_apply (s : σ) (i j : Fin n) :
    (classRep (k := k) (n := n) rels (PresentedGroup.of s)).1 i j =
      Ideal.Quotient.mk (representationIdeal k n rels) (X (s, i, j)) := by
  rw [classRep_of]
  rfl

variable {rels} {B : Type*} [CommRing B] [Algebra k B]

/-- The relators of a presented group are trivial at the matrices of its generators in a
representation. -/
theorem lift_rep_of (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin n) B) {r : FreeGroup σ}
    (hr : r ∈ rels) : FreeGroup.lift (fun s => ρ (PresentedGroup.of s)) r = 1 := by
  have h : FreeGroup.lift (fun s => ρ (PresentedGroup.of s)) = ρ.comp (PresentedGroup.mk rels) :=
    FreeGroup.ext_hom _ _ fun s => by simp [PresentedGroup.of]
  rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]

/-- The algebra map from the quotient by the ideal of the representation scheme to `B` that belongs
to a representation of the presented group in `SL_n(B)`: it sends the classes of the generic
matrices to the matrices of the generators. -/
def evalRep (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin n) B) :
    (MvPolynomial (σ × Fin n × Fin n) k ⧸ representationIdeal k n rels) →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (evalAt fun s => ρ (PresentedGroup.of s))
    fun _ hp => evalAt_eq_zero _ (fun _ hr => lift_rep_of ρ hr) hp

/-- The map that belongs to `ρ` sends the entries of a generic matrix to those of the matrix of the
generator. -/
theorem evalRep_mk (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin n) B) (s : σ)
    (i j : Fin n) :
    evalRep (k := k) ρ (Ideal.Quotient.mk _ (X (s, i, j))) = (ρ (PresentedGroup.of s)).1 i j :=
  aeval_X _ _

/-- The map that belongs to `ρ` carries the universal representation to `ρ`. -/
theorem evalRep_classRep (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin n) B)
    (g : PresentedGroup rels) (i j : Fin n) :
    evalRep (k := k) ρ ((classRep (k := k) rels g).1 i j) = (ρ g).1 i j := by
  have h : (SpecialLinearGroup.map (evalRep (k := k) ρ).toRingHom).comp
      (classRep (k := k) rels) = ρ :=
    PresentedGroup.ext fun s => by
      ext i j
      exact (congrArg _ (classRep_of_apply rels s i j)).trans (evalRep_mk ρ s i j)
  exact congrArg (fun A : SpecialLinearGroup (Fin n) B => A.1 i j) (DFunLike.congr_fun h g)

end universal

end Published3.CharacterVariety

end
