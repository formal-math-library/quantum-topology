/-
The basis of the complex of a marked diagram by the choices of a generator in every tensor factor.
-/
import Canon.KhovanovRozansky.Complex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The basis of a tensor product of the factors of a diagram

The complex of a marked diagram is a right-bracketed tensor product of the complexes of crossings,
of the factorizations of arcs and of circles.  Each factor has a basis: a resolution and a basis
element of its factorization for a crossing, `1` or the odd generator for an arc, a power of `X`
for a circle.  A basis element of the tensor product is a choice of one basis element in every
factor.

* `KhovanovRozansky.singleGenEquiv`, `KhovanovRozansky.crossingGenEquiv`: the bases of the factors.
* `KhovanovRozansky.tensorListIndexEquiv`: the basis of a tensor product of factors.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization.GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A zero object has no basis element. -/
theorem isEmpty_gen_of_isZero {M : GradedFactorization ι n w} (h : Limits.IsZero M) :
    IsEmpty M.Gen := by
  refine ⟨fun g => M.basis.ne_zero g ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val ((Limits.IsZero.iff_id_eq_zero M).1 h))
    (M.basis g)

end MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A factorization placed in degree `0` has only its own basis elements. -/
theorem bijective_singleGen (M : GradedFactorization ι n w) :
    Function.Bijective fun g : M.Gen =>
      (⟨0, cast (congrArg GradedFactorization.Gen
        (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 M).symm) g⟩ :
        Σ i, (((HomologicalComplex.single (GradedFactorization ι n w)
          (ComplexShape.up ℤ) 0).obj M).X i).Gen) := by
  refine ⟨fun g g' h => by simpa using eq_of_heq (Sigma.mk.inj h).2, fun ⟨i, g⟩ => ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨cast (congrArg GradedFactorization.Gen
      (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 M)) g, by simp⟩
  · exact (GradedFactorization.isEmpty_gen_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)).elim g

/-- The basis of a factorization placed in degree `0`. -/
noncomputable def singleGenEquiv (M : GradedFactorization ι n w) :
    M.Gen ≃ Σ i, (((HomologicalComplex.single (GradedFactorization ι n w)
      (ComplexShape.up ℤ) 0).obj M).X i).Gen :=
  Equiv.ofBijective _ (bijective_singleGen M)

/-- The cohomological degree of a resolution of a crossing with the sign `s`: `0` for the oriented
one; for the one with a wide edge (`b` true) `1` if the crossing is positive and `-1` if not. -/
def crossingHeight (s b : Bool) : ℤ :=
  if b then (if s then 1 else -1) else 0

/-- At the two degrees of the complex of a crossing the labels of a basis are the four of a
resolution. -/
theorem gen_crossingComplexB_X (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s b : Bool) :
    ((crossingComplexB n s i₁ i₂ i₃ i₄).X (crossingHeight s b)).Gen = (Fin 2 ⊕ Fin 2) := by
  cases s <;> cases b <;> simp [crossingHeight, crossingComplexB, HomologicalComplex.double] <;> rfl

/-- The complex of a crossing has only the basis elements of its two resolutions. -/
theorem bijective_crossingGen (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : Bool) :
    Function.Bijective fun g : Bool × (Fin 2 ⊕ Fin 2) =>
      (⟨crossingHeight s g.1, cast (gen_crossingComplexB_X n i₁ i₂ i₃ i₄ s g.1).symm g.2⟩ :
        Σ i, ((crossingComplexB n s i₁ i₂ i₃ i₄).X i).Gen) := by
  constructor
  · rintro ⟨b, g⟩ ⟨b', g'⟩ h
    obtain ⟨hb, hg⟩ := Sigma.mk.inj h
    have : b = b' := by cases s <;> cases b <;> cases b' <;> simp_all [crossingHeight]
    subst this
    simpa using eq_of_heq hg
  · rintro ⟨i, g⟩
    by_cases h₀ : i = crossingHeight s false
    · subst h₀
      exact ⟨(false, cast (gen_crossingComplexB_X n i₁ i₂ i₃ i₄ s false) g), by simp⟩
    by_cases h₁ : i = crossingHeight s true
    · subst h₁
      exact ⟨(true, cast (gen_crossingComplexB_X n i₁ i₂ i₃ i₄ s true) g), by simp⟩
    refine (GradedFactorization.isEmpty_gen_of_isZero ?_).elim g
    cases s <;> simp only [crossingHeight, if_true, Bool.false_eq_true, if_false] at h₀ h₁
    · exact HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) i h₁ h₀
    · exact HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel 0 1 by simp) i h₀ h₁

/-- The basis of the complex of a crossing with the sign `s`: a resolution, true at the wide
edge, and a basis element of its factorization, even or odd. -/
noncomputable def crossingGenEquiv (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : Bool) :
    Bool × (Fin 2 ⊕ Fin 2) ≃ Σ i, ((crossingComplexB n s i₁ i₂ i₃ i₄).X i).Gen :=
  Equiv.ofBijective _ (bijective_crossingGen n i₁ i₂ i₃ i₄ s)

/-- The basis elements of a tensor product are the pairs of basis elements of the factors. -/
noncomputable def tensorGenEquiv (P Q : complex.Piece ι n) :
    (Σ i, (P.2.X i).Gen) × (Σ i, (Q.2.X i).Gen) ≃ Σ i, ((P.tensor Q).2.X i).Gen where
  toFun x := ⟨x.1.1 + x.2.1, ⟨⟨(x.1.1, x.2.1), rfl⟩, (x.1.2, x.2.2)⟩⟩
  invFun y := (⟨y.2.1.1.1, y.2.2.1⟩, ⟨y.2.1.1.2, y.2.2.2⟩)
  left_inv x := rfl
  right_inv := by
    rintro ⟨k, ⟨⟨i, j⟩, h⟩, g, g'⟩
    change i + j = k at h
    subst h
    rfl

/-- The basis of the tensor product of a list of factors: one basis element in every factor. -/
noncomputable def tensorListIndexEquiv : ∀ l : List (complex.Piece ι n),
    (∀ r : Fin l.length, Σ i, ((l.get r).2.X i).Gen) ≃
      Σ i, ((complex.Piece.tensorList l).2.X i).Gen
  | [] =>
    (@Equiv.ofUnique _ Unit ⟨⟨fun r => r.elim0⟩, fun _ => funext fun r => r.elim0⟩ _).trans
      (singleGenEquiv (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0))
  | [P] =>
    (Fin.consEquiv fun r : Fin 1 => Σ i, ((([P] : List (complex.Piece ι n)).get r).2.X i).Gen).symm.trans
      (Equiv.prodUnique _ _)
  | P :: Q :: l =>
    (Fin.consEquiv fun r : Fin (Q :: l).length.succ =>
        Σ i, (((P :: Q :: l).get r).2.X i).Gen).symm.trans
      (((Equiv.refl _).prodCongr (tensorListIndexEquiv (Q :: l))).trans (tensorGenEquiv _ _))

/-- A change of name of a factorization keeps parities and degrees of basis elements. -/
theorem parity_deg_cast {M N : GradedFactorization ι n w} (h : M = N) (g : M.Gen) :
    N.parity (cast (congrArg GradedFactorization.Gen h) g) = M.parity g ∧
      N.deg (cast (congrArg GradedFactorization.Gen h) g) = M.deg g := by
  subst h
  exact ⟨rfl, rfl⟩

/-- A factorization placed in degree `0` keeps the parities and degrees of its basis elements. -/
theorem singleGenEquiv_spec (M : GradedFactorization ι n w) (g : M.Gen) :
    let C := (HomologicalComplex.single (GradedFactorization ι n w) (ComplexShape.up ℤ) 0).obj M
    (singleGenEquiv M g).1 = 0 ∧
      (C.X (singleGenEquiv M g).1).parity (singleGenEquiv M g).2 = M.parity g ∧
      (C.X (singleGenEquiv M g).1).deg (singleGenEquiv M g).2 = M.deg g :=
  ⟨rfl, parity_deg_cast
    (HomologicalComplex.single_obj_X_self (c := ComplexShape.up ℤ) 0 M).symm g⟩

/-- The cohomological degree, the parity and the degree of a basis element of a tensor product of
factors are the sums of those of the chosen basis elements. -/
theorem tensorListIndexEquiv_spec : ∀ (l : List (complex.Piece ι n))
    (g : ∀ r : Fin l.length, Σ i, ((l.get r).2.X i).Gen),
    let T := complex.Piece.tensorList l
    let x := tensorListIndexEquiv l g
    x.1 = ∑ r, (g r).1 ∧
      (T.2.X x.1).parity x.2 = ∑ r, ((l.get r).2.X (g r).1).parity (g r).2 ∧
      (T.2.X x.1).deg x.2 = ∑ r, ((l.get r).2.X (g r).1).deg (g r).2
  | [], g => by
    have h := singleGenEquiv_spec
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0) ()
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact h
  | [P], g => by
    simp only [List.length_singleton, Finset.univ_unique, Finset.sum_singleton]
    exact ⟨rfl, rfl, rfl⟩
  | P :: Q :: l, g => by
    obtain ⟨h₁, h₂, h₃⟩ := tensorListIndexEquiv_spec (Q :: l) fun r => g r.succ
    refine ⟨?_, ?_, ?_⟩
    · refine (congrArg ((g 0).1 + ·) h₁).trans (Eq.symm ?_)
      exact Fin.sum_univ_succ fun r : Fin (Q :: l).length.succ => (g r).1
    · refine (congrArg (((P.2.X (g 0).1).parity (g 0).2) + ·) h₂).trans (Eq.symm ?_)
      exact Fin.sum_univ_succ fun r : Fin (Q :: l).length.succ =>
        (((P :: Q :: l).get r).2.X (g r).1).parity (g r).2
    · refine (congrArg (((P.2.X (g 0).1).deg (g 0).2) + ·) h₃).trans (Eq.symm ?_)
      exact Fin.sum_univ_succ fun r : Fin (Q :: l).length.succ =>
        (((P :: Q :: l).get r).2.X (g r).1).deg (g r).2

/-- A basis element of a factorization seen in an equal one has the same parity and degree. -/
theorem parity_deg_of_heq {M N : GradedFactorization ι n w} (h : N = M) {g : N.Gen} {g' : M.Gen}
    (hg : HEq g g') : N.parity g = M.parity g' ∧ N.deg g = M.deg g' := by
  subst h
  rw [eq_of_heq hg]
  exact ⟨rfl, rfl⟩

/-- In the basis of the complex of a crossing the parity of a basis element is that of its label in
the resolution, and its degree that of its label in the shifted resolution. -/
theorem crossingGenEquiv_spec (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (s : Bool) (b : Bool)
    (g : Fin 2 ⊕ Fin 2) :
    let C := crossingComplexB n s i₁ i₂ i₃ i₄
    let x := crossingGenEquiv n i₁ i₂ i₃ i₄ s (b, g)
    x.1 = crossingHeight s b ∧ (C.X x.1).parity x.2 = Sum.elim (fun _ => 0) (fun _ => 1) g ∧
      (C.X x.1).deg x.2 = if b then
          Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g - 1 + (if s then -(n : ℤ) else n)
        else Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g +
          (if s then 1 - (n : ℤ) else n - 1) := by
  refine ⟨rfl, ?_⟩
  have hg : HEq (crossingGenEquiv n i₁ i₂ i₃ i₄ s (b, g)).2 g := cast_heq _ _
  cases s <;> cases b
  · obtain ⟨hp, hd⟩ := parity_deg_of_heq (M := (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1))
      (show (crossingComplexB n false i₁ i₂ i₃ i₄).X (crossingHeight false false) = _ by
        simp [crossingHeight, crossingComplexB, HomologicalComplex.double])
      hg
    exact ⟨hp, hd⟩
  · obtain ⟨hp, hd⟩ := parity_deg_of_heq (M := (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (n : ℤ))
      (show (crossingComplexB n false i₁ i₂ i₃ i₄).X (crossingHeight false true) = _ by
        simp [crossingHeight, crossingComplexB, HomologicalComplex.double])
      hg
    exact ⟨hp, hd⟩
  · obtain ⟨hp, hd⟩ := parity_deg_of_heq (M := (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n))
      (show (crossingComplexB n true i₁ i₂ i₃ i₄).X (crossingHeight true false) = _ by
        simp [crossingHeight, crossingComplexB, HomologicalComplex.double])
      hg
    exact ⟨hp, hd⟩
  · obtain ⟨hp, hd⟩ := parity_deg_of_heq (M := (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n))
      (show (crossingComplexB n true i₁ i₂ i₃ i₄).X (crossingHeight true true) = _ by
        simp [crossingHeight, crossingComplexB, HomologicalComplex.double])
      hg
    exact ⟨hp, hd⟩

end KhovanovRozansky
