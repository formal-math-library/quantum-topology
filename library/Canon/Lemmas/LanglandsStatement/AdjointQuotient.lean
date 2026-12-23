/-
The Lie algebras of the multiplicative and the special linear group.
-/
import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Values of the Lie algebra functor and of the adjoint quotient

The Lie algebra of `SL_n` over `R` consists of the matrices of trace zero, on which the group acts
by conjugation.  The Lie algebra of the multiplicative group is the line.

## Main results

* `LanglandsStatement.AdjointQuotient.exists_specialLinear`: the Lie algebra of `SL_n`.
* `LanglandsStatement.AdjointQuotient.exists_multiplicative`: that of the multiplicative group.
* `LanglandsStatement.AdjointQuotient.zero_fullyFaithful`: the origin of the adjoint quotient is
  fully faithful, with image the points over the origin.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations TrivSqZeroExt

namespace LanglandsStatement.AdjointQuotient

section Matrices

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The determinant of a matrix near the identity to first order. -/
theorem det_one_add_eps (M : Matrix (Fin n) (Fin n) R) :
    (1 + (DualNumber.eps : DualNumber R) • M.map (inl : R → DualNumber R)).det =
      1 + DualNumber.eps * inl M.trace := by
  have h : (M.map (inl : R → DualNumber R)).trace = inl M.trace :=
    (map_sum (inlHom R R) _ _).symm
  rw [Matrix.det_one_add_smul, h, sq, DualNumber.eps_mul_eps, mul_zero, add_zero, mul_comm]

/-- A matrix over the dual numbers that reduces to the identity. -/
theorem eq_one_add_eps {N : Matrix (Fin n) (Fin n) (DualNumber R)} (h : N.map fst = 1) :
    N = 1 + (DualNumber.eps : DualNumber R) • (N.map snd).map (inl : R → DualNumber R) := by
  ext i j
  · have hij := congrFun (congrFun h i) j
    by_cases e : i = j
    · subst e; simpa using hij
    · simpa [e] using hij
  · by_cases e : i = j
    · subst e; simp
    · simp [e]

/-- The coefficient of `ε` in a matrix near the identity. -/
theorem map_snd_one_add_eps (M : Matrix (Fin n) (Fin n) R) :
    (1 + (DualNumber.eps : DualNumber R) • M.map (inl : R → DualNumber R)).map snd = M := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · simp [e]

/-- The reduction of a matrix near the identity. -/
theorem map_fst_one_add_eps (M : Matrix (Fin n) (Fin n) R) :
    (1 + (DualNumber.eps : DualNumber R) • M.map (inl : R → DualNumber R)).map fst = 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · simp [e]

end Matrices

section SpecialLinear

variable {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k}

/-- The matrix of a tangent vector of `SL_n`: the coefficients of `ε` in its entries. -/
def lieMatrix (x : (pointReduction k (SpecialLinearFunctions k n) R).ker) :
    Matrix (Fin n) (Fin n) R :=
  (matrixOfPoint x.1).1.map snd

theorem map_fst_matrixOfPoint (x : (pointReduction k (SpecialLinearFunctions k n) R).ker) :
    (matrixOfPoint x.1).1.map fst = 1 := by
  have h := congrArg (fun p => (matrixOfPoint p).1) (MonoidHom.mem_ker.1 x.2)
  rw [map_one] at h
  exact h

theorem matrixOfPoint_eq (x : (pointReduction k (SpecialLinearFunctions k n) R).ker) :
    (matrixOfPoint x.1).1 =
      1 + (DualNumber.eps : DualNumber R) • (lieMatrix x).map (inl : R → DualNumber R) :=
  eq_one_add_eps (map_fst_matrixOfPoint x)

theorem trace_lieMatrix (x : (pointReduction k (SpecialLinearFunctions k n) R).ker) :
    (lieMatrix x).trace = 0 := by
  have h := (matrixOfPoint x.1).2
  rw [matrixOfPoint_eq, det_one_add_eps] at h
  simpa using congrArg snd h

/-- The tangent vectors of `SL_n` at the identity are the matrices of trace zero. -/
theorem bijective_lieMatrix : Function.Bijective
    (fun x : (pointReduction k (SpecialLinearFunctions k n) R).ker =>
      (⟨lieMatrix x, trace_lieMatrix x⟩ : {M : Matrix (Fin n) (Fin n) R // M.trace = 0})) := by
  constructor
  · intro x y h
    have h' : lieMatrix x = lieMatrix y := congrArg Subtype.val h
    refine Subtype.ext (bijective_matrixOfPoint.1 (Subtype.ext ?_))
    rw [matrixOfPoint_eq, matrixOfPoint_eq, h']
  · rintro ⟨M, hM⟩
    have hd : (1 + (DualNumber.eps : DualNumber R) •
        M.map (inl : R → DualNumber R)).det = 1 := by
      rw [det_one_add_eps, hM, inl_zero, mul_zero, add_zero]
    obtain ⟨p, hp⟩ := bijective_matrixOfPoint (k := k) (n := n) (R := DualNumber R).2 ⟨_, hd⟩
    refine ⟨⟨p, MonoidHom.mem_ker.2 (bijective_matrixOfPoint.1 (Subtype.ext ?_))⟩,
      Subtype.ext ?_⟩
    · rw [map_one]
      change (matrixOfPoint p).1.map fst = 1
      rw [hp, map_fst_one_add_eps]
    · change (matrixOfPoint p).1.map snd = M
      rw [hp, map_snd_one_add_eps]

/-- Conjugation by a constant point conjugates the matrix. -/
theorem lieMatrix_conjugate (g : Points k (SpecialLinearFunctions k n) R)
    (x : (pointReduction k (SpecialLinearFunctions k n) R).ker) :
    lieMatrix (conjugateByConstant k (SpecialLinearFunctions k n) R g x) =
      (matrixOfPoint g).1 * lieMatrix x * ((matrixOfPoint g)⁻¹).1 := by
  have hc (h : Points k (SpecialLinearFunctions k n) R) :
      (matrixOfPoint (constantPoint k (SpecialLinearFunctions k n) R h)).1 =
        (inlHom (R : Type u) (R : Type u)).mapMatrix (matrixOfPoint h).1 := rfl
  have hM : (matrixOfPoint (conjugateByConstant k (SpecialLinearFunctions k n) R g x).1).1 =
      1 + (DualNumber.eps : DualNumber R) •
        ((matrixOfPoint g).1 * lieMatrix x * ((matrixOfPoint g)⁻¹).1).map
          (inl : R → DualNumber R) := by
    change (matrixOfPoint (constantPoint k _ R g * x.1 * (constantPoint k _ R g)⁻¹)).1 = _
    rw [← map_inv, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hc, hc, matrixOfPoint_eq x, mul_add, mul_one, add_mul,
      ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.SpecialLinearGroup.coe_one, map_one, mul_smul_comm, smul_mul_assoc, map_inv]
    congr 2
    exact ((map_mul (inlHom (R : Type u) (R : Type u)).mapMatrix _ _).trans
      (congrArg (· * _) (map_mul (inlHom (R : Type u) (R : Type u)).mapMatrix _ _))).symm
  change (matrixOfPoint (conjugateByConstant k _ R g x).1).1.map snd = _
  rw [hM, map_snd_one_add_eps]

variable (k n) in
/-- The Lie algebra of `SL_n`: its points over `R` are the matrices of trace zero, naturally in `R`,
and the group acts on them by conjugation. -/
theorem exists_specialLinear :
    ∃ e : ∀ R : CommAlgCat.{u} k, (lieAlgebraFunctor k (SpecialLinearFunctions k n)).obj R ≃
        {M : Matrix (Fin n) (Fin n) R // M.trace = 0},
      (∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
        (x : (lieAlgebraFunctor k (SpecialLinearFunctions k n)).obj R),
        (e S ((lieAlgebraFunctor k (SpecialLinearFunctions k n)).map f x)).1 =
          (e R x).1.map f.hom) ∧
      ∀ (R : CommAlgCat.{u} k) (g : Points k (SpecialLinearFunctions k n) R)
        (x : (lieAlgebraFunctor k (SpecialLinearFunctions k n)).obj R),
        (e R ((adjointActedFunctor k (SpecialLinearFunctions k n)).act R g x)).1 =
          (matrixOfPoint g).1 * (e R x).1 * ((matrixOfPoint g)⁻¹).1 :=
  ⟨fun _ => Equiv.ofBijective _ bijective_lieMatrix, fun _ _ => rfl,
    fun _ g x => lieMatrix_conjugate g x⟩

end SpecialLinear

section Multiplicative

variable {k : Type u} [CommRing k]

/-- The unit of the dual numbers with reduction one and the given coefficient of `ε`. -/
def unitOneAdd {R : Type*} [CommRing R] (a : R) : (DualNumber R)ˣ where
  val := 1 + inr a
  inv := 1 - inr a
  val_inv := TrivSqZeroExt.ext (by simp) (by simp)
  inv_val := TrivSqZeroExt.ext (by simp) (by simp)

theorem fst_unitOfPoint {R : CommAlgCat.{u} k}
    (x : (pointReduction k (AddMonoidAlgebra k ℤ) R).ker) :
    (unitOfPoint x.1 : DualNumber R).fst = 1 := by
  have h := congrArg (fun p => (unitOfPoint p : (R : Type u))) (MonoidHom.mem_ker.1 x.2)
  rw [map_one] at h
  exact h

variable (k) in
/-- The Lie algebra of the multiplicative group is the line: its points over `R` are the units
`1 + a ε` for `a` in `R`, naturally in `R`. -/
theorem exists_multiplicative :
    ∃ e : ∀ R : CommAlgCat.{u} k, (lieAlgebraFunctor k (AddMonoidAlgebra k ℤ)).obj R ≃ R,
      (∀ (R : CommAlgCat.{u} k) (x : (pointReduction k (AddMonoidAlgebra k ℤ) R).ker),
        (unitOfPoint x.1 : DualNumber R) = 1 + inr (e R x)) ∧
      ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
        (x : (lieAlgebraFunctor k (AddMonoidAlgebra k ℤ)).obj R),
        e S ((lieAlgebraFunctor k (AddMonoidAlgebra k ℤ)).map f x) = f.hom (e R x) := by
  have hb (R : CommAlgCat.{u} k) : Function.Bijective
      fun x : (pointReduction k (AddMonoidAlgebra k ℤ) R).ker =>
        (unitOfPoint x.1 : DualNumber R).snd := by
    constructor
    · intro x y h
      exact Subtype.ext (bijective_unitOfPoint.1 (Units.ext (TrivSqZeroExt.ext
        ((fst_unitOfPoint x).trans (fst_unitOfPoint y).symm) h)))
    · intro a
      obtain ⟨p, hp⟩ := (bijective_unitOfPoint (k := k) (R := DualNumber R)).2 (unitOneAdd a)
      refine ⟨⟨p, MonoidHom.mem_ker.2 (bijective_unitOfPoint.1 (Units.ext ?_))⟩, ?_⟩
      · rw [map_one]
        change (unitOfPoint p : DualNumber R).fst = 1
        rw [hp]
        simp [unitOneAdd]
      · change (unitOfPoint p : DualNumber R).snd = a
        rw [hp]
        simp [unitOneAdd]
  exact ⟨fun R => Equiv.ofBijective _ (hb R), fun R x => TrivSqZeroExt.ext
    (by simpa using fst_unitOfPoint x) (zero_add _).symm, fun _ _ => rfl⟩

end Multiplicative

section Zero

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The origin of the adjoint quotient is fully faithful: the automorphisms of the point zero over
`R` are all of `G(R)`.  The points isomorphic to its values are those over the origin. -/
theorem zero_fullyFaithful :
    (adjointQuotientZero k H).toFunctor.Full ∧ (adjointQuotientZero k H).toFunctor.Faithful ∧
      ∀ b : (adjointActedFunctor k H).QuotientPoint,
        (∃ a, Nonempty ((adjointQuotientZero k H).toFunctor.obj a ≅ b)) ↔
          b.point = (1 : (pointReduction k H b.base).ker) := by
  refine ⟨⟨fun f => ⟨⟨f.base, f.elem, rfl⟩, rfl⟩⟩, ⟨fun {a b f g} h => ?_⟩,
    fun b => ⟨fun ⟨a, ⟨i⟩⟩ => ?_, fun h => ?_⟩⟩
  · let z (R : CommAlgCat.{u} k) : (adjointActedFunctor k H).QuotientPoint :=
      ⟨R, (1 : (pointReduction k H R).ker)⟩
    exact ActedFunctor.QuotientPoint.Hom.ext
      (congrArg (fun m : z a.base ⟶ z b.base => m.base) h)
      (congrArg (fun m : z a.base ⟶ z b.base => m.elem) h)
  · have h := i.hom.act_map
    have h1 : (adjointActedFunctor k H).space.map i.hom.base (1 : (pointReduction k H a.base).ker) =
        (1 : (pointReduction k H b.base).ker) :=
      (NatTrans.naturality_apply (zeroSection k H).toNatTrans i.hom.base PUnit.unit).symm
    have h2 := ((zeroSection k H).equivariant b.base i.hom.elem PUnit.unit).symm
    exact h.symm.trans ((congrArg _ h1).trans h2)
  · exact ⟨⟨b.base, PUnit.unit⟩, ⟨eqToIso (congrArg (ActedFunctor.QuotientPoint.mk b.base) h.symm)⟩⟩

end Zero

end LanglandsStatement.AdjointQuotient

end
