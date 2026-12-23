/-
The coordinate ring of the scheme of matrices of framed representations.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.FramedMatrices
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Generic matrices of framed representations

The matrices of framed representations are the points of an affine scheme over `ℚ`, which is closed
in a product of general linear groups.

## Main definitions

* `FockGoncharov.GenericRing m g n`: the coordinate ring of the product of groups.
* `FockGoncharov.FramedMatrices.Ring m g n`: the coordinate ring of the scheme.
* `FockGoncharov.FramedMatrices.universal`: the matrices over this ring of which all others are
  images.
-/

open Matrix MvPolynomial
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

/-- The names of the matrices `a_i, b_i, h_k, t_k`. -/
abbrev MatrixIndex (g n : ℕ) : Type := Fin g ⊕ Fin g ⊕ Fin n ⊕ Fin n

/-- The variables: the entries of the matrices and the scalar. -/
abbrev MatrixVar (m g n : ℕ) : Type := Option (MatrixIndex g n × Fin m × Fin m)

/-- The generic matrices, with variables as entries. -/
def variableMatrix (m : ℕ) (j : MatrixIndex g n) :
    Matrix (Fin m) (Fin m) (MvPolynomial (MatrixVar m g n) ℚ) :=
  of fun p q => X (some (j, p, q))

variable (m g n) in
/-- The product of the determinants of the generic matrices and the scalar. -/
def variableDet : MvPolynomial (MatrixVar m g n) ℚ :=
  X none * ∏ j, (variableMatrix m j).det

variable (m g n) in
/-- The ring of **generic invertible matrices** and a generic unit over `ℚ`. -/
abbrev GenericRing : Type := Localization.Away (variableDet m g n)

theorem isUnit_algebraMap_det (j : MatrixIndex g n) :
    IsUnit (algebraMap _ (GenericRing m g n) (variableMatrix m j).det) :=
  isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _))
    (IsLocalization.Away.algebraMap_isUnit (variableDet m g n))

/-- The generic invertible matrices. -/
def genericMatrix (j : MatrixIndex g n) : GL (Fin m) (GenericRing m g n) :=
  GeneralLinearGroup.mk'' ((variableMatrix m j).map (algebraMap _ _)) (by
    have h := isUnit_algebraMap_det (m := m) j
    rwa [RingHom.map_det] at h)

variable (m g n) in
/-- The generic unit. -/
def genericUnit : (GenericRing m g n)ˣ :=
  IsUnit.unit (a := algebraMap _ _ (X none)) (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _))
    (IsLocalization.Away.algebraMap_isUnit (variableDet m g n)))

variable {R : Type*} [CommRing R]

/-- Homomorphisms from the ring of generic matrices are determined by the images of these. -/
theorem genericRing_hom_ext {f f' : GenericRing m g n →+* R}
    (h : ∀ j, GeneralLinearGroup.map f (genericMatrix j) =
      GeneralLinearGroup.map f' (genericMatrix j))
    (h' : f (genericUnit m g n).1 = f' (genericUnit m g n).1) : f = f' := by
  refine IsLocalization.ringHom_ext (.powers (variableDet m g n))
    (MvPolynomial.ringHom_ext (fun r => ?_) fun v => ?_)
  · exact congr($(Subsingleton.elim ((f.comp (algebraMap _ _)).comp C)
      ((f'.comp (algebraMap _ _)).comp C)) r)
  · rcases v with - | ⟨j, p, q⟩
    · exact h'
    · exact congr($(h j) p q)

variable [Algebra ℚ R]

/-- Invertible matrices and a unit are the images of the generic ones. -/
theorem exists_genericRing_algHom (u : MatrixIndex g n → GL (Fin m) R) (c : Rˣ) :
    ∃ f : GenericRing m g n →ₐ[ℚ] R,
      (∀ j, GeneralLinearGroup.map f.toRingHom (genericMatrix j) = u j) ∧
        f (genericUnit m g n).1 = c := by
  let v : MatrixVar m g n → R
    | none => c
    | some (j, p, q) => u j p q
  have hv (j : MatrixIndex g n) : (aeval v).mapMatrix (variableMatrix m j) = (u j).1 := by
    ext p q
    simp [variableMatrix, v]
  have hu : IsUnit (aeval v (variableDet m g n)) := by
    rw [variableDet, map_mul, map_prod, aeval_X]
    refine c.isUnit.mul (IsUnit.prod_univ_iff.2 fun j => ?_)
    rw [AlgHom.map_det, hv]
    exact (isUnit_iff_isUnit_det _).1 (u j).isUnit
  let f : GenericRing m g n →ₐ[ℚ] R := IsLocalization.liftAlgHom (M := .powers (variableDet m g n))
    (f := aeval v) (by
      rintro ⟨_, k, rfl⟩
      rw [map_pow]
      exact hu.pow k)
  have hf (x : MvPolynomial (MatrixVar m g n) ℚ) : f (algebraMap _ _ x) = aeval v x :=
    IsLocalization.lift_eq _ x
  refine ⟨f, fun j => Units.ext ?_, ?_⟩
  · rw [← hv]
    ext p q
    exact hf _
  · exact (hf _).trans (aeval_X v none)

variable (m g n) in
/-- The word in the generic matrices. -/
def genericWord : GL (Fin m) (GenericRing m g n) :=
  surfaceWord (fun i => genericMatrix (.inl i)) (fun i => genericMatrix (.inr (.inl i)))
    fun k => genericMatrix (.inr (.inr (.inl k))) * genericMatrix (.inr (.inr (.inr k))) *
      (genericMatrix (.inr (.inr (.inl k))))⁻¹

variable (m g n) in
/-- The equations of the scheme of matrices of framed representations: the word in the generic
matrices is scalar, and the last matrices are upper triangular. -/
def framedRelation : (Fin m × Fin m) ⊕ (Fin n × {p : Fin m × Fin m // p.2 < p.1}) →
    GenericRing m g n
  | .inl (p, q) => genericWord m g n p q - GeneralLinearGroup.scalar (Fin m) (genericUnit m g n) p q
  | .inr (k, p) => genericMatrix (.inr (.inr (.inr k))) p.1.1 p.1.2

namespace FramedMatrices

/-- The images of the generic matrices along a homomorphism that kills the equations. -/
@[simps]
def ofHom {R : Type*} [CommRing R] (f : GenericRing m g n →+* R)
    (hf : ∀ i, f (framedRelation m g n i) = 0) : FramedMatrices m g n R where
  a i := GeneralLinearGroup.map f (genericMatrix (.inl i))
  b i := GeneralLinearGroup.map f (genericMatrix (.inr (.inl i)))
  h k := GeneralLinearGroup.map f (genericMatrix (.inr (.inr (.inl k))))
  t k := GeneralLinearGroup.map f (genericMatrix (.inr (.inr (.inr k))))
  c := Units.map f (genericUnit m g n)
  blockTriangular k p q hpq := hf (.inr (k, ⟨(p, q), hpq⟩))
  relation := by
    simp only [← map_mul, ← map_inv]
    rw [← map_surfaceWord]
    refine Units.ext (Matrix.ext fun p q => ?_)
    refine (sub_eq_zero.1 ((map_sub f _ _).symm.trans (hf (.inl (p, q))))).trans ?_
    simp [diagonal_apply, apply_ite f]

variable (m g n) in
/-- The **coordinate ring** of the scheme of matrices of framed representations. -/
abbrev Ring : Type :=
  GenericRing m g n ⧸ Ideal.span (Set.range (framedRelation m g n))

variable (m g n) in
/-- The **universal matrices** of framed representations. -/
def universal : FramedMatrices m g n (Ring m g n) :=
  ofHom (Ideal.Quotient.mk _) fun i =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i))

instance : Algebra.FiniteType ℚ (Ring m g n) :=
  have : Algebra.FiniteType (MvPolynomial (MatrixVar m g n) ℚ) (GenericRing m g n) :=
    IsLocalization.finiteType_of_monoid_fg (.powers (variableDet m g n)) _
  have : Algebra.FiniteType ℚ (GenericRing m g n) :=
    .trans (S := MvPolynomial (MatrixVar m g n) ℚ) inferInstance this
  inferInstance

/-- Homomorphisms from the coordinate ring are determined by the images of the universal
matrices. -/
theorem hom_ext {S : Type*} [CommRing S] {f f' : Ring m g n →+* S}
    (h : (universal m g n).map f = (universal m g n).map f') : f = f' := by
  refine Ideal.Quotient.ringHom_ext
    (genericRing_hom_ext (fun j => ?_) (congrArg (fun y => y.c.1) h))
  refine Units.ext (Matrix.ext fun p q => ?_)
  rcases j with i | i | k | k
  exacts [congr($(congrArg FramedMatrices.a h) i p q), congr($(congrArg FramedMatrices.b h) i p q),
    congr($(congrArg FramedMatrices.h h) k p q), congr($(congrArg FramedMatrices.t h) k p q)]

/-- **Matrices of framed representations are the points of the coordinate ring.** -/
theorem exists_map_universal_eq (y : FramedMatrices m g n R) :
    ∃ f : Ring m g n →ₐ[ℚ] R, (universal m g n).map f.toRingHom = y := by
  obtain ⟨f, hf, hc⟩ := exists_genericRing_algHom
    (Sum.elim y.a (Sum.elim y.b (Sum.elim y.h y.t))) y.c
  have hw : GeneralLinearGroup.map f.toRingHom (genericWord m g n) = .scalar (Fin m) y.c := by
    rw [← y.relation, genericWord, map_surfaceWord]
    simp only [map_mul, map_inv, hf]
    rfl
  have h (i) : f (framedRelation m g n i) = 0 := by
    rcases i with ⟨p, q⟩ | ⟨k, p⟩
    · refine (map_sub f _ _).trans (sub_eq_zero.2 (congr($hw p q).trans ?_))
      simp [diagonal_apply, apply_ite f, hc]
    · exact congr($(hf (.inr (.inr (.inr k)))) p.1.1 p.1.2).trans (y.blockTriangular k p.2)
  refine ⟨Ideal.Quotient.liftₐ _ f fun x hx => ?_, ?_⟩
  · exact (Ideal.span_le (I := RingHom.ker f)).2 (Set.range_subset_iff.2 h) hx
  · exact FramedMatrices.ext (funext fun i => hf (.inl i)) (funext fun i => hf (.inr (.inl i)))
      (funext fun k => hf (.inr (.inr (.inl k)))) (funext fun k => hf (.inr (.inr (.inr k))))
      (Units.ext hc)

end FramedMatrices

end FockGoncharov
