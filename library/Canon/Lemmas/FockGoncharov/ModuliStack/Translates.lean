/-
Families of matrices up to conjugation, scalars and upper triangular matrices.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Translates of families of matrices

A framed representation is given by an invertible matrix for each loop `l`, up to scalars, and one
for each flag `f`, up to upper triangular matrices on the right.  The families that give the
translates by invertible matrices of the framed representation of a family `y` are parametrised by
an open part of an affine space, once the first entry of one triangular matrix is made `1`.

## Main definitions and statements

* `FockGoncharov.IsTranslate a y' y`: the family `y'` gives the translate by `a` of that of `y`.
* `FockGoncharov.TranslateVar`: the parameters.
* `FockGoncharov.translate θ y`: the family with parameters `θ`.
* `FockGoncharov.IsTranslate.exists_translate_eq`: every translate has parameters.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

variable {m : ℕ} {L F : Type*} {R S : Type*} [CommRing R] [CommRing S]

/-- The family `y'` gives the translate by `a` of the framed representation given by `y`. -/
structure IsTranslate (a : GL (Fin m) R) (y' y : L ⊕ F → GL (Fin m) R) : Prop where
  loop (l : L) : ∃ u : Rˣ, (y' (.inl l) : Matrix (Fin m) (Fin m) R) =
    (u : R) • ((a * y (.inl l) * a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)
  flag (f : F) : (((a * y (.inr f))⁻¹ * y' (.inr f) : GL (Fin m) R) :
    Matrix (Fin m) (Fin m) R).IsUpperTriangular

variable [NeZero m] {f₀ : F}

/-- The parameters of translates: the entries of a matrix, the entries on and above the diagonal of
a matrix for each flag, without one of them, and a number for each loop. -/
abbrev TranslateVar (m : ℕ) [NeZero m] (L : Type*) {F : Type*} (f₀ : F) : Type _ :=
  (Fin m × Fin m) ⊕ {q : F × Fin m × Fin m // q.2.1 ≤ q.2.2 ∧ q ≠ (f₀, 0, 0)} ⊕ L

namespace TranslateVar

/-- The matrix with parameters `θ`. -/
def mover (θ : TranslateVar m L f₀ → R) : Matrix (Fin m) (Fin m) R :=
  of fun i j => θ (.inl (i, j))

open Classical in
/-- The upper triangular matrix of a flag with parameters `θ`. -/
def triangular (θ : TranslateVar m L f₀ → R) (f : F) : Matrix (Fin m) (Fin m) R :=
  of fun i j => if h : i ≤ j ∧ (f, i, j) ≠ (f₀, 0, 0) then θ (.inr (.inl ⟨(f, i, j), h⟩))
    else if i = j then 1 else 0

theorem isUpperTriangular_triangular (θ : TranslateVar m L f₀ → R) (f : F) :
    (triangular θ f).IsUpperTriangular := fun i j (hij : j < i) => by
  rw [triangular, of_apply, dif_neg fun h => absurd h.1 hij.not_ge, if_neg hij.ne']

theorem triangular_zero_zero (θ : TranslateVar m L f₀ → R) : triangular θ f₀ 0 0 = 1 := by
  rw [triangular, of_apply, dif_neg fun h => h.2 rfl, if_pos rfl]

/-- The parameters are read off the matrices and numbers. -/
theorem exists_param (a : Matrix (Fin m) (Fin m) R) (t : F → Matrix (Fin m) (Fin m) R)
    (ht : ∀ f, (t f).IsUpperTriangular) (ht₀ : t f₀ 0 0 = 1) (u : L → R) :
    ∃ θ : TranslateVar m L f₀ → R, mover θ = a ∧ triangular θ = t ∧
      ∀ l, θ (.inr (.inr l)) = u l := by
  refine ⟨Sum.elim (fun q => a q.1 q.2) (Sum.elim (fun q => t q.1.1 q.1.2.1 q.1.2.2) u), rfl, ?_,
    fun l => rfl⟩
  funext f
  ext i j
  rw [triangular, of_apply]
  split_ifs with h h'
  · rfl
  · subst h'
    obtain ⟨rfl, rfl, -⟩ : f = f₀ ∧ i = 0 ∧ i = 0 := by
      simpa using h
    exact ht₀.symm
  · rcases le_or_gt i j with hij | hij
    · have : (f, i, j) = (f₀, 0, 0) := by_contra fun h0 => h ⟨hij, h0⟩
      simp only [Prod.mk.injEq] at this
      exact absurd (this.2.1.trans this.2.2.symm) h'
    · exact (ht f hij).symm

/-- Parameters with the same matrices and numbers are equal. -/
theorem ext {θ θ' : TranslateVar m L f₀ → R} (h : mover θ = mover θ')
    (h' : triangular θ = triangular θ') (hl : ∀ l, θ (.inr (.inr l)) = θ' (.inr (.inr l))) :
    θ = θ' := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨⟨f, i, j⟩, hq⟩ | l
  · exact congrFun (congrFun h i) j
  · have := congrFun (congrFun (congrFun h' f) i) j
    rwa [triangular, triangular, of_apply, of_apply, dif_pos hq, dif_pos hq] at this
  · exact hl l

end TranslateVar

open TranslateVar

/-- The family with parameters `θ` among the translates of `y`. -/
def translate (θ : TranslateVar m L f₀ → R) (y : L ⊕ F → Matrix (Fin m) (Fin m) R) :
    L ⊕ F → Matrix (Fin m) (Fin m) R
  | .inl l => θ (.inr (.inr l)) • (mover θ * y (.inl l) * (mover θ).adjugate)
  | .inr f => mover θ * y (.inr f) * triangular θ f

theorem map_mover (g : R →+* S) (θ : TranslateVar m L f₀ → R) :
    (mover θ).map g = mover fun v => g (θ v) :=
  rfl

theorem map_triangular (g : R →+* S) (θ : TranslateVar m L f₀ → R) (f : F) :
    (triangular θ f).map g = triangular (fun v => g (θ v)) f := by
  ext i j
  simp only [triangular, map_apply, of_apply]
  split_ifs
  · rfl
  · exact map_one g
  · exact map_zero g

theorem map_translate (g : R →+* S) (θ : TranslateVar m L f₀ → R)
    (y : L ⊕ F → Matrix (Fin m) (Fin m) R) (q : L ⊕ F) :
    (translate θ y q).map g = translate (fun v => g (θ v)) (fun q => (y q).map g) q := by
  rcases q with l | f
  · simp only [translate]
    rw [map_smul' _ _ _ (map_mul g), ← map_mover]
    show _ • g.mapMatrix _ = _ • (g.mapMatrix _ * g.mapMatrix _ * adjugate (g.mapMatrix _))
    rw [← RingHom.map_adjugate, ← map_mul, ← map_mul]
  · simp only [translate]
    rw [← map_mover, ← map_triangular, ← Matrix.map_mul, ← Matrix.map_mul]

omit [NeZero m] in
/-- The adjugate of an invertible matrix. -/
theorem adjugate_coe (a : GL (Fin m) R) : (a : Matrix (Fin m) (Fin m) R).adjugate =
    (a : Matrix (Fin m) (Fin m) R).det • ((a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
  rw [coe_units_inv, inv_def, smul_smul,
    Ring.mul_inverse_cancel _ ((isUnit_iff_isUnit_det _).1 a.isUnit), one_smul]

variable [Fintype L] [Fintype F]

/-- The parameters are those of a translate when this is a unit. -/
def TranslateVar.discr (θ : TranslateVar m L f₀ → R) : R :=
  (mover θ).det * (∏ l, θ (.inr (.inr l))) * ∏ f, (triangular θ f).det

theorem TranslateVar.map_discr (g : R →+* S) (θ : TranslateVar m L f₀ → R) :
    g (discr θ) = discr fun v => g (θ v) := by
  simp only [discr, map_mul, map_prod, RingHom.map_det, ← map_triangular, ← map_mover]
  rfl

/-- **Translates have parameters.** -/
theorem IsTranslate.exists_translate_eq {a : GL (Fin m) R} {y' y : L ⊕ F → GL (Fin m) R}
    (h : IsTranslate a y' y) (f₀ : F) : ∃ (θ : TranslateVar m L f₀ → R) (c : Rˣ),
      mover θ = (c : R) • (a : Matrix (Fin m) (Fin m) R) ∧ IsUnit (discr θ) ∧
        ∀ q, translate θ (fun q => y q) q = y' q := by
  choose u hu using h.loop
  let t : F → GL (Fin m) R := fun f => (a * y (.inr f))⁻¹ * y' (.inr f)
  have ht : ∀ f, (t f : Matrix (Fin m) (Fin m) R).IsUpperTriangular := h.flag
  have hdet : ∀ b : GL (Fin m) R, IsUnit (b : Matrix (Fin m) (Fin m) R).det := fun b =>
    (isUnit_iff_isUnit_det _).1 b.isUnit
  obtain ⟨c, hc⟩ : IsUnit ((t f₀ : Matrix (Fin m) (Fin m) R) 0 0) := by
    have := hdet (t f₀)
    rw [det_of_isUpperTriangular (ht f₀)] at this
    exact IsUnit.prod_univ_iff.1 this 0
  let b : GL (Fin m) R := a * GeneralLinearGroup.scalar (Fin m) c
  have hb : (b : Matrix (Fin m) (Fin m) R) = (c : R) • (a : Matrix (Fin m) (Fin m) R) := by
    ext i j
    simp [b, mul_comm]
  obtain ⟨d, hd⟩ := hdet b
  obtain ⟨θ, h1, h2, h3⟩ := exists_param (f₀ := f₀) ((c : R) • (a : Matrix (Fin m) (Fin m) R))
    (fun f => ((c⁻¹ : Rˣ) : R) • (t f : Matrix (Fin m) (Fin m) R))
    (fun f i j hij => by rw [Matrix.smul_apply, ht f hij, smul_zero])
    (by rw [Matrix.smul_apply, ← hc, smul_eq_mul, Units.inv_mul])
    fun l => ((u l * d⁻¹ : Rˣ) : R)
  refine ⟨θ, c, h1, ?_, ?_⟩
  · rw [discr, h1, ← hb, h2]
    refine ((hdet b).mul ?_).mul ?_
    · exact IsUnit.prod_univ_iff.2 fun l => h3 l ▸ Units.isUnit _
    · refine IsUnit.prod_univ_iff.2 fun f => ?_
      rw [det_smul]
      exact ((Units.isUnit _).pow _).mul (hdet _)
  · rintro (l | f)
    · rw [translate, h1, ← hb, h3, adjugate_coe, Matrix.mul_smul, smul_smul, hu, ← hd,
        Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
      congr 1
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      have hcomm : GeneralLinearGroup.scalar (Fin m) c * y (.inl l) =
          y (.inl l) * GeneralLinearGroup.scalar (Fin m) c := by
        ext i j
        simp [mul_comm]
      rw [show b = a * GeneralLinearGroup.scalar (Fin m) c from rfl, mul_assoc a, hcomm]
      group
    · rw [translate, h1, h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
      rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left]

/-- **Parameters give translates.** -/
theorem exists_isTranslate {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ))
    (y : L ⊕ F → GL (Fin m) R) : ∃ (a : GL (Fin m) R) (y' : L ⊕ F → GL (Fin m) R),
      (a : Matrix (Fin m) (Fin m) R) = mover θ ∧
        (∀ q, (y' q : Matrix (Fin m) (Fin m) R) = translate θ (fun q => y q) q) ∧
          IsTranslate a y' y := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (IsUnit.mul_iff.1 h).imp_left IsUnit.mul_iff.1
  rw [IsUnit.prod_univ_iff] at h2 h3
  choose u hu using h2
  let a : GL (Fin m) R := GeneralLinearGroup.mk'' _ h1
  let t : F → GL (Fin m) R := fun f => GeneralLinearGroup.mk'' _ (h3 f)
  obtain ⟨d, hd⟩ := h1
  have hloop : ∀ l, ((a * y (.inl l) * a⁻¹ * GeneralLinearGroup.scalar (Fin m) (u l * d) :
      GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = ((u l * d : Rˣ) : R) •
        ((a * y (.inl l) * a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := fun l => by
    ext i j
    simp [mul_comm]
  refine ⟨a, Sum.elim (fun l => a * y (.inl l) * a⁻¹ * GeneralLinearGroup.scalar (Fin m) (u l * d))
    fun f => a * y (.inr f) * t f, rfl, ?_, fun l => ⟨u l * d, hloop l⟩, fun f => ?_⟩
  · rintro (l | f)
    · have e : (a : Matrix (Fin m) (Fin m) R).det = d := hd.symm
      rw [translate, show mover θ = a from rfl, adjugate_coe, Matrix.mul_smul, smul_smul, ← hu, e]
      exact hloop l
    · rfl
  · rw [Sum.elim_inr, inv_mul_cancel_left]
    exact isUpperTriangular_triangular θ f

end FockGoncharov
