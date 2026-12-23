/-
Matrices of framed representations.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.Conjugation
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem

/-!
# Matrices of framed representations

Near a point of the base a framed representation into `PGL_m` is given by invertible matrices: `a_i`
and `b_i` for the loops along the handles, and for each puncture `h_k` for the flag and an upper
triangular `t_k`, such that `h_k t_k h_k⁻¹` represents the loop round the puncture.

## Main definitions

* `FockGoncharov.FramedMatrices m g n R`: such matrices over `R`.
* `FockGoncharov.FramedMatrices.map`: base change.
* `FockGoncharov.FramedMatrices.representation`: the framed representation they give.
-/

open Matrix
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

universe u v w

variable {m g n : ℕ} {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- The left side of the relation between the standard generators of the fundamental group. -/
def surfaceWord {G : Type*} [Group G] (a b : Fin g → G) (c : Fin n → G) : G :=
  (List.ofFn fun i => ⁅a i, b i⁆).prod * (List.ofFn c).prod

theorem map_surfaceWord {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : Fin g → G)
    (c : Fin n → G) : f (surfaceWord a b c) =
      surfaceWord (fun i => f (a i)) (fun i => f (b i)) fun k => f (c k) := by
  simp [surfaceWord, List.map_ofFn, Function.comp_def, map_list_prod, map_commutatorElement]

/-- Conjugation by a scalar matrix is trivial. -/
theorem MatrixAut.conj_scalar (c : Rˣ) :
    MatrixAut.conj (GeneralLinearGroup.scalar (Fin m) c) = 1 := by
  rw [← map_one MatrixAut.conj, MatrixAut.conj_eq_conj_iff, ProjGenLinGroup.mk_scalar, map_one]

variable (m g n R) in
/-- **Matrices of a framed representation** over `R` of the group of a surface of genus `g` with `n`
punctures. -/
@[ext]
structure FramedMatrices where
  /-- The matrices of the first loops along the handles. -/
  a : Fin g → GL (Fin m) R
  /-- The matrices of the second loops along the handles. -/
  b : Fin g → GL (Fin m) R
  /-- The matrices whose first columns span the flags at the punctures. -/
  h : Fin n → GL (Fin m) R
  /-- The matrices of the loops round the punctures, in the bases of the columns of `h`. -/
  t : Fin n → GL (Fin m) R
  /-- The scalar in the relation. -/
  c : Rˣ
  blockTriangular (k : Fin n) : (t k).1.BlockTriangular id
  relation : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = GeneralLinearGroup.scalar (Fin m) c

namespace FramedMatrices

/-- The base change of matrices along a homomorphism. -/
def map (f : R →+* S) (y : FramedMatrices m g n R) : FramedMatrices m g n S where
  a i := GeneralLinearGroup.map f (y.a i)
  b i := GeneralLinearGroup.map f (y.b i)
  h k := GeneralLinearGroup.map f (y.h k)
  t k := GeneralLinearGroup.map f (y.t k)
  c := Units.map f y.c
  blockTriangular k i j hij := (congrArg f (y.blockTriangular k hij)).trans (map_zero f)
  relation := by
    have h := congrArg (GeneralLinearGroup.map f) y.relation
    rw [map_surfaceWord] at h
    simp only [map_mul, map_inv] at h
    rw [h]
    ext i j
    simp [diagonal_apply, apply_ite f]

/-- The framed representation that matrices give. -/
def representation (y : FramedMatrices m g n R) :
    FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n)) where
  α i := MatrixAut.conj (y.a i)
  β i := MatrixAut.conj (y.b i)
  γ k := MatrixAut.conj (y.h k * y.t k * (y.h k)⁻¹)
  flag k := (MatrixAut.conj (y.h k) : MatrixAut m R)
  relation := by
    have h := congrArg MatrixAut.conj y.relation
    rwa [map_surfaceWord, MatrixAut.conj_scalar] at h
  mem_stabilizer j k hjk := by
    obtain rfl := Option.some.inj hjk
    refine QuotientGroup.eq.2 ?_
    have h : (MatrixAut.conj (y.h j * y.t j * (y.h j)⁻¹) * MatrixAut.conj (y.h j))⁻¹ *
        MatrixAut.conj (y.h j) = (MatrixAut.conj (y.t j))⁻¹ := by
      simp only [map_mul, map_inv]
      group
    exact h ▸ (MatrixAut.borel m R).inv_mem (MatrixAut.conj_mem_borel_iff.2 (y.blockTriangular j))

end FramedMatrices

end FockGoncharov
