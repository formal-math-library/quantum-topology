/-
The cochain complex cut out of a module with an endomorphism by a family of submodules.
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The complex of the pieces of a graded differential module

Let `d` be an endomorphism of a module `M` and `P i`, `i : ℤ`, submodules with `d (P i) ≤ P (i + 1)`
on which `d ∘ d` vanishes.  Then the `P i` with the restrictions of `d` form a cochain complex,
`ModuleComplex.ofPieces`.  Its homology in degree `i` is the module of the elements of `P i` killed
by `d`, modulo those that are images under `d` of elements of `P (i - 1)`
(`ModuleComplex.ofPiecesHomologyEquiv`).
-/

open CategoryTheory

namespace ModuleComplex

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The endomorphism `d` between the pieces `P i` and `P j`: it is used when `j = i + 1`, and the
zero map otherwise. -/
def pieceMap (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
    (i j : ℤ) : P i →ₗ[R] P j :=
  (if i + 1 = j then d else 0).restrict (p := P i) (q := P j) (by
    intro x hx
    by_cases h : i + 1 = j
    · rw [if_pos h]
      exact h ▸ hP i x hx
    · rw [if_neg h]
      exact (P j).zero_mem)

theorem pieceMap_apply (d : M →ₗ[R] M) (P : ℤ → Submodule R M)
    (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1)) {i j : ℤ} (h : i + 1 = j) (x : P i) :
    (pieceMap d P hP i j x : M) = d x.1 := by
  unfold pieceMap
  rw [LinearMap.coe_restrict_apply, if_pos h]

theorem pieceMap_of_ne (d : M →ₗ[R] M) (P : ℤ → Submodule R M)
    (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1)) {i j : ℤ} (h : ¬ i + 1 = j) :
    pieceMap d P hP i j = 0 := by
  ext x
  unfold pieceMap
  rw [LinearMap.coe_restrict_apply, if_neg h]
  rfl

/-- The cochain complex whose module in degree `i` is the submodule `P i` of `M` and whose
differential is the restriction of the endomorphism `d` of `M`. -/
def ofPieces (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
    (hd : ∀ i, ∀ x ∈ P i, d (d x) = 0) : CochainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (P i)
  d i j := ModuleCat.ofHom (pieceMap d P hP i j)
  shape i j h := by
    rw [pieceMap_of_ne d P hP h]
    rfl
  d_comp_d' i j k hij hjk := by
    ext x
    change ((pieceMap d P hP j k (pieceMap d P hP i j x) : P k) : M) = ((0 : P k) : M)
    rw [pieceMap_apply d P hP hjk, pieceMap_apply d P hP hij]
    exact hd i x.1 x.2

variable (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
  (hd : ∀ i, ∀ x ∈ P i, d (d x) = 0)

theorem ofPieces_d_apply {i j : ℤ} (h : i + 1 = j) (x : P i) :
    (P j).subtype (((ofPieces d P hP hd).d i j).hom x) = d x.1 :=
  pieceMap_apply d P hP h x

/-- The elements of `P i` killed by the differential of the complex of pieces are the elements of
`P i` killed by `d`. -/
def ofPiecesCyclesEquiv (i : ℤ) :
    LinearMap.ker (pieceMap d P hP i (i + 1)) ≃ₗ[R] ↥(LinearMap.ker d ⊓ P i) where
  toFun x := ⟨x.1.1, by
    refine ⟨?_, x.1.2⟩
    have h := congrArg Subtype.val (LinearMap.mem_ker.1 x.2)
    rw [pieceMap_apply d P hP rfl] at h
    exact LinearMap.mem_ker.2 h⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, by
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    rw [pieceMap_apply d P hP rfl]
    exact LinearMap.mem_ker.1 y.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homology in degree `i` of the complex of pieces: the elements of `P i` killed by `d`,
modulo those that are images under `d` of elements of `P (i - 1)`. -/
noncomputable def ofPiecesHomologyEquiv (i : ℤ) :
    (ofPieces d P hP hd).homology i ≃ₗ[R]
      (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) :=
  (((ofPieces d P hP hd).homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)) ≪≫
      ((ofPieces d P hP hd).sc' (i - 1) i (i + 1)).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (ofPiecesCyclesEquiv d P hP i) (by
      ext y
      rw [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hx
        refine ⟨w.1, w.2, ?_⟩
        exact (pieceMap_apply d P hP (by ring) w).symm
      · rintro ⟨w, hw, hwy⟩
        refine ⟨(ofPiecesCyclesEquiv d P hP i).symm y, LinearMap.mem_range.2 ⟨⟨w, hw⟩, ?_⟩, ?_⟩
        · refine Subtype.ext (Subtype.ext ?_)
          exact (pieceMap_apply d P hP (by ring) ⟨w, hw⟩).trans hwy
        · exact (ofPiecesCyclesEquiv d P hP i).apply_symm_apply y))

end ModuleComplex
