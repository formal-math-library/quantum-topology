/-
The linear lattice of a string of norms.
-/
import Canon.Lemmas.Greene.ContinuedFraction
import Canon.Lemmas.Greene.LinearLattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The lattice of a norm string

A string `l` of integers `≥ 2` gives the linear lattice with vertices of these norms.  Its vertex
basis has the tridiagonal Gram matrix of `l`, whose determinant is the numerator of the continued
fraction, and a lattice spanned by vectors with this Gram matrix is isometric to it.

## Main results

* `Greene.det_chainMatrix`: the determinant of the tridiagonal matrix is the numerator.
* `Greene.LinearLatticeData.ofString`, `Greene.LinearLatticeData.vertexBasis`.
* `Greene.LinearLatticeData.two_le_form_self`: no vector of norm `1`.
* `Greene.LinearLatticeData.exists_isometry_of_chain`: recognition from a spanning chain.
-/

namespace Greene

open Finset Matrix

/-- The Gram matrix of a chain of vertices of the given norms. -/
def chainMatrix (l : List ℤ) : Matrix (Fin l.length) (Fin l.length) ℤ :=
  Matrix.of fun i j => if i = j then l.get i
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- The determinant of a chain matrix is the numerator of its string. -/
theorem det_chainMatrix : ∀ l : List ℤ, (chainMatrix l).det = num l
  | [] => by simp
  | [a] => by
    have h : (chainMatrix [a]).det = chainMatrix [a] 0 0 := det_fin_one (chainMatrix [a])
    rw [h]
    simp [chainMatrix, num_cons]
  | a :: b :: l => by
    have h1 := det_chainMatrix (b :: l)
    have h2 := det_chainMatrix l
    let A : Matrix (Fin (l.length + 1 + 1)) (Fin (l.length + 1 + 1)) ℤ := chainMatrix (a :: b :: l)
    let B : Matrix (Fin (l.length + 1)) (Fin (l.length + 1)) ℤ := chainMatrix (b :: l)
    have hsub : A.submatrix Fin.succ Fin.succ = B := by
      ext i j
      simp [A, B, chainMatrix]
    have hminor : (A.submatrix Fin.succ (Fin.succ 0).succAbove).det = -num l := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero (fun i _ => ?_), add_zero]
      · have hs : (A.submatrix Fin.succ (Fin.succ 0).succAbove).submatrix (Fin.succAbove 0)
            Fin.succ = chainMatrix l := by
          ext i j
          simp [A, chainMatrix]
        rw [hs, h2]
        simp [A, chainMatrix]
      · simp [A, chainMatrix, Fin.ext_iff]
    change A.det = _
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
      sum_eq_zero (fun i _ => ?_), add_zero, Fin.succAbove_zero, hsub, hminor,
      show B.det = num (b :: l) from h1, num_cons a, den_cons]
    · simp [A, chainMatrix]
      ring
    · simp [A, chainMatrix, Fin.ext_iff]

namespace LinearLatticeData

open LinearMap (BilinForm)

/-- The linear lattice data of a string of norms. -/
def ofString (l : List ℤ) : LinearLatticeData where
  length := l.length + 1
  excess m := (l.getD (m - 1) 2 - 2).toNat
  gap m := m = 0 ∨ m = l.length + 1
  gap_zero := Or.inl rfl
  gap_length := Or.inr rfl

/-- The excess of a vertex is its norm less two. -/
theorem excess_ofString {l : List ℤ} (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) {i : ℕ} (hi : i < l.length) :
    ((ofString l).excess (i + 1) : ℤ) = l[i] - 2 := by
  have := hl _ (List.getElem_mem hi)
  simp [ofString, List.getD, List.getElem?_eq_getElem hi]
  omega

/-- Every run of positions from `1` to `length - 1` is an interval. -/
theorem isInterval_ofString (l : List ℤ) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hj : j ≤ l.length + 1) : (ofString l).IsInterval i j :=
  ⟨hij, hj, fun m hm hm' hg => by rcases hg with h | h <;> omega⟩

/-- A vertex of the lattice of a string. -/
def vertex (l : List ℤ) (i : Fin l.length) : (ofString l).lattice :=
  (isInterval_ofString l (Nat.succ_pos i) (Nat.lt_succ_self _)
    (by have := i.isLt; omega : (i : ℕ) + 1 + 1 ≤ l.length + 1)).vec

/-- The coordinates with respect to the vertices. -/
def coordEquiv (l : List ℤ) : (ofString l).lattice ≃ₗ[ℤ] (Fin l.length → ℤ) where
  toFun x i := (x : ℕ → ℤ) (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun m => if h : 1 ≤ m ∧ m ≤ l.length then c ⟨m - 1, by omega⟩ else 0, by
    intro m hm
    simp only [ofString] at hm
    dsimp only
    rw [dif_neg]
    omega⟩
  left_inv x := by
    refine Subtype.ext (funext fun m => ?_)
    dsimp only
    split_ifs with h
    · rw [Nat.sub_add_cancel h.1]
    · refine (x.2 m ?_).symm
      simp only [ofString]
      omega
  right_inv c := funext fun i => by
    simp

/-- The vertex basis of the lattice of a string. -/
noncomputable def vertexBasis (l : List ℤ) : Module.Basis (Fin l.length) ℤ (ofString l).lattice :=
  Module.Basis.ofEquivFun (coordEquiv l)

/-- The members of the vertex basis are the vertices. -/
theorem vertexBasis_apply (l : List ℤ) (i : Fin l.length) : vertexBasis l i = vertex l i := by
  refine (coordEquiv l).injective (funext fun j => ?_)
  rw [vertexBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  simp only [coordEquiv, vertex, IsInterval.vec, indicator, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- The Gram matrix of the vertices. -/
theorem form_vertex {l : List ℤ} (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (i j : Fin l.length) :
    (ofString l).form (vertex l i) (vertex l j) = chainMatrix l i j := by
  rw [vertex, vertex, IsInterval.form_vec]
  by_cases hij : i = j
  · subst hij
    simp [chainMatrix, excess_ofString hl i.isLt]
    ring
  · have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    have he : Ico (max ((i : ℕ) + 1) ((j : ℕ) + 1)) (min ((i : ℕ) + 1 + 1) ((j : ℕ) + 1 + 1)) = ∅ :=
      Ico_eq_empty (by omega)
    rw [he, sum_empty]
    simp only [chainMatrix, Matrix.of_apply, if_neg hij]
    split_ifs <;> omega

/-- A nonzero vector of a sum of linear lattices has norm at least two. -/
theorem two_le_form_self {D : LinearLatticeData} {x : D.lattice} (hx : x ≠ 0) :
    2 ≤ D.form x x := by
  let d : ℕ → ℤ := fun m => (x : ℕ → ℤ) (m + 1) - (x : ℕ → ℤ) m
  have htel : ∑ m ∈ range D.length, d m = 0 := by
    rw [sum_range_sub, D.apply_of_length_le x le_rfl, D.apply_zero x, sub_zero]
  have heven : Even (∑ m ∈ range D.length, d m * d m) := by
    have : Even (∑ m ∈ range D.length, (d m * d m - d m)) :=
      sum_induction _ Even (fun _ _ => Even.add) Even.zero fun m _ => by
        rw [show d m * d m - d m = (d m - 1) * ((d m - 1) + 1) by ring]
        exact Int.even_mul_succ_self _
    rwa [sum_sub_distrib, htel, sub_zero] at this
  have hexc : 0 ≤ ∑ m ∈ range D.length, (D.excess m : ℤ) * ((x : ℕ → ℤ) m * (x : ℕ → ℤ) m) :=
    sum_nonneg fun m _ => mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)
  have hne : ∑ m ∈ range D.length, d m * d m ≠ 0 := fun h0 => by
    have hz := (sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg (d m)).1 h0
    refine hx (Subtype.ext (funext fun m => ?_))
    rw [ZeroMemClass.coe_zero, Pi.zero_apply]
    induction m with
    | zero => exact D.apply_zero x
    | succ m ih =>
      by_cases hm : m < D.length
      · have := mul_self_eq_zero.1 (hz m (mem_range.2 hm))
        simp only [d] at this
        omega
      · exact D.apply_of_length_le x (by omega)
  have hpos : 0 ≤ ∑ m ∈ range D.length, d m * d m := sum_nonneg fun m _ => mul_self_nonneg _
  rw [form_apply, ambientForm_apply, sum_add_distrib]
  obtain ⟨r, hr⟩ := heven
  have : (2 : ℤ) ≤ ∑ m ∈ range D.length, d m * d m := by omega
  linarith

/-- **Recognition of a linear lattice.** A lattice spanned by vectors with the Gram matrix of a
string is isometric to the lattice of the string, these vectors going to the vertices. -/
theorem exists_isometry_of_chain {M : Type*} [AddCommGroup M] {B : BilinForm ℤ M} {l : List ℤ}
    (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (v : Fin l.length → M) (hspan : Submodule.span ℤ (Set.range v) = ⊤)
    (hv : ∀ i j, B (v i) (v j) = chainMatrix l i j) :
    ∃ e : M ≃ₗ[ℤ] (ofString l).lattice,
      (∀ x y, (ofString l).form (e x) (e y) = B x y) ∧ ∀ i, e (v i) = vertex l i := by
  have hli : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun c hc => congrFun <|
    eq_zero_of_vecMul_eq_zero (M := chainMatrix l) (by rw [det_chainMatrix]; exact (num_pos l hl).ne')
      (funext fun j => by
        simpa [vecMul, dotProduct, hv] using congrArg (fun x => B x (v j)) hc)
  let b := Module.Basis.mk hli hspan.ge
  let e := b.equiv (vertexBasis l) (Equiv.refl _)
  have he : ∀ i, e (v i) = vertex l i := fun i => by
    rw [show v i = b i from (Module.Basis.mk_apply hli hspan.ge i).symm, Module.Basis.equiv_apply,
      Equiv.refl_apply, vertexBasis_apply]
  refine ⟨e, fun x y => ?_, he⟩
  have : ((ofString l).form.compl₁₂ (e : M →ₗ[ℤ] (ofString l).lattice) e) = B := by
    refine LinearMap.ext_basis b b fun i j => ?_
    simp [b, he, form_vertex hl, hv]
  exact LinearMap.congr_fun₂ this x y

end LinearLatticeData

end Greene
