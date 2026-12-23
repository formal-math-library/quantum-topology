/-
The torsion of a polygon with constant coefficients.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleValue

/-!
# The torsion of a polygon with constant coefficients

A complex whose edges are, for an order `σ` of its vertices, the edges from `σ i` to `σ (i + 1)`
in the cyclic order, with nothing above, has with constant coefficients of rank `r` the
coboundary `C = P - 1` of the cycle, up to the signs of the orientations of the edges.  The
determinant of `C Cᵀ + J`, where `J` is the matrix with all entries `1`, is `N ^ 3`, and the
torsion of the complex in the harmonic cochains with the coefficients `a` and `c` is
`N ^ r * |det c| / |det a|`.

* `Gauge.IsReidemeisterTorsion.cycleCochains`: the harmonic cochains of a polygon.
* `Gauge.IsReidemeisterTorsion.value_cycleCochains`: the torsion of a polygon.
-/

namespace Gauge

open scoped Matrix Kronecker

namespace IsReidemeisterTorsion

variable {N r : ℕ}

/-- The coboundary of the cycle on `Fin N`: at `i` the value at the successor of `i` minus the
value at `i`. -/
def cycleMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if j = finRotate N i then 1 else 0) - if j = i then 1 else 0

/-- The rows and the columns of the coboundary of the cycle add up to zero. -/
theorem sum_cycleMatrix (i : Fin N) :
    ∑ j, cycleMatrix N i j = 0 ∧ ∑ j, cycleMatrix N j i = 0 := by
  unfold cycleMatrix
  refine ⟨by simp [Finset.sum_sub_distrib], ?_⟩
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate N) fun k => if i = k then (1 : ℝ) else 0]
  simp

/-- The coboundary of the cycle with its last row replaced by ones has the determinant `± N`. -/
theorem det_cycleMatrix_updateRow_sq (m : ℕ) :
    ((cycleMatrix (m + 1)).updateRow (Fin.last m) 1).det ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
  set K := (cycleMatrix (m + 1)).updateRow (Fin.last m) 1 with hK
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun j k => if k ≤ j then 1 else 0
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun j k (h : j < k) => if_neg (not_le.2 h)]
    simp [U]
  let W := (K * U).submatrix id (finRotate (m + 1))
  have hi : ∀ i, i ≠ Fin.last m → ∀ k, W i k = if k = i then 1 else 0 := by
    intro i hi k
    have hv : ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = i + 1 := by
      rw [coe_finRotate, if_neg hi]
    have hdiff : (K * U) i (finRotate (m + 1) k) =
        U (finRotate (m + 1) i) (finRotate (m + 1) k) - U i (finRotate (m + 1) k) := by
      simp [hK, Matrix.mul_apply, Matrix.updateRow_ne hi, cycleMatrix, sub_mul,
        Finset.sum_sub_distrib]
    change (K * U) i (finRotate (m + 1) k) = _
    rw [hdiff]
    simp only [U, Fin.le_def, hv, Fin.ext_iff]
    have hk := k.2
    rw [coe_finRotate]
    by_cases hkl : k = Fin.last m
    · have : (i : ℕ) ≠ m := fun e => hi (Fin.ext e)
      subst hkl
      simp [Ne.symm this]
    · rw [if_neg hkl]
      have hkl' : (k : ℕ) ≠ m := fun e => hkl (Fin.ext e)
      rcases lt_trichotomy (k : ℕ) i with h | h | h
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), sub_self]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h, sub_zero]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
  have hlast : W (Fin.last m) (Fin.last m) = ((m + 1 : ℕ) : ℝ) := by
    change (K * U) (Fin.last m) (finRotate (m + 1) (Fin.last m)) = _
    rw [finRotate_last]
    rw [hK, Matrix.mul_apply]
    simp [U]
  have htri : W.BlockTriangular OrderDual.toDual := by
    intro i k (h : i < k)
    rw [hi i (ne_of_lt (lt_of_lt_of_le h (Fin.le_last k))), if_neg (ne_of_gt h)]
  have hW : W.det = ((m + 1 : ℕ) : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular W htri, Finset.prod_eq_single (Fin.last m)
      (fun i _ h => by rw [hi i h, if_pos rfl]) (fun h => absurd (Finset.mem_univ _) h), hlast]
  have h2 := Matrix.det_permute' (finRotate (m + 1)) (K * U)
  rw [show ((K * U).submatrix id (finRotate (m + 1))).det = W.det from rfl, hW, Matrix.det_mul,
    hU, mul_one] at h2
  rw [h2, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (m + 1))) with h | h <;> simp [h]

/-- **The determinant of a polygon.**  For the coboundary `C` of the cycle with `N` vertices and
the matrix `J` with all entries `1`, the determinant of `C Cᵀ + J` is `N ^ 3`. -/
theorem det_cycleMatrix_mul_transpose_add (hN : 0 < N) :
    (cycleMatrix N * (cycleMatrix N)ᵀ + Matrix.of fun _ _ => (1 : ℝ)).det = (N : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  set C := cycleMatrix (m + 1)
  set α : ℝ := (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ with hα
  have hα2 : α * α * ((m + 1 : ℕ) : ℝ) = 1 := by
    rw [hα, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  set A := C + Matrix.of fun _ _ => α with hA
  have e1 : A * Aᵀ = C * Cᵀ + Matrix.of fun _ _ => (1 : ℝ) := by
    ext i j
    simp only [hA, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [(sum_cycleMatrix i).1, (sum_cycleMatrix j).1]
    linear_combination hα2
  have e2 : A.det = α * ((m + 1 : ℕ) : ℝ) * (C.updateRow (Fin.last m) 1).det := by
    have hsum : (∑ k, (1 : ℝ) • A k) = (α * ((m + 1 : ℕ) : ℝ)) • (1 : Fin (m + 1) → ℝ) := by
      funext j
      refine (Finset.sum_apply j Finset.univ fun k => (1 : ℝ) • A k).trans ?_
      change ∑ k, (1 : ℝ) * (C k j + α) = α * ((m + 1 : ℕ) : ℝ) * 1
      simp only [one_mul, mul_one, Finset.sum_add_distrib, C, (sum_cycleMatrix j).2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
      ring
    have h1 := Matrix.det_updateRow_sum A (Fin.last m) (fun _ => (1 : ℝ))
    rw [hsum, Matrix.det_updateRow_smul, one_smul] at h1
    rw [← h1]
    congr 1
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = Fin.last m then 0 else α) (Fin.last m) (if_pos rfl) fun i j => ?_
    by_cases hi : i = Fin.last m
    · subst hi
      simp
    · simp [hi, hA]
  rw [← e1, Matrix.det_mul, Matrix.det_transpose, e2, ← sq, mul_pow,
    det_cycleMatrix_updateRow_sq]
  linear_combination ((m + 1 : ℕ) : ℝ) ^ 3 * hα2

/-- A function on the cycle that does not change from a vertex to its successor is constant. -/
theorem eq_const_of_finRotate {α : Type*} {w : Fin N → α} (h : ∀ i, w (finRotate N i) = w i)
    (i j : Fin N) : w i = w j := by
  have key : ∀ k : ℕ, ∀ hk : k < N, w ⟨k, hk⟩ = w ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [← ih (by omega), ← h ⟨k, by omega⟩, finRotate_of_lt (by omega)]
  exact (key i i.2).trans (key j j.2).symm

variable {F : Finset (Finset (Fin N))} (σ : Equiv.Perm (Fin N)) (ε : Fin N ≃ Face F 1)

/-- The sign of the edge of `i` of a polygon: `1` if it is oriented, from its smaller to its
larger vertex, along the cyclic order `σ`, and `-1` otherwise. -/
def cycleSign (i : Fin N) : ℝ :=
  if σ i < σ (finRotate N i) then 1 else -1

/-- The square of the sign of an edge is `1`. -/
theorem cycleSign_mul_self (i : Fin N) : cycleSign σ i * cycleSign σ i = 1 := by
  unfold cycleSign
  split_ifs <;> simp

/-- The harmonic cochains of a polygon with constant coefficients of rank `r`: in degree zero
the constant cochains with the coefficients `a`, in degree one the cochains with the
coefficients `c` times the signs of the edges, and none above. -/
def cycleCochains (a c : Matrix (Fin r) (Fin r) ℝ) :
    ∀ q, Matrix (Face F q × Fin r) (Fin (circleBetti r q)) ℝ
  | 0 => fun p j => a p.2 j
  | 1 => fun p j => cycleSign σ (ε.symm p.1) * c p.2 j
  | _ + 2 => 0

/-- The cochains with the coefficients `a` and `c` are the standard ones multiplied by `a` and
`c`. -/
theorem cycleCochains_eq_mul (a c : Matrix (Fin r) (Fin r) ℝ) :
    cycleCochains σ ε a c = fun q => cycleCochains σ ε 1 1 q * circleBasisChange a c q := by
  funext q
  match q with
  | 0 =>
    ext p j
    change a p.2 j = ∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) p.2 l * a l j
    simp [Matrix.one_apply]
  | 1 =>
    ext p j
    change cycleSign σ (ε.symm p.1) * c p.2 j =
      ∑ l : Fin r, cycleSign σ (ε.symm p.1) * (1 : Matrix (Fin r) (Fin r) ℝ) p.2 l * c l j
    simp [Matrix.one_apply]
  | q + 2 =>
    ext p j
    exact Fin.elim0 j

variable (hsing : ∀ v, ({v} : Finset (Fin N)) ∈ F)
  (hε : ∀ i, (ε i).1 = {σ i, σ (finRotate N i)})

/-- The vertices of a polygon in its cyclic order. -/
noncomputable def cycleVertex : Fin N ≃ Face F 0 :=
  Equiv.ofBijective (fun i => ⟨{σ i}, hsing _, Finset.card_singleton _⟩)
    ⟨fun i j h => σ.injective (Finset.singleton_inj.1 (congrArg Subtype.val h)), fun f => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 f.2.2
      exact ⟨σ.symm v, Subtype.ext (by simp [hv])⟩⟩

include hε in
/-- The coboundary of a polygon with constant coefficients of rank one, in the cyclic order: the
coboundary of the cycle times the signs of the edges. -/
theorem coboundary_cycle_apply (i k : Fin N) :
    coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 (ε i, 0)
      (cycleVertex σ hsing k, 0) = cycleSign σ i * cycleMatrix N i k := by
  have hne : σ i ≠ σ (finRotate N i) := by
    intro h
    have h2 := (ε i).2.2
    rw [hε i, h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.card_singleton] at h2
    omega
  change (∑ v ∈ (ε i).1, if ({σ k} : Finset (Fin N)) = (ε i).1.erase v then
    (-1 : ℝ) ^ ((ε i).1.filter (· < v)).card * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 else 0) = _
  rw [hε i, Finset.sum_pair hne]
  have e1 : ({σ i, σ (finRotate N i)} : Finset (Fin N)).erase (σ i) = {σ (finRotate N i)} :=
    Finset.erase_insert (by simpa using hne)
  have e2 : ({σ i, σ (finRotate N i)} : Finset (Fin N)).erase (σ (finRotate N i)) = {σ i} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hne.symm)
  simp only [e1, e2, Finset.singleton_inj, σ.injective.eq_iff, Matrix.one_apply_eq, mul_one,
    Finset.filter_insert, Finset.filter_singleton, lt_irrefl, cycleSign, cycleMatrix]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, not_lt.2 h.le, if_true, if_false]
    split_ifs <;> simp_all
  · simp only [h, not_lt.2 h.le, if_true, if_false]
    split_ifs <;> simp_all

include hε in
/-- The coboundary of a polygon with constant coefficients of rank `r`, in the cyclic order. -/
theorem coboundary_cycle_one_apply (i k : Fin N) (p p' : Fin r) :
    coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1 0 (ε i, p)
      (cycleVertex σ hsing k, p') =
        cycleSign σ i * cycleMatrix N i k * if p = p' then 1 else 0 := by
  rw [coboundary_one_eq_kronecker, Matrix.kronecker_apply, Matrix.one_apply]
  exact congrArg (· * _) (coboundary_cycle_apply σ ε hsing hε i k)

include hε hsing in
/-- A cochain of degree one of a polygon that is orthogonal to the coboundaries is a constant
times the signs of the edges. -/
theorem exists_eq_cycleSign_mul {k : ℕ} (Z : Matrix (Face F 1 × Fin r) (Fin k) ℝ)
    (hZ : (coboundary F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1 0)ᵀ * Z = 0) (p : Fin r)
    (j : Fin k) (i i' : Fin N) :
    cycleSign σ i * Z (ε i, p) j = cycleSign σ i' * Z (ε i', p) j := by
  refine eq_const_of_finRotate (w := fun i => cycleSign σ i * Z (ε i, p) j) (fun i => ?_) i i'
  have h := congrFun (congrFun hZ (cycleVertex σ hsing (finRotate N i), p)) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fintype.sum_prod_type] at h
  rw [← ε.sum_comp] at h
  simp only [coboundary_cycle_one_apply σ ε hsing hε, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simp only [cycleMatrix, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, (finRotate N).injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  linarith

variable (hcard : ∀ s ∈ F, s.card ≤ 2)

include hcard in
/-- A polygon has no faces of dimension above one. -/
theorem isEmpty_face_cycle (q : ℕ) : IsEmpty (Face F (q + 2)) :=
  ⟨fun f => by have := hcard _ f.2.1; have := f.2.2; omega⟩

include hε hsing hcard in
/-- **The torsion of a polygon with constant coefficients.**  For invertible matrices `a` and
`c` the torsion of a polygon with `N` vertices in the cochains `cycleCochains a c` is
`N ^ r * |det c| / |det a|`. -/
theorem value_cycleCochains (hN : 2 ≤ N) (a c : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0)
    (hc : c.det ≠ 0) :
    value F (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) (cycleCochains σ ε a c) =
      (N : ℝ) ^ r * |c.det| / |a.det| := by
  set g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ := fun _ _ => 1
  set D : Matrix (Face F 1) (Face F 0) ℝ :=
    (coboundary F (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0).submatrix
      (Equiv.prodUnique (Face F 1) (Fin 1)).symm (Equiv.prodUnique (Face F 0) (Fin 1)).symm
    with hD
  have hDe : ∀ i k, D (ε i) (cycleVertex σ hsing k) = cycleSign σ i * cycleMatrix N i k :=
    coboundary_cycle_apply σ ε hsing hε
  set z : Face F 1 → ℝ := fun f => cycleSign σ (ε.symm f) with hz
  have hL0 : laplacian F g 0 = (Dᵀ * D) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have h00 : coboundary F g 0 0 = 0 := by
      ext x y
      refine Finset.sum_eq_zero fun v hv => if_neg fun h => ?_
      have h1 : y.1.1.card = 1 := y.1.2.2
      rw [h, Finset.card_erase_of_mem hv, x.1.2.2] at h1
      omega
    unfold laplacian
    rw [show (0 : ℕ) - 1 = 0 from rfl, h00, Matrix.zero_mul, add_zero,
      show coboundary F g (0 + 1) 0 = D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) from
        coboundary_one_eq_kronecker F 1 0,
      ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, Matrix.transpose_one,
      Matrix.one_mul]
  have hL1 : laplacian F g 1 = (D * Dᵀ) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have := isEmpty_face_cycle hcard 0
    have h21 : (coboundary F g (1 + 1) 1)ᵀ * coboundary F g (1 + 1) 1 = 0 := by
      ext x y
      simp [Matrix.mul_apply]
    unfold laplacian
    rw [h21, zero_add,
      show coboundary F g 1 (1 - 1) = D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) from
        coboundary_one_eq_kronecker F 1 0,
      ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, Matrix.transpose_one,
      Matrix.one_mul]
  have hD1 : D.mulVec (fun _ => 1) = 0 := by
    funext f
    obtain ⟨i, rfl⟩ := ε.surjective f
    simp [Matrix.mulVec, dotProduct, ← (cycleVertex σ hsing).sum_comp, hDe, ← Finset.mul_sum,
      (sum_cycleMatrix i).1]
  have hDz : Dᵀ.mulVec z = 0 := by
    funext v
    obtain ⟨k, rfl⟩ := (cycleVertex σ hsing).surjective v
    simp only [Matrix.mulVec, dotProduct, ← ε.sum_comp, Matrix.transpose_apply, hDe, hz,
      Equiv.symm_apply_apply, Pi.zero_apply]
    rw [Finset.sum_congr rfl fun i _ => show cycleSign σ i * cycleMatrix N i k * cycleSign σ i =
      cycleMatrix N i k by linear_combination cycleMatrix N i k * cycleSign_mul_self σ i]
    exact (sum_cycleMatrix k).2
  have hdet : (D * Dᵀ + Matrix.of fun f f' => z f * z f').det = (N : ℝ) ^ 3 := by
    rw [← Matrix.det_submatrix_equiv_self ε]
    have e : (D * Dᵀ + Matrix.of fun f f' => z f * z f').submatrix ε ε =
        Matrix.diagonal (cycleSign σ) *
          (cycleMatrix N * (cycleMatrix N)ᵀ + Matrix.of fun _ _ => (1 : ℝ)) *
          Matrix.diagonal (cycleSign σ) := by
      ext i i'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        ← (cycleVertex σ hsing).sum_comp, hDe, hz, Equiv.symm_apply_apply, mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    rw [e, Matrix.det_mul, Matrix.det_mul, det_cycleMatrix_mul_transpose_add (by omega),
      Matrix.det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => cycleSign_mul_self σ i, one_mul]
  have hZ0 : cycleCochains (r := r) σ ε 1 1 0 = scalarColumns r (fun _ : Face F 0 => 1) := by
    ext p j
    simp [cycleCochains, scalarColumns, Matrix.one_apply]
  have hZ1 : cycleCochains (r := r) σ ε 1 1 1 = scalarColumns r z := by
    ext p j
    simp [cycleCochains, scalarColumns, Matrix.one_apply, hz]
  have hcard0 : ∑ _f : Face F 0, (1 : ℝ) * 1 = N := by
    simp [← (cycleVertex σ hsing).sum_comp]
  have hcard1 : ∑ f, z f * z f = (N : ℝ) := by
    simp [← ε.sum_comp, hz, cycleSign_mul_self]
  have hG0 : ((cycleCochains (r := r) σ ε 1 1 0)ᵀ * cycleCochains (r := r) σ ε 1 1 0).det =
      (N : ℝ) ^ r := by
    rw [hZ0, scalarColumns_transpose_mul, hcard0]
    simp
  have hG1 : ((cycleCochains (r := r) σ ε 1 1 1)ᵀ * cycleCochains (r := r) σ ε 1 1 1).det =
      (N : ℝ) ^ r := by
    rw [hZ1, scalarColumns_transpose_mul, hcard1]
    simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlap : ∀ q, laplacian F g q * cycleCochains (r := r) σ ε 1 1 q = 0 := by
    intro q
    match q with
    | 0 =>
      rw [hL0, hZ0]
      exact kronecker_one_mul_scalarColumns _ _ (by rw [← Matrix.mulVec_mulVec, hD1, Matrix.mulVec_zero])
    | 1 =>
      rw [hL1, hZ1]
      exact kronecker_one_mul_scalarColumns _ _ (by rw [← Matrix.mulVec_mulVec, hDz, Matrix.mulVec_zero])
    | q + 2 =>
      ext p j
      exact Fin.elim0 j
  have hG : ∀ q, ((cycleCochains (r := r) σ ε 1 1 q)ᵀ * cycleCochains (r := r) σ ε 1 1 q).det ≠
      0 := by
    intro q
    match q with
    | 0 => rw [hG0]; positivity
    | 1 => rw [hG1]; positivity
    | q + 2 => simp
  have hP : ∀ q, (circleBasisChange a c q).det ≠ 0 := by
    intro q
    match q with
    | 0 => exact ha
    | 1 => exact hc
    | q + 2 => simp [circleBasisChange]
  have hbase : value F g (cycleCochains (r := r) σ ε 1 1) = (N : ℝ) ^ r := by
    unfold value
    rw [← Finset.prod_subset (Finset.range_mono hN)]
    · rw [Finset.prod_range_succ, Finset.prod_range_one, hG0, hG1, hL1, hZ1,
        det_kronecker_one_add_scalarColumns, hdet, show exponent 0 = 0 by decide,
        show exponent 1 = 1 by decide]
      simp only [Int.cast_zero, Int.cast_one, zero_div, Real.rpow_zero, one_mul]
      rw [← pow_mul, ← Real.rpow_natCast (N : ℝ) r, ← Real.rpow_natCast (N : ℝ) (3 * r),
        ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le,
        ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    · intro q _ hq
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by simp at hq; omega⟩
      have := isEmpty_face_cycle hcard q'
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty, Real.one_rpow, Real.one_rpow, one_mul]
  rw [cycleCochains_eq_mul, value_mul F g _ _ hlap hG hP, hbase,
    ← Finset.prod_subset (Finset.range_mono hN)]
  · rw [Finset.prod_range_succ, Finset.prod_range_one]
    rw [show (-1 : ℤ) ^ (1 + 1) = 1 by norm_num, zpow_one, show (-1 : ℤ) ^ (0 + 1) = -1 by
      norm_num, zpow_neg_one]
    simp only [circleBasisChange]
    ring
  · intro q _ hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by simp at hq; omega⟩
    simp [circleBasisChange]

end IsReidemeisterTorsion

end Gauge
