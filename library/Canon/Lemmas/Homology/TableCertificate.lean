import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Total homology of an endomorphism from an incidence table

For an endomorphism `d` of a module `M` the total homology is the module of cycles modulo
the boundaries, `ker d ⧸ (range d).submoduleOf (ker d)`; no assumption `d ∘ d = 0` is made.

* `HomologyCertificate.equivTotal`: a retraction onto a module `H`, in the shape of a chain
  contraction, identifies the total homology with `H`.
* `HomologyCertificate.tableFree`: the same for `M = ι → R` with `d` given by integer
  incidence numbers, `(d f) y = ∑ x, f x * inc x y`: a list `g` of the basis without
  repetition and as long as the basis, the table `T` of the incidence numbers along the list
  and integer matrices
  `Z`, `Q`, `S`, `U` with `Z * T = 0`, `T * Q = 0`, `Z * Q = 1` and
  `S * T + Q * Z + T * U = 1` identify the total homology with the free module on the rows of
  `Z`.  The hypotheses on the list and the table are closed statements about the basis, the
  others are closed statements about integer matrices.
* `HomologyCertificate.tableFreeOfRows`: the same with every matrix given by the lists of the
  non-zero entries of its rows, so that checking the hypotheses takes time proportional to the
  number of non-zero entries.
-/

namespace HomologyCertificate

section Total

variable {R : Type*} [Ring R]
variable {M H : Type*} [AddCommGroup M] [AddCommGroup H] [Module R M] [Module R H]

/-- The map from the cycles of `d` modulo its boundaries to `H` induced by a map
`q : M → H` which kills the boundaries. -/
def descTotal (d : M →ₗ[R] M) (q : M →ₗ[R] H) (hq : q ∘ₗ d = 0) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[R] H :=
  ((LinearMap.range d).submoduleOf (LinearMap.ker d)).liftQ
    (q ∘ₗ (LinearMap.ker d).subtype) (by
      rintro b hb
      obtain ⟨x, hxb⟩ := (Submodule.mem_comap.mp hb : _ ∈ LinearMap.range d)
      change q (b : M) = 0
      have : ((LinearMap.ker d).subtype b : M) = (b : M) := rfl
      rw [← this, ← hxb]
      exact LinearMap.congr_fun hq x)

/-- The induced map sends the class of a cycle `b` to `q b`. -/
theorem descTotal_mk (d : M →ₗ[R] M) (q : M →ₗ[R] H) (hq : q ∘ₗ d = 0)
    (b : ↥(LinearMap.ker d)) :
    descTotal d q hq (Submodule.Quotient.mk b) = q b := rfl

/-- **Certificate for the total homology of an endomorphism.**  Let `d` be an endomorphism of
`M`.  Suppose given `z : H → M` with values in the cycles, `q : M → H` killing the boundaries
with `q ∘ z = id`, and maps `s t : M → M` with `d (s b) + z (q b) + t (d b) = b` for all `b`.
Then `q` induces a bijection from the cycles modulo the boundaries onto `H`. -/
theorem descTotal_bijective (d : M →ₗ[R] M) (z : H →ₗ[R] M) (q : M →ₗ[R] H)
    (s t : M →ₗ[R] M) (hdz : d ∘ₗ z = 0) (hq : q ∘ₗ d = 0) (hqz : q ∘ₗ z = LinearMap.id)
    (hid : ∀ b, d (s b) + z (q b) + t (d b) = b) :
    Function.Bijective (descTotal d q hq) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H b =>
      rw [descTotal_mk] at hx
      have hbd : d (b : M) = 0 := b.2
      have h1 : (b : M) = d (s b) := by
        have h0 := hid (b : M)
        rw [hbd, map_zero, add_zero, hx, map_zero, add_zero] at h0
        exact h0.symm
      rw [Submodule.Quotient.mk_eq_zero]
      change (b : M) ∈ LinearMap.range d
      rw [h1]
      exact LinearMap.mem_range_self d _
  · intro h
    refine ⟨Submodule.Quotient.mk ⟨z h, LinearMap.congr_fun hdz h⟩, ?_⟩
    rw [descTotal_mk]
    exact LinearMap.congr_fun hqz h

/-- The linear equivalence given by a certificate for the total homology of an endomorphism
(see `descTotal_bijective`). -/
noncomputable def equivTotal (d : M →ₗ[R] M) (z : H →ₗ[R] M) (q : M →ₗ[R] H)
    (s t : M →ₗ[R] M) (hdz : d ∘ₗ z = 0) (hq : q ∘ₗ d = 0) (hqz : q ∘ₗ z = LinearMap.id)
    (hid : ∀ b, d (s b) + z (q b) + t (d b) = b) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R] H :=
  LinearEquiv.ofBijective (descTotal d q hq) (descTotal_bijective d z q s t hdz hq hqz hid)

/-- The equivalence of a certificate sends the class of a cycle `b` to `q b`. -/
theorem equivTotal_mk (d : M →ₗ[R] M) (z : H →ₗ[R] M) (q : M →ₗ[R] H)
    (s t : M →ₗ[R] M) (hdz : d ∘ₗ z = 0) (hq : q ∘ₗ d = 0) (hqz : q ∘ₗ z = LinearMap.id)
    (hid : ∀ b, d (s b) + z (q b) + t (d b) = b) (b : ↥(LinearMap.ker d)) :
    equivTotal d z q s t hdz hq hqz hid (Submodule.Quotient.mk b) = q b := rfl

end Total

section Table

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Total homology from an incidence table.**  Let `d` be the endomorphism of `ι → R` with
integer incidence numbers `inc x y` (the coefficient of `y` in `d x`).  Let `g` list `N`
different elements of the basis `ι`, which has `N` elements, and let `T` be the table of the
incidence numbers along the list.
Integer matrices `Z`, `Q`, `S`, `U` with `Z * T = 0` (the rows of `Z` are cycles),
`T * Q = 0` (the columns of `Q` are functionals killing the boundaries), `Z * Q = 1` and
`S * T + Q * Z + T * U = 1` identify the cycles of `d` modulo its boundaries with the free
module on the rows of `Z`. -/
noncomputable def tableFree (inc : ι → ι → ℤ) (d : (ι → R) →ₗ[R] (ι → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    {N k : ℕ} (g : Fin N → ι) (hg : Function.Injective g) (hN : Fintype.card ι = N)
    (T : Matrix (Fin N) (Fin N) ℤ) (hT : ∀ i j, inc (g i) (g j) = T i j)
    (Z : Matrix (Fin k) (Fin N) ℤ) (Q : Matrix (Fin N) (Fin k) ℤ)
    (S U : Matrix (Fin N) (Fin N) ℤ)
    (hZT : Z * T = 0) (hTQ : T * Q = 0) (hZQ : Z * Q = 1)
    (hid : S * T + Q * Z + T * U = 1) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
      ≃ₗ[R] (Fin k → R) := by
  classical
  let e : Fin N ≃ ι := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by rw [Fintype.card_fin, hN]⟩)
  let φ : ℤ →+* R := Int.castRingHom R
  let T' : Matrix ι ι R := (T.map φ).submatrix e.symm e.symm
  let Z' : Matrix (Fin k) ι R := (Z.map φ).submatrix id e.symm
  let Q' : Matrix ι (Fin k) R := (Q.map φ).submatrix e.symm id
  let S' : Matrix ι ι R := (S.map φ).submatrix e.symm e.symm
  let U' : Matrix ι ι R := (U.map φ).submatrix e.symm e.symm
  have hdT : d = T'.vecMulLinear := by
    refine LinearMap.ext fun f => funext fun y => ?_
    rw [hd, Matrix.vecMulLinear_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := hT (e.symm x) (e.symm y)
    have hx : g (e.symm x) = x := e.apply_symm_apply x
    have hy : g (e.symm y) = y := e.apply_symm_apply y
    rw [hx, hy] at h
    rw [h]
    rfl
  have hZT' : Z' * T' = 0 := by
    show (Z.map φ).submatrix id e.symm * (T.map φ).submatrix e.symm e.symm = 0
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hZT]
    ext i j
    simp
  have hTQ' : T' * Q' = 0 := by
    show (T.map φ).submatrix e.symm e.symm * (Q.map φ).submatrix e.symm id = 0
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hTQ]
    ext i j
    simp
  have hZQ' : Z' * Q' = 1 := by
    show (Z.map φ).submatrix id e.symm * (Q.map φ).submatrix e.symm id = 1
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hZQ, Matrix.map_one φ φ.map_zero φ.map_one]
    rfl
  have hid' : S' * T' + Q' * Z' + T' * U' = 1 := by
    show (S.map φ).submatrix e.symm e.symm * (T.map φ).submatrix e.symm e.symm
      + (Q.map φ).submatrix e.symm id * (Z.map φ).submatrix id e.symm
      + (T.map φ).submatrix e.symm e.symm * (U.map φ).submatrix e.symm e.symm = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      show (Q.map φ).submatrix e.symm id * (Z.map φ).submatrix id e.symm
        = ((Q.map φ) * (Z.map φ)).submatrix e.symm e.symm from
        Matrix.submatrix_mul_equiv (Q.map φ) (Z.map φ) e.symm (Equiv.refl _) e.symm,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    ext x y
    have h := congrArg φ (congrFun (congrFun hid (e.symm x)) (e.symm y))
    simp only [Matrix.add_apply, map_add] at h
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.map_apply]
    rw [h, Matrix.one_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos (congrArg e.symm hxy), map_one]
    · rw [if_neg hxy, if_neg (fun h' => hxy (e.symm.injective h')), map_zero]
  rw [hdT]
  refine equivTotal T'.vecMulLinear Z'.vecMulLinear Q'.vecMulLinear S'.vecMulLinear
    U'.vecMulLinear ?_ ?_ ?_ ?_
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hZT', Matrix.vecMul_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hTQ', Matrix.vecMul_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hZQ', Matrix.vecMul_one, LinearMap.id_apply]
  · intro b
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← Matrix.vecMul_add, ← Matrix.vecMul_add, hid', Matrix.vecMul_one]

/-- The entry at `j` of the row of integers whose non-zero entries are listed in `r` as pairs of
a position and a value (entries listed at one position add up). -/
def rowEntry {n : ℕ} (r : List (Fin n × ℤ)) (j : Fin n) : ℤ :=
  (r.map fun e => if e.1 = j then e.2 else 0).sum

/-- The entry at `j` of the product of the row listed in `r` with the matrix whose rows are
listed in `B`. -/
def rowMul {n l : ℕ} (r : List (Fin n × ℤ)) (B : Fin n → List (Fin l × ℤ)) (j : Fin l) : ℤ :=
  (r.map fun e => e.2 * rowEntry (B e.1) j).sum

/-- The product of a listed row with a vector is the sum over the list. -/
theorem sum_rowEntry_mul {n : ℕ} (r : List (Fin n × ℤ)) (f : Fin n → ℤ) :
    ∑ k, rowEntry r k * f k = (r.map fun e => e.2 * f e.1).sum := by
  induction r with
  | nil => simp [rowEntry]
  | cons e r ih =>
    have h : ∀ k, rowEntry (e :: r) k = (if e.1 = k then e.2 else 0) + rowEntry r k := fun k => by
      simp [rowEntry]
    simp only [h, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp

/-- The product of the matrices with listed rows `A` and `B` has the entries `rowMul`. -/
theorem mul_of_rowEntry {m n l : ℕ} (A : Fin m → List (Fin n × ℤ))
    (B : Fin n → List (Fin l × ℤ)) (i : Fin m) (j : Fin l) :
    ((Matrix.of fun i k => rowEntry (A i) k) * (Matrix.of fun k j => rowEntry (B k) j)) i j
      = rowMul (A i) B j := by
  rw [Matrix.mul_apply]
  exact sum_rowEntry_mul (A i) fun k => rowEntry (B k) j

/-- **Total homology from an incidence table, with listed rows.**  The statement of `tableFree`
for matrices given by the lists of the non-zero entries of their rows: `T i` lists the incidence
numbers from the `i`-th basis element, `Z i` the coefficients of the `i`-th cycle, `Q i` the
values of the functionals at the `i`-th basis element, and `S i`, `U i` the rows of the two
homotopies.  The hypotheses are the entries of `Z * T = 0`, `T * Q = 0`, `Z * Q = 1` and
`S * T + Q * Z + T * U = 1`. -/
noncomputable def tableFreeOfRows (inc : ι → ι → ℤ) (d : (ι → R) →ₗ[R] (ι → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    {N k : ℕ} (g : Fin N → ι) (hg : Function.Injective g) (hN : Fintype.card ι = N)
    (T : Fin N → List (Fin N × ℤ)) (hT : ∀ i j, inc (g i) (g j) = rowEntry (T i) j)
    (Z : Fin k → List (Fin N × ℤ)) (Q : Fin N → List (Fin k × ℤ))
    (S U : Fin N → List (Fin N × ℤ))
    (hZT : ∀ i j, rowMul (Z i) T j = 0) (hTQ : ∀ i j, rowMul (T i) Q j = 0)
    (hZQ : ∀ i j, rowMul (Z i) Q j = if i = j then 1 else 0)
    (hid : ∀ i j, rowMul (S i) T j + rowMul (Q i) Z j + rowMul (T i) U j
      = if i = j then 1 else 0) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
      ≃ₗ[R] (Fin k → R) :=
  tableFree inc d hd g hg hN (Matrix.of fun i j => rowEntry (T i) j) hT
    (Matrix.of fun i j => rowEntry (Z i) j) (Matrix.of fun i j => rowEntry (Q i) j)
    (Matrix.of fun i j => rowEntry (S i) j) (Matrix.of fun i j => rowEntry (U i) j)
    (by
      ext i j
      rw [mul_of_rowEntry, hZT]
      rfl)
    (by
      ext i j
      rw [mul_of_rowEntry, hTQ]
      rfl)
    (by
      ext i j
      rw [mul_of_rowEntry, hZQ, Matrix.one_apply])
    (by
      ext i j
      rw [Matrix.add_apply, Matrix.add_apply, mul_of_rowEntry, mul_of_rowEntry, mul_of_rowEntry,
        hid, Matrix.one_apply])

end Table

end HomologyCertificate
