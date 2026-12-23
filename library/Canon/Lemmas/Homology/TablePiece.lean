import Canon.Lemmas.Homology.TableCertificate
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.ToDFinsupp

/-!
# One degree of the homology of an endomorphism from a certificate of the total homology

Let `d` be an endomorphism of a module `M` which is graded: `P` is the part of `M` in one degree
and `P'` the part in the degree that `d` maps to it.  The homology of `d` in the degree of `P` is
the module of the cycles in `P` modulo the boundaries of elements of `P'`,
`(ker d ⊓ P) ⧸ (P'.map d).comap (ker d ⊓ P).subtype`.

* `HomologyCertificate.equivPiece`: a certificate for the total homology (a retraction onto a
  module `H` in the shape of a chain contraction) whose cycles are homogeneous identifies the
  homology in the degree of `P` with the part of `H` in that degree; the homotopies of the
  certificate need not be homogeneous.
* `HomologyCertificate.tablePiece`: the same for `M = ι → R` with `d` given by integer incidence
  numbers and a degree on the basis `ι`, from integer matrices whose identities hold in `R`: the
  homology in a degree `b` is free on the cycles of the certificate of degree `b`.
* `HomologyCertificate.tablePieceOfRowsMod`: the same with every matrix given by the lists of the
  non-zero entries of its rows and the identities required modulo an integer `n` that is zero in
  `R`; with `n = 0` they are identities over the integers and `R` is arbitrary.
* `HomologyCertificate.nonempty_directSum_linearEquiv`: if the homology in every degree `b` is
  free on the elements of degree `b` of a finite set `κ`, the direct sum over all degrees is free
  on `κ`.
-/

open scoped DirectSum

namespace HomologyCertificate

section Piece

variable {R : Type*} [Ring R]
variable {M H H' : Type*} [AddCommGroup M] [AddCommGroup H] [AddCommGroup H']
variable [Module R M] [Module R H] [Module R H']

/-- The map from the cycles of `d` in `P` modulo the boundaries of elements of `P'` to `H'`
induced by a map `q : M → H'` which kills the boundaries. -/
def descPiece (d : M →ₗ[R] M) (P P' : Submodule R M) (q : M →ₗ[R] H') (hq : q ∘ₗ d = 0) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (P'.map d).comap (LinearMap.ker d ⊓ P).subtype) →ₗ[R] H' :=
  ((P'.map d).comap (LinearMap.ker d ⊓ P).subtype).liftQ
    (q ∘ₗ (LinearMap.ker d ⊓ P).subtype) (by
      rintro b hb
      obtain ⟨x, -, hxb⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hb)
      change q (b : M) = 0
      have : ((LinearMap.ker d ⊓ P).subtype b : M) = (b : M) := rfl
      rw [← this, ← hxb]
      exact LinearMap.congr_fun hq x)

/-- The induced map sends the class of a cycle `b` to `q b`. -/
theorem descPiece_mk (d : M →ₗ[R] M) (P P' : Submodule R M) (q : M →ₗ[R] H') (hq : q ∘ₗ d = 0)
    (b : ↥(LinearMap.ker d ⊓ P)) :
    descPiece d P P' q hq (Submodule.Quotient.mk b) = q b := rfl

/-- **Certificate for one degree of the homology of an endomorphism.**  Let `z`, `q`, `s`, `t` be
a certificate for the total homology of `d` as in `descTotal_bijective`.  Let `P` and `P'` be
submodules of `M` and `π`, `π'` endomorphisms of `M` such that `π` fixes `P`, `π'` has values in
`P'` and `π (d x) = d (π' x)`: the component of a boundary in the degree of `P` is the boundary
of the component in the degree of `P'`.  Let `j : H' → H` and `r : H → H'` with `r ∘ j = id` be
such that `z ∘ j` has values in `P` and `π (z h) = z (j (r h))`: the cycles of the certificate are
homogeneous and `H'` is the part of `H` in the degree of `P`.  Then `r ∘ q` induces a bijection
from the cycles in `P` modulo the boundaries of elements of `P'` onto `H'`. -/
theorem descPiece_bijective (d : M →ₗ[R] M) (P P' : Submodule R M) (π π' : M →ₗ[R] M)
    (hπ : ∀ x ∈ P, π x = x) (hπ' : ∀ x, π' x ∈ P') (hπd : ∀ x, π (d x) = d (π' x))
    (z : H →ₗ[R] M) (q : M →ₗ[R] H) (s t : M →ₗ[R] M)
    (hdz : d ∘ₗ z = 0) (hq : q ∘ₗ d = 0) (hqz : q ∘ₗ z = LinearMap.id)
    (hid : ∀ b, d (s b) + z (q b) + t (d b) = b)
    (r : H →ₗ[R] H') (j : H' →ₗ[R] H) (hrj : r ∘ₗ j = LinearMap.id)
    (hzP : ∀ v, z (j v) ∈ P) (hπz : ∀ h, π (z h) = z (j (r h))) :
    Function.Bijective (descPiece d P P' (r ∘ₗ q)
      (by rw [LinearMap.comp_assoc, hq, LinearMap.comp_zero])) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H b =>
      rw [descPiece_mk] at hx
      have hx' : r (q (b : M)) = 0 := hx
      have hbd : d (b : M) = 0 := LinearMap.mem_ker.mp b.2.1
      have h1 : (b : M) = d (π' (s b)) := by
        have h0 := congrArg π (hid (b : M))
        rw [hbd, map_zero, add_zero, map_add, hπd, hπz, hx', map_zero, map_zero, add_zero,
          hπ _ b.2.2] at h0
        exact h0.symm
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨π' (s b), hπ' _, h1.symm⟩)
  · intro v
    refine ⟨Submodule.Quotient.mk
      ⟨z (j v), LinearMap.mem_ker.mpr (LinearMap.congr_fun hdz (j v)), hzP v⟩, ?_⟩
    rw [descPiece_mk]
    show r (q (z (j v))) = v
    have h1 : q (z (j v)) = j v := LinearMap.congr_fun hqz (j v)
    rw [h1]
    exact LinearMap.congr_fun hrj v

/-- The linear equivalence given by a certificate for one degree of the homology of an
endomorphism (see `descPiece_bijective`). -/
noncomputable def equivPiece (d : M →ₗ[R] M) (P P' : Submodule R M) (π π' : M →ₗ[R] M)
    (hπ : ∀ x ∈ P, π x = x) (hπ' : ∀ x, π' x ∈ P') (hπd : ∀ x, π (d x) = d (π' x))
    (z : H →ₗ[R] M) (q : M →ₗ[R] H) (s t : M →ₗ[R] M)
    (hdz : d ∘ₗ z = 0) (hq : q ∘ₗ d = 0) (hqz : q ∘ₗ z = LinearMap.id)
    (hid : ∀ b, d (s b) + z (q b) + t (d b) = b)
    (r : H →ₗ[R] H') (j : H' →ₗ[R] H) (hrj : r ∘ₗ j = LinearMap.id)
    (hzP : ∀ v, z (j v) ∈ P) (hπz : ∀ h, π (z h) = z (j (r h))) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (P'.map d).comap (LinearMap.ker d ⊓ P).subtype) ≃ₗ[R] H' :=
  LinearEquiv.ofBijective _
    (descPiece_bijective d P P' π π' hπ hπ' hπd z q s t hdz hq hqz hid r j hrj hzP hπz)

end Piece

section Table

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One degree of the homology from an incidence table, with a certificate over the ring.**
Let `d` be an endomorphism of `ι → R` with integer incidence numbers `inc`, let `g` list the
basis, let `T` be the table of the incidence numbers along the list and let `Z`, `Q`, `S`, `U` be
integer matrices for which `Z * T = 0`, `T * Q = 0`, `Z * Q = 1` and `S * T + Q * Z + T * U = 1`
hold in `R`, that is, after the entries are mapped to `R`.  Let the basis carry a degree `deg`,
let `P` and `P'` be the chains supported in the degrees `b` and `b'`, and suppose that a non-zero
incidence number from `x` to `y` occurs with `x` of degree `b'` exactly when `y` has degree `b`.
If the `i`-th row of `Z` is supported in the degree `bdeg i`, then the cycles in `P` modulo the
boundaries of elements of `P'` form the free module on the rows of `Z` of degree `b`. -/
noncomputable def tablePiece (inc : ι → ι → ℤ) (d : (ι → R) →ₗ[R] (ι → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    {δ : Type*} [DecidableEq δ] (deg : ι → δ) (b b' : δ)
    (hinc : ∀ x y, inc x y ≠ 0 → (deg x = b' ↔ deg y = b))
    (P P' : Submodule R (ι → R))
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → deg x = b)
    (hP' : ∀ f, f ∈ P' ↔ ∀ x, f x ≠ 0 → deg x = b')
    {N k : ℕ} (g : Fin N → ι) (hg : Function.Injective g) (hN : Fintype.card ι = N)
    (T : Matrix (Fin N) (Fin N) ℤ) (hT : ∀ i j, inc (g i) (g j) = T i j)
    (Z : Matrix (Fin k) (Fin N) ℤ) (Q : Matrix (Fin N) (Fin k) ℤ)
    (S U : Matrix (Fin N) (Fin N) ℤ)
    (hZT : (Z * T).map (Int.castRingHom R) = 0) (hTQ : (T * Q).map (Int.castRingHom R) = 0)
    (hZQ : (Z * Q).map (Int.castRingHom R) = 1)
    (hid : (S * T + Q * Z + T * U).map (Int.castRingHom R) = 1)
    (bdeg : Fin k → δ) (hZ : ∀ i m, Z i m ≠ 0 → deg (g m) = bdeg i) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (P'.map d).comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] ({i : Fin k // bdeg i = b} → R) := by
  classical
  let e : Fin N ≃ ι := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by rw [Fintype.card_fin, hN]⟩)
  let φ : ℤ →+* R := Int.castRingHom R
  have hZT : (Z * T).map φ = 0 := hZT
  have hTQ : (T * Q).map φ = 0 := hTQ
  have hZQ : (Z * Q).map φ = 1 := hZQ
  have hid : (S * T + Q * Z + T * U).map φ = 1 := hid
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
    rfl
  have hTQ' : T' * Q' = 0 := by
    show (T.map φ).submatrix e.symm e.symm * (Q.map φ).submatrix e.symm id = 0
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hTQ]
    rfl
  have hZQ' : Z' * Q' = 1 := by
    show (Z.map φ).submatrix id e.symm * (Q.map φ).submatrix e.symm id = 1
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hZQ]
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
    have h := congrFun (congrFun hid (e.symm x)) (e.symm y)
    simp only [Matrix.map_apply, Matrix.add_apply, map_add] at h
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.map_apply]
    rw [h, Matrix.one_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos (congrArg e.symm hxy)]
    · rw [if_neg hxy, if_neg (fun h' => hxy (e.symm.injective h'))]
  -- the rows of `Z'` are homogeneous
  have hZ' : ∀ i x, Z' i x ≠ 0 → deg x = bdeg i := by
    intro i x hix
    have h1 : Z i (e.symm x) ≠ 0 := by
      intro h0
      apply hix
      show φ (Z i (e.symm x)) = 0
      rw [h0, map_zero]
    have h2 := hZ i (e.symm x) h1
    have hx : g (e.symm x) = x := e.apply_symm_apply x
    rwa [hx] at h2
  -- the projections onto the chains of degree `b` and of degree `b'`
  let π : (ι → R) →ₗ[R] (ι → R) :=
    { toFun := fun f x => if deg x = b then f x else 0
      map_add' := fun f f' => funext fun x => by
        by_cases hx : deg x = b <;> simp [hx]
      map_smul' := fun c f => funext fun x => by
        by_cases hx : deg x = b <;> simp [hx] }
  let π' : (ι → R) →ₗ[R] (ι → R) :=
    { toFun := fun f x => if deg x = b' then f x else 0
      map_add' := fun f f' => funext fun x => by
        by_cases hx : deg x = b' <;> simp [hx]
      map_smul' := fun c f => funext fun x => by
        by_cases hx : deg x = b' <;> simp [hx] }
  have hπ : ∀ f ∈ P, π f = f := by
    intro f hf
    funext x
    show (if deg x = b then f x else 0) = f x
    by_cases hx : deg x = b
    · rw [if_pos hx]
    · rw [if_neg hx]
      by_contra h0
      exact hx ((hP f).1 hf x (fun h => h0 h.symm))
  have hπ' : ∀ f, π' f ∈ P' := by
    intro f
    refine (hP' _).2 fun x hx => ?_
    by_contra h0
    apply hx
    show (if deg x = b' then f x else 0) = 0
    rw [if_neg h0]
  have hπd : ∀ f, π (d f) = d (π' f) := by
    intro f
    funext y
    show (if deg y = b then d f y else 0) = d (π' f) y
    rw [hd, hd]
    by_cases hy : deg y = b
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : inc x y = 0
      · rw [h0, Int.cast_zero, mul_zero, mul_zero]
      · show f x * (inc x y : R) = (if deg x = b' then f x else 0) * (inc x y : R)
        rw [if_pos ((hinc x y h0).2 hy)]
    · rw [if_neg hy]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      by_cases h0 : inc x y = 0
      · rw [h0, Int.cast_zero, mul_zero]
      · show (if deg x = b' then f x else 0) * (inc x y : R) = 0
        rw [if_neg (fun hx => hy ((hinc x y h0).1 hx)), zero_mul]
  -- the part of the free module on the rows of `Z` in the degree `b`
  let r : (Fin k → R) →ₗ[R] ({i : Fin k // bdeg i = b} → R) := LinearMap.funLeft R R Subtype.val
  let j : ({i : Fin k // bdeg i = b} → R) →ₗ[R] (Fin k → R) :=
    { toFun := fun v i => if h : bdeg i = b then v ⟨i, h⟩ else 0
      map_add' := fun v v' => funext fun i => by
        by_cases hi : bdeg i = b <;> simp [hi]
      map_smul' := fun c v => funext fun i => by
        by_cases hi : bdeg i = b <;> simp [hi] }
  have hrj : r ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun v => funext fun i => ?_
    show (if h : bdeg i.1 = b then v ⟨i.1, h⟩ else 0) = v i
    rw [dif_pos i.2]
  have hzP : ∀ v, Z'.vecMulLinear (j v) ∈ P := by
    intro v
    refine (hP _).2 fun x hx => ?_
    by_contra hxb
    apply hx
    rw [Matrix.vecMulLinear_apply]
    show ∑ i, j v i * Z' i x = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : bdeg i = b
    · have h0 : Z' i x = 0 := by
        by_contra h1
        exact hxb ((hZ' i x h1).trans hi)
      rw [h0, mul_zero]
    · show (if h : bdeg i = b then v ⟨i, h⟩ else 0) * Z' i x = 0
      rw [dif_neg hi, zero_mul]
  have hπz : ∀ h, π (Z'.vecMulLinear h) = Z'.vecMulLinear (j (r h)) := by
    intro h
    funext x
    show (if deg x = b then Z'.vecMulLinear h x else 0) = Z'.vecMulLinear (j (r h)) x
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply]
    show (if deg x = b then ∑ i, h i * Z' i x else 0) = ∑ i, j (r h) i * Z' i x
    by_cases hx : deg x = b
    · rw [if_pos hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      show h i * Z' i x = (if h' : bdeg i = b then r h ⟨i, h'⟩ else 0) * Z' i x
      by_cases hi : bdeg i = b
      · rw [dif_pos hi]
        rfl
      · rw [dif_neg hi, zero_mul]
        have h0 : Z' i x = 0 := by
          by_contra h1
          exact hi ((hZ' i x h1).symm.trans hx)
        rw [h0, mul_zero]
    · rw [if_neg hx]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      show (if h' : bdeg i = b then r h ⟨i, h'⟩ else 0) * Z' i x = 0
      by_cases hi : bdeg i = b
      · have h0 : Z' i x = 0 := by
          by_contra h1
          exact hx ((hZ' i x h1).trans hi)
        rw [h0, mul_zero]
      · rw [dif_neg hi, zero_mul]
  subst hdT
  refine equivPiece T'.vecMulLinear P P' π π' hπ hπ' hπd Z'.vecMulLinear Q'.vecMulLinear
    S'.vecMulLinear U'.vecMulLinear ?_ ?_ ?_ ?_ r j hrj hzP hπz
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hZT', Matrix.vecMul_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hTQ', Matrix.vecMul_zero, LinearMap.zero_apply]
  · refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hZQ', Matrix.vecMul_one, LinearMap.id_apply]
  · intro a
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← Matrix.vecMul_add, ← Matrix.vecMul_add, hid', Matrix.vecMul_one]

/-- **One degree of the homology from an incidence table, with listed rows, modulo an integer.**
The statement of `tablePiece` for a ring `R` in which the integer `n` is zero and for matrices
given by the lists of the non-zero entries of their rows, as in `tableFreeOfRows`: the identities
`Z * T = 0`, `T * Q = 0`, `Z * Q = 1` and `S * T + Q * Z + T * U = 1` of the certificate are
required modulo `n`.  For `n = 0` they are identities of integer matrices, and `R` is any
commutative ring. -/
noncomputable def tablePieceOfRowsMod (n : ℤ) (hn : (n : R) = 0) (inc : ι → ι → ℤ)
    (d : (ι → R) →ₗ[R] (ι → R)) (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    {δ : Type*} [DecidableEq δ] (deg : ι → δ) (b b' : δ)
    (hinc : ∀ x y, inc x y ≠ 0 → (deg x = b' ↔ deg y = b))
    (P P' : Submodule R (ι → R))
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → deg x = b)
    (hP' : ∀ f, f ∈ P' ↔ ∀ x, f x ≠ 0 → deg x = b')
    {N k : ℕ} (g : Fin N → ι) (hg : Function.Injective g) (hN : Fintype.card ι = N)
    (T : Fin N → List (Fin N × ℤ)) (hT : ∀ i j, inc (g i) (g j) = rowEntry (T i) j)
    (Z : Fin k → List (Fin N × ℤ)) (Q : Fin N → List (Fin k × ℤ))
    (S U : Fin N → List (Fin N × ℤ))
    (hZT : ∀ i j, n ∣ rowMul (Z i) T j) (hTQ : ∀ i j, n ∣ rowMul (T i) Q j)
    (hZQ : ∀ i j, n ∣ rowMul (Z i) Q j - if i = j then 1 else 0)
    (hid : ∀ i j, n ∣ rowMul (S i) T j + rowMul (Q i) Z j + rowMul (T i) U j
      - if i = j then 1 else 0)
    (bdeg : Fin k → δ) (hZ : ∀ i m, rowEntry (Z i) m ≠ 0 → deg (g m) = bdeg i) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (P'.map d).comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] ({i : Fin k // bdeg i = b} → R) :=
  have cast_zero : ∀ m : ℤ, n ∣ m → (m : R) = 0 := fun m hm => by
    obtain ⟨c, rfl⟩ := hm
    rw [Int.cast_mul, hn, zero_mul]
  have cast_one : ∀ (m : ℤ) (p : Prop) [Decidable p], n ∣ m - (if p then 1 else 0) →
      (m : R) = if p then 1 else 0 := fun m p _ hm => by
    have h := cast_zero _ hm
    rw [Int.cast_sub, sub_eq_zero] at h
    rw [h]
    split_ifs <;> simp
  tablePiece inc d hd deg b b' hinc P P' hP hP' g hg hN
    (Matrix.of fun i j => rowEntry (T i) j) hT
    (Matrix.of fun i j => rowEntry (Z i) j) (Matrix.of fun i j => rowEntry (Q i) j)
    (Matrix.of fun i j => rowEntry (S i) j) (Matrix.of fun i j => rowEntry (U i) j)
    (by
      ext i j
      rw [Matrix.map_apply, mul_of_rowEntry]
      exact cast_zero _ (hZT i j))
    (by
      ext i j
      rw [Matrix.map_apply, mul_of_rowEntry]
      exact cast_zero _ (hTQ i j))
    (by
      ext i j
      rw [Matrix.map_apply, mul_of_rowEntry, Matrix.one_apply]
      exact cast_one _ _ (hZQ i j))
    (by
      ext i j
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, mul_of_rowEntry, mul_of_rowEntry,
        mul_of_rowEntry, Matrix.one_apply]
      exact cast_one _ _ (hid i j))
    bdeg hZ

end Table

section DirectSum

/-- If, for every degree `b`, the module `Hm b` is free on the elements of degree `b` of a finite
set `κ`, then the direct sum of the modules `Hm b` over all degrees is free on `κ`. -/
theorem nonempty_directSum_linearEquiv {R : Type*} [CommRing R] {δ : Type*} [DecidableEq δ]
    {κ : Type*} [Fintype κ] (deg : κ → δ) (Hm : δ → Type*) [∀ b, AddCommGroup (Hm b)]
    [∀ b, Module R (Hm b)] (h : ∀ b, Nonempty (Hm b ≃ₗ[R] ({k : κ // deg k = b} → R))) :
    Nonempty ((⨁ b, Hm b) ≃ₗ[R] (κ → R)) := by
  classical
  let e1 : (⨁ b, Hm b) ≃ₗ[R] (Π₀ b, ({k : κ // deg k = b} →₀ R)) :=
    DFinsupp.mapRange.linearEquiv fun b =>
      (Classical.choice (h b)).trans (Finsupp.linearEquivFunOnFinite R R _).symm
  let e3 : (Π₀ b, ({k : κ // deg k = b} →₀ R)) ≃ₗ[R] ((Σ b, {k : κ // deg k = b}) →₀ R) :=
    (sigmaFinsuppLequivDFinsupp R).symm
  let e4 : ((Σ b, {k : κ // deg k = b}) →₀ R) ≃ₗ[R] (κ →₀ R) :=
    Finsupp.domLCongr (Equiv.sigmaFiberEquiv deg)
  exact ⟨e1.trans (e3.trans (e4.trans (Finsupp.linearEquivFunOnFinite R R κ)))⟩

end DirectSum

end HomologyCertificate
