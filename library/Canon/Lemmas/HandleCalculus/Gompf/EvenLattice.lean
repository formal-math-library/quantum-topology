import Canon.Lemmas.QuadraticForm.ArfSignedCount
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant
import Canon.Lemmas.QuadraticForm.SymmetricBorder
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-!
# Quadratic forms over `ZMod 2` that come from even integral lattices

Let `q` be a quadratic form over `ZMod 2` and `g` a basis of its space. A symmetric integer matrix
`A` with even diagonal *presents* `q` when `A i i` is twice an integer that reduces to `q (g i)`
and the entries off the diagonal reduce to the values of the polar form of `q`.

## Main results

* `QuadraticForm.signedCount_eq_of_presentation`: when `det A` is odd, the sign of the signed count
  of `q` is `χ₈ (det A)`.
* `QuadraticForm.arfInvariant_eq_zero_of_isSquare_det`: the Arf invariant of `q` vanishes when
  `det A` is, up to sign, an odd square.
* `QuadraticForm.arfInvariant_eq_zero_of_lattice`: the Arf invariant of a nondegenerate form `q`
  vanishes when there are elements `x i` of an even unimodular lattice, as many as the rank, whose
  Gram matrix presents `q`. The `x i` need not generate the lattice.
* `QuadraticForm.even_sum_mul_of_isSquare_det`, `QuadraticForm.even_sum_mul_of_lattice`: the same
  in terms of the squares of the elements `a i`, `b i` of a symplectic basis modulo `2`.
* `QuadraticForm.nonempty_isometryEquiv_dualProd`: a nondegenerate form with Arf invariant `0` is
  hyperbolic.
* `QuadraticForm.exists_lagrangian`: such a form vanishes on a subspace that is its own
  orthogonal complement.
-/

open Matrix Module QuadraticMap

namespace QuadraticForm

/-- Two quadratic maps with the same values and the same polar values on a basis are equal. -/
theorem eq_of_basis {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (b : Basis ι R M) {Q Q' : QuadraticMap R M N}
    (h : ∀ i, Q (b i) = Q' (b i))
    (hpol : ∀ i j, i ≠ j → polar Q (b i) (b j) = polar Q' (b i) (b j)) : Q = Q' := by
  classical
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [← toQuadraticMap_toBilin Q b, ← toQuadraticMap_toBilin Q' b]
  congr 1
  refine b.ext fun i => b.ext fun j => ?_
  rw [QuadraticMap.toBilin_apply, QuadraticMap.toBilin_apply]
  split_ifs with h1
  · exact h i
  · exact hpol i j h1
  · rfl

/-- A symmetric integer matrix with even diagonal is the sum of a matrix and its transpose. -/
theorem exists_add_transpose_eq {ι : Type*} (A : Matrix ι ι ℤ) (hA : A.IsSymm) (k : ι → ℤ)
    (hk : ∀ i, A i i = 2 * k i) : ∃ S : Matrix ι ι ℤ, S + Sᵀ = A ∧ ∀ i, S i i = k i := by
  classical
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨Matrix.of fun i j => if i = j then k i else if i < j then A i j else 0, ?_,
    fun i => if_pos rfl⟩
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h.ne', h, h.not_gt]
  · simp [hk, two_mul]
  · simp [h.ne, h.ne', h, h.not_gt, hA.apply i j]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The signed count of a quadratic form over `ZMod 2` presented by a symmetric integer matrix `A`
with even diagonal and odd determinant: its sign is `χ₈ (det A)`. -/
theorem signedCount_eq_of_presentation [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (g : Basis ι (ZMod 2) V) (A : Matrix ι ι ℤ) (hA : A.IsSymm) (k : ι → ℤ)
    (hk : ∀ i, A i i = 2 * k i) (hq : ∀ i, q (g i) = (k i : ZMod 2))
    (hpol : ∀ i j, i ≠ j → polar q (g i) (g j) = (A i j : ZMod 2)) (hdet : Odd A.det) :
    signedCount q = ZMod.χ₈ ((A.det : ℤ) : ZMod 8) * 2 ^ (Fintype.card ι / 2) := by
  obtain ⟨S, hS, hSk⟩ := exists_add_transpose_eq A hA k hk
  have hdet' : Odd (S + Sᵀ).det := by rwa [hS]
  have hg : ∀ i, g.equivFun (g i) = Pi.single i 1 := fun i => by
    rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
  have key : ∀ v, q v = Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (g.equivFun v) := by
    refine fun v => DFunLike.congr_fun (eq_of_basis g (Q := q) (Q' := (Matrix.toQuadraticForm'
      (S.map (Int.cast : ℤ → ZMod 2))).comp g.equivFun.toLinearMap) (fun i => ?_)
        fun i j hij => ?_) v
    · rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, hg, toQuadraticForm'_map_intCast_apply, hq]
      simp [Pi.single_apply, hSk]
    · have h1 : polar (⇑((Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))).comp
          g.equivFun.toLinearMap)) (g i) (g j) =
          polar (⇑(Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))))
            (Pi.single i 1) (Pi.single j 1) := by
        simp only [polar, QuadraticMap.comp_apply, LinearEquiv.coe_coe, map_add, hg]
      rw [hpol i j hij, h1, polar_toQuadraticForm'_map_intCast, ← hS]
      simp [Pi.single_apply]
  rw [← hS, ← signedCount_toQuadraticForm'_of_odd_det S hdet']
  exact signedCount_congr _ _ g.equivFun.toEquiv fun v => (key v).symm

/-- The character `χ₈` is `1` at an odd integer that is a square up to sign. -/
theorem χ₈_eq_one_of_isSquare_abs {d : ℤ} (hd : Odd d) (h : IsSquare |d|) :
    ZMod.χ₈ ((d : ℤ) : ZMod 8) = 1 := by
  obtain ⟨r, hr⟩ := h
  have hr' : Odd r := by
    have h1 : Odd (r * r) := hr ▸ odd_abs.2 hd
    exact (Int.odd_mul.1 h1).1
  have h8 : ZMod.χ₈ ((r * r : ℤ) : ZMod 8) = 1 := by
    rw [Int.cast_mul, map_mul]
    exact χ₈_mul_self_of_odd _ (by
      rw [castHom_intCast_zmod_eight]; exact ZMod.intCast_eq_one_iff_odd.2 hr')
  rcases abs_choice d with h1 | h1
  · rw [← h1, hr, h8]
  · have h2 : d = -(r * r) := by rw [← hr, h1, neg_neg]
    have hneg : ∀ u : ZMod 8, ZMod.χ₈ (-u) = ZMod.χ₈ u := by decide
    rw [h2, Int.cast_neg, hneg, h8]

/-- **Theorem.** A quadratic form over `ZMod 2` presented by a symmetric integer matrix with even
diagonal, whose determinant is an odd square up to sign, has Arf invariant `0`. -/
theorem arfInvariant_eq_zero_of_isSquare_det [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (g : Basis ι (ZMod 2) V) (A : Matrix ι ι ℤ) (hA : A.IsSymm) (k : ι → ℤ)
    (hk : ∀ i, A i i = 2 * k i) (hq : ∀ i, q (g i) = (k i : ZMod 2))
    (hpol : ∀ i j, i ≠ j → polar q (g i) (g j) = (A i j : ZMod 2)) (hdet : Odd A.det)
    (hsq : IsSquare |A.det|) : arfInvariant q = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  rw [arfInvariant_eq_signClass, signedCount_eq_of_presentation q g A hA k hk hq hpol hdet,
    χ₈_eq_one_of_isSquare_abs hdet hsq, one_mul]
  exact signClass_of_pos (pow_pos two_pos _)

/-- A symmetric integer matrix that presents a quadratic form over `ZMod 2` with nondegenerate
polar form has odd determinant. -/
theorem odd_det_of_presentation (q : QuadraticForm (ZMod 2) V) (g : Basis ι (ZMod 2) V)
    (A : Matrix ι ι ℤ) (hk : ∀ i, Even (A i i))
    (hpol : ∀ i j, i ≠ j → polar q (g i) (g j) = (A i j : ZMod 2))
    (hnd : ∀ x, (∀ y, polar q x y = 0) → x = 0) : Odd A.det := by
  have h1 : A.map (Int.cast : ℤ → ZMod 2) = LinearMap.BilinForm.toMatrix g q.polarBilin := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply, polarBilin_apply_apply]
    by_cases hij : i = j
    · subst hij
      rw [polar_self_zmodTwo]
      exact ZMod.intCast_eq_zero_iff_even.2 (hk i)
    · exact (hpol i j hij).symm
  have : Module.Finite (ZMod 2) V := Module.Finite.of_basis g
  have h2 : (LinearMap.BilinForm.toMatrix g q.polarBilin).det ≠ 0 := by
    rw [← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx => hnd x fun y => ?_
    rw [← polarBilin_apply_apply]
    exact hx y
  have h3 : ((A.det : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2)).det :=
    (Int.castRingHom (ZMod 2)).map_det A
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, h3, h1]
  exact h2

/-- The Gram determinant of a family of elements of a unimodular lattice, as many as the rank, is
a square up to sign. -/
theorem isSquare_abs_det_gram {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : Function.Surjective B) (x : ι → L)
    (hcard : Fintype.card ι = Module.finrank ℤ L) :
    IsSquare |(Matrix.of fun i j => B (x i) (x j)).det| := by
  obtain ⟨b⟩ : Nonempty (Basis ι ℤ L) :=
    ⟨(Module.finBasisOfFinrankEq ℤ L hcard.symm).reindex (Fintype.equivFin ι).symm⟩
  set G : Matrix ι ι ℤ := LinearMap.BilinForm.toMatrix b B with hG
  set X : Matrix ι ι ℤ := Matrix.of fun i j => b.repr (x i) j with hX
  have h1 : (Matrix.of fun i j => B (x i) (x j)) = X * G * Xᵀ := by
    ext i j
    rw [Matrix.of_apply, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B, ← hG,
      Matrix.mul_assoc]
    rfl
  have h2 : IsUnit G.det := by
    choose y hy using fun i => hB (b.coord i)
    have h3 : (Matrix.of fun i j => b.repr (y i) j) * G = 1 := by
      ext i j
      have h4 : (Matrix.of fun i j => b.repr (y i) j) i ⬝ᵥ G *ᵥ b.repr (b j) = B (y i) (b j) :=
        (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B (y i) (b j)).symm
      rw [hy, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_pi_single,
        Matrix.mulVec_single_one] at h4
      rw [Matrix.mul_apply', Matrix.one_apply]
      refine h4.trans ?_
      rw [Pi.single_apply]
    have h4 := congrArg Matrix.det h3
    rw [Matrix.det_mul, Matrix.det_one] at h4
    exact IsUnit.of_mul_eq_one_right _ h4
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  refine ⟨|X.det|, ?_⟩
  rw [abs_mul, abs_mul, Int.isUnit_iff_abs_eq.1 h2, mul_one]

/-- **Theorem.** Let `q` be a nondegenerate quadratic form over `ZMod 2` with the basis `g`, and let
`x i` be elements of an even unimodular lattice, as many as its rank, whose Gram matrix presents
`q`. Then the Arf invariant of `q` is `0`. -/
theorem arfInvariant_eq_zero_of_lattice [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (hnd : ∀ x, (∀ y, polar q x y = 0) → x = 0) (g : Basis ι (ZMod 2) V) {L : Type*}
    [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] (B : LinearMap.BilinForm ℤ L)
    (hsymm : B.IsSymm) (hB : Function.Surjective B) (x : ι → L)
    (hcard : Fintype.card ι = Module.finrank ℤ L) (k : ι → ℤ)
    (hk : ∀ i, B (x i) (x i) = 2 * k i) (hq : ∀ i, q (g i) = (k i : ZMod 2))
    (hpol : ∀ i j, i ≠ j → polar q (g i) (g j) = (B (x i) (x j) : ZMod 2)) :
    arfInvariant q = ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  arfInvariant_eq_zero_of_isSquare_det q g (Matrix.of fun i j => B (x i) (x j))
    (Matrix.IsSymm.ext fun i j => hsymm.eq (x j) (x i)) k hk hq hpol
    (odd_det_of_presentation q g _ (fun i => ⟨k i, (hk i).trans (two_mul _)⟩) hpol hnd)
    (isSquare_abs_det_gram B hB x hcard)

omit [Fintype ι] [DecidableEq ι] in
/-- The polar form of the hyperbolic form. -/
theorem polar_dualProd (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    (x y : Module.Dual (ZMod 2) M × M) :
    polar (dualProd (ZMod 2) M) x y = x.1 y.2 + y.1 x.2 := by
  simp only [polar, dualProd_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

/-- A quadratic form over `ZMod 2` with nondegenerate polar form and Arf invariant `0` is
hyperbolic. -/
theorem nonempty_isometryEquiv_dualProd [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (hnd : ∀ x, (∀ y, polar q x y = 0) → x = 0)
    (h : arfInvariant q = ((0 : ZMod 2) : WithTop (ZMod 2))) :
    ∃ n : ℕ, Nonempty (q.IsometryEquiv (dualProd (ZMod 2) (Fin n → ZMod 2))) := by
  classical
  have hV := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [ZMod.card] at hV
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank (ZMod 2) V = n + n := by
    have h1 : (signedCount q).natAbs ^ 2 = 2 ^ Module.finrank (ZMod 2) V := by
      have h2 := signedCount_sq_of_nondegenerate q hnd
      rw [← Int.natAbs_sq, hV] at h2
      exact_mod_cast h2
    have h2 := congrArg (fun m : ℕ => m.factorization 2) h1
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, mul_one] at h2
    exact ⟨_, h2.symm.trans (two_mul _)⟩
  have : Finite (Module.Dual (ZMod 2) (Fin n → ZMod 2)) := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (Module.Dual (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  have hnd' : ∀ x, (∀ y, polar (dualProd (ZMod 2) (Fin n → ZMod 2)) x y = 0) → x = 0 := by
    intro x hx
    refine Prod.ext (LinearMap.ext fun y => ?_) (funext fun i => ?_)
    · have h1 := hx (0, y)
      rw [polar_dualProd] at h1
      simpa using h1
    · have h1 := hx (LinearMap.proj i, 0)
      rw [polar_dualProd] at h1
      simpa using h1
  refine ⟨n, nonempty_isometryEquiv_of_signClass_eq q _ hnd hnd' ?_ ?_⟩
  · rw [hV, hn, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Module.finrank_prod,
      Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  · rw [← arfInvariant_eq_signClass, h, signedCount_of_lagrangian _ (Submodule.prod ⊤ ⊥)]
    · exact (signClass_of_pos (by exact_mod_cast Nat.card_pos)).symm
    · rintro v ⟨-, hv⟩
      rw [dualProd_apply, (Submodule.mem_bot _).1 hv, map_zero]
    · refine fun v hv => ⟨trivial, (Submodule.mem_bot _).2 (funext fun i => ?_)⟩
      have h1 := hv (LinearMap.proj i, 0) ⟨trivial, Submodule.zero_mem _⟩
      rw [polar_dualProd] at h1
      simpa using h1

/-- A quadratic form over `ZMod 2` with nondegenerate polar form and Arf invariant `0` vanishes on
a subspace that is its own orthogonal complement. -/
theorem exists_lagrangian [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (hnd : ∀ x, (∀ y, polar q x y = 0) → x = 0)
    (h : arfInvariant q = ((0 : ZMod 2) : WithTop (ZMod 2))) :
    ∃ H : Submodule (ZMod 2) V, (∀ v ∈ H, q v = 0) ∧
      ∀ v, (∀ w ∈ H, polar q v w = 0) ↔ v ∈ H := by
  obtain ⟨n, ⟨e⟩⟩ := nonempty_isometryEquiv_dualProd q hnd h
  have he : ∀ v w, polar q v w = polar (dualProd (ZMod 2) (Fin n → ZMod 2)) (e v) (e w) :=
    fun v w => by simp only [polar, ← e.map_app, map_add]
  set H : Submodule (ZMod 2) V := (Submodule.prod ⊤ ⊥).comap e.toLinearEquiv.toLinearMap
  have hH : ∀ v, v ∈ H ↔ (e v).2 = 0 := fun v =>
    ⟨fun hv => (Submodule.mem_bot _).1 hv.2, fun hv => ⟨trivial, (Submodule.mem_bot _).2 hv⟩⟩
  refine ⟨H, fun v hv => ?_, fun v =>
    ⟨fun hv => (hH v).2 (funext fun i => ?_), fun hv w hw => ?_⟩⟩
  · rw [← e.map_app, dualProd_apply, (hH v).1 hv, map_zero]
  · obtain ⟨w, hw⟩ := e.toLinearEquiv.surjective (LinearMap.proj i, 0)
    have hw' : e w = (LinearMap.proj i, 0) := hw
    have h1 := hv w ((hH w).2 (by rw [hw']))
    rw [he, polar_dualProd, hw'] at h1
    simpa using h1
  · rw [he, polar_dualProd, (hH v).1 hv, (hH w).1 hw, map_zero, map_zero, add_zero]

omit [Fintype ι] in
/-- A symmetric integer matrix that is modulo `2` the Gram matrix of a symplectic basis is modulo
`2` a block matrix. -/
theorem map_intCast_eq_fromBlocks {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) :
    A.map (Int.cast : ℤ → ZMod 2) = Matrix.fromBlocks 0 1 1 0 := by
  have h1 : ∀ i j, (A (.inl i) (.inr j) : ZMod 2) = (1 : Matrix ι ι (ZMod 2)) i j := fun i j => by
    rw [Matrix.one_apply]
    split_ifs with hij
    · exact ZMod.intCast_eq_one_iff_odd.2 ((hab i j).2 hij)
    · exact ZMod.intCast_eq_zero_iff_even.2 (Int.not_odd_iff_even.1 (mt (hab i j).1 hij))
  ext (i | i) (j | j)
  · exact ZMod.intCast_eq_zero_iff_even.2 (haa i j)
  · exact h1 i j
  · rw [Matrix.map_apply, ← hA.apply, h1, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
      Matrix.one_apply]
    simp only [eq_comm]
  · exact ZMod.intCast_eq_zero_iff_even.2 (hbb i j)

/-- A symmetric integer matrix that is modulo `2` the Gram matrix of a symplectic basis has odd
determinant. -/
theorem odd_det_of_symplectic {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) : Odd A.det := by
  have h1 : ((A.det : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2)).det :=
    (Int.castRingHom (ZMod 2)).map_det A
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, h1,
    map_intCast_eq_fromBlocks hA haa hbb hab]
  have h2 : (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) *
      Matrix.fromBlocks 0 1 1 0 = 1 := by
    simp [Matrix.fromBlocks_multiply]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_one] at h3
  exact left_ne_zero_of_mul (h3.trans_ne one_ne_zero)

/-- **Theorem** (for handle systems). Let `A` be a symmetric integer matrix that is modulo `2` the
Gram matrix of a symplectic basis and has the diagonal entries `2 k i` and `2 l i`. If the
determinant of `A` is a square up to sign, then the sum of the products `k i * l i` is even. -/
theorem even_sum_mul_of_isSquare_det {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm) {k l : ι → ℤ}
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) (hsq : IsSquare |A.det|) :
    Even (∑ i, k i * l i) := by
  obtain ⟨S, hS, hSk⟩ := exists_add_transpose_eq A hA (Sum.elim k l)
    (by rintro (i | i); exacts [hk i, hl i])
  set q := Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))
  set g := Pi.basisFun (ZMod 2) (ι ⊕ ι)
  have hq : ∀ i, q (g i) = ((Sum.elim k l i : ℤ) : ZMod 2) := fun i => by
    rw [toQuadraticForm'_map_intCast_apply, ← hSk i]
    simp [g, Pi.single_apply]
  have hpol : ∀ i j, polar q (g i) (g j) = A.map (Int.cast : ℤ → ZMod 2) i j := fun i j => by
    rw [polar_toQuadraticForm'_map_intCast, ← hS]
    simp [g, Pi.single_apply]
  rw [map_intCast_eq_fromBlocks hA haa hbb hab] at hpol
  have hdet := odd_det_of_symplectic hA haa hbb hab
  have h1 := signedCount_of_symplecticBasis q g (fun i j => hpol _ _) (fun i j => hpol _ _)
    fun i j => (hpol _ _).trans (Matrix.one_apply ..)
  have h2 := signedCount_toQuadraticForm'_of_odd_det S (by rwa [hS])
  rw [hS, χ₈_eq_one_of_isSquare_abs hdet hsq, one_mul] at h2
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sum]
  have h3 : 0 < zmodTwoSign (∑ i, q (g (Sum.inl i)) * q (g (Sum.inr i))) := by
    refine (mul_pos_iff_of_pos_left (pow_pos two_pos (Fintype.card ι))).1 ?_
    rw [← h1]
    exact h2 ▸ pow_pos two_pos _
  simp only [hq, Sum.elim_inl, Sum.elim_inr, ← Int.cast_mul] at h3
  revert h3
  generalize ∑ i, ((k i * l i : ℤ) : ZMod 2) = c
  revert c
  decide

/-- **Theorem** (for handle systems). Let `a i`, `b i` be elements of a unimodular lattice, together
as many as its rank, whose Gram matrix is modulo `2` that of a symplectic basis. If their squares
are `2 k i` and `2 l i`, then the sum of the products `k i * l i` is even. -/
theorem even_sum_mul_of_lattice {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (B : LinearMap.BilinForm ℤ L) (hsymm : B.IsSymm)
    (hB : Function.Surjective B) (a b : ι → L)
    (hcard : Fintype.card ι + Fintype.card ι = Module.finrank ℤ L) (k l : ι → ℤ)
    (hk : ∀ i, B (a i) (a i) = 2 * k i) (hl : ∀ i, B (b i) (b i) = 2 * l i)
    (haa : ∀ i j, i ≠ j → Even (B (a i) (a j))) (hbb : ∀ i j, i ≠ j → Even (B (b i) (b j)))
    (hab : ∀ i j, Odd (B (a i) (b j)) ↔ i = j) : Even (∑ i, k i * l i) := by
  have h1 := isSquare_abs_det_gram B hB (Sum.elim a b) (by rw [Fintype.card_sum, hcard])
  refine even_sum_mul_of_isSquare_det (Matrix.IsSymm.ext fun i j => hsymm.eq _ _) hk hl
    (fun i j => ?_) (fun i j => ?_) hab h1
  · obtain rfl | hij := eq_or_ne i j
    exacts [⟨k i, (hk i).trans (two_mul _)⟩, haa i j hij]
  · obtain rfl | hij := eq_or_ne i j
    exacts [⟨l i, (hl i).trans (two_mul _)⟩, hbb i j hij]

end QuadraticForm
