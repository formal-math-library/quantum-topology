import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDet
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Valuation.Basic

/-!
# Degrees of lines in a bundle with connection on a curve

A bundle with connection on a curve is described by its generic fibre `V`, a vector space over the
function field `K`, an additive map satisfying the Leibniz rule for a derivation `D` of `K`, and
at each place `x` a basis in which the connection has no pole: as `D` is the vector field dual to
a differential with divisor `c`, this asks that its matrix has order at least `-c x`.

The only input from the curve is the residue theorem in the form that a line bundle with
connection has degree zero. From it every rational section `v` of divisor at least `d` satisfies
`m * deg d ≤ (m choose 2) * deg c` for some `1 ≤ m ≤ rank`, so line subbundles have degree at most
`(rank - 1) * (g - 1)` in genus `g ≥ 1`: this is the bound behind the quasi-compactness of the
stack of local systems.
-/

open Finset Matrix Module

namespace Canon.LanglandsStatement.LocalSystems

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {D : Derivation R K K}
  {V : Type*} [AddCommGroup V] [Module K V] {n m : ℕ}

/-- The sum of finitely many functions of nonnegative order has nonnegative order. -/
theorem nonneg_sum (v : AddValuation K (WithTop ℤ)) {α : Type*} {s : Finset α} {f : α → K}
    (hf : ∀ a ∈ s, 0 ≤ v (f a)) : 0 ≤ v (∑ a ∈ s, f a) :=
  v.map_le_sum hf

/-- The determinant of a matrix of nonnegative order has nonnegative order. -/
theorem nonneg_det (v : AddValuation K (WithTop ℤ)) {Q : Matrix (Fin m) (Fin m) K}
    (hQ : ∀ i j, 0 ≤ v (Q i j)) : 0 ≤ v Q.det := by
  rw [det_apply']
  refine nonneg_sum v fun τ _ => ?_
  have hp : ∀ s : Finset (Fin m), 0 ≤ v (∏ i ∈ s, Q (τ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, v.map_mul]; exact add_nonneg (hQ _ _) ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
    simpa [h, v.map_neg] using hp univ

/-- Matrices with `p` of order at least `a` and `q` of order at least `b` multiply to order at
least `a + b`. -/
theorem le_mul_apply (v : AddValuation K (WithTop ℤ)) {α β γ : Type*} [Fintype β]
    {p : Matrix α β K} {q : Matrix β γ K} {a b : WithTop ℤ} (hp : ∀ i j, a ≤ v (p i j))
    (hq : ∀ i j, b ≤ v (q i j)) (i : α) (j : γ) : a + b ≤ v ((p * q) i j) := by
  rw [mul_apply]
  exact v.map_le_sum fun l _ => by rw [v.map_mul]; exact add_le_add (hp i l) (hq l j)

/-- Among the square minors of full width of a matrix of full column rank, one of least order is
nonzero, and expressing all rows through its rows has coefficients of nonnegative order. -/
theorem exists_minor_of_injective (v : AddValuation K (WithTop ℤ)) (C : Matrix (Fin n) (Fin m) K)
    (hC : LinearIndependent K C.col) :
    ∃ S : Fin m → Fin n, (C.submatrix S id).det ≠ 0 ∧
      ∀ l s, 0 ≤ v ((C * (C.submatrix S id)⁻¹) l s) := by
  have hspan : finrank K (Submodule.span K (Set.range C.row)) = m := by
    rw [← C.rank_eq_finrank_span_row, ← C.rank_transpose,
      LinearIndependent.rank_matrix (M := Cᵀ) hC, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' K C.row
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, hspan', hspan]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hne : (C.submatrix (a ∘ e) id).det ≠ 0 :=
    ((isUnit_iff_isUnit_det (C.submatrix (a ∘ e) id)).mp
      (linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective))).ne_zero
  have hfun : (Finset.univ : Finset (Fin m → Fin n)).Nonempty := ⟨a ∘ e, mem_univ _⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_min_image univ (fun S => v (C.submatrix S id).det) hfun
  have hdet : (C.submatrix S id).det ≠ 0 := fun h => by
    have := hS (a ∘ e) (mem_univ _)
    rw [h, v.map_zero, top_le_iff, v.top_iff] at this
    exact hne this
  refine ⟨S, hdet, fun l s => ?_⟩
  set P := C.submatrix S id with hP
  set r := (C * P⁻¹) l with hr
  have hrow : (∑ i, r i • P i) = C l := by
    have h : (C * P⁻¹ * P) l = C l := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.mul_one]
    rw [← h]
    ext j
    simp [mul_apply, hr, Finset.sum_apply]
  have hupd : C.submatrix (Function.update S s l) id = P.updateRow s (C l) := by
    ext i j
    rcases eq_or_ne i s with rfl | hi <;> simp [*]
  have hle := hS (Function.update S s l) (mem_univ _)
  rw [hupd, ← hrow, det_updateRow_sum, smul_eq_mul, v.map_mul] at hle
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hdet)
  rw [← hz] at hle
  rcases eq_or_ne (v (r s)) ⊤ with hv | hv
  · rw [hv]
    exact le_top
  · obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hv
    rw [← hw] at hle ⊢
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle
    exact_mod_cast (by omega : (0 : ℤ) ≤ w)

/-- The connection matrix `G` acts on coordinates by `a ↦ D a + G a`. -/
theorem repr_connection (nabla : V →+ V)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v)
    (b : Basis (Fin n) K V) (v : V) (l : Fin n) :
    b.repr (nabla v) l = D (b.repr v l) + ∑ i, b.repr (nabla (b i)) l * b.repr v i := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, hnabla, map_add, map_smul, Finset.sum_add_distrib, Finsupp.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  simp [Basis.repr_self, Finsupp.single_apply]

variable {nabla : V →+ V} (v₀ : V)

/-- Until the first iterate of `nabla` that depends on the earlier ones, the iterates are
independent; this happens after at most `rank` steps, and not at once for a nonzero vector. -/
theorem exists_cyclic_length [FiniteDimensional K V] (h₀ : v₀ ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ finrank K V ∧
      LinearIndependent K (fun i : Fin m => nabla^[i] v₀) ∧
        nabla^[m] v₀ ∈ Submodule.span K (Set.range fun i : Fin m => nabla^[i] v₀) := by
  classical
  let P : ℕ → Prop := fun j =>
    nabla^[j] v₀ ∈ Submodule.span K (Set.range fun i : Fin j => nabla^[i] v₀)
  have hli : ∀ j, (∀ i < j, ¬ P i) → LinearIndependent K (fun i : Fin j => nabla^[i] v₀) := by
    intro j
    induction j with
    | zero => exact fun _ => linearIndependent_empty_type
    | succ j ih =>
      intro h
      rw [show (fun i : Fin (j + 1) => nabla^[i] v₀) =
        Fin.snoc (fun i : Fin j => nabla^[i] v₀) (nabla^[j] v₀) from funext fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp, linearIndependent_finSnoc]
      exact ⟨ih fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self⟩
  have hex : ∃ j, P j := by
    by_contra! h
    have := (hli (finrank K V + 1) fun i _ => h i).fintype_card_le_finrank
    simp at this
  refine ⟨Nat.find hex, ?_, ?_, hli _ fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp [P] at this
    exact h₀ this
  · simpa using (hli _ fun i hi => Nat.find_min hex hi).fintype_card_le_finrank

/-- Coefficients of the `j`-th iterate of `nabla` on `f • s` in the iterates of `h • nabla` on
`s`. -/
private def iterateCoeff (D : Derivation R K K) (f h : K) : ℕ → ℕ → K
  | 0, i => if i = 0 then f else 0
  | j + 1, 0 => D (iterateCoeff D f h j 0)
  | j + 1, i + 1 => D (iterateCoeff D f h j (i + 1)) + h⁻¹ * iterateCoeff D f h j i

/-- The coefficients vanish above the diagonal. -/
private theorem iterateCoeff_of_lt (f h : K) :
    ∀ {j i : ℕ}, j < i → iterateCoeff D f h j i = 0
  | 0, i + 1, _ => by simp [iterateCoeff]
  | j + 1, i + 1, hji => by
    simp [iterateCoeff, iterateCoeff_of_lt f h (show j < i + 1 by omega),
      iterateCoeff_of_lt f h (show j < i by omega)]

/-- The diagonal coefficients are `f h⁻ʲ`. -/
private theorem iterateCoeff_self (f h : K) : ∀ j, iterateCoeff D f h j j = f * h⁻¹ ^ j
  | 0 => by simp [iterateCoeff]
  | j + 1 => by
    simp [iterateCoeff, iterateCoeff_of_lt f h j.lt_succ_self, iterateCoeff_self f h j,
      pow_succ]
    ring

/-- The iterates of `nabla` on `f • s` through those of `h • nabla` on `s`. -/
private theorem iterate_eq_sum
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v) (f : K) {h : K}
    (hh : h ≠ 0) (s : V) : ∀ j N, j < N → nabla^[j] (f • s) =
      ∑ i ∈ range N, iterateCoeff D f h j i • (fun w => h • nabla w)^[i] s
  | 0, N, hN => by
    rw [Finset.sum_eq_single 0] <;> simp +contextual [iterateCoeff, hN.ne']
  | j + 1, N, hN => by
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hstep : ∀ i, nabla ((fun w => h • nabla w)^[i] s) =
        h⁻¹ • (fun w => h • nabla w)^[i + 1] s := fun i => by
      rw [Function.iterate_succ_apply', inv_smul_smul₀ hh]
    rw [Function.iterate_succ_apply', iterate_eq_sum hnabla f hh s j N (by omega), map_sum]
    simp only [hnabla, hstep, smul_smul, sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => iterateCoeff D f h (j + 1) i • _) N]
    simp only [iterateCoeff, add_smul, sum_add_distrib, Function.iterate_zero_apply,
      mul_comm h⁻¹]
    have hlast : iterateCoeff D f h j N = 0 := iterateCoeff_of_lt f h (by omega)
    have hN' : ∑ i ∈ range N, D (iterateCoeff D f h j (i + 1)) •
          (fun w => h • nabla w)^[i + 1] s + D (iterateCoeff D f h j 0) • s =
        ∑ i ∈ range N, D (iterateCoeff D f h j i) • (fun w => h • nabla w)^[i] s := by
      refine (Finset.sum_range_succ' (fun i => D (iterateCoeff D f h j i) •
        (fun w => h • nabla w)^[i] s) N).symm.trans ?_
      rw [sum_range_succ, hlast]
      simp
    rw [← hN']
    abel

/-- Multiplying by a vector field `h` with `v h = c` makes the connection preserve the sections of
nonnegative order. -/
private theorem nonneg_iterate
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v)
    (v : AddValuation K (WithTop ℤ)) {c : ℤ}
    (hD : ∀ a, 0 ≤ v a → ((-c : ℤ) : WithTop ℤ) ≤ v (D a)) (b : Basis (Fin n) K V)
    (hb : ∀ i l, ((-c : ℤ) : WithTop ℤ) ≤ v (b.repr (nabla (b i)) l)) {h : K}
    (hh : v h = c) {s : V} (hs : ∀ l, 0 ≤ v (b.repr s l)) :
    ∀ j l, 0 ≤ v (b.repr ((fun w => h • nabla w)^[j] s) l)
  | 0, l => hs l
  | j + 1, l => by
    have ih := nonneg_iterate hnabla v hD b hb hh hs j
    rw [Function.iterate_succ_apply', map_smul, Finsupp.smul_apply, smul_eq_mul, v.map_mul, hh]
    have : ((-c : ℤ) : WithTop ℤ) ≤ v (b.repr (nabla ((fun w => h • nabla w)^[j] s)) l) := by
      rw [repr_connection nabla hnabla b]
      exact v.map_le_add (hD _ (ih l)) (v.map_le_sum fun i _ => by
        rw [v.map_mul]; simpa using add_le_add (hb i l) (ih i))
    calc (0 : WithTop ℤ) = (c : WithTop ℤ) + ((-c : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add, add_neg_cancel]; rfl
      _ ≤ _ := add_le_add le_rfl this

/-- At one place: a stable span of the first `m` iterates of a section of order at least `d` has
a determinant `q`, of order at least `m d - (m choose 2) c`, after dividing by which the trace
of the connection has no pole. -/
theorem exists_det_at_place
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v)
    (v : AddValuation K (WithTop ℤ)) {c d : ℤ} (hsurj : ∀ z : ℤ, ∃ f : K, v f = z)
    (hD : ∀ a, 0 ≤ v a → ((-c : ℤ) : WithTop ℤ) ≤ v (D a)) (b : Basis (Fin n) K V)
    (hb : ∀ i l, ((-c : ℤ) : WithTop ℤ) ≤ v (b.repr (nabla (b i)) l))
    (hd : ∀ l, (d : WithTop ℤ) ≤ v (b.repr v₀ l))
    (hli : LinearIndependent K (fun i : Fin m => nabla^[i] v₀)) (A : Matrix (Fin m) (Fin m) K)
    (hA : ∀ j : Fin m, nabla (nabla^[j] v₀) = ∑ i : Fin m, A i j • nabla^[i] v₀) :
    ∃ q : K, q ≠ 0 ∧ ((m * d - (m.choose 2) * c : ℤ) : WithTop ℤ) ≤ v q ∧
      ((-c : ℤ) : WithTop ℤ) ≤ v (A.trace - D q / q) := by
  set C : Matrix (Fin n) (Fin m) K := of fun l j => b.repr (nabla^[j] v₀) l with hC
  set G : Matrix (Fin n) (Fin n) K := of fun l i => b.repr (nabla (b i)) l with hG
  have hCli : LinearIndependent K C.col := by
    have := hli.map' b.equivFun.toLinearMap b.equivFun.ker
    exact this
  obtain ⟨S, hdet, hE⟩ := exists_minor_of_injective v C hCli
  set P := C.submatrix S id with hP
  refine ⟨P.det, hdet, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hsurj d
    obtain ⟨h, hh⟩ := hsurj c
    have hf0 : f ≠ 0 := v.ne_top_iff.mp (hf ▸ WithTop.coe_ne_top)
    have hh0 : h ≠ 0 := v.ne_top_iff.mp (hh ▸ WithTop.coe_ne_top)
    set s := f⁻¹ • v₀ with hs
    have hv₀ : v₀ = f • s := (smul_inv_smul₀ hf0 v₀).symm
    have hreg : ∀ l, 0 ≤ v (b.repr s l) := fun l => by
      rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul, v.map_mul, v.map_inv, hf]
      calc (0 : WithTop ℤ) = -(d : WithTop ℤ) + (d : WithTop ℤ) := by
            rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, neg_add_cancel]
            rfl
        _ ≤ _ := add_le_add le_rfl (hd l)
    set Q : Matrix (Fin m) (Fin m) K :=
      of fun i j => b.repr ((fun w => h • nabla w)^[(j : ℕ)] s) (S i) with hQ
    set U : Matrix (Fin m) (Fin m) K := of fun i j => iterateCoeff D f h j i with hU
    have hPQU : P = Q * U := by
      ext i j
      simp only [hP, hC, submatrix_apply, id_eq, of_apply, mul_apply, hQ, hU]
      rw [hv₀, iterate_eq_sum hnabla f hh0 s j m j.isLt, Finset.sum_range, map_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hUdet : U.det = ∏ j : Fin m, f * h⁻¹ ^ (j : ℕ) := by
      have hU' : U.IsUpperTriangular := fun i j (hij : j < i) =>
        iterateCoeff_of_lt f h (Fin.lt_def.mp hij)
      rw [det_of_isUpperTriangular hU']
      simp [hU, iterateCoeff_self]
    rw [hPQU, det_mul, v.map_mul, hUdet, ← Finset.prod_range (fun j => f * h⁻¹ ^ j),
      Finset.prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, Finset.sum_range_id,
      v.map_mul, v.map_pow, v.map_pow, v.map_inv, hf, hh, ← Nat.choose_two_right]
    calc ((m * d - (m.choose 2) * c : ℤ) : WithTop ℤ)
        = 0 + (m • (d : WithTop ℤ) + m.choose 2 • -(c : WithTop ℤ)) := by
          rw [zero_add, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_nsmul,
            ← WithTop.coe_nsmul, ← WithTop.coe_add]
          simp [sub_eq_add_neg]
      _ ≤ _ := add_le_add (nonneg_det v fun i j =>
          nonneg_iterate hnabla v hD b hb hh hreg j (S i)) le_rfl
  · have hCA : C * A = C.map D + G * C := by
      ext l j
      have := congrArg (fun w => b.repr w l) (hA j)
      rw [repr_connection nabla hnabla b] at this
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul] at this
      simp only [hC, hG, mul_apply, of_apply, Matrix.add_apply, map_apply, this, mul_comm (A _ _)]
    set E := C * P⁻¹ with hEdef
    have hCE : C = E * P := by
      rw [hEdef, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.mul_one]
    have hPA : P * A = P.map D + (G.submatrix S id * E) * P := by
      rw [Matrix.mul_assoc, ← hCE]
      ext i j
      exact congrFun (congrFun hCA (S i)) j
    have htr : A.trace = D P.det / P.det + (G.submatrix S id * E).trace := by
      have := congrArg (fun M => (P⁻¹ * M).trace) hPA
      simp only [← Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mul,
        Matrix.mul_add, trace_add] at this
      rw [this, D.map_det_div, trace_mul_comm (P⁻¹ * G.submatrix S id * E) P, hEdef]
      simp only [← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mul]
    rw [htr, add_sub_cancel_left]
    refine v.map_le_sum fun i _ => ?_
    simpa using le_mul_apply v (a := ((-c : ℤ) : WithTop ℤ)) (b := 0)
      (p := G.submatrix S id) (q := E) (fun i l => hb l (S i)) hE i i

variable {ι : Type*} {ord : ι → AddValuation K (WithTop ℤ)} {c : ι →₀ ℤ}

/-- The degree of a rational section of a bundle with connection: if it has order at least `d x`
at each place then `m * deg d ≤ (m choose 2) * deg c` for some `1 ≤ m ≤ rank`. The hypothesis
`hres` is the residue theorem, saying that a line bundle with connection has degree zero. -/
theorem exists_mul_degree_le
    (hsurj : ∀ x (z : ℤ), ∃ f : K, ord x f = z)
    (hD : ∀ x a, 0 ≤ ord x a → ((-c x : ℤ) : WithTop ℤ) ≤ ord x (D a))
    (hres : ∀ (θ : K) (z : ι → ℤ), (∀ x, ∃ f : K, ord x f = z x ∧
      ((-c x : ℤ) : WithTop ℤ) ≤ ord x (θ + D f / f)) →
        (Function.support z).Finite ∧ ∑ᶠ x, z x = 0)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v)
    (b : ι → Basis (Fin n) K V)
    (hb : ∀ x i l, ((-c x : ℤ) : WithTop ℤ) ≤ ord x ((b x).repr (nabla (b x i)) l))
    [FiniteDimensional K V] (h₀ : v₀ ≠ 0) (d : ι →₀ ℤ)
    (hd : ∀ x l, (d x : WithTop ℤ) ≤ ord x ((b x).repr v₀ l)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ finrank K V ∧
      m * d.sum (fun _ z => z) ≤ m.choose 2 * c.sum (fun _ z => z) := by
  obtain ⟨m, hm, hmn, hli, hmem⟩ := exists_cyclic_length (K := K) (nabla := nabla) v₀ h₀
  have hstab : ∀ j : Fin m,
      nabla (nabla^[j] v₀) ∈ Submodule.span K (Set.range fun i : Fin m => nabla^[i] v₀) := by
    intro j
    rw [← Function.iterate_succ_apply' nabla]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with h | h
    · exact Submodule.subset_span ⟨⟨_, h⟩, rfl⟩
    · rwa [h]
  choose A hA using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (hstab j)
  choose q hq hqd hqres using fun x => exists_det_at_place v₀ hnabla (ord x) (hsurj x) (hD x)
    (b x) (hb x) (hd x) hli (of fun i j => A j i) (fun j => (hA j).symm)
  choose z hz using fun x => WithTop.ne_top_iff_exists.mp ((ord x).ne_top_iff.mpr (hq x))
  obtain ⟨hfin, hsum⟩ := hres (of fun i j => A j i).trace (fun x => -z x) fun x =>
    ⟨(q x)⁻¹, by rw [(ord x).map_inv, ← hz x]; rfl, by
      convert hqres x using 2
      rw [sub_eq_add_neg]
      simp only [Derivation.leibniz_inv, smul_eq_mul, inv_pow]
      field_simp⟩
  refine ⟨m, hm, hmn, ?_⟩
  let w : ι →₀ ℤ := Finsupp.ofSupportFinite (fun x => -z x) hfin
  have hw : w.sum (fun _ a => a) = 0 := by
    rw [← hsum, finsum_eq_sum_of_support_subset (s := w.support) _ fun x hx => by
      simpa [w, Finsupp.ofSupportFinite_coe] using hx]
    rfl
  have hle : (m : ℤ) • d + w ≤ (m.choose 2 : ℤ) • c := fun x => by
    have := hqd x
    rw [← hz x, WithTop.coe_le_coe] at this
    simp [w, Finsupp.ofSupportFinite_coe]
    linarith
  set T : (ι →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ with hT
  have hTsum : ∀ e : ι →₀ ℤ, T e = e.sum fun _ a => a := fun e => rfl
  have hmono : ∀ e : ι →₀ ℤ, 0 ≤ e → 0 ≤ T e := fun e he =>
    Finset.sum_nonneg fun x _ => he x
  have := hmono _ (sub_nonneg.mpr hle)
  rw [map_sub, map_add, map_zsmul, map_zsmul, hTsum, hTsum, hTsum, hw] at this
  simpa [smul_eq_mul] using this

/-- The degree of a rational section is bounded by the rank and the degree of the canonical
divisor alone. -/
theorem two_mul_degree_le
    (hsurj : ∀ x (z : ℤ), ∃ f : K, ord x f = z)
    (hD : ∀ x a, 0 ≤ ord x a → ((-c x : ℤ) : WithTop ℤ) ≤ ord x (D a))
    (hres : ∀ (θ : K) (z : ι → ℤ), (∀ x, ∃ f : K, ord x f = z x ∧
      ((-c x : ℤ) : WithTop ℤ) ≤ ord x (θ + D f / f)) →
        (Function.support z).Finite ∧ ∑ᶠ x, z x = 0)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = D a • v + a • nabla v)
    (b : ι → Basis (Fin n) K V)
    (hb : ∀ x i l, ((-c x : ℤ) : WithTop ℤ) ≤ ord x ((b x).repr (nabla (b x i)) l))
    [FiniteDimensional K V] (h₀ : v₀ ≠ 0) (d : ι →₀ ℤ)
    (hd : ∀ x l, (d x : WithTop ℤ) ≤ ord x ((b x).repr v₀ l)) :
    2 * d.sum (fun _ z => z) ≤ (finrank K V - 1 : ℕ) * max (c.sum fun _ z => z) 0 := by
  obtain ⟨m, hm, hmn, hle⟩ := exists_mul_degree_le v₀ hsurj hD hres hnabla b hb h₀ d hd
  set δ := d.sum fun _ z => z
  set γ := c.sum fun _ z => z
  have h2 : 2 * (m.choose 2 : ℤ) = m * ((m : ℤ) - 1) := by
    have h : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [← Nat.cast_one, ← Nat.cast_sub hm]
    exact_mod_cast h
  have h3 : (m : ℤ) * (2 * δ) ≤ m * ((m - 1) * γ) := by
    rw [← mul_assoc (m : ℤ) ((m : ℤ) - 1), ← h2]
    linarith
  have h4 := le_of_mul_le_mul_left h3 (by exact_mod_cast hm)
  refine h4.trans (le_trans (mul_le_mul_of_nonneg_left (le_max_left γ 0) (by omega)) ?_)
  exact mul_le_mul_of_nonneg_right (by omega) (le_max_right γ 0)

end Canon.LanglandsStatement.LocalSystems
