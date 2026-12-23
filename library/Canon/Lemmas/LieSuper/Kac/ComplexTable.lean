/-
Chevalley generators of a Lie superalgebra from a table of structure constants.
-/
import Canon.Lemmas.LieSuper.Kac.Defs
import Canon.Lemmas.LieSuper.Ladder.PlaneTable

/-!
# Chevalley generators from a table of structure constants

Let `g` be a Lie superalgebra with a homogeneous basis whose brackets are integer combinations
listed in a table, over a field with a square root `I` of `-1`.  A vector with coefficients in
the Gaussian integers is given by two lists of integer coefficients, for its real and its
imaginary part; the brackets of such vectors are computed by a list program that the kernel can
run.  This file turns lists of candidate Chevalley generators, whose relations the program has
checked, into a `LieSuperalgebraB.CartanDatum`.

## Main definitions

* `LieSuperalgebraB.ComplexTable.gval`: the vector `∑ a • x i + I • ∑ b • x j` of two lists.
* `LieSuperalgebraB.ComplexTable.gbr`: the lists of the bracket of two such vectors.
* `LieSuperalgebraB.ComplexTable.nest`: the lists of an iterated bracket of generators.

## Main results

* `LieSuperalgebraB.ComplexTable.bracket_gval`: the bracket of two vectors given by lists.
* `LieSuperalgebraB.ComplexTable.exists_cartanDatum`: Chevalley generators from lists that pass
  the checks of the list program.
-/

namespace LieSuperalgebraB

namespace ComplexTable

open LadderTable PlaneTable

/-! ### Collecting equal places -/

section Collect

variable {N : Type*} [AddCommGroup N]

/-- The non-zero entries of a row of integers, as a list of coefficients of places, the places
being counted from `j`. -/
def sparseList : ℕ → List ℤ → List (ℕ × ℤ)
  | _, [] => []
  | j, c :: r => if c = 0 then sparseList (j + 1) r else (j, c) :: sparseList (j + 1) r

/-- The combination over the non-zero entries of a row is the value of the row. -/
theorem comb_sparseList (y : ℕ → N) (j : ℕ) (r : List ℤ) :
    comb y (sparseList j r) = rowVal y j r := by
  induction r generalizing j with
  | nil => rfl
  | cons c r ih =>
    rw [sparseList, rowVal, wsum]
    split_ifs with hc
    · rw [ih, hc, zero_smul, zero_add]
      rfl
    · rw [comb_cons, ih]
      rfl

/-- A list of coefficients of places with the coefficients of equal places added up, the zero
coefficients left out and the places in increasing order. -/
def collect (s : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  sparseList 0 (denseRow s)

/-- Collecting the coefficients of equal places does not change a combination. -/
theorem comb_collect (y : ℕ → N) (s : List (ℕ × ℤ)) : comb y (collect s) = comb y s := by
  rw [collect, comb_sparseList, rowVal_denseRow]

/-- A list of coefficients with all coefficients multiplied by an integer. -/
def scale (c : ℤ) (s : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  s.map fun e => (e.1, c * e.2)

/-- The combination of a list whose coefficients are multiplied by an integer. -/
theorem comb_scale (y : ℕ → N) (c : ℤ) (s : List (ℕ × ℤ)) :
    comb y (scale c s) = c • comb y s :=
  comb_map_mul y c s

end Collect

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L}

/-! ### Brackets of combinations -/

/-- The list of the coefficients of the bracket of two combinations, from the table `T` of the
brackets. -/
def brList (T : ℕ → ℕ → List (ℕ × ℤ)) (s t : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  s.flatMap fun e => (adList T e.1 t).map fun f => (f.1, e.2 * f.2)

/-- The bracket of two combinations of a family whose brackets are given by the table `T`. -/
theorem bracket_comb_comb (x : ℕ → L) (T : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : ℕ, g.bracket (x a) (x j) = comb x (T a j)) (s t : List (ℕ × ℤ)) :
    g.bracket (comb x s) (comb x t) = comb x (brList T s t) := by
  induction s with
  | nil => simp [brList]
  | cons e s ih =>
    rw [comb_cons, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, ih,
      bracket_comb x T hB]
    unfold brList
    rw [List.flatMap_cons, comb_append, comb_map_mul]

/-! ### Vectors with Gaussian integer coefficients -/

/-- Two lists of integer coefficients of places: the real and the imaginary part of a vector
with coefficients in the Gaussian integers. -/
abbrev Gauss : Type :=
  List (ℕ × ℤ) × List (ℕ × ℤ)

/-- Equality of two pairs of lists of coefficients is decidable: a shortcut for the checks of
the list programs, to be made a local instance where the checks are run. -/
abbrev decEqGauss : DecidableEq Gauss :=
  inferInstanceAs (DecidableEq (List (ℕ × ℤ) × List (ℕ × ℤ)))

/-- The vector `∑ a • x i + I • ∑ b • x j` given by two lists of coefficients. -/
def gval (x : ℕ → L) (I : K) (p : Gauss) : L :=
  comb x p.1 + I • comb x p.2

/-- The two lists with equal places collected. -/
def gnorm (p : Gauss) : Gauss :=
  (collect p.1, collect p.2)

/-- Collecting equal places does not change the vector. -/
theorem gval_gnorm (x : ℕ → L) (I : K) (p : Gauss) : gval x I (gnorm p) = gval x I p := by
  simp [gval, gnorm, comb_collect]

/-- The vector of two empty lists is zero. -/
@[simp]
theorem gval_nil (x : ℕ → L) (I : K) : gval x I ([], []) = 0 := by
  simp [gval]

/-- The lists of the bracket of two vectors with Gaussian integer coefficients, from the table
`T` of the brackets. -/
def gbr (T : ℕ → ℕ → List (ℕ × ℤ)) (p q : Gauss) : Gauss :=
  gnorm (brList T p.1 q.1 ++ scale (-1) (brList T p.2 q.2),
    brList T p.1 q.2 ++ brList T p.2 q.1)

/-- The bracket of two vectors with Gaussian integer coefficients. -/
theorem bracket_gval (x : ℕ → L) (T : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : ℕ, g.bracket (x a) (x j) = comb x (T a j)) {I : K} (hI : I * I = -1)
    (p q : Gauss) : g.bracket (gval x I p) (gval x I q) = gval x I (gbr T p q) := by
  rw [gbr, gval_gnorm]
  simp only [gval, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, comb_append,
    comb_scale, bracket_comb_comb x T hB, smul_add, smul_smul, hI]
  module

/-- The lists of the product of a vector with the Gaussian integer `a + b I`. -/
def gsmul (a b : ℤ) (p : Gauss) : Gauss :=
  gnorm (scale a p.1 ++ scale (-b) p.2, scale b p.1 ++ scale a p.2)

/-- The product of a vector with a Gaussian integer. -/
theorem gval_gsmul (x : ℕ → L) {I : K} (hI : I * I = -1) (a b : ℤ) (p : Gauss) :
    gval x I (gsmul a b p) = ((a : K) + b * I) • gval x I p := by
  rw [gsmul, gval_gnorm]
  have h : -(b : K) = b * (I * I) := by rw [hI, mul_neg_one]
  simp only [gval, comb_append, comb_scale, ← Int.cast_smul_eq_zsmul K, Int.cast_neg]
  rw [h]
  module

/-- The lists of the sum of two vectors. -/
def gadd (p q : Gauss) : Gauss :=
  (p.1 ++ q.1, p.2 ++ q.2)

/-- The sum of two vectors. -/
theorem gval_gadd (x : ℕ → L) (I : K) (p q : Gauss) :
    gval x I (gadd p q) = gval x I p + gval x I q := by
  simp only [gval, gadd, comb_append, smul_add]
  abel

/-! ### Parity and non-vanishing -/

/-- All the places of the two lists have the parity `b`. -/
def homog (odd : ℕ → Bool) (b : Bool) (p : Gauss) : Bool :=
  p.1.all (fun e => odd e.1 == b) && p.2.all (fun e => odd e.1 == b)

/-- A combination of vectors of one parity is homogeneous. -/
theorem comb_mem_part {x : ℕ → L} {odd : ℕ → Bool}
    (hx : ∀ i, x i ∈ g.part (if odd i then 1 else 0)) (b : Bool) (s : List (ℕ × ℤ))
    (h : s.all (fun e => odd e.1 == b) = true) : comb x s ∈ g.part (if b then 1 else 0) := by
  induction s with
  | nil => exact Submodule.zero_mem _
  | cons e s ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [comb_cons]
    have h1 : odd e.1 = b := by simpa using h.1
    have h2 := hx e.1
    rw [h1] at h2
    exact Submodule.add_mem _ (zsmul_mem h2 _) (ih h.2)

/-- A vector whose lists have places of one parity is homogeneous. -/
theorem gval_mem_part {x : ℕ → L} {odd : ℕ → Bool}
    (hx : ∀ i, x i ∈ g.part (if odd i then 1 else 0)) (I : K) {b : Bool} {p : Gauss}
    (h : homog odd b p = true) : gval x I p ∈ g.part (if b then 1 else 0) := by
  rw [homog, Bool.and_eq_true] at h
  exact Submodule.add_mem _ (comb_mem_part hx b p.1 h.1)
    (Submodule.smul_mem _ _ (comb_mem_part hx b p.2 h.2))

/-- A vector with a non-zero Gaussian integer coordinate in a basis is not zero. -/
theorem gval_ne_zero [CharZero K] (w : Module.Basis (Fin n) K L) {I : K} (hI : I * I = -1)
    (p : Gauss) (j : Fin n) (h : coeff p.1 j ≠ 0 ∨ coeff p.2 j ≠ 0) :
    gval (extend w) I p ≠ 0 := by
  intro h0
  have h1 := congrArg (w.coord j) h0
  rw [gval, map_add, map_smul, coord_comb, coord_comb, map_zero, smul_eq_mul] at h1
  have h2 : ((coeff p.1 j * coeff p.1 j + coeff p.2 j * coeff p.2 j : ℤ) : K) = 0 := by
    push_cast
    linear_combination ((coeff p.1 j : K) - I * coeff p.2 j) * h1 +
      (coeff p.2 j : K) ^ 2 * hI
  have h3 : coeff p.1 j * coeff p.1 j + coeff p.2 j * coeff p.2 j = 0 := by
    exact_mod_cast h2
  have h4 : coeff p.1 j = 0 := by
    nlinarith [mul_self_nonneg (coeff p.1 j), mul_self_nonneg (coeff p.2 j)]
  have h5 : coeff p.2 j = 0 := by
    nlinarith [mul_self_nonneg (coeff p.1 j), mul_self_nonneg (coeff p.2 j)]
  rcases h with h | h
  · exact h h4
  · exact h h5

/-! ### Iterated brackets of generators -/

/-- The lists of the `k`-th generator: the raising generators `E 0, …, E (r - 1)` and then the
lowering generators `F 0, …, F (r - 1)`. -/
def gens (r : ℕ) (E F : ℕ → Gauss) (k : ℕ) : Gauss :=
  if k < r then E k else if k < r + r then F (k - r) else ([], [])

/-- The lists of the iterated bracket `[G k₁, [G k₂, … [G k_m, G k₀]]]` of generators, for the
word `([k₁, …, k_m], k₀)`. -/
def nest (T : ℕ → ℕ → List (ℕ × ℤ)) (G : ℕ → Gauss) (u : List ℕ × ℕ) : Gauss :=
  u.1.foldr (fun k v => gbr T (G k) v) (G u.2)

/-- The iterated brackets of generators lie in the subspace that the generators generate under
brackets. -/
theorem gval_nest_mem (x : ℕ → L) (T : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : ℕ, g.bracket (x a) (x j) = comb x (T a j)) {I : K} (hI : I * I = -1)
    (S : Set L) (G : ℕ → Gauss) (hG : ∀ k, gval x I (G k) ∈ S ∨ gval x I (G k) = 0)
    (u : List ℕ × ℕ) : gval x I (nest T G u) ∈ g.lieSpan S := by
  obtain ⟨l, k₀⟩ := u
  induction l with
  | nil =>
    rcases hG k₀ with h | h
    · exact g.subset_lieSpan S h
    · change gval x I (G k₀) ∈ _
      rw [h]
      exact Submodule.zero_mem _
  | cons k l ih =>
    change gval x I (gbr T (G k) (nest T G (l, k₀))) ∈ _
    rw [← bracket_gval x T hB hI]
    rcases hG k with h | h
    · exact g.bracket_mem_lieSpan h ih
    · rw [h, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _

/-- The lists of a combination, with Gaussian integer coefficients, of the members of a list of
vectors: a term `(t, a, b)` stands for `a + b I` times the `t`-th member. -/
def certVal (V : List Gauss) (c : List (ℕ × ℤ × ℤ)) : Gauss :=
  gnorm (c.foldr (fun t acc => gadd (gsmul t.2.1 t.2.2 (V.getD t.1 ([], []))) acc) ([], []))

/-- A combination of vectors of a subspace lies in the subspace. -/
theorem gval_certVal_mem (x : ℕ → L) {I : K} (hI : I * I = -1) (N : Submodule K L)
    (V : List Gauss) (hV : ∀ v ∈ V, gval x I v ∈ N) (c : List (ℕ × ℤ × ℤ)) :
    gval x I (certVal V c) ∈ N := by
  rw [certVal, gval_gnorm]
  induction c with
  | nil =>
    rw [List.foldr_nil, gval_nil]
    exact Submodule.zero_mem _
  | cons t c ih =>
    rw [List.foldr_cons, gval_gadd, gval_gsmul x hI]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ih
    by_cases ht : t.1 < V.length
    · rw [List.getD_eq_getElem _ _ ht]
      exact hV _ (List.getElem_mem ht)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.1 ht), gval_nil]
      exact Submodule.zero_mem _

/-- A subspace stable under the brackets with a set is everything if it contains a non-zero
integer multiple of each vector of a basis. -/
theorem lieSpan_eq_top [CharZero K] (w : Module.Basis (Fin n) K L) (S : Set L)
    (h : ∀ j : Fin n, ∃ m : ℤ, m ≠ 0 ∧ (m : K) • w j ∈ g.lieSpan S) : g.lieSpan S = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← w.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨m, hm, hmem⟩ := h j
  have hm' : (m : K) ≠ 0 := Int.cast_ne_zero.2 hm
  have h1 := Submodule.smul_mem _ (m : K)⁻¹ hmem
  rwa [inv_smul_smul₀ hm'] at h1

/-! ### The Chevalley generators -/

/-- Elements `h i` with `[h i, e j] = A i j • e j` for non-zero vectors `e j` and an invertible
matrix `A` are linearly independent. -/
theorem linearIndependent_of_bracket_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h e : ι → L) (A : Matrix ι ι K) (hhe : ∀ i j, g.bracket (h i) (e j) = A i j • e j)
    (he : ∀ j, e j ≠ 0) (hA : A.det ≠ 0) : LinearIndependent K h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : ∀ j, ∑ i, c i * A i j = 0 := by
    intro j
    have h2 : g.bracket (∑ i, c i • h i) (e j) = (∑ i, c i * A i j) • e j := by
      rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, hhe, smul_smul]
    rw [hc, map_zero, LinearMap.zero_apply] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_right (he j)
  have h3 : Matrix.vecMul c A = 0 := funext fun j => by
    simpa [Matrix.vecMul, dotProduct] using h1 j
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hA h3) i

/-- **Chevalley generators from lists.** Let `w` be a homogeneous basis of a Lie superalgebra,
indexed by `Fin n`, whose brackets are the integer combinations of a table `TB`, over a field
of characteristic zero with a square root `I` of `-1`.  Let `E i`, `F i`, `H i`, for `i < r`,
be lists of Gaussian integer coefficients and `A` a matrix of integers with non-zero
determinant such that, for the list program `gbr`: the `E i` and `F i` are homogeneous of the
parities `po i`, the `E i` are not zero, `[E i, F j]` is `H i` for `i = j` and zero otherwise,
the `H i` commute, `[H i, E j] = A i j E j` and `[H i, F j] = -A i j F j`; and such that each
basis vector has a non-zero integer multiple that is a combination `certs j` of the iterated
brackets `words` of the generators, whose lists are `V`.  Then the vectors of these lists are
Chevalley generators with the matrix `A` and the parities `po`. -/
theorem exists_cartanDatum [CharZero K] (w : g.HomogeneousBasis (Fin n)) (odd : ℕ → Bool)
    (hdeg : ∀ c : Fin n, w.degree c = if odd c then 1 else 0) (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : Fin n, g.bracket (w.basis a) (w.basis j) = comb (extend w.basis) (TB a j))
    {I : K} (hI : I * I = -1) (r : ℕ) (E F H : ℕ → Gauss) (A : ℕ → ℕ → ℤ) (po : ℕ → Bool)
    (words : List (List ℕ × ℕ)) (V : List Gauss) (certs : ℕ → List (ℕ × ℤ × ℤ))
    (mult : ℕ → ℤ)
    (hpar : ∀ i < r, homog odd (po i) (E i) = true ∧ homog odd (po i) (F i) = true)
    (hne : ∀ i < r, ∃ j < n, coeff (E i).1 j ≠ 0 ∨ coeff (E i).2 j ≠ 0)
    (hef : ∀ i < r, ∀ j < r,
      gbr (bounded n TB) (E i) (F j) = if i = j then gnorm (H i) else ([], []))
    (hhh : ∀ i < r, ∀ j < r, gbr (bounded n TB) (H i) (H j) = ([], []))
    (hhe : ∀ i < r, ∀ j < r, gbr (bounded n TB) (H i) (E j) = gsmul (A i j) 0 (E j))
    (hhf : ∀ i < r, ∀ j < r, gbr (bounded n TB) (H i) (F j) = gsmul (-A i j) 0 (F j))
    (hword : words.map (nest (bounded n TB) (gens r E F)) = V)
    (hcert : ∀ j < n, certVal V (certs j) = ([(j, mult j)], []) ∧ mult j ≠ 0)
    (hdet : (Matrix.of fun i j : Fin r => ((A i j : ℤ) : K)).det ≠ 0) :
    ∃ d : g.CartanDatum (Fin r), d.A = Matrix.of (fun i j : Fin r => ((A i j : ℤ) : K)) ∧
      d.p = fun i : Fin r => if po i then (1 : ZMod 2) else 0 := by
  have hB' := bracket_extend (g := g) w.basis TB hB
  have hmem : ∀ i : ℕ, extend w.basis i ∈ g.part (if odd i then 1 else 0) := by
    intro i
    by_cases hi : i < n
    · have h1 := w.mem_part ⟨i, hi⟩
      rw [hdeg] at h1
      rw [← extend_val w.basis ⟨i, hi⟩] at h1
      exact h1
    · rw [extend_of_le w.basis (Nat.not_lt.1 hi)]
      exact Submodule.zero_mem _
  have hbr := bracket_gval (g := g) (extend w.basis) (bounded n TB) hB' hI
  have he0 : ∀ j : Fin r, gval (extend w.basis) I (E j) ≠ 0 := by
    intro j
    obtain ⟨k, hk, hc⟩ := hne j j.2
    exact gval_ne_zero w.basis hI (E j) ⟨k, hk⟩ hc
  have hhe' : ∀ i j : Fin r, g.bracket (gval (extend w.basis) I (H i))
      (gval (extend w.basis) I (E j)) =
      (Matrix.of fun i j : Fin r => ((A i j : ℤ) : K)) i j • gval (extend w.basis) I (E j) := by
    intro i j
    rw [hbr, hhe i i.2 j j.2, gval_gsmul _ hI]
    simp
  refine ⟨{
    A := Matrix.of fun i j : Fin r => ((A i j : ℤ) : K)
    p := fun i => if po i then 1 else 0
    h := fun i => gval (extend w.basis) I (H i)
    e := fun i => gval (extend w.basis) I (E i)
    f := fun i => gval (extend w.basis) I (F i)
    e_mem := fun i => gval_mem_part hmem I (hpar i i.2).1
    f_mem := fun i => gval_mem_part hmem I (hpar i i.2).2
    bracket_e_f := fun i => by rw [hbr, hef i i.2 i i.2, if_pos rfl, gval_gnorm]
    bracket_e_f_ne := fun i j hij => by
      rw [hbr, hef i i.2 j j.2, if_neg fun h => hij (Fin.ext h), gval_nil]
    bracket_h_h := fun i j => by rw [hbr, hhh i i.2 j j.2, gval_nil]
    bracket_h_e := hhe'
    bracket_h_f := fun i j => by
      rw [hbr, hhf i i.2 j j.2, gval_gsmul _ hI]
      simp
    linearIndependent_h := linearIndependent_of_bracket_eq_smul _ _ _ hhe' he0 hdet
    det_ne_zero := hdet
    lieSpan_eq_top := ?_ }, rfl, rfl⟩
  refine lieSpan_eq_top w.basis _ fun j => ⟨mult j, (hcert j j.2).2, ?_⟩
  have hG : ∀ k, gval (extend w.basis) I (gens r E F k) ∈
      (Set.range fun i : Fin r => gval (extend w.basis) I (E i)) ∪
        Set.range (fun i : Fin r => gval (extend w.basis) I (F i)) ∨
      gval (extend w.basis) I (gens r E F k) = 0 := by
    intro k
    unfold gens
    split_ifs with h1 h2
    · exact Or.inl (Or.inl ⟨⟨k, h1⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨k - r, by omega⟩, rfl⟩)
    · exact Or.inr (gval_nil _ _)
  have hV : ∀ v ∈ V, gval (extend w.basis) I v ∈ g.lieSpan
      ((Set.range fun i : Fin r => gval (extend w.basis) I (E i)) ∪
        Set.range (fun i : Fin r => gval (extend w.basis) I (F i))) := by
    intro v hv
    rw [← hword] at hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact gval_nest_mem _ _ hB' hI _ _ hG u
  have h1 := gval_certVal_mem (extend w.basis) hI _ V hV (certs j)
  rw [(hcert j j.2).1] at h1
  have h2 : gval (extend w.basis) I ([((j : ℕ), mult j)], []) = (mult j : K) • w.basis j := by
    simp [gval, Int.cast_smul_eq_zsmul]
  rwa [h2] at h1

end ComplexTable

end LieSuperalgebraB
