import Canon.Lemmas.JonesApproximation.PlatFormula.Circles
import Canon.Lemmas.JonesDichotomy.GenericPath
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The Jones polynomial of a plat closure in the generic path model

Let `A` be a unit of a field, `δ = -A² - A⁻²`, and let the weights `λ_1, …, λ_{r-1}` of the
generic path model at `δ` not vanish. The matrices of the generators on the walks of fewer than
`r` steps form a representation of the Temperley–Lieb algebra with loop value `δ`, in which the
product of the generators at the even places is `δ ^ n` times the projection to the zigzag walk
`1, 2, 1, …, 1`. So the Jones polynomial of the plat closure of a braid word on `2n` strands, at
`A⁻²` for the square root of the variable, is a unit multiple of one entry of the matrix of the
word, at every `A` whose weights do not vanish: no root of unity is needed.

## Main definitions

* `JonesRep.Generic.loop A`: the loop value `-A² - A⁻²`.
* `JonesRep.Generic.letterMatrix A r n ℓ x`: the matrix of a letter of a braid word, `A + A⁻¹ e_i`
  for a generator and `A e_i + A⁻¹` for its inverse.
* `JonesRep.Generic.wordMatrix A r n ℓ w`: the product of the matrices of the letters of a word.

## Main statements

* `JonesRep.Generic.weight_loop_ne_zero`: the weight `λ_j` at `-A² - A⁻²` does not vanish when
  `A ^ (4 j) ≠ 1`.
* `JonesRep.Generic.exists_algHom_tl`: the generic path model as a homomorphism of algebras from
  the Temperley–Lieb algebra.
* `JonesRep.Generic.pow_platLoops`: `δ ^ platLoops n T = δ ^ n * (matrix of T) zigzag zigzag`.
* `JonesRep.Generic.eval₂_jones_platClosure`: the plat formula
  `V(plat w)(A⁻²) = (-A³) ^ (-writhe) * δ ^ (n - 1) * (matrix of w) zigzag zigzag`.
-/

namespace JonesRep.Generic

open Matrix TemperleyLiebB JonesApproximation Diagram LinkPoly LaurentPolynomial

variable {K : Type*} [Field K]

/-! ### The loop value of a unit and its weights -/

/-- The loop value `-A² - A⁻²` of the Kauffman bracket at a unit `A`. -/
def loop (A : Kˣ) : K :=
  -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2

/-- The weights at the loop value `-A² - A⁻²` in closed form:
`(A² - A⁻²) λ_j = (-1) ^ (j + 1) (A ^ (2j) - A ^ (-2j))`. -/
theorem sub_mul_weight_loop (A : Kˣ) (j : ℕ) :
    ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * weight (loop A) j =
      (-1) ^ (j + 1) * ((A : K) ^ (2 * j) - ((A⁻¹ : Kˣ) : K) ^ (2 * j)) := by
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := by simp
  have key : ∀ j : ℕ, ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * weight (loop A) j =
        (-1) ^ (j + 1) * ((A : K) ^ (2 * j) - ((A⁻¹ : Kˣ) : K) ^ (2 * j)) ∧
      ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * weight (loop A) (j + 1) =
        (-1) ^ (j + 2) * ((A : K) ^ (2 * (j + 1)) - ((A⁻¹ : Kˣ) : K) ^ (2 * (j + 1))) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [weight_zero]
        ring
      · rw [weight_one]
        ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : weight (loop A) (j + 2) =
          loop A * weight (loop A) (j + 1) - weight (loop A) j := by
        linear_combination weight_add (loop A) j
      have e1 : (A : K) ^ (2 * (j + 1)) * ((A⁻¹ : Kˣ) : K) ^ 2 = (A : K) ^ (2 * j) := by
        have : (A : K) ^ (2 * (j + 1)) = (A : K) ^ (2 * j) * (A : K) ^ 2 := by ring
        rw [this, mul_assoc, ← mul_pow, hab, one_pow, mul_one]
      have e2 : ((A⁻¹ : Kˣ) : K) ^ (2 * (j + 1)) * (A : K) ^ 2 = ((A⁻¹ : Kˣ) : K) ^ (2 * j) := by
        have : ((A⁻¹ : Kˣ) : K) ^ (2 * (j + 1)) =
            ((A⁻¹ : Kˣ) : K) ^ (2 * j) * ((A⁻¹ : Kˣ) : K) ^ 2 := by ring
        rw [this, mul_assoc, ← mul_pow, mul_comm ((A⁻¹ : Kˣ) : K), hab, one_pow, mul_one]
      rw [hrec, mul_sub, mul_left_comm, ih.2, ih.1]
      unfold loop
      have e3 : (2 * (j + 1 + 1)) = 2 * (j + 1) + 2 := by ring
      rw [e3, pow_add, pow_add]
      linear_combination (-1 : K) ^ (j + 3) * e1 - (-1 : K) ^ (j + 3) * e2
  exact (key j).1

/-- The weight `λ_j` at the loop value `-A² - A⁻²` does not vanish when `A ^ (4 j) ≠ 1`. -/
theorem weight_loop_ne_zero (A : Kˣ) {j : ℕ} (h : (A : K) ^ (4 * j) ≠ 1) :
    weight (loop A) j ≠ 0 := by
  intro h0
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := by simp
  have h1 := sub_mul_weight_loop A j
  rw [h0, mul_zero] at h1
  have h2 : (A : K) ^ (2 * j) - ((A⁻¹ : Kˣ) : K) ^ (2 * j) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    · exact h3
  apply h
  have h4 : (A : K) ^ (4 * j) = (A : K) ^ (2 * j) * (A : K) ^ (2 * j) := by ring
  rw [h4]
  nth_rewrite 2 [sub_eq_zero.1 h2]
  rw [← mul_pow, hab, one_pow]

/-! ### The representation of the Temperley–Lieb algebra -/

/-- The matrix of the Temperley–Lieb generator with index `i` in the generic path model, for
every natural number `i`: the zero matrix when `i` is not the index of a generator. -/
def tlOrZero (δ : K) (r n ℓ i : ℕ) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  if h : i < n - 1 then tl δ r n ℓ ⟨i, h⟩ else 0

/-- For the index of a generator, `tlOrZero` is the matrix of the generator. -/
theorem tlOrZero_of_lt (δ : K) (r n ℓ : ℕ) {i : ℕ} (h : i < n - 1) :
    tlOrZero δ r n ℓ i = tl δ r n ℓ ⟨i, h⟩ :=
  dif_pos h

/-- **The generic path model is a representation of the Temperley–Lieb algebra.** When the
weights of the vertices `1, …, r - 1` at the loop value `δ` do not vanish and `n < r`, there is a
homomorphism of algebras from the Temperley–Lieb algebra on `n` strands with loop value `δ` to
the matrices on the walks of `n` steps from `1` to `ℓ` that sends every generator to its matrix in
the generic path model. -/
theorem exists_algHom_tl {δ : K} {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (ℓ : ℕ) :
    ∃ f : TL K δ n →ₐ[K] Matrix (Path r n ℓ) (Path r n ℓ) K,
      ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen K δ i hi) = tl δ r n ℓ ⟨i, by omega⟩ := by
  obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (k := K) (δ := δ) (n := n) (tlOrZero δ r n ℓ)
    (fun i hi => by
      rw [tlOrZero_of_lt δ r n ℓ (by omega : i < n - 1)]
      exact tl_mul_self hr hw _)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt δ r n ℓ (by omega : i < n - 1),
        tlOrZero_of_lt δ r n ℓ (by omega : j < n - 1)]
      rcases hij with h | h
      · exact tl_mul_mul_self' hw (i := ⟨j, by omega⟩) (j := ⟨i, by omega⟩) h
      · exact tl_mul_mul_self hw (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt δ r n ℓ (by omega : i < n - 1),
        tlOrZero_of_lt δ r n ℓ (by omega : j < n - 1)]
      exact tl_comm_of_add_two_le (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (by
        change i + 2 ≤ j
        omega))
  exact ⟨f, fun i hi => by rw [hf i hi, tlOrZero_of_lt δ r n ℓ (by omega : i < n - 1)]⟩

/-! ### The zigzag walk -/

/-- **The column of an even generator at the zigzag walk.** In the generic path model the matrix
of the generator with index `2j` has the entry `δ` from the zigzag walk to itself and no other
entry in the column of the zigzag walk. -/
theorem tl_apply_zigzag (δ : K) (r n : ℕ) (hr : 3 ≤ r) {j : ℕ} (hj : j < n)
    (p : Path r (2 * n) 1) :
    tl δ r (2 * n) 1 ⟨2 * j, by omega⟩ p (zigzag r n hr) =
      if p = zigzag r n hr then δ else 0 := by
  have hz0 : (zigzag r n hr).vertex (2 * j) = 1 := by
    rw [zigzag_vertex r n hr (by omega)]
    unfold zigzagVertex
    rw [if_pos (by omega)]
  have hz1 : (zigzag r n hr).vertex (2 * j + 1) = 2 := by
    rw [zigzag_vertex r n hr (by omega)]
    unfold zigzagVertex
    rw [if_neg (by omega)]
  have hz2 : (zigzag r n hr).vertex (2 * j + 2) = 1 := by
    rw [zigzag_vertex r n hr (by omega)]
    unfold zigzagVertex
    rw [if_pos (by omega)]
  by_cases hp : p = zigzag r n hr
  · rw [if_pos hp, hp]
    unfold tl
    rw [if_pos ⟨fun _ _ => rfl, by
      change (zigzag r n hr).vertex (2 * j) = (zigzag r n hr).vertex (2 * j + 2)
      rw [hz0, hz2]⟩]
    change weight δ ((zigzag r n hr).vertex (2 * j + 1)) /
      weight δ ((zigzag r n hr).vertex (2 * j)) = δ
    rw [hz0, hz1, weight_two, weight_one, div_one]
  · rw [if_neg hp]
    unfold tl
    rw [if_neg]
    rintro ⟨hagree, -⟩
    apply hp
    apply Subtype.ext
    funext i
    by_cases hi : (i : ℕ) = 2 * j + 1
    · -- the vertex between the two steps of the cap is a neighbour of the vertex `1`
      have hi' : i = ⟨2 * j + 1, by omega⟩ := Fin.ext hi
      have h0 : p.1 ⟨2 * j, by omega⟩ = (zigzag r n hr).1 ⟨2 * j, by omega⟩ :=
        hagree ⟨2 * j, by omega⟩ (by
          change 2 * j ≠ 2 * j + 1
          omega)
      have h0' : (p.1 ⟨2 * j, by omega⟩ : ℕ) = 1 := by
        rw [h0]
        have := (zigzag r n hr).vertex_eq (by omega : 2 * j < 2 * n + 1)
        rw [hz0] at this
        exact this.symm
      have hstep := p.step (by omega : 2 * j < 2 * n)
      have hne := p.val_ne_zero ⟨2 * j + 1, by omega⟩
      have h1' : (p.1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        rcases hstep with h | h
        · rw [← h, h0']
        · omega
      have hz : ((zigzag r n hr).1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        have := (zigzag r n hr).vertex_eq (by omega : 2 * j + 1 < 2 * n + 1)
        rw [hz1] at this
        exact this.symm
      rw [hi']
      exact Fin.ext (h1'.trans hz.symm)
    · exact hagree i hi

/-- **The row of an even generator at the zigzag walk.** In the generic path model the matrix of
the generator with index `2j` has the entry `δ` from the zigzag walk to itself and no other entry
in the row of the zigzag walk. -/
theorem tl_zigzag_apply (δ : K) (r n : ℕ) (hr : 3 ≤ r) {j : ℕ} (hj : j < n)
    (p : Path r (2 * n) 1) :
    tl δ r (2 * n) 1 ⟨2 * j, by omega⟩ (zigzag r n hr) p =
      if p = zigzag r n hr then δ else 0 := by
  by_cases hp : p = zigzag r n hr
  · rw [hp, tl_apply_zigzag δ r n hr hj]
  · rw [if_neg hp]
    have hz0 : (zigzag r n hr).vertex (2 * j) = 1 := by
      rw [zigzag_vertex r n hr (by omega)]
      unfold zigzagVertex
      rw [if_pos (by omega)]
    have hz1 : (zigzag r n hr).vertex (2 * j + 1) = 2 := by
      rw [zigzag_vertex r n hr (by omega)]
      unfold zigzagVertex
      rw [if_neg (by omega)]
    unfold tl
    rw [if_neg]
    rintro ⟨hagree, -⟩
    apply hp
    apply Subtype.ext
    funext i
    by_cases hi : (i : ℕ) = 2 * j + 1
    · have hi' : i = ⟨2 * j + 1, by omega⟩ := Fin.ext hi
      have h0 : (zigzag r n hr).1 ⟨2 * j, by omega⟩ = p.1 ⟨2 * j, by omega⟩ :=
        hagree ⟨2 * j, by omega⟩ (by
          change 2 * j ≠ 2 * j + 1
          omega)
      have h0' : (p.1 ⟨2 * j, by omega⟩ : ℕ) = 1 := by
        rw [← h0]
        have := (zigzag r n hr).vertex_eq (by omega : 2 * j < 2 * n + 1)
        rw [hz0] at this
        exact this.symm
      have hstep := p.step (by omega : 2 * j < 2 * n)
      have hne := p.val_ne_zero ⟨2 * j + 1, by omega⟩
      have h1' : (p.1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        rcases hstep with h | h
        · rw [← h, h0']
        · omega
      have hz : ((zigzag r n hr).1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        have := (zigzag r n hr).vertex_eq (by omega : 2 * j + 1 < 2 * n + 1)
        rw [hz1] at this
        exact this.symm
      rw [hi']
      exact Fin.ext (h1'.trans hz.symm)
    · exact (hagree i hi).symm

/-- The column and the row at the zigzag walk of a product of generators at even places: the
product of `m` of them has the entry `δ ^ m` from the zigzag walk to itself and no other entry
in the column or in the row of the zigzag walk. -/
theorem prod_tlOrZero_zigzag (δ : K) (r n : ℕ) (hr : 3 ≤ r) (L : List ℕ)
    (hL : ∀ i ∈ L, ∃ j, j < n ∧ i = 2 * j) (p : Path r (2 * n) 1) :
    (L.map (tlOrZero δ r (2 * n) 1)).prod p (zigzag r n hr) =
        (if p = zigzag r n hr then δ ^ L.length else 0) ∧
      (L.map (tlOrZero δ r (2 * n) 1)).prod (zigzag r n hr) p =
        (if p = zigzag r n hr then δ ^ L.length else 0) := by
  classical
  induction L generalizing p with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply,
      Matrix.one_apply]
    refine ⟨rfl, ?_⟩
    by_cases h : p = zigzag r n hr
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun e => h e.symm]
  | cons i L ih =>
    obtain ⟨j, hj, rfl⟩ := hL i List.mem_cons_self
    have ih' := ih fun i hi => hL i (List.mem_cons_of_mem _ hi)
    have e : tlOrZero δ r (2 * n) 1 (2 * j) = tl δ r (2 * n) 1 ⟨2 * j, by omega⟩ :=
      tlOrZero_of_lt δ r (2 * n) 1 (by omega)
    rw [List.map_cons, List.prod_cons, List.length_cons, e, Matrix.mul_apply, Matrix.mul_apply]
    constructor
    · rw [Finset.sum_eq_single (zigzag r n hr)
        (fun b _ hb => by rw [(ih' b).1, if_neg hb, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), (ih' _).1, if_pos rfl,
        tl_apply_zigzag δ r n hr hj]
      by_cases h : p = zigzag r n hr
      · rw [if_pos h, if_pos h, pow_succ]
        ring
      · rw [if_neg h, if_neg h, zero_mul]
    · rw [Finset.sum_eq_single (zigzag r n hr)
        (fun b _ hb => by rw [tl_zigzag_apply δ r n hr hj, if_neg hb, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), (ih' _).2, tl_zigzag_apply δ r n hr hj,
        if_pos rfl]
      by_cases h : p = zigzag r n hr
      · rw [if_pos h, if_pos h, pow_succ]
        ring
      · rw [if_neg h, if_neg h, mul_zero]

/-- The product of the matrices of the Temperley–Lieb generators of the generic path model along
a word in the generators, on the walks of `n` steps from `1` to `ℓ`. -/
def tlWordMatrix (δ : K) (r n ℓ : ℕ) (T : List (Fin (n - 1))) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  (T.map (tl δ r n ℓ)).prod

/-- The matrix of a word with a first generator is the matrix of the generator times the matrix
of the rest. -/
theorem tlWordMatrix_cons (δ : K) (r n ℓ : ℕ) (i : Fin (n - 1)) (T : List (Fin (n - 1))) :
    tlWordMatrix δ r n ℓ (i :: T) = tl δ r n ℓ i * tlWordMatrix δ r n ℓ T := by
  unfold tlWordMatrix
  rw [List.map_cons, List.prod_cons]

/-- **The circles of a plat closure in the generic path model.** Let the weights of the vertices
`1, …, r - 1` at the loop value `δ` not vanish, let `1 ≤ n` and `2n < r`, and let `T` be a word
in the Temperley–Lieb generators on `2n` strands. Then `δ` to the number of circles of the plat
closure of `T` is `δ ^ n` times the entry at the zigzag walk of the product of the matrices of
the generators of `T`. -/
theorem pow_platLoops {δ : K} {r n : ℕ} (hn : 1 ≤ n) (hr : 2 * n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (T : List (Fin (2 * n - 1))) :
    δ ^ Braid.platLoops n T =
      δ ^ n * tlWordMatrix δ r (2 * n) 1 T (zigzag r n (by omega)) (zigzag r n (by omega)) := by
  classical
  have hr3 : 3 ≤ r := by omega
  obtain ⟨f, hf⟩ := exists_algHom_tl hr hw 1
  have hδ : δ ≠ 0 := by
    have h2 := hw 2 (by omega) (by omega)
    rwa [weight_two] at h2
  have hd : δ ^ n ≠ 0 := pow_ne_zero _ hδ
  -- the images of the three products
  have hcap : ((Braid.capWord n).map fun i => f (TL.genOrOne K δ (2 * n) i)) =
        (Braid.capWord n).map (tlOrZero δ r (2 * n) 1) := by
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj' : j < n := List.mem_range.1 hj
    have h1 : 2 * j + 1 < 2 * n := by omega
    rw [TL.genOrOne_of_lt h1, hf _ h1, tlOrZero_of_lt δ r (2 * n) 1 (by omega)]
  have hword : (T.map fun i : Fin (2 * n - 1) => f (TL.genOrOne K δ (2 * n) i.val)) =
        T.map (tl δ r (2 * n) 1) := by
    refine List.map_congr_left fun i _ => ?_
    have h1 : (i : ℕ) + 1 < 2 * n := by have := i.isLt; omega
    rw [TL.genOrOne_of_lt h1, hf _ h1]
  have key := congrArg f (Braid.capWord_mul_word_mul_capWord K δ n T)
  rw [map_mul, map_mul, map_smul, map_list_prod, map_list_prod, List.map_map, List.map_map] at key
  change ((Braid.capWord n).map fun i => f (TL.genOrOne K δ (2 * n) i)).prod *
      (T.map fun i : Fin (2 * n - 1) => f (TL.genOrOne K δ (2 * n) i.val)).prod *
      ((Braid.capWord n).map fun i => f (TL.genOrOne K δ (2 * n) i)).prod =
    δ ^ Braid.platLoops n T •
      ((Braid.capWord n).map fun i => f (TL.genOrOne K δ (2 * n) i)).prod at key
  rw [hcap, hword] at key
  -- the entry at the zigzag walk
  have hP := prod_tlOrZero_zigzag δ r n hr3 (Braid.capWord n) (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact ⟨j, List.mem_range.1 hj, rfl⟩)
  have hlen : (Braid.capWord n).length = n := by
    unfold Braid.capWord
    rw [List.length_map, List.length_range]
  rw [hlen] at hP
  have hentry := congrFun (congrFun key (zigzag r n hr3)) (zigzag r n hr3)
  rw [Matrix.smul_apply, smul_eq_mul, (hP _).1, if_pos rfl, Matrix.mul_apply,
    Finset.sum_eq_single (zigzag r n hr3)
      (fun b _ hb => by rw [(hP b).1, if_neg hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).1, if_pos rfl, Matrix.mul_apply,
    Finset.sum_eq_single (zigzag r n hr3)
      (fun b _ hb => by rw [(hP b).2, if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).2, if_pos rfl] at hentry
  have hentry' : δ ^ n * (δ ^ n * tlWordMatrix δ r (2 * n) 1 T (zigzag r n hr3) (zigzag r n hr3)) =
      δ ^ n * δ ^ Braid.platLoops n T := by
    unfold tlWordMatrix
    linear_combination hentry
  exact (mul_left_cancel₀ hd hentry').symm

/-! ### Braid words -/

/-- The matrix of a letter of a braid word in the generic path model at the unit `A`, as the
Kauffman bracket gives it to the crossing of the letter in a plat closure: `A + A⁻¹ e_i` for the
letter `(i, true)` of a generator and `A e_i + A⁻¹` for the letter `(i, false)` of its inverse.
The two are inverse to each other when the Temperley–Lieb relations hold. -/
def letterMatrix (A : Kˣ) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  if x.2 then (A : K) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) +
      ((A⁻¹ : Kˣ) : K) • tl (loop A) r n ℓ x.1
  else (A : K) • tl (loop A) r n ℓ x.1 +
      ((A⁻¹ : Kˣ) : K) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K)

/-- The matrix of a braid word in the generic path model at the unit `A`: the product of the
matrices of its letters, the first letter on the left. -/
def wordMatrix (A : Kˣ) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  (w.map (letterMatrix A r n ℓ)).prod

/-- The matrix of the empty word is the unit matrix. -/
theorem wordMatrix_nil (A : Kˣ) (r n ℓ : ℕ) : wordMatrix A r n ℓ [] = 1 :=
  rfl

/-- The matrix of a word with a first letter is the matrix of the letter times the matrix of the
rest. -/
theorem wordMatrix_cons (A : Kˣ) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ (x :: w) = letterMatrix A r n ℓ x * wordMatrix A r n ℓ w := by
  unfold wordMatrix
  rw [List.map_cons, List.prod_cons]

/-- The matrix of a product of two words is the product of their matrices. -/
theorem wordMatrix_append (A : Kˣ) (r n ℓ : ℕ) (w w' : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ (w ++ w') = wordMatrix A r n ℓ w * wordMatrix A r n ℓ w' := by
  unfold wordMatrix
  rw [List.map_append, List.prod_append]

/-- **Expansion over the states.** The matrix of a braid word in the generic path model is the
sum over the states `s` of the word of `A ^ a * A⁻¹ ^ b` times the matrix of the word of `s` in
the Temperley–Lieb generators, where `a` is the number of letters with bit `false` and `b` the
number of letters with bit `true`. -/
theorem wordMatrix_eq_sum (A : Kˣ) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix A r n ℓ w =
      ∑ s : Fin w.length → Bool,
        ((A : K) ^ (Finset.univ.filter fun l => s l = false).card *
          ((A⁻¹ : Kˣ) : K) ^ (Finset.univ.filter fun l => s l = true).card) •
          tlWordMatrix (loop A) r n ℓ (stateWord w s) := by
  induction w with
  | nil =>
    change (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) = ∑ s : Fin 0 → Bool, _
    rw [Fintype.sum_unique]
    simp [tlWordMatrix, stateWord]
  | cons x w ih =>
    rw [wordMatrix_cons, ih]
    have hsum : ∀ F : (Fin (w.length + 1) → Bool) → Matrix (Path r n ℓ) (Path r n ℓ) K,
        ∑ s : Fin (w.length + 1) → Bool, F s =
          ∑ g : Fin w.length → Bool, (F (Fin.cons false g) + F (Fin.cons true g)) := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool).sum_comp F,
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [add_comm]
      rfl
    have hgoal : (∑ s : Fin (x :: w).length → Bool,
        ((A : K) ^ (Finset.univ.filter fun l => s l = false).card *
          ((A⁻¹ : Kˣ) : K) ^ (Finset.univ.filter fun l => s l = true).card) •
          tlWordMatrix (loop A) r n ℓ (stateWord (x :: w) s)) =
        ∑ g : Fin w.length → Bool,
          (((A : K) ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons false g : Fin (w.length + 1) → Bool) l = false).card *
            ((A⁻¹ : Kˣ) : K) ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons false g : Fin (w.length + 1) → Bool) l = true).card) •
            tlWordMatrix (loop A) r n ℓ (stateWord (x :: w) (Fin.cons false g)) +
          ((A : K) ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons true g : Fin (w.length + 1) → Bool) l = false).card *
            ((A⁻¹ : Kˣ) : K) ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons true g : Fin (w.length + 1) → Bool) l = true).card) •
            tlWordMatrix (loop A) r n ℓ (stateWord (x :: w) (Fin.cons true g))) :=
      hsum _
    rw [hgoal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [card_filter_cons_eq, card_filter_cons_eq, card_filter_cons_eq, card_filter_cons_eq,
      stateWord_cons_cons, stateWord_cons_cons]
    rcases x with ⟨i, f⟩
    cases f
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, List.singleton_append,
        List.nil_append, tlWordMatrix_cons, pow_add, pow_one, pow_zero]
      unfold letterMatrix
      simp only [Bool.false_eq_true, if_false, add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      module
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, List.singleton_append,
        List.nil_append, tlWordMatrix_cons, pow_add, pow_one, pow_zero]
      unfold letterMatrix
      simp only [if_true, add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      module

/-! ### The plat formula -/

/-- **The plat formula at a generic parameter.** Let `A` be a unit of a field, `δ = -A² - A⁻²`,
and let the weights `λ_1, …, λ_{r-1}` of the generic path model at `δ` not vanish. For a braid
word `w` on `2n` strands with `1 ≤ n` and `2n < r`, and any orientation of its plat closure, the
Jones polynomial of the plat closure, evaluated with `A⁻²` as the square root of the variable, is
`(-A³) ^ (-writhe) * δ ^ (n - 1)` times the entry of the matrix of `w` in the generic path model
at the zigzag walk `1, 2, 1, …, 2, 1` of `2n` steps. -/
theorem eval₂_jones_platClosure (A : Kˣ) {r n : ℕ} (hn : 1 ≤ n) (hr : 2 * n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    eval₂ (Int.castRingHom K) (A⁻¹ ^ 2) (jones (Braid.platClosure n w) o) =
      (((-A ^ 3) ^ (-(Braid.platClosure n w).writhe o) : Kˣ) : K) * loop A ^ (n - 1) *
        wordMatrix A r (2 * n) 1 w (zigzag r n (by omega)) (zigzag r n (by omega)) := by
  have hr3 : 3 ≤ r := by omega
  rw [eval₂_jones_eq_jonesAt, jonesAt_eq_zpow_mul_normBracket, mul_assoc]
  congr 1
  have hδ : loop A ≠ 0 := by
    have h2 := hw 2 (by omega) (by omega)
    rwa [weight_two] at h2
  have hkey : ∀ s : Fin w.length → Bool,
      loop A ^ ((Braid.platClosure n w).numCircles s - 1) =
        loop A ^ (n - 1) *
          tlWordMatrix (loop A) r (2 * n) 1 (stateWord w s) (zigzag r n hr3) (zigzag r n hr3) := by
    intro s
    have hc : 1 ≤ (Braid.platClosure n w).numCircles s :=
      one_le_numCircles _ (platClosure_numCrossings_pos_or_loops_pos hn w) s
    have e1 : loop A ^ (Braid.platClosure n w).numCircles s =
        loop A ^ ((Braid.platClosure n w).numCircles s - 1) * loop A := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    have e2 : loop A ^ n = loop A ^ (n - 1) * loop A := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have h1 := pow_platLoops hn hr hw (stateWord w s)
    rw [← Braid.numCircles_platClosure_eq_platLoops w s, e1, e2] at h1
    refine mul_right_cancel₀ hδ (h1.trans ?_)
    ring
  have hsum : normBracket A (Braid.platClosure n w) =
      ∑ s : Fin w.length → Bool,
        (A : K) ^ (Finset.univ.filter fun l => s l = false).card *
          ((A⁻¹ : Kˣ) : K) ^ (Finset.univ.filter fun l => s l = true).card *
          loop A ^ ((Braid.platClosure n w).numCircles s - 1) :=
    rfl
  rw [hsum, wordMatrix_eq_sum, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, hkey s]
  ring

end JonesRep.Generic
