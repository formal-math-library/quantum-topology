import Canon.Lemmas.JonesApproximation.PlatFormula.CapWord
import Canon.Lemmas.JonesApproximation.PlatFormula.StateSum
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The circles of a plat closure in the path model

The matrices of the Temperley–Lieb generators of the path model of Aharonov, Jones and Landau
satisfy the relations of the Temperley–Lieb algebra with loop value `d = 2 cos(π/k)`, so the
path model is a representation of that algebra. On `2n` strands the product
`e_0 e_2 ⋯ e_{2n-2}` of the generators at the even places acts as `d ^ n` times the projection
to the zigzag walk `1, 2, 1, …, 1`. Applying the representation to the identity
`W * X * W = d ^ platLoops n T • W` of the Temperley–Lieb algebra and reading the entry at the
zigzag walk gives the number of circles of the plat closure of a word `T` in the generators as
an entry of the matrix of `T`.

## Main statements

* `JonesApproximation.exists_algHom_tl`: the path model as a homomorphism of algebras from the
  Temperley–Lieb algebra.
* `JonesApproximation.tl_apply_zigzag`: the column of an even generator at the zigzag walk.
* `JonesApproximation.two_mul_cos_pow_platLoops`:
  `d ^ platLoops n T = d ^ n * (matrix of T) zigzag zigzag`.
-/

namespace JonesApproximation

open JonesRep TemperleyLiebB

/-- The matrix of the Temperley–Lieb generator with index `i` in the path model, for every
natural number `i`: the zero matrix when `i` is not the index of a generator. -/
noncomputable def tlOrZero (k n ℓ i : ℕ) : Matrix (Path k n ℓ) (Path k n ℓ) ℝ :=
  if h : i < n - 1 then tl k n ℓ ⟨i, h⟩ else 0

/-- For the index of a generator, `tlOrZero` is the matrix of the generator. -/
theorem tlOrZero_of_lt (k n ℓ : ℕ) {i : ℕ} (h : i < n - 1) :
    tlOrZero k n ℓ i = tl k n ℓ ⟨i, h⟩ :=
  dif_pos h

/-- **The path model is a representation of the Temperley–Lieb algebra.** There is a
homomorphism of algebras from the Temperley–Lieb algebra on `n` strands with loop value
`2 cos(π/k)` to the matrices on the walks of `n` steps from `1` to `ℓ` that sends every generator
to its matrix in the path model. -/
theorem exists_algHom_tl (k n ℓ : ℕ) :
    ∃ f : TL ℝ (2 * Real.cos (Real.pi / k)) n →ₐ[ℝ] Matrix (Path k n ℓ) (Path k n ℓ) ℝ,
      ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen ℝ (2 * Real.cos (Real.pi / k)) i hi) =
        tl k n ℓ ⟨i, by omega⟩ := by
  obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (k := ℝ) (δ := 2 * Real.cos (Real.pi / k))
    (n := n) (tlOrZero k n ℓ)
    (fun i hi => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1)]
      exact tl_mul_self _)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1), tlOrZero_of_lt k n ℓ (by omega : j < n - 1)]
      rcases hij with h | h
      · exact tl_mul_mul_self' (i := ⟨j, by omega⟩) (j := ⟨i, by omega⟩) h
      · exact tl_mul_mul_self (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1), tlOrZero_of_lt k n ℓ (by omega : j < n - 1)]
      exact tl_comm_of_add_two_le (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (by
        change i + 2 ≤ j
        omega))
  exact ⟨f, fun i hi => by rw [hf i hi, tlOrZero_of_lt k n ℓ (by omega : i < n - 1)]⟩

/-- The weight of the vertex `2` is `2 cos(π/k)` times the weight of the vertex `1`. -/
theorem weight_two (k : ℕ) : weight k 2 = 2 * Real.cos (Real.pi / k) * weight k 1 := by
  have h := weight_add k 0
  rwa [weight_zero, zero_add] at h

/-- **The column of an even generator at the zigzag walk.** The matrix of the generator with
index `2j` has the entry `2 cos(π/k)` from the zigzag walk to itself and no other entry in the
column of the zigzag walk: the caps of a plat closure fix the zigzag walk up to the loop
value. -/
theorem tl_apply_zigzag (k n : ℕ) (hk : 3 ≤ k) {j : ℕ} (hj : j < n) (p : Path k (2 * n) 1) :
    tl k (2 * n) 1 ⟨2 * j, by omega⟩ p (zigzag k n hk) =
      if p = zigzag k n hk then 2 * Real.cos (Real.pi / k) else 0 := by
  have hz0 : (zigzag k n hk).vertex (2 * j) = 1 := by
    rw [zigzag_vertex k n hk (by omega)]
    unfold zigzagVertex
    rw [if_pos (by omega)]
  have hz1 : (zigzag k n hk).vertex (2 * j + 1) = 2 := by
    rw [zigzag_vertex k n hk (by omega)]
    unfold zigzagVertex
    rw [if_neg (by omega)]
  have hz2 : (zigzag k n hk).vertex (2 * j + 2) = 1 := by
    rw [zigzag_vertex k n hk (by omega)]
    unfold zigzagVertex
    rw [if_pos (by omega)]
  by_cases hp : p = zigzag k n hk
  · rw [if_pos hp, hp, tl_diag _ _ (by
      change (zigzag k n hk).vertex (2 * j) = (zigzag k n hk).vertex (2 * j + 2)
      rw [hz0, hz2])]
    change weight k ((zigzag k n hk).vertex (2 * j + 1)) /
      weight k ((zigzag k n hk).vertex (2 * j)) = 2 * Real.cos (Real.pi / k)
    rw [hz0, hz1, weight_two]
    exact mul_div_cancel_right₀ _ (weight_pos one_ne_zero (by omega)).ne'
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
      have h0 : p.1 ⟨2 * j, by omega⟩ = (zigzag k n hk).1 ⟨2 * j, by omega⟩ :=
        hagree ⟨2 * j, by omega⟩ (by
          change 2 * j ≠ 2 * j + 1
          omega)
      have h0' : (p.1 ⟨2 * j, by omega⟩ : ℕ) = 1 := by
        rw [h0]
        have := (zigzag k n hk).vertex_eq (by omega : 2 * j < 2 * n + 1)
        rw [hz0] at this
        exact this.symm
      have hstep := p.step (by omega : 2 * j < 2 * n)
      have hne := p.val_ne_zero ⟨2 * j + 1, by omega⟩
      have h1' : (p.1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        rcases hstep with h | h
        · rw [← h, h0']
        · omega
      have hz : ((zigzag k n hk).1 ⟨2 * j + 1, by omega⟩ : ℕ) = 2 := by
        have := (zigzag k n hk).vertex_eq (by omega : 2 * j + 1 < 2 * n + 1)
        rw [hz1] at this
        exact this.symm
      rw [hi']
      exact Fin.ext (h1'.trans hz.symm)
    · exact hagree i hi

/-- The row of an even generator at the zigzag walk: the matrices of the generators are
symmetric. -/
theorem tl_zigzag_apply (k n : ℕ) (hk : 3 ≤ k) {j : ℕ} (hj : j < n) (p : Path k (2 * n) 1) :
    tl k (2 * n) 1 ⟨2 * j, by omega⟩ (zigzag k n hk) p =
      if p = zigzag k n hk then 2 * Real.cos (Real.pi / k) else 0 := by
  rw [← tl_apply_zigzag k n hk hj p, ← Matrix.transpose_apply (tl k (2 * n) 1 ⟨2 * j, by omega⟩),
    tl_transpose]

/-- The column and the row at the zigzag walk of a product of generators at even places: the
product of `m` of them has the entry `(2 cos(π/k)) ^ m` from the zigzag walk to itself and no
other entry in the column or in the row of the zigzag walk. -/
theorem prod_tlOrZero_zigzag (k n : ℕ) (hk : 3 ≤ k) (L : List ℕ)
    (hL : ∀ i ∈ L, ∃ j, j < n ∧ i = 2 * j) (p : Path k (2 * n) 1) :
    (L.map (tlOrZero k (2 * n) 1)).prod p (zigzag k n hk) =
        (if p = zigzag k n hk then (2 * Real.cos (Real.pi / k)) ^ L.length else 0) ∧
      (L.map (tlOrZero k (2 * n) 1)).prod (zigzag k n hk) p =
        (if p = zigzag k n hk then (2 * Real.cos (Real.pi / k)) ^ L.length else 0) := by
  classical
  induction L generalizing p with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply,
      Matrix.one_apply]
    refine ⟨rfl, ?_⟩
    by_cases h : p = zigzag k n hk
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun e => h e.symm]
  | cons i L ih =>
    obtain ⟨j, hj, rfl⟩ := hL i List.mem_cons_self
    have ih' := ih fun i hi => hL i (List.mem_cons_of_mem _ hi)
    have e : tlOrZero k (2 * n) 1 (2 * j) = tl k (2 * n) 1 ⟨2 * j, by omega⟩ :=
      tlOrZero_of_lt k (2 * n) 1 (by omega)
    rw [List.map_cons, List.prod_cons, List.length_cons, e, Matrix.mul_apply, Matrix.mul_apply]
    constructor
    · rw [Finset.sum_eq_single (zigzag k n hk)
        (fun b _ hb => by rw [(ih' b).1, if_neg hb, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), (ih' _).1, if_pos rfl, tl_apply_zigzag k n hk hj]
      by_cases h : p = zigzag k n hk
      · rw [if_pos h, if_pos h, pow_succ]
        ring
      · rw [if_neg h, if_neg h, zero_mul]
    · rw [Finset.sum_eq_single (zigzag k n hk)
        (fun b _ hb => by rw [tl_zigzag_apply k n hk hj, if_neg hb, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), (ih' _).2, tl_zigzag_apply k n hk hj, if_pos rfl]
      by_cases h : p = zigzag k n hk
      · rw [if_pos h, if_pos h, pow_succ]
        ring
      · rw [if_neg h, if_neg h, mul_zero]

/-- **The circles of a plat closure in the path model.** Let `d = 2 cos(π/k)` with `k ≥ 3`, and
let `T` be a word in the Temperley–Lieb generators on `2n` strands. Then `d` to the number of
circles of the plat closure of `T` is `d ^ n` times the entry at the zigzag walk of the product
of the matrices of the generators of `T` in the path model. -/
theorem two_mul_cos_pow_platLoops (k n : ℕ) (hk : 3 ≤ k) (T : List (Fin (2 * n - 1))) :
    (2 * Real.cos (Real.pi / k)) ^ Braid.platLoops n T =
      (2 * Real.cos (Real.pi / k)) ^ n *
        tlWordMatrix k (2 * n) 1 T (zigzag k n hk) (zigzag k n hk) := by
  classical
  obtain ⟨f, hf⟩ := exists_algHom_tl k (2 * n) 1
  have hd : (2 * Real.cos (Real.pi / k)) ^ n ≠ 0 := pow_ne_zero _ (two_mul_cos_pos hk).ne'
  -- the images of the three products
  have hcap : ((Braid.capWord n).map fun i =>
      f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i)) =
        (Braid.capWord n).map (tlOrZero k (2 * n) 1) := by
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj' : j < n := List.mem_range.1 hj
    have h1 : 2 * j + 1 < 2 * n := by omega
    rw [TL.genOrOne_of_lt h1, hf _ h1, tlOrZero_of_lt k (2 * n) 1 (by omega)]
  have hword : (T.map fun i : Fin (2 * n - 1) =>
      f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i.val)) =
        T.map (tl k (2 * n) 1) := by
    refine List.map_congr_left fun i _ => ?_
    have h1 : (i : ℕ) + 1 < 2 * n := by have := i.isLt; omega
    rw [TL.genOrOne_of_lt h1, hf _ h1]
  have key := congrArg f
    (Braid.capWord_mul_word_mul_capWord ℝ (2 * Real.cos (Real.pi / k)) n T)
  rw [map_mul, map_mul, map_smul, map_list_prod, map_list_prod, List.map_map, List.map_map] at key
  change ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i)).prod *
      (T.map fun i : Fin (2 * n - 1) =>
        f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i.val)).prod *
      ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i)).prod =
    (2 * Real.cos (Real.pi / k)) ^ Braid.platLoops n T •
      ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (2 * Real.cos (Real.pi / k)) (2 * n) i)).prod at key
  rw [hcap, hword] at key
  -- the entry at the zigzag walk
  have hP := prod_tlOrZero_zigzag k n hk (Braid.capWord n) (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact ⟨j, List.mem_range.1 hj, rfl⟩)
  have hlen : (Braid.capWord n).length = n := by
    unfold Braid.capWord
    rw [List.length_map, List.length_range]
  rw [hlen] at hP
  have hentry := congrFun (congrFun key (zigzag k n hk)) (zigzag k n hk)
  rw [Matrix.smul_apply, smul_eq_mul, (hP _).1, if_pos rfl, Matrix.mul_apply,
    Finset.sum_eq_single (zigzag k n hk)
      (fun b _ hb => by rw [(hP b).1, if_neg hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).1, if_pos rfl, Matrix.mul_apply,
    Finset.sum_eq_single (zigzag k n hk)
      (fun b _ hb => by rw [(hP b).2, if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).2, if_pos rfl] at hentry
  have hentry' : (2 * Real.cos (Real.pi / k)) ^ n *
      ((2 * Real.cos (Real.pi / k)) ^ n *
        tlWordMatrix k (2 * n) 1 T (zigzag k n hk) (zigzag k n hk)) =
      (2 * Real.cos (Real.pi / k)) ^ n * (2 * Real.cos (Real.pi / k)) ^ Braid.platLoops n T := by
    unfold tlWordMatrix
    linear_combination hentry
  exact (mul_left_cancel₀ hd hentry').symm

end JonesApproximation
