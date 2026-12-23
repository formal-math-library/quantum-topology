import Canon.Lemmas.YangBaxter.SiteTensor
import Mathlib.Algebra.BigOperators.Fin

/-!
# State sums of braid words for `R`-matrices that permute colours

Let the basis be divided into colours and let `R` map the pair of colours `(c, c')` to `(c', c)`.
A diagonal entry of the operator of a word can only be nonzero at a labelling whose colours are
constant on the cycles of the permutation of the word; for a knot the state sum is then a sum over
colours, and on one colour it is the state sum of the restricted `R`-matrices.  The file also
closes the last strand of a word that does not touch it outside one middle piece.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

variable {K : Type*} [CommRing K] {N n m : ℕ} {κ : Type*}

/-- The position that a letter moves a strand to. -/
def letterSwap (x : Fin (m - 1) × Bool) : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨x.1.val, by omega⟩ ⟨x.1.val + 1, by omega⟩

/-- The permutation of the positions by a word. -/
def wordSwap : List (Fin (m - 1) × Bool) → Equiv.Perm (Fin m)
  | [] => 1
  | x :: w => wordSwap w * letterSwap x

/-- A matrix on pairs exchanges the colours of the pair. -/
def SwapsColour (col : Fin N → κ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Prop :=
  ∀ a b c d, R (a, b) (c, d) ≠ 0 → col a = col d ∧ col b = col c

/-- A nonzero entry of a letter has the colours exchanged. -/
theorem colour_of_letterMatrix {col : Fin N → κ}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K} (hR : SwapsColour col R)
    (hR' : SwapsColour col R') {x : Fin (m - 1) × Bool} {b a : Fin m → Fin N}
    (h : letterMatrix R R' m x b a ≠ 0) (j : Fin m) : col (b j) = col (a (letterSwap x j)) := by
  unfold letterMatrix at h
  split_ifs at h with hag
  · have hp : SwapsColour col (bif x.2 then R else R') := by cases x.2 <;> simpa
    obtain ⟨h1, h2⟩ := hp _ _ _ _ h
    unfold letterSwap
    rcases eq_or_ne j ⟨x.1.val, by omega⟩ with rfl | h0
    · rw [Equiv.swap_apply_left]
      exact h1
    rcases eq_or_ne j ⟨x.1.val + 1, by omega⟩ with rfl | h0'
    · rw [Equiv.swap_apply_right]
      exact h2
    rw [Equiv.swap_apply_of_ne_of_ne h0 h0',
      hag j (fun e => h0 (Fin.ext e)) fun e => h0' (Fin.ext e)]
  · exact absurd rfl h

/-- A nonzero entry of a word has the colours moved by the permutation of the word. -/
theorem colour_of_wordMatrix {col : Fin N → κ}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K} (hR : SwapsColour col R)
    (hR' : SwapsColour col R') : ∀ {w : List (Fin (m - 1) × Bool)} {b a : Fin m → Fin N},
    wordMatrix R R' m w b a ≠ 0 → ∀ j, col (b j) = col (a (wordSwap w j))
  | [], b, a, h, j => by
    rw [wordMatrix_nil] at h
    have : b = a := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    rw [this]
    rfl
  | x :: w, b, a, h, j => by
    rw [wordMatrix_cons, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [colour_of_letterMatrix hR hR' (left_ne_zero_of_mul hc) j,
      colour_of_wordMatrix hR hR' (right_ne_zero_of_mul hc) (letterSwap x j)]
    rfl

/-- The restriction of a matrix on pairs to a set of basis vectors: `R` maps the pairs from the
image of `e` to combinations of such pairs, with the coefficients `S`. -/
def Restricts (e : Fin n → Fin N) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (S : Matrix (Fin n × Fin n) (Fin n × Fin n) K) : Prop :=
  ∀ x y, R x (e y.1, e y.2) = ∑ u : Fin n × Fin n, if (e u.1, e u.2) = x then S u y else 0

/-- The matrix of the inclusion of the labellings by the image of `e`. -/
def inclusion (e : Fin n → Fin N) (m : ℕ) : Matrix (Fin m → Fin N) (Fin m → Fin n) K :=
  fun h b => if e ∘ b = h then 1 else 0

/-- A product with the inclusion on the right selects a column. -/
theorem mul_inclusion_apply (e : Fin n → Fin N) (M : Matrix (Fin m → Fin N) (Fin m → Fin N) K)
    (h : Fin m → Fin N) (b : Fin m → Fin n) :
    (M * inclusion e m : Matrix _ _ K) h b = M h (e ∘ b) := by
  simp [Matrix.mul_apply, inclusion]

/-- A letter restricts to the letter of the restricted matrices. -/
theorem letterMatrix_mul_inclusion {e : Fin n → Fin N}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    {S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) K} (hR : Restricts e R S)
    (hR' : Restricts e R' S') (x : Fin (m - 1) × Bool) :
    letterMatrix R R' m x * inclusion e m = inclusion e m * letterMatrix S S' m x := by
  have hp : Restricts e (bif x.2 then R else R') (bif x.2 then S else S') := by
    cases x.2 <;> simpa
  ext h a
  rw [mul_inclusion_apply, Matrix.mul_apply]
  set i₀ : Fin m := ⟨x.1.val, by omega⟩
  set i₁ : Fin m := ⟨x.1.val + 1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hterm : ∀ b : Fin m → Fin n,
      inclusion e m h b * letterMatrix S S' m x b a =
        if ∀ j : Fin m, j.val ≠ i₀.val → j.val ≠ i₁.val → a j = b j then
          (if e ∘ b = h then (bif x.2 then S else S') (b i₀, b i₁) (a i₀, a i₁) else 0)
        else 0 := by
    intro b
    unfold inclusion letterMatrix
    by_cases hb : ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j
    · rw [if_pos hb, if_pos fun j h1 h2 => (hb j h1 h2).symm, ite_mul, one_mul, zero_mul]
    · rw [if_neg hb, mul_zero, if_neg fun e' => hb fun j h1 h2 => (e' j h1 h2).symm]
  rw [Finset.sum_congr rfl fun b _ => hterm b, sum_agree_pair hne]
  unfold letterMatrix
  by_cases hag : ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → h j = (e ∘ a) j
  · rw [if_pos hag, ← Finset.sum_product', Finset.univ_product_univ]
    refine (hp _ (a i₀, a i₁)).trans (Finset.sum_congr rfl fun u _ => ?_)
    have hiff : e ∘ Function.update (Function.update a i₀ u.1) i₁ u.2 = h ↔
        (e u.1, e u.2) = (h i₀, h i₁) := by
      constructor
      · intro e'
        rw [← e', Function.comp_apply, Function.comp_apply, Function.update_self,
          Function.update_of_ne hne, Function.update_self]
      · intro e'
        rw [Prod.mk.injEq] at e'
        funext j
        rcases eq_or_ne j i₁ with rfl | h1
        · simp [e'.2]
        rcases eq_or_ne j i₀ with rfl | h0
        · simp [Function.update_of_ne h1, e'.1]
        rw [Function.comp_apply, Function.update_of_ne h1, Function.update_of_ne h0]
        exact (hag j (fun e => h0 (Fin.ext e)) fun e => h1 (Fin.ext e)).symm
    rw [if_congr hiff rfl rfl, Function.update_self, Function.update_of_ne hne,
      Function.update_self]
  · rw [if_neg hag]
    refine (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => if_neg fun e' => hag ?_).symm
    intro j h1 h2
    rw [← e', Function.comp_apply, Function.update_of_ne, Function.update_of_ne]
    · rfl
    · exact fun e'' => h1 (congrArg Fin.val e'')
    · exact fun e'' => h2 (congrArg Fin.val e'')

/-- A word restricts to the word of the restricted matrices. -/
theorem wordMatrix_mul_inclusion {e : Fin n → Fin N}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    {S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) K} (hR : Restricts e R S)
    (hR' : Restricts e R' S') (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m w * inclusion e m = inclusion e m * wordMatrix S S' m w := by
  induction w with
  | nil => rw [wordMatrix_nil, wordMatrix_nil, Matrix.one_mul, Matrix.mul_one]
  | cons x w ih =>
    rw [wordMatrix_cons, wordMatrix_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      letterMatrix_mul_inclusion hR hR', Matrix.mul_assoc]

/-- The entries of a word among labellings by the image of `e`. -/
theorem wordMatrix_apply_comp {e : Fin n → Fin N} (he : Function.Injective e)
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    {S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) K} (hR : Restricts e R S)
    (hR' : Restricts e R' S') (w : List (Fin (m - 1) × Bool)) (b a : Fin m → Fin n) :
    wordMatrix R R' m w (e ∘ b) (e ∘ a) = wordMatrix S S' m w b a := by
  have h := congrFun (congrFun (wordMatrix_mul_inclusion hR hR' w) (e ∘ b)) a
  rw [mul_inclusion_apply, Matrix.mul_apply, Finset.sum_eq_single b] at h
  · simpa [inclusion] using h
  · intro c _ hc
    have hne : ¬ e ∘ c = e ∘ b := fun e' => hc (funext fun j => he (congrFun e' j))
    simp [inclusion, hne]
  · simp

/-- A word on `m` strands on the first of `m + 1` strands. -/
def addStrand (w : List (Fin (m - 1) × Bool)) : List (Fin (m + 1 - 1) × Bool) :=
  w.map fun x => (x.1.castLE (by omega), x.2)

/-- A letter below the last strand does not see it. -/
theorem letterMatrix_snoc (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (x : Fin (m - 1) × Bool) (g g' : Fin m → Fin N) (u v : Fin N) :
    letterMatrix R R' (m + 1) (x.1.castLE (by omega), x.2) (Fin.snoc g u) (Fin.snoc g' v) =
      if u = v then letterMatrix R R' m x g g' else 0 := by
  unfold letterMatrix
  have hi : ∀ (k : ℕ) (hk : k < m) (f : Fin m → Fin N) (w : Fin N),
      (Fin.snoc f w : Fin (m + 1) → Fin N) ⟨k, by omega⟩ = f ⟨k, hk⟩ := fun k hk f w =>
    Fin.snoc_castSucc (α := fun _ => Fin N) w f ⟨k, hk⟩
  simp only [Fin.val_castLE]
  rw [hi x.1.val (by omega) g u, hi (x.1.val + 1) (by omega) g u, hi x.1.val (by omega) g' v,
    hi (x.1.val + 1) (by omega) g' v]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    refine if_congr ⟨fun h j h1 h2 => ?_, fun h j h1 h2 => ?_⟩ rfl rfl
    · simpa using h j.castSucc h1 h2
    · refine Fin.lastCases ?_ (fun k h1 h2 => ?_) j h1 h2
      · intros
        simp
      · simpa using h k h1 h2
  · rw [if_neg huv, if_neg fun h => huv ?_]
    simpa using h (Fin.last m) (by simp; omega) (by simp; omega)

/-- A word below the last strand does not see it. -/
theorem wordMatrix_snoc (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (w : List (Fin (m - 1) × Bool)) (g g' : Fin m → Fin N) (u v : Fin N) :
    wordMatrix R R' (m + 1) (addStrand w) (Fin.snoc g u)
      (Fin.snoc g' v) = if u = v then wordMatrix R R' m w g g' else 0 := by
  induction w generalizing g u with
  | nil =>
    simp only [addStrand, List.map_nil, wordMatrix_nil, Matrix.one_apply, Fin.snoc_inj]
    split_ifs <;> simp_all
  | cons x w ih =>
    rw [addStrand, List.map_cons, wordMatrix_cons, wordMatrix_cons, Matrix.mul_apply, Matrix.mul_apply,
     
      ← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
    have hs : ∀ (q : Fin N) (h : Fin m → Fin N),
        (Fin.snocEquiv fun _ : Fin (m + 1) => Fin N) (q, h) =
          (Fin.snoc h q : Fin (m + 1) → Fin N) := fun _ _ => rfl
    simp only [addStrand] at ih
    simp only [hs, letterMatrix_snoc, ih, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u (fun q _ hq => Finset.sum_eq_zero fun h _ => by simp [hq])
        (by simp)]
      simp
    · rw [if_neg huv]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun h _ => ?_
      split_ifs with h1 h2
      · exact absurd (h2.trans h1) huv
      all_goals rfl

/-- The operator on two strands left when the last of three strands of a matrix is closed with
weights `μ`. -/
def closeThird (μ : Fin N → K) (M : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  fun b a => ∑ x, μ x * M ![b.1, b.2, x] ![a.1, a.2, x]

/-- An operator on three strands moved to the strands `1`, `2`, `3` of four. -/
def raiseThree (M : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K) :
    Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) K :=
  fun b a => if b 0 = a 0 then M ![b 1, b 2, b 3] ![a 1, a 2, a 3] else 0

/-- **Closing the last of four strands.** When only a middle piece touches the last strand, the
sum over its labels is the operator on three strands with the closed middle piece. -/
theorem sum_snoc_raiseThree (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (M : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K) (μ : Fin N → K)
    (A B : List (Fin (3 - 1) × Bool)) (g : Fin 3 → Fin N) :
    ∑ x, μ x * (wordMatrix R R' (3 + 1) (addStrand A) *
        raiseThree M * wordMatrix R R' (3 + 1) (addStrand B))
      (Fin.snoc g x) (Fin.snoc g x) =
    (wordMatrix R R' 3 A * letterMatrix (closeThird μ M) (closeThird μ M) 3
        ((1 : Fin 2), true) * wordMatrix R R' 3 B) g g := by
  have hs : ∀ (q : Fin N) (h : Fin 3 → Fin N),
      (Fin.snocEquiv fun _ : Fin (3 + 1) => Fin N) (q, h) =
        (Fin.snoc h q : Fin (3 + 1) → Fin N) := fun _ _ => rfl
  have hM : ∀ (h h' : Fin 3 → Fin N) (u v : Fin N),
      raiseThree M (Fin.snoc h u) (Fin.snoc h' v) =
        if h 0 = h' 0 then M ![h 1, h 2, u] ![h' 1, h' 2, v] else 0 := fun _ _ _ _ => rfl
  have hL : ∀ h h' : Fin 3 → Fin N,
      letterMatrix (closeThird μ M) (closeThird μ M) 3 ((1 : Fin 2), true) h h' =
        ∑ x, μ x * (if h 0 = h' 0 then M ![h 1, h 2, x] ![h' 1, h' 2, x] else 0) := by
    intro h h'
    unfold letterMatrix closeThird
    have hcond : (∀ j : Fin 3, j.val ≠ ((1 : Fin 2), true).1.val →
        j.val ≠ ((1 : Fin 2), true).1.val + 1 → h j = h' j) ↔ h 0 = h' 0 := by
      refine ⟨fun e => e 0 (by decide) (by decide), fun e j h1 h2 => ?_⟩
      fin_cases j <;> simp_all
    rw [if_congr hcond rfl rfl]
    split_ifs
    · rfl
    · simp
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hL]
  simp only [← (Fin.snocEquiv fun _ : Fin (3 + 1) => Fin N).sum_comp, Fintype.sum_prod_type,
    hs, wordMatrix_snoc, hM]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : h 0 = h' 0
  · simp only [if_pos hh, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp [if_neg hh]

end LinkPoly.MortonCromwell
