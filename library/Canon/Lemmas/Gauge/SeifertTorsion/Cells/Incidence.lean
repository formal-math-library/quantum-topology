/-
The integral incidence of the capped cells and the form of their twisted boundaries.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Comparison
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Meridians

/-!
# The incidence of the capped cells

With the staircases as meridians the boundaries at the trivial representation are integral, they
form a complex with a sign in every column, and the boundaries at any representation are these
integers times products of the matrices of the representation.

* `Gauge.SeifertTorsion.integerBoundary`: the integral boundaries, with
  `Gauge.SeifertTorsion.integerBoundary_mul`, `Gauge.SeifertTorsion.sum_integerBoundary_zero`,
  `Gauge.SeifertTorsion.exists_integerBoundary_unit`.
* `Gauge.SeifertTorsion.isTwistOf_cappedBoundary`: the twisted boundaries.
-/

open Matrix

noncomputable section

namespace Gauge.SeifertTorsion

variable {n : ℕ}

/-- The signs of the discs in the boundaries of the balls. -/
def ballSign : Matrix Cap Cap ℤ :=
  of fun x y => if x.1 = y.1 then
    (if y.2 then (if x.2 then -1 else 1) else if x.2 then 1 else -1) else 0

/-- The integral boundaries of the capped cells. -/
def integerBoundary (s : Fin 3 → Slope) (mid : Fin (n + 1)) :
    ∀ j, Matrix (CappedCells n n j) (CappedCells n n (j + 1)) ℤ
  | 0 => productBoundaryOne (1 : Fin 3 → ℤ) mid n
  | 1 => fromCols (productBoundaryTwo (1 : Fin 3 → ℤ) mid n) (meridians s 1 mid)
  | 2 => fromBlocks (productBoundaryThree (1 : Fin 3 → ℤ) mid n) (bands s 1 mid) 0 ballSign
  | _ + 3 => 0

/-- A matrix that is an integer times a member of a monoid of matrices. -/
def IsTwistOf (S : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)) (x : Matrix (Fin 3) (Fin 3) ℝ) (z : ℤ) :
    Prop :=
  ∃ W ∈ S, x = z • W

namespace IsTwistOf

variable {S : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)} {x : Matrix (Fin 3) (Fin 3) ℝ} {z : ℤ}

/-- A member is once itself. -/
theorem of_mem (h : x ∈ S) : IsTwistOf S x 1 := ⟨x, h, (one_smul ℤ x).symm⟩

/-- Zero is zero times a member. -/
theorem zero : IsTwistOf S 0 0 := ⟨1, S.one_mem, (zero_smul ℤ _).symm⟩

/-- One is once itself. -/
theorem one : IsTwistOf S 1 1 := of_mem S.one_mem

/-- The negative. -/
theorem neg (h : IsTwistOf S x z) : IsTwistOf S (-x) (-z) := by
  obtain ⟨W, hW, rfl⟩ := h
  exact ⟨W, hW, (neg_smul z W).symm⟩

/-- An integral multiple. -/
theorem smul (h : IsTwistOf S x z) (k : ℤ) : IsTwistOf S (k • x) (k • z) := by
  obtain ⟨W, hW, rfl⟩ := h
  exact ⟨W, hW, smul_smul k z W⟩

/-- The determinant where the integer is a sign. -/
theorem det_mul_self (h : IsTwistOf S x z) (hS : ∀ W ∈ S, W.det * W.det = 1) (hz : z * z = 1) :
    x.det * x.det = 1 := by
  obtain ⟨W, hW, rfl⟩ := h
  rcases mul_self_eq_one_iff.1 hz with rfl | rfl
  · simpa using hS W hW
  · simpa [det_neg, pow_succ] using hS W hW

end IsTwistOf

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {mid : Fin (n + 1)}
  {S : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)}

/-- Entries of tensor products. -/
theorem IsTwistOf.tensorMatrix {a b a' b' : Type*} {F : Matrix a b (Matrix (Fin 3) (Fin 3) ℝ)}
    {F' : Matrix a b ℤ} (h : ∀ i j, IsTwistOf S (F i j) (F' i j)) (G : Matrix a' b' ℤ) (x : a × a')
    (y : b × b') : IsTwistOf S (tensorMatrix F G x y) (tensorMatrix F' G x y) :=
  (h x.1 y.1).smul (G x.2 y.2)

/-- Entries of identities. -/
theorem isTwistOf_one_apply {a : Type*} [DecidableEq a] (i j : a) :
    IsTwistOf S ((1 : Matrix a a (Matrix (Fin 3) (Fin 3) ℝ)) i j) ((1 : Matrix a a ℤ) i j) := by
  by_cases h : i = j
  · subst h
    simpa only [Matrix.one_apply_eq] using IsTwistOf.one
  · simpa only [Matrix.one_apply_ne h] using IsTwistOf.zero

/-- Entries of the boundary of the edges of the pants. -/
theorem isTwistOf_pantsEdgeBoundary (hP : ∀ i, P i ∈ S) (hn : n ≠ 0)
    (hmid : mid ≠ 0) (x : PantsNode n) (e : PantsEdge n) :
    IsTwistOf S (pantsEdgeBoundary P mid x e) (pantsEdgeBoundary (1 : Fin 3 → ℤ) mid x e) := by
  rcases e with ⟨i, j⟩ | i <;> simp only [pantsEdgeBoundary, of_apply, Pi.one_apply, ite_self]
  · have hne : ((i, j + 1) : PantsNode n) ≠ (i, j) := by
      intro h
      have h1 : (1 : Fin (n + 1)) = 0 := by simpa using congrArg Prod.snd h
      simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hn] at h1
    by_cases h1 : x = (i, j + 1)
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg hne, if_neg hne, sub_zero, sub_zero]
      split_ifs
      exacts [IsTwistOf.of_mem (hP i), IsTwistOf.one]
    · rw [if_neg h1, if_neg h1]
      split_ifs
      · simpa using IsTwistOf.one.neg
      · simpa using IsTwistOf.zero
  · by_cases h1 : x = (i - 1, mid)
    · subst h1
      have hne : ((i - 1, mid) : PantsNode n) ≠ (i, 0) := fun h => hmid (congrArg Prod.snd h)
      simpa [hne] using IsTwistOf.one
    · rw [if_neg h1, if_neg h1]
      split_ifs
      · simpa using IsTwistOf.one.neg
      · simpa using IsTwistOf.zero

/-- Entries of the boundary of the faces of the pants. -/
theorem isTwistOf_pantsFaceBoundary (hP : ∀ i, P i ∈ S) (e : PantsEdge n)
    (f : PantsFace) :
    IsTwistOf S (pantsFaceBoundary P mid e f) (pantsFaceBoundary (1 : Fin 3 → ℤ) mid e f) := by
  have hpre : ∀ i, IsTwistOf S (arcPrefix P i) 1 := by
    intro i
    fin_cases i
    exacts [IsTwistOf.one, IsTwistOf.of_mem (hP 0), IsTwistOf.of_mem (S.mul_mem (hP 1) (hP 0))]
  have hsuf : ∀ i, IsTwistOf S (arcSuffix P i) 1 := by
    intro i
    fin_cases i
    exacts [IsTwistOf.of_mem (hP 0), IsTwistOf.of_mem (S.mul_mem (hP 1) (hP 0)), IsTwistOf.one]
  have h1 : ∀ i, arcPrefix (1 : Fin 3 → ℤ) i = 1 ∧ arcSuffix (1 : Fin 3 → ℤ) i = 1 := by
    intro i
    fin_cases i <;> simp [arcPrefix, arcSuffix]
  cases f <;> rcases e with ⟨i, j⟩ | i <;>
    simp only [pantsFaceBoundary, of_apply, (h1 _).1, (h1 _).2, ite_self]
  · split_ifs
    exacts [IsTwistOf.zero, hpre i, hsuf i]
  · exact (hsuf _).neg
  · split_ifs
    exacts [IsTwistOf.one, IsTwistOf.zero]
  · exact IsTwistOf.one

/-- A jump of at most one in the potential. -/
theorem Slope.isTwistOf_potential_sub (s : Slope) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ S)
    {t t' : ℤ} (h : |t - t'| ≤ 1) :
    IsTwistOf S (s.potential Q t - s.potential Q t') (t - t') := by
  have hrot : ∀ e, s.rot Q e ∈ S := fun e => S.pow_mem hQ _
  obtain rfl | rfl | rfl : t = t' ∨ t = t' + 1 ∨ t' = t + 1 := by
    have := abs_le.1 h
    omega
  · simpa using IsTwistOf.zero
  · rw [s.potential_succ, add_sub_cancel_left, add_sub_cancel_left]
    exact IsTwistOf.of_mem (hrot _)
  · rw [s.potential_succ, sub_add_cancel_left, sub_add_cancel_left]
    exact (IsTwistOf.of_mem (hrot _)).neg

/-- Rounded quotients of numbers at most one divisor apart. -/
theorem abs_neg_ediv_sub_le {x y d : ℤ} (hd : 0 < d) (h : |x - y| ≤ d) :
    |(-(x / d)) - -(y / d)| ≤ 1 := by
  have h' := abs_le.1 h
  have h1 : x / d ≤ y / d + 1 := by
    rw [← Int.add_mul_ediv_right _ _ hd.ne', one_mul]
    exact Int.ediv_le_ediv hd (by omega)
  have h2 : y / d ≤ x / d + 1 := by
    rw [← Int.add_mul_ediv_right _ _ hd.ne', one_mul]
    exact Int.ediv_le_ediv hd (by omega)
  rw [abs_le]
  omega

namespace Slope

variable (s : Slope) {h : ℤ} (hh : 0 < h) (hβ : s.β ≤ h) (hα : |s.α| ≤ h)

include hh hβ in
/-- The levels on the two sides of an arc. -/
theorem abs_level_sub_arc (k : ℤ) (x : ℤ × ℤ) :
    |s.level h k x - s.level h k (x.1, x.2 - 1)| ≤ 1 := by
  refine abs_neg_ediv_sub_le (by omega) ?_
  simp only [Slope.low]
  ring_nf
  have := s.β_pos
  rw [abs_le]
  omega

include hh hα in
/-- The levels on the two sides of an edge along the fibre. -/
theorem abs_level_sub_fibre (k : ℤ) (x : ℤ × ℤ) :
    |s.level h k (x.1 - 1, x.2) - s.level h k x| ≤ 1 := by
  refine abs_neg_ediv_sub_le (by omega) ?_
  simp only [Slope.low]
  ring_nf
  rw [abs_neg]
  omega

include hh in
/-- The levels of consecutive staircases. -/
theorem abs_level_sub_band (k : ℤ) (x : ℤ × ℤ) :
    |s.level h k x - s.level h (k + 1) x| ≤ 1 := by
  refine abs_neg_ediv_sub_le (by omega) ?_
  ring_nf
  rw [abs_le]
  omega

end Slope

variable {s : Fin 3 → Slope}

/-- Entries of the meridians. -/
theorem isTwistOf_meridians (hP : ∀ i, P i ∈ S) (hmid : 2 * (mid : ℕ) = n + 1)
    (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ)) (e : ProductEdge n n) (c : Cap) :
    IsTwistOf S (meridians s P mid e c) (meridians s (1 : Fin 3 → ℤ) mid e c) := by
  have hh : (0 : ℤ) < (mid : ℕ) := by omega
  have h1 : ∀ i, (s i).arcCoeff (mid : ℕ) ((1 : Fin 3 → ℤ) i) =
      fun k x => (s i).level (mid : ℕ) k x - (s i).level (mid : ℕ) k (x.1, x.2 - 1) := fun i => by
    funext k x
    simp [Slope.arcCoeff, Slope.potential_one]
  have h2 : ∀ i, (s i).fibreCoeff (mid : ℕ) ((1 : Fin 3 → ℤ) i) =
      fun k x => (s i).level (mid : ℕ) k (x.1 - 1, x.2) - (s i).level (mid : ℕ) k x := fun i => by
    funext k x
    simp [Slope.fibreCoeff, Slope.potential_one]
  rcases e with ⟨⟨i, j⟩ | i, y⟩ | ⟨⟨i, j⟩, y⟩
  · by_cases hi : i = c.1
    · simp only [meridians, of_apply, if_pos hi, h1]
      exact (s i).isTwistOf_potential_sub (hP i) ((s i).abs_level_sub_arc hh (hs i).1 _ _)
    · simp only [meridians, of_apply, if_neg hi]
      exact IsTwistOf.zero
  · exact IsTwistOf.zero
  · by_cases hi : i = c.1
    · simp only [meridians, of_apply, if_pos hi, h2]
      exact (s i).isTwistOf_potential_sub (hP i) ((s i).abs_level_sub_fibre hh (hs i).2 _ _)
    · simp only [meridians, of_apply, if_neg hi]
      exact IsTwistOf.zero

/-- Entries of the bands. -/
theorem isTwistOf_bands (hP : ∀ i, P i ∈ S) (hmid : 2 * (mid : ℕ) = n + 1) (e : ProductFace n n)
    (c : Cap) : IsTwistOf S (bands s P mid e c) (bands s (1 : Fin 3 → ℤ) mid e c) := by
  have hh : (0 : ℤ) < (mid : ℕ) := by omega
  have h1 : ∀ i, (s i).bandCoeff (mid : ℕ) ((1 : Fin 3 → ℤ) i) =
      fun k x => (s i).level (mid : ℕ) k x - (s i).level (mid : ℕ) (k + 1) x := fun i => by
    funext k x
    simp [Slope.bandCoeff, Slope.potential_one]
  rcases e with ⟨f, y⟩ | ⟨⟨i, j⟩ | i, y⟩
  · exact IsTwistOf.zero
  · by_cases hi : i = c.1
    · simp only [bands, of_apply, if_pos hi, h1]
      exact (s i).isTwistOf_potential_sub (hP i) ((s i).abs_level_sub_band hh _ _)
    · simp only [bands, of_apply, if_neg hi]
      exact IsTwistOf.zero
  · exact IsTwistOf.zero

/-- **The twisted boundaries** are the integral ones times members of a monoid with the
matrices of the representation. -/
theorem isTwistOf_cappedBoundary (hP : ∀ i, P i ∈ S)
    (hmid : 2 * (mid : ℕ) = n + 1) (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ)) :
    ∀ j a b, IsTwistOf S
      (cappedBoundary P mid (meridians s P mid) (bands s P mid) (capExponent s) j a b)
      (integerBoundary s mid j a b) := by
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  have hh : (0 : ℤ) < (mid : ℕ) := by omega
  intro j
  match j with
  | 0 =>
    rintro x (e | e)
    · exact IsTwistOf.tensorMatrix (isTwistOf_pantsEdgeBoundary hP hn hm) _ _ _
    · exact IsTwistOf.tensorMatrix isTwistOf_one_apply _ _ _
  | 1 =>
    rintro a ((f | f) | c)
    · rcases a with a | a
      · exact IsTwistOf.tensorMatrix (isTwistOf_pantsFaceBoundary hP) _ _ _
      · exact IsTwistOf.zero
    · rcases a with a | a
      · exact (IsTwistOf.tensorMatrix isTwistOf_one_apply _ _ _).neg
      · exact IsTwistOf.tensorMatrix (isTwistOf_pantsEdgeBoundary hP hn hm) _ _ _
    · exact isTwistOf_meridians hP hmid hs a c
  | 2 =>
    rintro (a | a) (b | b)
    · rcases a with a | a
      · exact IsTwistOf.tensorMatrix isTwistOf_one_apply _ _ _
      · exact IsTwistOf.tensorMatrix (isTwistOf_pantsFaceBoundary hP) _ _ _
    · exact isTwistOf_bands hP hmid a b
    · exact IsTwistOf.zero
    · simp only [cappedBoundary, cappedThree, integerBoundary, fromBlocks_apply₂₂, ballBoundary,
        ballSign, of_apply]
      have hp : ∀ l, IsTwistOf S (P b.1 ^ capExponent s b.1 l) 1 := fun l =>
        IsTwistOf.of_mem (S.pow_mem (hP _) _)
      split_ifs
      exacts [(hp 3).neg, hp 2, hp 1, (hp 0).neg, IsTwistOf.zero]
  | _ + 3 => exact fun _ _ => IsTwistOf.zero

/-- The sum of the integral boundary of an edge is zero. -/
theorem sum_integerBoundary_zero (b : CappedCells n n 1) :
    ∑ a, integerBoundary s mid 0 a b = 0 := by
  rcases b with ⟨⟨i, j⟩ | i, k⟩ | ⟨x, k⟩ <;>
    simp [integerBoundary, productBoundaryOne, tensorMatrix, pantsEdgeBoundary, polygonBoundary,
      Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_sub_distrib, Prod.ext_iff, ite_and]

/-- The twisted boundaries at the trivial representation are the integral ones. -/
theorem cappedBoundary_one (hmid : 2 * (mid : ℕ) = n + 1)
    (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ)) (j : ℕ) :
    cappedBoundary 1 mid (meridians s 1 mid) (bands s 1 mid) (capExponent s) j =
      (integerBoundary s mid j).map fun z : ℤ => (z : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨W, hW, h⟩ := isTwistOf_cappedBoundary (S := ⊥) (P := 1) (s := s)
    (fun _ => Submonoid.mem_bot.2 rfl) hmid hs j a b
  rw [h, Submonoid.mem_bot.1 hW, zsmul_one]
  rfl

/-- The integral boundaries form a complex. -/
theorem integerBoundary_mul (hmid : 2 * (mid : ℕ) = n + 1)
    (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ)) (j : ℕ) :
    integerBoundary s mid j * integerBoundary s mid (j + 1) = 0 := by
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  have h := (isCapping_meridians (s := s) (P := (1 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)) hmid
    fun i => by simp).cappedBoundary_mul
    (by simp) hm j
  rw [cappedBoundary_one hmid hs, cappedBoundary_one hmid hs] at h
  ext x y
  have h1 := congrFun (congrFun h x) y
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, ← Int.cast_mul,
    ← Int.cast_sum] at h1 ⊢
  have h2 := congrFun (congrFun h1 0) 0
  exact_mod_cast (by simpa [Matrix.intCast_apply] using h2 :
    ((∑ k, integerBoundary s mid j x k * integerBoundary s mid (j + 1) k y : ℤ) : ℝ) = 0)

/-- Every column has a sign. -/
theorem exists_integerBoundary_unit (hmid : 2 * (mid : ℕ) = n + 1)
    (hs : ∀ i, (s i).β ≤ (mid : ℕ) ∧ |(s i).α| ≤ (mid : ℕ)) :
    ∀ j b, ∃ a, integerBoundary s mid j a b * integerBoundary s mid j a b = 1 := by
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  have hone : (1 : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff, Nat.one_mod_eq_zero_iff, hn]
  have hpoly : ∀ k : Fin (n + 1), polygonBoundary n k k = -1 := fun k => by
    simp [polygonBoundary, hone]
  have hh : (0 : ℤ) < (mid : ℕ) := by omega
  intro j b
  match j with
  | 0 =>
    rcases b with ⟨⟨i, l⟩ | i, k⟩ | ⟨x, k⟩
    · exact ⟨((i, l), k), by simp [integerBoundary, productBoundaryOne, tensorMatrix,
        pantsEdgeBoundary, hone]⟩
    · exact ⟨((i, 0), k), by simp [integerBoundary, productBoundaryOne, tensorMatrix,
        pantsEdgeBoundary, Ne.symm hm]⟩
    · exact ⟨(x, k), by simp [integerBoundary, productBoundaryOne, tensorMatrix, hpoly]⟩
  | 1 =>
    rcases b with (⟨f, k⟩ | ⟨e, k⟩) | ⟨i, b⟩
    · refine ⟨Sum.inl (Sum.inr 0, k), ?_⟩
      cases f <;> simp [integerBoundary, productBoundaryTwo, tensorMatrix, pantsFaceBoundary,
        arcSuffix]
    · exact ⟨Sum.inl (e, k), by
        simp [integerBoundary, productBoundaryTwo, tensorMatrix, hpoly]⟩
    · let L : ℤ → ℤ := fun y => (s i).level (mid : ℕ) (capIndex b) ((n + 1 : ℕ), y)
      obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), L (y : ℕ) ≠ L ((y : ℕ) - 1) := by
        by_contra! h
        have hall : ∀ l : ℕ, l ≤ n + 1 → L ((l : ℤ) - 1) = L (-1) := by
          intro l
          induction l with
          | zero => simp
          | succ l ih =>
            intro hl
            rw [← ih (by omega)]
            simpa using h ⟨l, by omega⟩
        have h1 := hall (n + 1) le_rfl
        have h2 : L (((n + 1 : ℕ) : ℤ) - 1) = L (-1) + (s i).β := by
          simp only [L]
          rw [show ((n + 1 : ℕ) : ℤ) - 1 = -1 + 2 * ((mid : ℕ) : ℤ) by omega,
            Slope.level_add_snd hh.ne']
        have := (s i).β_pos
        omega
      refine ⟨Sum.inl (Sum.inl (i, 0), y), ?_⟩
      have h1 : (meridians s (1 : Fin 3 → ℤ) mid (Sum.inl (Sum.inl (i, 0), y)) (i, b) : ℤ) =
          L (y : ℕ) - L ((y : ℕ) - 1) := by
        simp [meridians, Slope.arcCoeff, Slope.potential_one, nodeRep, L]
      simp only [integerBoundary, fromCols_apply_inr, h1]
      have h2 := abs_le.1 ((s i).abs_level_sub_arc hh (hs i).1 (capIndex b)
        ((n + 1 : ℕ), ((y : ℕ) : ℤ)))
      obtain h3 | h3 : L (y : ℕ) - L ((y : ℕ) - 1) = 1 ∨ L (y : ℕ) - L ((y : ℕ) - 1) = -1 := by
        simp only [L] at h2 hy ⊢
        omega
      · rw [h3]; norm_num
      · rw [h3]; norm_num
  | 2 =>
    rcases b with ⟨f, k⟩ | ⟨i, b⟩
    · exact ⟨Sum.inl (Sum.inl (f, k)), by
        simp [integerBoundary, productBoundaryThree, tensorMatrix, hpoly]⟩
    · exact ⟨Sum.inr (i, b), by cases b <;> simp [integerBoundary, ballSign]⟩
  | _ + 3 => exact b.elim

end Gauge.SeifertTorsion
