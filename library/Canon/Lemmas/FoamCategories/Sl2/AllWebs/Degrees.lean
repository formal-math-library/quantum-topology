/-
Relations of foams between all sl2 webs without a condition on degrees.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths
import Mathlib.RingTheory.LaurentSeries

/-!
# Degrees of foams between all webs

The value of an elementary foam on two colourings is a monomial in the variable, and its exponent is
given by the degree of the foam and the rotation numbers of the colourings. So the parts of a
combination of foams that have different degrees do not cancel: a combination of foams is a relation
as soon as it evaluates to zero, whether or not it is of one degree.

* `FoamCat.Sl2.AllWebs.value_mem_weighted`: the exponents of the values of an elementary foam.
* `FoamCat.Sl2.AllWebs.mem_ideal_iff_evaluation`: the relations over the integers.
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange (toRing_int)
open scoped LaurentSeries RatFunc

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-! ### Monomials -/

/-- The multiples of the monomial of degree `m`, where the variable has degree `2`. -/
def monomials (m : ℤ) : AddSubgroup (RatFunc ℚ) where
  carrier := {f | ∀ n, (algebraMap (RatFunc ℚ) ℚ⸨X⸩ f).coeff n ≠ 0 → 2 * n = m}
  zero_mem' := fun n h => by simp at h
  add_mem' := fun {f g} hf hg n h => by
    by_contra hn
    refine h ?_
    rw [map_add, HahnSeries.coeff_add, not_ne_iff.1 fun e => hn (hf n e),
      not_ne_iff.1 fun e => hn (hg n e), add_zero]
  neg_mem' := fun {f} hf n h => hf n (by simpa using h)

theorem X_zpow_mem_monomials (n : ℤ) : (RatFunc.X ^ n : RatFunc ℚ) ∈ monomials (2 * n) := by
  intro k hk
  rw [map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow] at hk
  rw [of_not_not fun h => hk (HahnSeries.coeff_single_of_ne h)]

theorem mul_mem_monomials {f g : RatFunc ℚ} {a b : ℤ} (hf : f ∈ monomials a)
    (hg : g ∈ monomials b) : f * g ∈ monomials (a + b) := by
  intro n hn
  rw [map_mul, HahnSeries.coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hi, hj, rfl⟩ := Finset.mem_antidiagonal.1 hij
  have := hf i hi
  have := hg j hj
  omega

/-- Constants have degree zero. -/
theorem ratCast_mem_monomials (c : ℚ) : (c : RatFunc ℚ) ∈ monomials 0 := by
  intro n hn
  rw [map_ratCast, ← map_ratCast (HahnSeries.C : ℚ →+* ℚ⸨X⸩), HahnSeries.C_apply] at hn
  rw [of_not_not fun h => hn (HahnSeries.coeff_single_of_ne h), mul_zero]

/-- The variables of the two pigments have degree `2`. -/
theorem oppositeVars_mem_monomials (p : Fin 2) : oppositeVars p ∈ monomials 2 := by
  have h : RatFunc.X ∈ monomials 2 := by simpa using X_zpow_mem_monomials 1
  fin_cases p
  · exact h
  · exact neg_mem h

/-- Powers of the difference of the variables. -/
theorem sub_zpow_mem_monomials (k n : ℤ) :
    (-1) ^ k * (oppositeVars 0 - oppositeVars 1) ^ n ∈ monomials (2 * n) := by
  have e : (-1) ^ k * (oppositeVars 0 - oppositeVars 1) ^ n =
      (((-1) ^ k * 2 ^ n : ℚ) : RatFunc ℚ) * RatFunc.X ^ n := by
    have : oppositeVars 0 - oppositeVars 1 = 2 * RatFunc.X := by
      simp only [oppositeVars, Matrix.cons_val]
      ring
    rw [this, mul_zpow]
    push_cast
    ring
  rw [e, ← zero_add (2 * n)]
  exact mul_mem_monomials (ratCast_mem_monomials _) (X_zpow_mem_monomials n)

/-- Monomials of different degrees do not cancel. -/
theorem eq_zero_of_sum_monomials {S : Finset ℤ} {f : ℤ → RatFunc ℚ} {c : ℤ}
    (hf : ∀ n ∈ S, f n ∈ monomials (c + n)) (h : ∑ n ∈ S, f n = 0) {n : ℤ} (hn : n ∈ S) :
    f n = 0 := by
  refine (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective ?_
  rw [map_zero]
  ext k
  by_contra hk
  have hnk := hf n hn k hk
  have hk' := congrArg (fun g => (algebraMap (RatFunc ℚ) ℚ⸨X⸩ g).coeff k) h
  simp only [map_sum, HahnSeries.coeff_sum, map_zero, HahnSeries.coeff_zero] at hk'
  refine hk ((Finset.sum_eq_single_of_mem n hn fun m hm hmn => ?_).symm.trans hk')
  by_contra hmk
  have := hf m hm k hmk
  omega

/-! ### Rotation numbers of levels -/

/-- The signed passages of the level lines between the level `b` and the next level `a`, at the
brick `i`, through one direction. -/
def corner (a b : Level) (i : ℤ) : ℤ :=
  if a i < b i then (if b (i - 1) < b i then 1 else 0) - (if a i < a (i + 1) then 1 else 0) else 0

/-- The rotation number of the level lines between the level `b` and the next level `a`. -/
def rowTurn (a b : Level) : ℤ := ∑ᶠ i, corner a b i

theorem finite_support_corner {a b : Level} (h : {j | a j ≠ b j}.Finite) :
    (Function.support (corner a b)).Finite :=
  h.subset fun j hj e => hj (if_neg (by simp [show a j = b j from e]))

/-- Rotation numbers differ by the counts at the bricks near the difference. -/
theorem rowTurn_sub {a b a' b' : Level} (h : {j | a j ≠ b j}.Finite) (h' : {j | a' j ≠ b' j}.Finite)
    {S : Finset ℤ} (hS : ∀ j ∉ S, corner a' b' j = corner a b j) :
    rowTurn a' b' - rowTurn a b = ∑ j ∈ S, (corner a' b' j - corner a b j) := by
  rw [rowTurn, rowTurn, ← finsum_sub_distrib (finite_support_corner h') (finite_support_corner h)]
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  by_contra hn
  exact hj (sub_eq_zero.2 (hS j hn))

theorem finite_ne_of_eq_off {a b a' b' : Level} {i : ℤ} (h : {j | a j ≠ b j}.Finite)
    (ha : ∀ j, j ≠ i → a' j = a j) (hb : ∀ j, j ≠ i → b' j = b j) : {j | a' j ≠ b' j}.Finite :=
  (h.union (Set.finite_singleton i)).subset fun j hj => by
    by_cases hji : j = i
    · exact .inr hji
    · exact .inl (by simpa [ha j hji, hb j hji] using hj)

/-- Raising a brick by one changes the rotation numbers of the rows above and below it by one less
half the number of edges at the brick. -/
theorem rowTurn_raise {a b b' d : Level} {i : ℤ} (hab : {j | a j ≠ b j}.Finite)
    (hbd : {j | b j ≠ d j}.Finite) (hb : ∀ j, b' j = b j + if j = i then 1 else 0)
    (h : ∀ k, ring a b d i k = b i ∨ ring a b d i k = b i + 1) :
    rowTurn a b' + rowTurn b' d - (rowTurn a b + rowTurn b d) =
      1 - ((Finset.univ.filter fun k => ring a b d i (k - 1) ≠ ring a b d i k).card / 2 : ℕ) := by
  have hb' : ∀ j ≠ i, b' j = b j := fun j hj => by simp [hb, hj]
  have e₁ := rowTurn_sub (S := {i, i + 1}) hab (finite_ne_of_eq_off hab (fun _ _ => rfl) hb')
    fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [corner, hb' j hj.1, hb' (j - 1) (by omega)]
  have e₂ := rowTurn_sub (S := {i - 1, i}) hbd (finite_ne_of_eq_off hbd hb' fun _ _ => rfl)
    fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [corner, hb' j hj.2, hb' (j + 1) (by omega)]
  rw [Finset.sum_pair (by omega)] at e₁ e₂
  have e : rowTurn a b' + rowTurn b' d - (rowTurn a b + rowTurn b d) =
      (rowTurn a b' - rowTurn a b) + (rowTurn b' d - rowTurn b d) := by ring
  rw [e, e₁, e₂]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [AllWebs.ring, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  simp only [corner, hb, AllWebs.ring, show i + 1 - 1 = i by omega, show i - 1 + 1 = i by omega,
    show i - 1 ≠ i by omega, show i + 1 ≠ i by omega, if_true, if_false, add_zero]
  generalize a (i + 1 + 1) = x
  generalize d (i - 1 - 1) = y
  generalize b i = c at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;>
    simp [h0, h1, h2, h3, h4, h5, Fin.sum_univ_six, Finset.card_filter] <;> ring

/-! ### Rotation numbers of colourings -/

/-- The difference of the heights of the two pigments. -/
def difference (b : Pair) : Level := fun i => b 0 i - b 1 i

/-- The rotation number of a colouring of a web, given by the pairs of its levels. -/
def pathTurn : List Pair → ℤ
  | a :: b :: s => rowTurn (difference a) (difference b) + pathTurn (b :: s)
  | _ => 0

theorem pathTurn_append (A : List Pair) (c : Pair) (B : List Pair) :
    pathTurn (A ++ c :: B) = pathTurn (A ++ [c]) + pathTurn (c :: B) := by
  induction A with
  | nil => simp [pathTurn]
  | cons a A ih =>
    cases A with
    | nil => simp [pathTurn]
    | cons b A =>
      simp only [List.cons_append, pathTurn] at ih ⊢
      rw [ih, add_assoc]

/-- The rotation number of a part of a colouring. -/
theorem pathTurn_context {m m' : List Pair} (h : m'.head? = m.head?)
    (h' : m'.getLast? = m.getLast?) (pre post : List Pair) :
    pathTurn (pre ++ m' ++ post) - pathTurn (pre ++ m ++ post) = pathTurn m' - pathTurn m := by
  have key : ∀ (s : List Pair) {c e}, s.head? = some c → s.getLast? = some e →
      pathTurn (pre ++ s ++ post) =
        pathTurn (pre ++ [c]) + pathTurn s + pathTurn (e :: post) := by
    intro s c e hc he
    obtain ⟨B, rfl⟩ := List.getLast?_eq_some_iff.1 he
    obtain ⟨s, hs⟩ := List.head?_eq_some_iff.1 hc
    rw [List.append_assoc, List.append_assoc, List.singleton_append]
    have : B ++ e :: post = c :: (s ++ post) := by
      rw [← List.cons_append, ← hs, List.append_assoc, List.singleton_append]
    rw [this, pathTurn_append, ← this, pathTurn_append B, add_assoc]
  cases m with
  | nil => simp_all
  | cons c s =>
    obtain ⟨e, he⟩ : ∃ e, (c :: s).getLast? = some e := ⟨_, List.getLast?_cons⟩
    rw [key _ (h.trans rfl) (h'.trans he), key _ rfl he]
    ring

/-! ### The exponents of elementary foams -/

/-- The heights of the pigments on the two sides of an edge: their differences are equal or
neighbours, and they are equal if and only if the label of the edge is even. -/
def Close (x y : Fin 2 → ℤ) : Prop :=
  (x 0 - x 1 - (y 0 - y 1)).natAbs ≤ 1 ∧ (Odd (∑ q, x q - ∑ q, y q) ↔ x 0 - x 1 ≠ y 0 - y 1)

theorem Close.symm {x y : Fin 2 → ℤ} (h : Close x y) : Close y x := by
  simp only [Close, Fin.sum_univ_two, Int.odd_iff] at *
  omega

theorem close_of_follows {x y : Fin 2 → ℤ}
    (h : ∀ p, Follows (x p - y p) (∑ q, x q - ∑ q, y q)) : Close x y := by
  have h₀ := h 0
  have h₁ := h 1
  simp only [Follows, Close, Fin.sum_univ_two, Int.odd_iff] at *
  rcases Int.lt_trichotomy (x 0 + x 1 - (y 0 + y 1)) 0 with hs | hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs] at h₀ h₁
    omega
  · omega
  · rw [Int.sign_eq_one_of_pos hs] at h₀ h₁
    omega

/-- The edges at a brick and the edges that reach it. -/
theorem close_ring {a b d : Pair} (ha : IsNext a b) (hb : IsNext b d) (hd : IsColouring d) (i : ℤ)
    (k : Fin 6) : Close (fun p => ring (a p) (b p) (d p) i k) (fun p => b p i) ∧
      Close (fun p => ring (a p) (b p) (d p) i k) (fun p => ring (a p) (b p) (d p) i (k - 1)) := by
  have up : ∀ {a b : Pair}, IsNext a b → ∀ j, Close (fun p => a p j) (fun p => b p j) :=
    fun h j => close_of_follows fun p => (h.2 p j).1
  have diag : ∀ {a b : Pair}, IsNext a b → ∀ j, Close (fun p => a p (j + 1)) (fun p => b p j) :=
    fun h j => close_of_follows fun p => (h.2 p j).2
  have diag' : ∀ {a b : Pair}, IsNext a b → ∀ j, Close (fun p => a p j) (fun p => b p (j - 1)) :=
    fun h j => by simpa using diag h (j - 1)
  have side : ∀ {b : Pair}, IsColouring b → ∀ j, Close (fun p => b p j) (fun p => b p (j - 1)) :=
    fun h j => close_of_follows fun p => h p j
  have side' : ∀ {b : Pair}, IsColouring b → ∀ j, Close (fun p => b p (j + 1)) (fun p => b p j) :=
    fun h j => by simpa using side h (j + 1)
  fin_cases k
  · exact ⟨up ha i, diag' ha i⟩
  · exact ⟨diag ha i, side' ha.1 i⟩
  · exact ⟨side' hb.1 i, (up ha (i + 1)).symm⟩
  · exact ⟨(up hb i).symm, (diag hb i).symm⟩
  · exact ⟨(diag' hb i).symm, (side hd i).symm⟩
  · exact ⟨(side hb.1 i).symm, up hb (i - 1)⟩

/-- The levels of a web differ in finitely many bricks, and so do the pigments on them. -/
theorem finite_difference {r : Row} {a b : Pair} (h : rowStep r a b) :
    {j | difference a j ≠ difference b j}.Finite :=
  r.hasFiniteSupport.subset fun j hj hr => hj (by
    have h₀ := (h.2.2 0 j).1
    have h₁ := (h.2.2 1 j).1
    rw [h.1 j, hr] at h₀ h₁
    simp only [Follows, add_zero, sub_self, Int.sign_zero, or_self] at h₀ h₁
    simp only [difference]
    omega)

theorem ring_difference (a b d : Pair) (i : ℤ) (k : Fin 6) :
    ring (a 0) (b 0) (d 0) i k - ring (a 1) (b 1) (d 1) i k =
      ring (difference a) (difference b) (difference d) i k := by
  fin_cases k <;> rfl

/-- The exponent of a membrane that changes the difference of the pigments. -/
theorem two_mul_neg_ringTurn {r' r : Row} {a b b' d : Pair} {i δ : ℤ} (hab : rowStep r' a b)
    (hbd : rowStep r b d) (hd : IsColouring d) (h₁ : IsNext a b') (h₂ : IsNext b' d)
    (hD : ∀ j, difference b' j = difference b j + if j = i then δ else 0) (hδ : δ = 1 ∨ δ = -1) :
    2 * -ringTurn (ring (difference a) (difference b) (difference d) i) (difference b i)
        (difference b' i) =
      ((Finset.univ.filter fun k => Odd (∑ p, ring (a p) (b p) (d p) i k -
        ∑ p, ring (a p) (b p) (d p) i (k - 1))).card / 2 : ℕ) - 1 +
          pathTurn [a, b, d] - pathTurn [a, b', d] := by
  have hr : ring (difference a) (difference b') (difference d) i =
      ring (difference a) (difference b) (difference d) i := by
    funext k
    fin_cases k <;> simp [ring, hD]
  have hodd : (Finset.univ.filter fun k => Odd (∑ p, ring (a p) (b p) (d p) i k -
        ∑ p, ring (a p) (b p) (d p) i (k - 1))) =
      Finset.univ.filter fun k => ring (difference a) (difference b) (difference d) i (k - 1) ≠
        ring (difference a) (difference b) (difference d) i k := by
    refine Finset.filter_congr fun k _ => ?_
    rw [(close_ring hab.2 hbd.2 hd i k).2.2, ring_difference, ring_difference, ne_comm]
  have hk : ∀ k,
      (ring (difference a) (difference b) (difference d) i k - difference b i).natAbs ≤ 1 ∧
      (ring (difference a) (difference b) (difference d) i k - difference b' i).natAbs ≤ 1 := by
    intro k
    have e := (close_ring hab.2 hbd.2 hd i k).1.1
    have e' := (close_ring h₁ h₂ hd i k).1.1
    rw [ring_difference] at e e'
    exact ⟨e, hr ▸ e'⟩
  have hi := hD i
  rw [if_pos rfl] at hi
  simp only [pathTurn, add_zero]
  rw [hodd, ringTurn]
  have fab := finite_difference hab
  have fbd := finite_difference hbd
  rcases hδ with rfl | rfl
  · rw [if_pos hi]
    have := rowTurn_raise fab fbd hD fun k => by
      have := hk k
      omega
    linarith
  · rw [if_neg (by omega)]
    have hne : ∀ j, j ≠ i → difference b' j = difference b j := fun j hj => by simp [hD, hj]
    have := rowTurn_raise (finite_ne_of_eq_off fab (fun _ _ => rfl) hne)
      (finite_ne_of_eq_off fbd hne fun _ _ => rfl) (b' := difference b) (i := i)
      (fun j => by rw [hD]; split_ifs <;> simp) fun k => by
        rw [hr]
        have := hk k
        omega
    rw [hr] at this
    linarith

/-- The combinations of colourings whose factors are monomials, of degree `e` less the rotation
number of the colouring. -/
def weighted (e : ℤ) : AddSubgroup (List Pair →₀ RatFunc ℚ) where
  carrier := {w | ∀ t, w t ∈ monomials (e - pathTurn t)}
  zero_mem' _ := zero_mem _
  add_mem' hv hw t := add_mem (hv t) (hw t)
  neg_mem' hw t := neg_mem (hw t)

theorem single_mem_weighted {e : ℤ} {s : List Pair} {f : RatFunc ℚ}
    (hf : f ∈ monomials (e - pathTurn s)) : single s f ∈ weighted e := by
  classical
  intro t
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hf
  · exact zero_mem _

/-- The weight of a membrane. -/
theorem weight_mem_monomials (a b b' d : Pair) (i : ℤ) : weight oppositeVars a b b' d i ∈
    monomials (2 * -ringTurn (ring (difference a) (difference b) (difference d) i) (difference b i)
      (difference b' i)) := by
  rw [← funext (ring_difference a b d i)]
  exact sub_zpow_mem_monomials _ _

/-- **The values of an elementary foam** are monomials; their exponents are given by the degree of
the foam and the rotation numbers of the colourings. -/
theorem value_mem_weighted {s t : List Row} (p : Piece s t) {h : Level} (hp : p.IsFoam h)
    {u : List Pair} (hu : IsPath fits rowStep (some h) s u) :
    value oppositeVars p u ∈ weighted (p.degree h + pathTurn u) := by
  classical
  obtain ⟨hc, e, he, hfit⟩ := hu
  have dots : ∀ (q : Fin 2 → Prop) [DecidablePred q],
      -∑ p, (if q p then 0 else oppositeVars p) ∈ monomials 2 := fun q _ => neg_mem (sum_mem
    fun p _ => by
      split_ifs
      · exact zero_mem _
      · exact oppositeVars_mem_monomials p)
  cases p with
  | sphere =>
    refine single_mem_weighted ?_
    rw [sq]
    simpa [Piece.degree] using
      mul_mem_monomials (oppositeVars_mem_monomials 0) (oppositeVars_mem_monomials 0)
  | dot i =>
    obtain ⟨b, rfl⟩ := hc
    refine single_mem_weighted ?_
    simpa [Piece.degree] using dots fun p => b p i = b p (i - 1)
  | rowDot r i t =>
    obtain ⟨a, b, _, rfl, h, b', hb'⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb'
    refine single_mem_weighted ?_
    simpa [Piece.degree] using dots fun p => a p (if t then i + 1 else i) = b p i
  | stretch =>
    obtain ⟨b, rfl⟩ := hc
    refine single_mem_weighted ?_
    simpa [Piece.degree, pathTurn, rowTurn, corner] using ratCast_mem_monomials 1
  | shrink =>
    obtain ⟨a, b, _, rfl, h, b', hb'⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb'
    obtain rfl := rowStep_zero h
    refine single_mem_weighted ?_
    simpa [Piece.degree, pathTurn, rowTurn, corner] using ratCast_mem_monomials 1
  | membrane r' r i c =>
    obtain ⟨a, b, _, rfl, hab, b₁, d, _, hb₁, hbd, d₁, hd₁⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb₁
    obtain ⟨rfl, rfl⟩ := List.cons.inj hd₁
    obtain rfl : d = e := by simpa using he
    obtain rfl := Option.some.inj hfit.1
    have hring : ring (fun j => ∑ p, d p j + r j + r' j) (fun j => ∑ p, d p j + r j)
        (fun j => ∑ p, d p j) i = fun k => ∑ p, ring (a p) (b p) (d p) i k := funext fun k => by
      simp only [← hbd.1, ← hab.1]
      fin_cases k <;> rfl
    refine sum_mem fun S _ => ?_
    split_ifs with hS
    · obtain ⟨hcard, h₁, h₂⟩ := hS
      refine single_mem_weighted ?_
      have hD : ∀ j, difference (raise b i c.sign S) j = difference b j + if j = i then
          (if 0 ∈ S then c.sign else 0) - (if 1 ∈ S then c.sign else 0) else 0 := fun j => by
        simp only [difference, raise]
        by_cases hj : j = i <;> simp [hj]
        ring
      convert weight_mem_monomials a b (raise b i c.sign S) d i using 2
      simp only [Piece.degree, hring]
      rcases hp.2.2 with hc | hc
      · rw [if_pos hc]
        refine (two_mul_neg_ringTurn hab hbd hfit.2.1 h₁ h₂ hD ?_).symm
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (hcard.trans hc)
        rcases Int.natAbs_eq_iff.1 hc with rfl | rfl <;> fin_cases p <;> simp
      · obtain rfl := (Finset.card_eq_iff_eq_univ S).1 (hcard.trans hc)
        have : difference (raise b i c.sign Finset.univ) = difference b := by
          funext j
          simp [hD]
        simp [this, hc, pathTurn, ringTurn]
    · exact zero_mem _

/-! ### Combinations of foams -/

variable {z : Option Level} {u v : List Row} {σ : Cell}

theorem evaluation_ι {K : Type*} [Field K] (x : Fin 2 → K) (l : Layer Row Gen) :
    evaluation x (FreeAlgebra.ι ℤ l) =
      labelOp (fun g : Gen => value x g.1.2.2.2) l.1.length l.2.2.length l.2.1 :=
  pathOp_ι _ l

/-- The values of a placed elementary foam. -/
theorem evaluation_ι_mem_weighted {l : Layer Row Gen} (h : l.2.1.reg = wordAct Row.act l.2.2 z)
    {s : List Pair} (hs : IsPath fits rowStep z (l.1 ++ l.2.1.dom ++ l.2.2) s) :
    evaluation oppositeVars (FreeAlgebra.ι ℤ l) (single s 1) ∈
      weighted (l.2.1.degree + pathTurn s) := by
  obtain ⟨pre, m, post, rfl, hpre, hpost, hm, -⟩ := hs.exists_context fun _ _ _ _ => fits_act
  rw [← h] at hm
  rw [evaluation_ι, labelOp_single_context _ _ hpre hpost]
  have hinj : Function.Injective fun m => pre ++ m ++ post := fun _ _ e =>
    List.append_cancel_left (List.append_cancel_right e)
  intro t
  change Finsupp.mapDomain _ _ _ ∈ _
  by_cases ht : ∃ m', pre ++ m' ++ post = t
  · obtain ⟨m', rfl⟩ := ht
    rw [Finsupp.mapDomain_apply hinj]
    by_cases h0 : value oppositeVars l.2.1.1.2.2.2 m m' = 0
    · exact h0 ▸ zero_mem _
    · obtain ⟨-, h₁, h₂⟩ := value_mem oppositeVars _ hm (Finsupp.mem_support_iff.2 h0)
      convert value_mem_weighted _ l.2.1.2 hm m' using 2
      change l.2.1.degree + _ - _ = l.2.1.degree + _ - _
      linarith [pathTurn_context h₁ h₂ pre post]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨m', e⟩ => ht ⟨m', e⟩]
    exact zero_mem _

/-- The values of a diagram of elementary foams. -/
theorem evaluation_mem_weighted {d : List (Layer Row Gen)}
    (hd : IsDiag Row.act Gen.reg Gen.dom Gen.cod z u v d) {e : ℤ} {w : List Pair →₀ RatFunc ℚ}
    (hw : w ∈ Finsupp.supported (RatFunc ℚ) (RatFunc ℚ) {s | IsPath fits rowStep z u s})
    (h : w ∈ weighted e) : evaluation oppositeVars (d.map (FreeAlgebra.ι ℤ)).prod w ∈
      weighted (e + layersDeg Gen.degree d) := by
  induction d generalizing u w e with
  | nil => simpa [evaluation] using h
  | cons l d ih =>
    obtain ⟨h₁, h₂, rfl, h₄⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, evaluation_mul, LinearMap.comp_apply, layersDeg_cons,
      ← add_assoc]
    refine ih h₄ (evaluation_mem_paths oppositeVars (ι_mem_cells (isDiag_cons_iff.2
      ⟨h₁, h₂, rfl, isDiag_nil_iff.2 rfl⟩)) hw) ?_
    have : w = ∑ s ∈ w.support, w s • single s 1 := by
      simpa [Finsupp.sum] using w.sum_single.symm
    rw [this, map_sum]
    refine sum_mem fun s hs t => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    convert mul_mem_monomials (h s) (evaluation_ι_mem_weighted h₁ (hw hs) t) using 2
    ring

/-- **A combination of foams is a relation** if and only if it evaluates to zero on every colouring
of its lower web. -/
theorem mem_ideal_iff_evaluation (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v) :
    σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z u v ↔
      ∀ s, IsPath fits rowStep z u s → evaluation oppositeVars σ (single s 1) = 0 := by
  refine ⟨fun h s hs => evaluation_eq_zero oppositeVars ?_ h hs, fun h => ?_⟩
  · rintro z u v ρ (⟨σ, -, -, h, rfl⟩ | ⟨h, -⟩)
    · rwa [toRing_int]
    · exact h.elim
  let B (n : ℤ) : Submodule ℤ Cell := Submodule.span ℤ {m | ∃ d,
    IsDiag Row.act Gen.reg Gen.dom Gen.cod z u v d ∧ layersDeg Gen.degree d = n ∧
      m = (d.map (FreeAlgebra.ι ℤ)).prod}
  have key : ∀ n, ∀ m ∈ B n, ∀ s, IsPath fits rowStep z u s →
      evaluation oppositeVars m (single s 1) ∈ weighted (pathTurn s + n) := by
    intro n m hm s hs
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl, rfl⟩ := hm
      exact evaluation_mem_weighted hd (Finsupp.single_mem_supported _ 1 hs)
        (single_mem_weighted (by simpa using ratCast_mem_monomials 1))
    | zero =>
      rw [evaluation, map_zero]
      exact zero_mem _
    | add m m' _ _ h h' =>
      rw [evaluation, map_add]
      exact add_mem h h'
    | smul c m _ h =>
      rw [evaluation, map_zsmul]
      exact zsmul_mem h c
  have hB : cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v ≤ ⨆ n, B n := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨d, hd, rfl, rfl⟩)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hB hσ)
  refine sum_mem fun n hn => (mem_ideal_iff
    (Submodule.span_mono (by rintro _ ⟨d, hd, -, e⟩; exact ⟨d, hd, e⟩) (hf n))
    (Submodule.span_mono (by rintro _ ⟨d, -, e⟩; exact ⟨d, e⟩) (hf n))).2 fun s hs => ?_
  ext t
  refine eq_zero_of_sum_monomials (c := pathTurn s - pathTurn t)
    (f := fun n => evaluation oppositeVars (f n) (single s 1) t) (fun n _ => ?_) ?_ hn
  · convert key n _ (hf n) s hs t using 2
    ring
  · have := DFunLike.congr_fun (h s hs) t
    simpa [evaluation, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] using this

end FoamCat.Sl2.AllWebs
