/-
A cube of resolutions deformed by reverse edge maps: its square, and a change of crossing.
-/
import Canon.Lemmas.Khovanov.ReverseEdge
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The deformed cube of resolutions

Setting of `Canon/Lemmas/Khovanov/ReverseEdge.lean`.  For a commutative ring `R` and a number
`a c` at every crossing `c` the deformed incidence matrix is the sum over the crossings of the
edge map plus `a c` times the reverse edge map, both with the sign of the edge.

## Main results

* `KhovanovB.CubeCommutes.deformedMatrix_mul_self_apply`: the square of the deformed matrix is
  diagonal in the states, and there it is the sum over the crossings of `a c` times the
  multiplication by the variables of the two strands.
* `KhovanovB.CubeCommutes.changeFactor_mul_deformedMatrix`: after rescaling, the deformed matrix
  of the cube flipped at one crossing `i` is that of the cube, for the same numbers `a`.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R]

/-- The sign of an edge does not depend on the smoothing at the crossing of the edge. -/
theorem edgeSign_update_self (s : Fin n → Bool) (c : Fin n) (v : Bool) :
    edgeSign (update s c v) c = edgeSign s c := by
  unfold edgeSign
  congr 2
  refine Finset.filter_congr fun k _ => and_congr_right fun hk => ?_
  rw [update_of_ne hk.ne]

/-- The square of the sign of an edge is `1`. -/
theorem edgeSign_mul_edgeSign (s : Fin n → Bool) (c : Fin n) : edgeSign s c * edgeSign s c = 1 := by
  rw [edgeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Flipping one crossing `k` changes the signs of the edges at the crossings after `k`. -/
theorem edgeSign_flip (s : Fin n → Bool) (k c : Fin n) :
    edgeSign (update s k (!s k)) c = if k < c then -edgeSign s c else edgeSign s c := by
  cases h : s k
  · exact edgeSign_update s k c h
  · have hu : update (update s k false) k true = s := by rw [update_idem, ← h, update_eq_self]
    have h' := edgeSign_update (update s k false) k c (update_self _ _ _)
    rw [hu] at h'
    rw [Bool.not_true, h']
    split_ifs <;> simp

/-- The signs of the two ways around a square are opposite, in whatever direction its edges are
followed. -/
theorem edgeSign_flip_antisymm (s : Fin n → Bool) {c c' : Fin n} (hne : c ≠ c') :
    edgeSign s c * edgeSign (update s c (!s c)) c' =
      -(edgeSign s c' * edgeSign (update s c' (!s c')) c) := by
  rw [edgeSign_flip s c c', edgeSign_flip s c' c]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt_of_gt h)]; ring
  · rw [if_neg (not_lt_of_gt h), if_pos h]; ring

/-- The edge map at `c` plus `a c` times the reverse edge map at `c`, without signs. -/
def deformedEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (a : Fin n → R) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) : R :=
  (edgeEntry circleOf p q mulCoeff comulCoeff c x y : R) +
    a c * (reverseEntry circleOf p q mulCoeff comulCoeff c x y : R)

/-- The incidence matrix of the cube deformed by the reverse edge maps with the coefficients
`a`. -/
def deformedMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (a : Fin n → R) :
    Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) R :=
  Matrix.of fun x y => ∑ c, (edgeSign x.1 c : R) * deformedEntry circleOf p q a c x y

/-- The entries of the deformed matrix. -/
theorem deformedMatrix_apply (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (a : Fin n → R)
    (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    deformedMatrix circleOf p q a x y =
      ∑ c, (edgeSign x.1 c : R) * deformedEntry circleOf p q a c x y :=
  rfl

/-- A deformed edge map changes the state at its crossing and nowhere else. -/
theorem deformedEntry_ne_zero_state {circleOf : ∀ s, X → Circ s} {p q : Fin n → X} {a : Fin n → R}
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : deformedEntry circleOf p q a c x y ≠ 0) : y.1 = update x.1 c (!x.1 c) := by
  by_contra hy
  have h1 : edgeEntry circleOf p q mulCoeff comulCoeff c x y = 0 :=
    of_not_not fun h' => hy (edgeEntry_ne_zero_state h')
  have h2 : reverseEntry circleOf p q mulCoeff comulCoeff c x y = 0 :=
    of_not_not fun h' => hy (reverseEntry_ne_zero_state h')
  exact h (by simp [deformedEntry, h1, h2])

/-- The sum over the middle states of the products of two deformed edge maps has no term unless
the last state is the first with both crossings flipped. -/
theorem deformedEntry_mul_eq_zero {circleOf : ∀ s, X → Circ s} {p q : Fin n → X} {a : Fin n → R}
    {c c' : Fin n} {x y z : Σ s : Fin n → Bool, Circ s → Bool}
    (h : z.1 ≠ update (update x.1 c (!x.1 c)) c' (!update x.1 c (!x.1 c) c')) :
    deformedEntry circleOf p q a c x y * deformedEntry circleOf p q a c' y z = 0 := by
  by_contra h0
  have h1 := deformedEntry_ne_zero_state (left_ne_zero_of_mul h0)
  have h2 := deformedEntry_ne_zero_state (right_ne_zero_of_mul h0)
  exact h (by rw [h2, h1])

variable [DecidableEq X] [∀ s, Fintype (Circ s)] {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}

/-- The deformed edge maps at two different crossings commute. -/
theorem sum_deformedEntry_mul_comm (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (a : Fin n → R) {c c' : Fin n} (hne : c ≠ c') (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y, deformedEntry circleOf p q a c x y * deformedEntry circleOf p q a c' y z =
      ∑ y, deformedEntry circleOf p q a c' x y * deformedEntry circleOf p q a c y z := by
  have h1 := congrArg (Int.cast : ℤ → R)
    (sum_edgeEntry_mul_edgeEntry_comm circleOf p q hsurj hMS hne x z)
  have h2 := congrArg (Int.cast : ℤ → R)
    (sum_edgeEntry_mul_reverseEntry_comm hsurj hMS hne x z)
  have h3 := congrArg (Int.cast : ℤ → R)
    (sum_edgeEntry_mul_reverseEntry_comm hsurj hMS hne.symm x z)
  have h4 := congrArg (Int.cast : ℤ → R)
    (sum_reverseEntry_mul_reverseEntry_comm hsurj hMS hne x z)
  push_cast at h1 h2 h3 h4
  -- expand both sides bilinearly
  have key : ∀ {α β : R} {A B A' B' : (Σ s : Fin n → Bool, Circ s → Bool) → R},
      ∑ y, (A y + α * B y) * (A' y + β * B' y) = (∑ y, A y * A' y) + β * (∑ y, A y * B' y) +
        α * (∑ y, B y * A' y) + α * β * ∑ y, B y * B' y := by
    intro α β A B A' B'
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [deformedEntry, key]
  linear_combination h1 + a c' * h2 - a c * h3 + a c * a c' * h4

/-- A deformed edge map followed by itself multiplies by `a c` times the variables of the two
strands. -/
theorem sum_deformedEntry_mul_self (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (a : Fin n → R) (c : Fin n) (s : Fin n → Bool) (ℓ ℓ'' : Circ s → Bool) :
    ∑ y, deformedEntry circleOf p q a c ⟨s, ℓ⟩ y * deformedEntry circleOf p q a c y ⟨s, ℓ''⟩ =
      a c * ((pointCoeff (circleOf s) (p c) ℓ ℓ'' + pointCoeff (circleOf s) (q c) ℓ ℓ'' : ℤ) :
        R) := by
  rw [← sum_edgeEntry_mul_reverseEntry_self hsurj hMS c s ℓ ℓ'', Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  -- two edges at one crossing, or two reverse edges, do not compose
  have hEE : edgeEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
      edgeEntry circleOf p q mulCoeff comulCoeff c y ⟨s, ℓ''⟩ = 0 := by
    by_contra h
    exact (edgeEntry_mul_edgeEntry_ne_zero circleOf p q _ _ h).2.2.1 rfl
  have hRR : reverseEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
      reverseEntry circleOf p q mulCoeff comulCoeff c y ⟨s, ℓ''⟩ = 0 := by
    unfold reverseEntry
    split_ifs with h1 h2 <;> try simp only [mul_zero, zero_mul]
    exact absurd h2.1 (by rw [h1.2, update_self]; exact Bool.false_ne_true)
  have hEE' := congrArg (Int.cast : ℤ → R) hEE
  have hRR' := congrArg (Int.cast : ℤ → R) hRR
  push_cast at hEE' hRR'
  simp only [deformedEntry]
  push_cast
  linear_combination hEE' + a c * a c * hRR'

/-- **The square of the deformed matrix.**  Between enhanced states over one state it is the sum
over the crossings of `a c` times the multiplication by the variables of the two strands at `c`;
between enhanced states over different states it is zero. -/
theorem deformedMatrix_mul_self_apply (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (a : Fin n → R) (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    (deformedMatrix circleOf p q a * deformedMatrix circleOf p q a) x z =
      ∑ c, ∑ y, deformedEntry circleOf p q a c x y * deformedEntry circleOf p q a c y z := by
  set T : Fin n → Fin n → R := fun c c' =>
    ∑ y, deformedEntry circleOf p q a c x y * deformedEntry circleOf p q a c' y z with hT
  set W : Fin n → Fin n → R := fun c c' =>
    ((edgeSign x.1 c * edgeSign (update x.1 c (!x.1 c)) c' : ℤ) : R) * T c c' with hW
  have step : (deformedMatrix circleOf p q a * deformedMatrix circleOf p q a) x z =
      ∑ c, ∑ c', W c c' := by
    rw [Matrix.mul_apply]
    simp only [deformedMatrix_apply, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [hW, hT]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : deformedEntry circleOf p q a c x y = 0
    · simp [h]
    · rw [deformedEntry_ne_zero_state h]
      push_cast
      exact mul_mul_mul_comm _ _ _ _
  have hdiag : ∀ c, W c c = T c c := fun c => by
    rw [hW]
    simp only [edgeSign_update_self, edgeSign_mul_edgeSign, Int.cast_one, one_mul]
  rw [step, ← Finset.sum_product', show (∑ c, T c c) = ∑ c, W c c from
    Finset.sum_congr rfl fun c _ => (hdiag c).symm,
    ← Finset.sum_filter_add_sum_filter_not _ (fun cc : Fin n × Fin n => cc.1 = cc.2)]
  -- the terms at two different crossings cancel in pairs
  have hoff : ∑ cc ∈ (univ ×ˢ univ).filter (fun cc : Fin n × Fin n => ¬ cc.1 = cc.2),
      W cc.1 cc.2 = 0 := by
    refine Finset.sum_involution (fun cc _ => (cc.2, cc.1)) (fun cc hcc => ?_) (fun cc hcc _ => ?_)
      (fun cc hcc => ?_) fun cc _ => rfl
    · have hne : cc.1 ≠ cc.2 := (Finset.mem_filter.1 hcc).2
      have hTT : T cc.1 cc.2 = T cc.2 cc.1 := sum_deformedEntry_mul_comm hsurj hMS a hne x z
      simp only [hW, hTT, edgeSign_flip_antisymm x.1 hne]
      push_cast
      exact add_eq_zero_iff_eq_neg.2 (neg_mul _ _)
    · exact fun h => (Finset.mem_filter.1 hcc).2 (congrArg Prod.fst h).symm
    · simpa [eq_comm] using (Finset.mem_filter.1 hcc).2
  rw [hoff, add_zero]
  exact Finset.sum_bij (fun cc _ => cc.1) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => Prod.ext h
      (((Finset.mem_filter.1 ha).2.symm.trans h).trans (Finset.mem_filter.1 hb).2))
    (fun c _ => ⟨(c, c), by simp, rfl⟩)
    fun cc hcc => by rw [(Finset.mem_filter.1 hcc).2]

/-- If at every state the sum over the crossings of `a c` times the multiplication by the
variables of the two strands vanishes, the deformed matrix squares to zero. -/
theorem deformedMatrix_mul_self (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (a : Fin n → R)
    (ha : ∀ (s : Fin n → Bool) (ℓ ℓ'' : Circ s → Bool), ∑ c, a c *
      ((pointCoeff (circleOf s) (p c) ℓ ℓ'' + pointCoeff (circleOf s) (q c) ℓ ℓ'' : ℤ) : R) = 0) :
    deformedMatrix circleOf p q a * deformedMatrix circleOf p q a = 0 := by
  refine Matrix.ext fun x z => ?_
  rw [deformedMatrix_mul_self_apply hsurj hMS, Matrix.zero_apply]
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ''⟩ := z
  by_cases h : t = s
  · subst h
    simp only [sum_deformedEntry_mul_self hsurj hMS]
    exact ha t ℓ ℓ''
  · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun y _ =>
      deformedEntry_mul_eq_zero ?_
    simpa using h

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- The factor by which the basis vector of a state is rescaled when the crossing `i` is changed:
a sign, and the coefficient `a i` over the 1-smoothing of `i`. -/
def changeFactor (a : Fin n → R) (i : Fin n) (s : Fin n → Bool) : R :=
  (-1) ^ (univ.filter fun k => i < k ∧ s k = true).card * if s i then a i else 1

omit [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- The factor `changeFactor` along an edge that does not change `i`. -/
theorem changeFactor_flip_of_ne (a : Fin n → R) {i c : Fin n} (hne : c ≠ i) (s : Fin n → Bool) :
    changeFactor a i (update s c (!s c)) =
      if i < c then -changeFactor a i s else changeFactor a i s := by
  have key : ∀ (v : Fin n → Bool), v c = false →
      ((-1) ^ (univ.filter fun k => i < k ∧ update v c true k = true).card : R) =
        if i < c then -(-1) ^ (univ.filter fun k => i < k ∧ v k = true).card
        else (-1) ^ (univ.filter fun k => i < k ∧ v k = true).card := by
    intro v hv
    by_cases h : i < c
    · have : (univ.filter fun k => i < k ∧ update v c true k = true) =
          insert c (univ.filter fun k => i < k ∧ v k = true) := by
        ext k
        by_cases hk : k = c
        · subst hk; simp [h]
        · simp [hk]
      rw [if_pos h, this, card_insert_of_notMem (by simp [hv]), pow_succ]
      ring
    · rw [if_neg h]
      congr 2
      refine Finset.filter_congr fun k _ => and_congr_right fun hk => ?_
      rw [update_of_ne fun e : k = c => h (by rw [← e]; exact hk)]
  unfold changeFactor
  rw [update_of_ne hne.symm]
  cases hs : s c
  · rw [Bool.not_false, key s hs]
    split_ifs <;> ring
  · have h1 := key (update s c false) (update_self _ _ _)
    rw [update_idem, ← hs, update_eq_self, hs] at h1
    rw [Bool.not_true, h1]
    split_ifs <;> ring

omit [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- **A change of crossing.**  Let `b` mark the crossing `i` alone.  Rescaled by `changeFactor`,
the deformed matrix of the cube flipped at `i` is the deformed matrix of the cube, with the same
coefficients `a`. -/
theorem changeFactor_mul_deformedMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (a : Fin n → R) {i : Fin n} {b : Fin n → Bool} (hb : ∀ k, b k = decide (k = i))
    (x y : Σ s : Fin n → Bool, Circ (flipState b s) → Bool) :
    changeFactor a i (flipGen b x).1 *
        deformedMatrix (fun s => circleOf (flipState b s)) p q a x y =
      deformedMatrix circleOf p q a (flipGen b x) (flipGen b y) *
        changeFactor a i (flipGen b y).1 := by
  have hR : ∀ c, reverseEntry (fun s => circleOf (flipState b s)) p q mulCoeff comulCoeff c x y =
      if b c then edgeEntry circleOf p q mulCoeff comulCoeff c (flipGen b x) (flipGen b y)
      else reverseEntry circleOf p q mulCoeff comulCoeff c (flipGen b x) (flipGen b y) := by
    intro c
    have hs : flipState b x.1 c = xor (x.1 c) (b c) := rfl
    have hiff : y.1 = update x.1 c false ↔
        flipState b y.1 = update (flipState b x.1) c (xor false (b c)) := by
      rw [← flipState_update, (flipState b).apply_eq_iff_eq]
    cases hc : b c <;> rw [hc] at hs hiff <;>
      simp only [Bool.false_eq_true, if_false, if_true, flipGen, Equiv.sigmaCongrLeft_apply,
        edgeEntry, reverseEntry, hs, Bool.xor_false, Bool.xor_true, Bool.not_eq_false'] <;>
      exact if_congr (and_congr_right fun _ => hiff) rfl rfl
  have hx : x.1 = update (flipGen b x).1 i (!(flipGen b x).1 i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [flipGen, flipState_apply, hb]
    · simp [flipGen, flipState_apply, hb, hk]
  rw [deformedMatrix_apply, deformedMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hE := edgeEntry_flip circleOf p q mulCoeff comulCoeff b c x y
  replace hR := hR c
  rw [hx]
  generalize flipGen b x = x' at *
  generalize flipGen b y = y' at *
  by_cases hci : c = i
  · subst hci
    rw [hb c, decide_eq_true rfl, if_pos rfl] at hE hR
    rw [edgeSign_update_self, deformedEntry, deformedEntry, hE, hR]
    -- at the crossing itself the factor exchanges the edge and its reverse
    have hf : ∀ v, changeFactor a c (update x'.1 c v) =
        (-1) ^ (univ.filter fun k => c < k ∧ x'.1 k = true).card * if v then a c else 1 := by
      intro v
      unfold changeFactor
      rw [update_self]
      congr 3
      refine Finset.filter_congr fun k _ => and_congr_right fun hk => ?_
      rw [update_of_ne hk.ne']
    have hs : changeFactor a c x'.1 = (-1) ^ (univ.filter fun k => c < k ∧ x'.1 k = true).card *
        if x'.1 c then a c else 1 := rfl
    unfold edgeEntry reverseEntry
    by_cases h1 : x'.1 c = false ∧ y'.1 = update x'.1 c true
    · have hy : changeFactor a c y'.1 =
          (-1) ^ (univ.filter fun k => c < k ∧ x'.1 k = true).card * if true then a c else 1 :=
        (congrArg (changeFactor a c) h1.2).trans (hf true)
      rw [if_pos h1, if_neg (by simp [h1.1]), hy, hs, h1.1]
      simp
      ring
    · by_cases h2 : x'.1 c = true ∧ y'.1 = update x'.1 c false
      · have hy : changeFactor a c y'.1 =
            (-1) ^ (univ.filter fun k => c < k ∧ x'.1 k = true).card * if false then a c else 1 :=
          (congrArg (changeFactor a c) h2.2).trans (hf false)
        rw [if_neg h1, if_pos h2, hy, hs, h2.1]
        simp
        ring
      · rw [if_neg h1, if_neg h2]
        simp
  · rw [hb c, decide_eq_false hci, if_neg Bool.false_ne_true] at hE hR
    rw [deformedEntry, hE, hR, ← deformedEntry]
    by_cases h : deformedEntry circleOf p q a c x' y' = 0
    · simp [h]
    · rw [deformedEntry_ne_zero_state h, changeFactor_flip_of_ne a hci, edgeSign_flip]
      split_ifs <;> push_cast <;> ring

end CubeCommutes

end KhovanovB
