/-
Spin correlations of the random-bond Ising model on the Nishimori line.
-/
import Canon.Lemmas.FurtherNotions.ToricCode.FaceSets

/-!
# Spin correlations on the Nishimori line

For the square lattice on the torus with bonds that are negative with probability `p`, on the
Nishimori line, this file bounds the disorder average of the correlation of two spins on the faces.
It is the average of a square (Nishimori's identity), so noisy bonds may be compared with erased
ones, and the correlations from one face add up to at most `5` for `1 / 4 ≤ p ≤ 1 / 2`.  For
`p ≤ 1 / 256` a Peierls count of the closed trails in the boundary between two configurations keeps
the average over all pairs of faces above a positive constant on large tori.

## Main definitions

* `FurtherNotions.ToricCode.meanCorrelation`: the averaged correlation of the spins at two faces.

## Main results

* `FurtherNotions.ToricCode.card_mul_meanCorrelation`: Nishimori's identity.
* `FurtherNotions.ToricCode.sum_meanCorrelation_le`: the bound from above.
* `FurtherNotions.ToricCode.le_sum_meanCorrelation`: the bound from below.
-/

open Finset EdgeTrail TorusChain

namespace FurtherNotions.ToricCode

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The sum over the configurations of the spins on the faces, `chainProb p (z + faceBoundary x)`
being the weight of the configuration `x` for the bonds `z`, of the product of the spins at `f` and
`g`. -/
noncomputable def spinSum (p : ℝ) (f g : Site L) (z : Edge L → ZMod 2) : ℝ :=
  ∑ x : Site L → ZMod 2, chainProb p (z + faceBoundary x) * spin (x f + x g)

/-- The correlation of the spins at `f` and `g`, averaged over independent bonds that are negative
with probability `p`. -/
noncomputable def meanCorrelation (p : ℝ) (f g : Site L) : ℝ :=
  ∑ z : Edge L → ZMod 2, chainProb p z * (spinSum p f g z / classWeight p z)

/-- Spins are multiplicative. -/
theorem spin_add (a b : ZMod 2) : spin (a + b) = spin a * spin b := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl
  · simp [spin]
  · rw [spin_add_one]
    simp [spin]

/-- Reversing the bonds around a set of faces reverses the spins in it. -/
theorem spinSum_add (f g : Site L) (z : Edge L → ZMod 2) (y : Site L → ZMod 2) :
    spinSum p f g (z + faceBoundary y) = spin (y f + y g) * spinSum p f g z := by
  rw [spinSum, spinSum, mul_sum, ← Equiv.sum_comp (Equiv.addLeft y)]
  refine sum_congr rfl fun x _ => ?_
  change chainProb p (z + faceBoundary y + faceBoundary (y + x)) *
    spin (y f + x f + (y g + x g)) = _
  rw [faceBoundary_add, add_assoc, ← add_assoc (faceBoundary y), ZModModule.add_self, zero_add,
    show y f + x f + (y g + x g) = y f + y g + (x f + x g) by ring, spin_add (y f + y g)]
  ring

/-- **Nishimori's identity for two spins**: the averaged correlation is the average of its square,
here with the weights of the classes of bonds. -/
theorem card_mul_meanCorrelation (f g : Site L) :
    (Fintype.card (Site L → ZMod 2) : ℝ) * meanCorrelation p f g =
      ∑ z : Edge L → ZMod 2, spinSum p f g z ^ 2 / classWeight p z := by
  have h : ∀ y : Site L → ZMod 2, meanCorrelation p f g = ∑ z : Edge L → ZMod 2,
      chainProb p (z + faceBoundary y) * spin (y f + y g) *
        (spinSum p f g z / classWeight p z) := fun y => by
    rw [meanCorrelation, ← Equiv.sum_comp (Equiv.addRight (faceBoundary y))]
    refine sum_congr rfl fun z _ => ?_
    rw [Equiv.coe_addRight, spinSum_add, classWeight_add_faceBoundary]
    ring
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const, sum_congr rfl fun y _ => h y, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul]
  change spinSum p f g z * _ = _
  ring

/-- **Bound by trails.**  For `p ≤ 1 / 2` the averaged correlation of two spins is at most the sum
over the trails of bonds between them, each bond counting `(1 - 2 * p) ^ 2`. -/
theorem meanCorrelation_le (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (f g : Site L) :
    meanCorrelation p f g ≤
      ∑ q ∈ trails (fun e : Edge L => e.1) (fun e => e.1 - ![(0, 1), (1, 0)] e.2) f g,
        ((1 - 2 * p) ^ 2) ^ q.length := by
  have hcard : (0 : ℝ) < Fintype.card (Site L → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hcard
  rw [card_mul_meanCorrelation]
  refine le_trans (le_of_eq ?_) ((sum_score_le (s := fun e : Edge L => e.1)
    (t := fun e => e.1 - ![(0, 1), (1, 0)] e.2) h0 h1 (u := f) (v := g) (O := ∅) (ν := fun _ => 1)
    (fun q hq hw => ⟨q, mem_trails.2 ⟨hq, hw⟩, fun _ => List.mem_toFinset.1⟩)
    (fun _ => zero_le_one) fun _ _ _ _ => rfl).trans_eq ?_)
  · simp only [one_mul, spinSum, classWeight, chainProb_eq_prod]
    rfl
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    refine congrArg _ (sum_congr rfl fun q hq => ?_)
    rw [sdiff_empty, List.toFinset_card_of_nodup (mem_trails.1 hq).1]

/-- **The correlations from one face add up to at most `5`** for `1 / 4 ≤ p ≤ 1 / 2`. -/
theorem sum_meanCorrelation_le (h0 : 1 / 4 ≤ p) (h1 : p ≤ 1 / 2) (f : Site L) :
    ∑ g, meanCorrelation p f g ≤ 5 := by
  have hr : (1 - 2 * p) ^ 2 ≤ 1 / 4 := by nlinarith
  have hD : ∀ v : Site L, #{e : Edge L | e.1 = v ∨ e.1 - ![(0, 1), (1, 0)] e.2 = v} ≤ 3 + 1 :=
    fun v => by
      refine (card_le_card (t := {(v, 0), (v, 1), (v + (0, 1), 0), (v + (1, 0), 1)}) ?_).trans
        card_le_four
      rintro ⟨u, b⟩ hu
      simp only [mem_filter, mem_univ, true_and] at hu
      simp only [mem_insert, mem_singleton, Prod.ext_iff (x := (u, b))]
      rcases hu with rfl | hu
      · rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl <;> simp
      · rw [sub_eq_iff_eq_add] at hu
        rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl <;> simp [hu]
  refine (sum_le_sum fun g _ => meanCorrelation_le (by linarith) h1 f g).trans
    ((sum_trails_le hD (sq_nonneg _) (by push_cast; linarith) f).trans ?_)
  push_cast
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  linarith

/-! ### Two configurations -/

/-- The probability of the bonds `z` together with the configuration `x` of the spins. -/
noncomputable def joint (p : ℝ) (z : Edge L → ZMod 2) (x : Site L → ZMod 2) : ℝ :=
  chainProb p z * chainProb p (z + faceBoundary x) / classWeight p z

/-- Probabilities are not negative. -/
theorem joint_nonneg (h0 : 0 < p) (h1 : p < 1) (z : Edge L → ZMod 2) (x : Site L → ZMod 2) :
    0 ≤ joint p z x :=
  div_nonneg (mul_nonneg (chainWeight_nonneg h0.le h1.le _) (chainWeight_nonneg h0.le h1.le _))
    (classWeight_pos h0 h1 z).le

/-- The bonds and the configuration can be exchanged. -/
theorem joint_add (z : Edge L → ZMod 2) (x : Site L → ZMod 2) :
    joint p (z + faceBoundary x) x = joint p z x := by
  rw [joint, joint, add_assoc, ZModModule.add_self, add_zero, classWeight_add_faceBoundary,
    mul_comm (chainProb p z)]

/-- Summing over the configurations gives the probability of the bonds. -/
theorem sum_joint (h0 : 0 < p) (h1 : p < 1) (z : Edge L → ZMod 2) :
    ∑ x, joint p z x = chainProb p z := by
  simp only [joint]
  rw [← sum_div, ← mul_sum]
  exact mul_div_cancel_right₀ _ (classWeight_pos h0 h1 z).ne'

/-- All probabilities add up to one. -/
theorem sum_chainProb (p : ℝ) : ∑ z : Edge L → ZMod 2, chainProb p z = 1 :=
  (Equiv.sum_comp ⟨support, chain, chain_support, support_chain⟩ (chainWeight p)).trans
    (sum_chainWeight p)

/-- The probability that at least half of the bonds of a set of `n` bonds are negative is at most
`(2 * √p) ^ n`. -/
theorem sum_chainProb_half_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (Q : Finset (Edge L)) :
    ∑ z : Edge L → ZMod 2 with Q.card ≤ 2 * #(Q ∩ support z), chainProb p z ≤
      (2 * Real.sqrt p) ^ Q.card := by
  have hw := chainWeight_nonneg (ι := Edge L) h0 h1
  have h2 : ∑ z : Edge L → ZMod 2 with Q.card ≤ 2 * #(Q ∩ support z), chainProb p z =
      ∑ E : Finset (Edge L) with Q.card ≤ 2 * #(Q ∩ E), chainWeight p E := by
    rw [sum_filter, sum_filter]
    exact Equiv.sum_comp ⟨support, chain, chain_support, support_chain⟩
      fun E => if Q.card ≤ 2 * #(Q ∩ E) then chainWeight p E else 0
  have hsub : (univ.filter fun E : Finset (Edge L) => Q.card ≤ 2 * #(Q ∩ E)) ⊆
      (Q.powerset.filter fun A => Q.card ≤ 2 * A.card).biUnion fun A =>
        univ.filter fun E => A ⊆ E := fun E hE =>
    mem_biUnion.2 ⟨Q ∩ E, mem_filter.2 ⟨mem_powerset.2 inter_subset_left, (mem_filter.1 hE).2⟩,
      mem_filter.2 ⟨mem_univ _, inter_subset_right⟩⟩
  rw [h2]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun E _ _ => hw E).trans
    ((sum_biUnion_le_sum _ _ _ hw).trans ?_)
  calc _ ≤ ∑ _A ∈ Q.powerset.filter fun A => Q.card ≤ 2 * A.card, Real.sqrt p ^ Q.card := by
        refine sum_le_sum fun A hA => ?_
        rw [sum_chainWeight_superset]
        calc p ^ A.card = Real.sqrt p ^ (2 * A.card) := by rw [pow_mul, Real.sq_sqrt h0]
          _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.mpr h1)
            (mem_filter.mp hA).2
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg p) _)
        exact_mod_cast (card_filter_le _ _).trans_eq (card_powerset Q)

open scoped Classical in
/-- The probability that the boundary between the configurations holds a set of `n` edges is at most
`2 * (2 * √p) ^ n`. -/
theorem sum_joint_subset_le (h0 : 0 < p) (h1 : p < 1) (Q : Finset (Edge L)) :
    ∑ x : Site L → ZMod 2 with Q ⊆ support (faceBoundary x), ∑ z, joint p z x ≤
      2 * (2 * Real.sqrt p) ^ Q.card := by
  set A : Finset (Edge L → ZMod 2) := {z | Q.card ≤ 2 * #(Q ∩ support z)} with hA
  have hhalf : ∀ x : Site L → ZMod 2, Q ⊆ support (faceBoundary x) →
      ∑ z, joint p z x ≤ 2 * ∑ z ∈ A, joint p z x := fun x hx => by
    have hcard : ∀ z : Edge L → ZMod 2,
        #(Q ∩ support (z + faceBoundary x)) + #(Q ∩ support z) = Q.card := fun z => by
      rw [show Q ∩ support (z + faceBoundary x) = Q \ support z by
        ext e
        simp only [mem_inter, mem_sdiff, support, mem_filter_univ, Pi.add_apply]
        refine and_congr_right fun he => ?_
        rw [(mem_filter.1 (hx he)).2]
        generalize z e = a
        revert a
        decide]
      exact card_sdiff_add_card_inter _ _
    have h3 : ∑ z ∈ Aᶜ, joint p z x ≤ ∑ z ∈ A, joint p z x := by
      have hsub : Aᶜ.image (· + faceBoundary x) ⊆ A := fun z hz => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        have hw' : ¬Q.card ≤ 2 * #(Q ∩ support w) := fun h =>
          mem_compl.1 hw (mem_filter.2 ⟨mem_univ w, h⟩)
        have := hcard w
        exact mem_filter.2 ⟨mem_univ _, by omega⟩
      have hinj : ∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ, a + faceBoundary x = b + faceBoundary x → a = b :=
        fun a _ b _ h => add_left_injective (faceBoundary x) h
      have himage := sum_image (f := fun z => joint p z x) hinj
      simp only [joint_add] at himage
      rw [← himage]
      exact sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => joint_nonneg h0 h1 z x
    rw [← sum_add_sum_compl A, two_mul]
    exact add_le_add le_rfl h3
  calc _ ≤ ∑ x : Site L → ZMod 2 with Q ⊆ support (faceBoundary x), 2 * ∑ z ∈ A, joint p z x :=
        sum_le_sum fun x hx => hhalf x (mem_filter.1 hx).2
    _ ≤ ∑ x : Site L → ZMod 2, 2 * ∑ z ∈ A, joint p z x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg two_pos.le (sum_nonneg fun z _ => joint_nonneg h0 h1 z x)
    _ = 2 * ∑ z ∈ A, chainProb p z := by
        rw [← mul_sum, sum_comm, sum_congr rfl fun z _ => sum_joint h0 h1 z]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_chainProb_half_le h0.le h1.le Q) two_pos.le

/-- The product of two spins, summed over all pairs of faces. -/
theorem sum_spin (x : Site L → ZMod 2) :
    ∑ f, ∑ g, spin (x f + x g) = (L : ℝ) ^ 4 - 2 * pairs x := by
  have h : ∀ f g : Site L, spin (x f + x g) = 1 - 2 * if x f ≠ x g then 1 else 0 := fun f g => by
    generalize x f = a
    generalize x g = b
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
      simp [spin, CharTwo.add_self_eq_zero] <;> norm_num
  have h2 : ((pairs x : ℕ) : ℝ) = ∑ f, ∑ g, if x f ≠ x g then 1 else 0 := by
    rw [pairs, card_filter, ← Fintype.sum_prod_type', Nat.cast_sum]
    exact sum_congr rfl fun q _ => by simp
  rw [h2]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, ZMod.card]
  simp
  ring

/-- What a closed trail of `n` edges in the boundary between two configurations counts. -/
noncomputable def trailCost (L n : ℕ) : ℝ :=
  (if 4 ≤ n then (L : ℝ) ^ 2 * n ^ 2 else 0) + if L ≤ n then 4 * (L : ℝ) ^ 4 else 0

/-- Costs are not negative. -/
theorem trailCost_nonneg (L n : ℕ) : 0 ≤ trailCost L n := by
  unfold trailCost
  split_ifs <;> positivity

open scoped Classical in
/-- The pairs of faces that a set separates cost at most what the closed trails in its boundary
do. -/
theorem eight_mul_pairs_le_sum (hL : 2 ≤ L) (x : Site L → ZMod 2) :
    (8 * pairs x : ℝ) ≤ ∑ v, ∑ q ∈ trails src tgt v v,
      if q.toFinset ⊆ support (faceBoundary x) then trailCost L q.length else 0 := by
  have hnn : ∀ q : List (Edge L),
      0 ≤ if q.toFinset ⊆ support (faceBoundary x) then trailCost L q.length else 0 := fun q => by
    split_ifs
    exacts [trailCost_nonneg _ _, le_rfl]
  by_cases hx : ∀ v, ∀ l : List (Edge L), IsWalk src tgt v l v → l.Nodup →
      l.toFinset ⊆ support (faceBoundary x) → l.length < L
  · have h1 := pairs_le_trailSquares hL x hx
    have h2 : ((8 * pairs x : ℕ) : ℝ) ≤
        ((L ^ 2 * trailSquares (support (faceBoundary x)) : ℕ) : ℝ) := Nat.cast_le.2 h1
    push_cast at h2
    refine h2.trans ?_
    rw [trailSquares, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [Nat.cast_sum, mul_sum, sum_filter]
    refine sum_le_sum fun q _ => ?_
    by_cases hq : q.toFinset ⊆ support (faceBoundary x)
    · by_cases h4 : 4 ≤ q.length
      · rw [if_pos ⟨h4, hq⟩, if_pos hq, trailCost, if_pos h4, Nat.cast_pow]
        refine le_add_of_nonneg_right ?_
        split_ifs <;> positivity
      · rw [if_neg fun h => h4 h.1, if_pos hq]
        exact trailCost_nonneg _ _
    · rw [if_neg fun h => hq h.2, if_neg hq]
  · push Not at hx
    obtain ⟨v, l, hw, hl, hsub, hlen⟩ := hx
    have h1 : ((8 * pairs x : ℕ) : ℝ) ≤ ((4 * L ^ 4 : ℕ) : ℝ) :=
      Nat.cast_le.2 (eight_mul_pairs_le_four_mul x)
    push_cast at h1
    refine h1.trans (le_trans ?_ (single_le_sum (fun w _ => sum_nonneg fun q _ => hnn q)
      (mem_univ v)))
    refine le_trans ?_ (single_le_sum (fun q _ => hnn q) (mem_trails.2 ⟨hl, hw⟩))
    rw [if_pos hsub, trailCost, if_pos hlen]
    refine le_add_of_nonneg_left ?_
    split_ifs <;> positivity

/-- The series of the costs of short trails. -/
theorem sum_short_le (N : ℕ) :
    ∑ n ∈ range N, (if 4 ≤ n + 1 then ((n + 1 : ℕ) : ℝ) ^ 2 else 0) * (3 / 8) ^ (n + 1) ≤
      7 / 10 := by
  have h : ∀ M : ℕ, ∑ n ∈ range (M + 3),
      (if 4 ≤ n + 1 then ((n + 1 : ℕ) : ℝ) ^ 2 else 0) * (3 / 8) ^ (n + 1) +
        (8 / 5 * ((M : ℝ) + 4) ^ 2 + 48 / 25 * (M + 4) + 264 / 125) * (3 / 8) ^ (M + 4) ≤
          7 / 10 := by
    intro M
    induction M with
    | zero => norm_num [sum_range_succ]
    | succ M ih =>
      refine le_trans (le_of_eq ?_) ih
      rw [show M + 1 + 3 = M + 3 + 1 by ring, sum_range_succ, if_pos (by omega)]
      push_cast
      ring
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right N 3))
    fun n _ _ => ?_) (le_trans (le_add_of_nonneg_right (by positivity)) (h N))
  split_ifs <;> positivity

/-- The series of the costs of long trails. -/
theorem sum_long_le (L N : ℕ) :
    ∑ n ∈ range N, (if L ≤ n + 1 then (1 : ℝ) else 0) * (3 / 8) ^ (n + 1) ≤
      8 / 5 * (3 / 8) ^ L := by
  have h : ∑ n ∈ range N, (if L ≤ n + 1 then (1 : ℝ) else 0) * (3 / 8) ^ (n + 1) +
      8 / 5 * (3 / 8) ^ max L (N + 1) ≤ 8 / 5 * (3 / 8) ^ L := by
    induction N with
    | zero =>
      rw [sum_range_zero, zero_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)) (by norm_num)
    | succ N ih =>
      refine le_trans ?_ ih
      rw [sum_range_succ]
      by_cases hL : L ≤ N + 1
      · rw [if_pos hL, max_eq_right hL, max_eq_right (by omega)]
        exact le_of_eq (by ring)
      · rw [if_neg hL, max_eq_left (by omega), max_eq_left (by omega)]
        exact le_of_eq (by ring)
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

/-- The averaged correlations of all pairs of faces count the pairs that are not separated. -/
theorem sum_meanCorrelation_eq (h0 : 0 < p) (h1 : p < 1) :
    ∑ f : Site L, ∑ g, meanCorrelation p f g =
      (L : ℝ) ^ 4 - 2 * ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * pairs x := by
  have h : ∀ f g : Site L, meanCorrelation p f g =
      ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * spin (x f + x g) := fun f g => by
    simp only [meanCorrelation, spinSum, joint, sum_mul, sum_div, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  have h2 : ∑ x : Site L → ZMod 2, ∑ z, joint p z x = 1 := by
    rw [sum_comm, sum_congr rfl fun z _ => sum_joint h0 h1 z, sum_chainProb]
  simp only [h]
  rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
  simp only [← mul_sum, sum_spin, mul_sub, sum_sub_distrib, ← sum_mul, h2, one_mul]
  rw [mul_sum]
  exact congrArg _ (sum_congr rfl fun x _ => by ring)

/-- The separated pairs of faces, on average, cost at most what all closed trails do. -/
theorem sum_joint_mul_pairs_le (hL : 2 ≤ L) (h0 : 0 < p) (h1 : p ≤ 1 / 256) :
    ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * (8 * pairs x) ≤
      ∑ v : Site L, ∑ q ∈ trails (src (L := L)) tgt v v,
        trailCost L q.length * (2 * (1 / 8) ^ q.length) := by
  classical
  have hp1 : p < 1 := by linarith
  have hs : 2 * Real.sqrt p ≤ 1 / 8 := by
    have : Real.sqrt p ≤ 1 / 16 :=
      (Real.sqrt_le_sqrt h1).trans_eq ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
        (by norm_num))
    linarith
  have hJ : ∀ x : Site L → ZMod 2, 0 ≤ ∑ z, joint p z x := fun x =>
    sum_nonneg fun z _ => joint_nonneg h0 hp1 z x
  calc _ ≤ ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * ∑ v, ∑ q ∈ trails src tgt v v,
        if q.toFinset ⊆ support (faceBoundary x) then trailCost L q.length else 0 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (eight_mul_pairs_le_sum hL x) (hJ x)
    _ = ∑ v, ∑ q ∈ trails (src (L := L)) tgt v v, trailCost L q.length *
        ∑ x : Site L → ZMod 2 with q.toFinset ⊆ support (faceBoundary x), ∑ z, joint p z x := by
        simp only [mul_sum (s := (univ : Finset (Site L)))]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        simp only [mul_sum (s := trails src tgt v v)]
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum, sum_filter]
        exact sum_congr rfl fun x _ => by split_ifs <;> ring
    _ ≤ _ := by
        refine sum_le_sum fun v _ => sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left ?_ (trailCost_nonneg _ _)
        refine (sum_joint_subset_le h0 hp1 q.toFinset).trans ?_
        rw [List.toFinset_card_of_nodup (mem_trails.1 hq).1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) two_pos.le

/-- **The spins keep together** for `p ≤ 1 / 256`: the correlations of all pairs of faces add up to
a positive share of the number of pairs on large tori. -/
theorem le_sum_meanCorrelation (hL : 2 ≤ L) (h0 : 0 < p) (h1 : p ≤ 1 / 256) :
    (8 / 15 - 64 / 15 * (L ^ 2 * (3 / 8) ^ L)) * (L : ℝ) ^ 4 ≤
      ∑ f : Site L, ∑ g, meanCorrelation p f g := by
  have hD : ∀ v : Site L, #{e : Edge L | src e = v ∨ tgt e = v} ≤ 3 + 1 := card_incident_le
  set F : ℕ → ℝ := fun n => trailCost L n * (2 * (1 / 8) ^ n) with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n => mul_nonneg (trailCost_nonneg _ _) (by positivity)
  have hzero : F 0 = 0 := by
    simp only [hF, trailCost]
    rw [if_neg (by norm_num), if_neg (by omega)]
    ring
  have hseries : ∀ N : ℕ, ∑ n ∈ range N, ((3 : ℕ) + 1) * ((3 : ℕ) : ℝ) ^ n * F (n + 1) ≤
      8 / 3 * ((L : ℝ) ^ 2 * (7 / 10) + 4 * (L : ℝ) ^ 4 * (8 / 5 * (3 / 8) ^ L)) := fun N => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (sum_short_le N) (by positivity))
        (mul_le_mul_of_nonneg_left (sum_long_le L N) (by positivity))) (by norm_num))
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have h8 : (3 / 8 : ℝ) ^ (n + 1) = 3 * 3 ^ n * (1 / 8) ^ (n + 1) := by
      rw [show (3 / 8 : ℝ) = 3 * (1 / 8) by norm_num, mul_pow, pow_succ 3 n]
      ring
    rw [h8]
    simp only [hF, trailCost]
    push_cast
    split_ifs <;> ring
  have hE : ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * (8 * pairs x) ≤
      (L : ℝ) ^ 2 *
        (8 / 3 * ((L : ℝ) ^ 2 * (7 / 10) + 4 * (L : ℝ) ^ 4 * (8 / 5 * (3 / 8) ^ L))) := by
    refine (sum_joint_mul_pairs_le hL h0 h1).trans ?_
    calc _ ≤ ∑ _v : Site L, 8 / 3 *
          ((L : ℝ) ^ 2 * (7 / 10) + 4 * (L : ℝ) ^ 4 * (8 / 5 * (3 / 8) ^ L)) := by
          refine sum_le_sum fun v _ => ?_
          refine (sum_le_sum_of_subset_of_nonneg (trails_subset v v)
            fun q _ _ => hF0 q.length).trans ((sum_trailsFrom_le hD hF0 v).trans ?_)
          rw [hzero, add_zero]
          exact hseries _
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  rw [sum_meanCorrelation_eq h0 (by linarith)]
  have h4 : ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * (8 * pairs x) =
      8 * ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * pairs x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h4] at hE
  nlinarith [hE]

end FurtherNotions.ToricCode
