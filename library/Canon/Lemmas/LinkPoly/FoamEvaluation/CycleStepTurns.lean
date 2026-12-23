/-
Cycle steps whose cycle is thick along two sides or along none.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSides

/-!
# Cycle steps thick along two sides or along none

Where the flow of a web is the same along two sides next to each other, so is that of each
pigment.  If the second web has the flow two along two sides of the cycle and one along the others
and the membrane is of thickness two, the first runs back with one pigment along each of the two
runs between them, and these two pigments are in the membrane.  If it has the flow one along all
sides and the membrane is of thickness one, the first does not pass the sides at all.  In both
cases the colourings and the squares of their numbers are explicit.

* `GlFoam.turnFlow_nonneg`, `GlFoam.turnFlow_eq_zero`: the changes of the pigments at a point.
* `GlFoam.eq_of_run`: values that change only at two sides.
* `GlFoam.IsCycleStep.exists_runs`: the pigments along the two runs.
* `GlFoam.IsCycleStep.squareWeight_sq_of_runs`: the squares of the numbers.
* `GlFoam.IsCycleStep.exists_colouring_of_equal_sides`: colourings from the second web.
* `GlFoam.IsCycleStep.squareWeight_sq_of_plain`: the same without thick sides.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ}

/-- A flow that is zero is zero for each pigment. -/
theorem pigmentFlow_eq_zero_of_netFlow {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {p q : ℝ × ℝ} (h : Γ.netFlow p q = 0) (i : Fin N) : Γ.pigmentFlow γ i p q = 0 := by
  have hsum := Γ.sum_pigmentFlow γ hγ.1 p q
  rw [h] at hsum
  rcases Γ.pigmentFlow_sign γ p q with hs | hs
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      rcases hs j with e | e <;> omega).1 hsum i (Finset.mem_univ i)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
      rcases hs j with e | e <;> omega).1 hsum i (Finset.mem_univ i)

/-- The flow of a pigment runs the way of the flow. -/
theorem pigmentFlow_nonneg {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {p q : ℝ × ℝ} (h : 0 ≤ Γ.netFlow p q) (i : Fin N) :
    Γ.pigmentFlow γ i p q = 0 ∨ Γ.pigmentFlow γ i p q = 1 := by
  rcases Γ.pigmentFlow_sign γ p q with hs | hs
  · exact hs i
  refine Or.inl (pigmentFlow_eq_zero_of_netFlow hγ (le_antisymm ?_ h) i)
  rw [← Γ.sum_pigmentFlow γ hγ.1 p q]
  exact Finset.sum_nonpos fun j _ => by rcases hs j with e | e <;> omega

/-- A flow one backwards is that of one pigment. -/
theorem exists_pigment_back {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {p q : ℝ × ℝ} (h : Γ.netFlow p q = -1) :
    ∃ a : Fin N, ∀ i, Γ.pigmentFlow γ i p q = -if i = a then 1 else 0 := by
  have hswap : Γ.netFlow q p = 1 := by
    simp only [PlaneWeb.netFlow] at h ⊢
    omega
  have hsum := Γ.sum_pigmentFlow γ hγ.1 q p
  have hs := fun i => pigmentFlow_nonneg hγ (hswap ▸ zero_le_one) i (p := q) (q := p)
  have hcard : ((Finset.univ.filter fun i => Γ.pigmentFlow γ i q p = 1).card : ℤ) = 1 := by
    rw [Finset.natCast_card_filter]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hsum.trans hswap)
    rcases hs i with e | e <;> simp [e]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by exact_mod_cast hcard :
    (Finset.univ.filter fun i => Γ.pigmentFlow γ i q p = 1).card = 1)
  refine ⟨a, fun i => ?_⟩
  have hi := Finset.ext_iff.1 ha i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi
  rw [Γ.pigmentFlow_swap γ i q p]
  rcases hs i with e | e <;> simp_all

section Signs

variable {γ : Fin Γ.numEdges → Finset (Fin N)} (hP : Function.Injective P) (hn : 3 ≤ n)
  (hγ : Γ.IsColouring γ)
  (hval : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3)
  (hside : ∀ k, Γ.Joins (P k) (P (k + 1)) ∨ Γ'.Joins (P k) (P (k + 1)))
include hP hn hγ hval hside

/-- Where the flow falls, so does that of each pigment or it stays. -/
theorem turnFlow_nonneg {k : Fin n}
    (h : Γ.netFlow (P k) (P (k + 1)) ≤ Γ.netFlow (P (k - 1)) (P k)) (i : Fin N) :
    0 ≤ turnFlow Γ γ P i k := by
  rcases turnFlow_sign hP hn hγ hval hside k with hs | hs
  · rcases hs i with e | e <;> omega
  have hsum : 0 ≤ ∑ j, turnFlow Γ γ P j k := by
    simp only [turnFlow, Finset.sum_sub_distrib, Γ.sum_pigmentFlow γ hγ.1]
    omega
  exact le_of_eq ((Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
    rcases hs j with e | e <;> omega).1 (le_antisymm (Finset.sum_nonpos fun j _ => by
      rcases hs j with e | e <;> omega) hsum) i (Finset.mem_univ i)).symm

/-- Where the flow rises, so does that of each pigment or it stays. -/
theorem turnFlow_nonpos {k : Fin n}
    (h : Γ.netFlow (P (k - 1)) (P k) ≤ Γ.netFlow (P k) (P (k + 1))) (i : Fin N) :
    turnFlow Γ γ P i k ≤ 0 := by
  rcases turnFlow_sign hP hn hγ hval hside k with hs | hs
  · have hsum : ∑ j, turnFlow Γ γ P j k ≤ 0 := by
      simp only [turnFlow, Finset.sum_sub_distrib, Γ.sum_pigmentFlow γ hγ.1]
      omega
    exact le_of_eq ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      rcases hs j with e | e <;> omega).1 (le_antisymm hsum (Finset.sum_nonneg fun j _ => by
        rcases hs j with e | e <;> omega)) i (Finset.mem_univ i))
  · rcases hs i with e | e <;> omega

/-- Where the flow stays, so does that of each pigment. -/
theorem turnFlow_eq_zero {k : Fin n}
    (h : Γ.netFlow (P (k - 1)) (P k) = Γ.netFlow (P k) (P (k + 1))) (i : Fin N) :
    turnFlow Γ γ P i k = 0 :=
  le_antisymm (turnFlow_nonpos hP hn hγ hval hside h.le i)
    (turnFlow_nonneg hP hn hγ hval hside h.ge i)

end Signs

/-- Values round a cycle that stay at every step are constant. -/
theorem eq_of_forall_succ {α : Type*} {f : Fin n → α} (h : ∀ k, f (k - 1) = f k) (k : Fin n) :
    f k = f 0 := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    by_cases h0 : k = 0
    · rw [h0]
    · have hlt : (k - 1).val < d := by
        rw [← hk, Fin.val_sub_one_of_ne_zero h0]
        have := Fin.val_ne_zero_iff.2 h0
        omega
      rw [← h k, ih _ hlt (k - 1) rfl]

/-- **Two runs.**  Values that change only at the ends of two sides `u` and `v` are those after
`u` or after `v`, and before `u` is as after `v`. -/
theorem eq_of_run {α : Type*} {f : Fin n → α} {u v : Fin n} (huv : u ≠ v) (hv : v + 1 ≠ u)
    (h : ∀ k, k ≠ u → k ≠ v → k - 1 ≠ u → k - 1 ≠ v → f (k - 1) = f k) :
    f (u - 1) = f (v + 1) ∧ ∀ k, k ≠ u → k ≠ v → f k = f (u + 1) ∨ f k = f (v + 1) := by
  set s := v + 1 with hs
  set U := u - s with hU
  have hU0 : U ≠ 0 := fun e => hv (sub_eq_zero.1 e).symm
  have key : ∀ e : Fin n, e ≠ U → e ≠ -1 → f (s + e) = if e < U then f s else f (u + 1) := by
    intro e
    induction he : e.val using Nat.strong_induction_on generalizing e with
    | _ d ih =>
      intro h1 h2
      by_cases h0 : e = 0
      · rw [h0, if_pos (Fin.pos_iff_ne_zero.2 hU0), add_zero]
      by_cases hp : e - 1 = U
      · have : s + e = u + 1 := by
          rw [sub_eq_iff_eq_add.1 hp, hU]
          abel
        rw [this, if_neg]
        have hval := Fin.val_sub_one_of_ne_zero h0
        rw [hp] at hval
        simp only [not_lt, Fin.le_def]
        omega
      have hmax : e - 1 ≠ -1 := fun e' => h0 (by simpa using eq_neg_iff_add_eq_zero.1 e')
      have hstep := h (s + e) (fun e' => h1 (by rw [hU, ← e', add_sub_cancel_left]))
        (fun e' => h2 (by rw [hs] at e'; linear_combination (norm := abel) e'))
        (fun e' => hp (by rw [hU, ← e']; abel))
        (fun e' => hmax (by rw [hs] at e'; linear_combination (norm := abel) e'))
      have hval := Fin.val_sub_one_of_ne_zero h0
      have hne := Fin.val_ne_zero_iff.2 h0
      rw [← hstep, add_sub_assoc, ih _ (by omega) (e - 1) rfl hp hmax]
      have hne' : (e - 1).val ≠ U.val := fun e' => hp (Fin.ext e')
      have hne'' : e.val ≠ U.val := fun e' => h1 (Fin.ext e')
      simp only [Fin.lt_def, hval] at hne' ⊢
      split_ifs <;> first | rfl | omega
  refine ⟨?_, fun k h1 h2 => ?_⟩
  · have e := key (U - 1) (fun e => hU0 ?_) fun e => hU0
      (by simpa using eq_neg_iff_add_eq_zero.1 e)
    · rw [show s + (U - 1) = u - 1 by rw [hU]; abel] at e
      rw [e, if_pos]
      rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hU0]
      have := Fin.val_ne_zero_iff.2 hU0
      omega
    · rw [sub_eq_self, Fin.one_eq_zero_iff] at e
      subst e
      exact Subsingleton.elim _ _
  · have e := key (k - s) (fun e => h1 (sub_left_inj.1 e)) fun e => h2 (by
      rw [hs] at e
      linear_combination (norm := abel) e)
    rw [add_sub_cancel] at e
    rw [e]
    split_ifs <;> simp

namespace IsCycleStep

variable {left : Bool} (h : IsCycleStep Γ Γ' m P left)
  (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

include h in
/-- Along a side the flows of the webs differ by the thickness of the membrane. -/
theorem netFlow_side (k : Fin n) :
    Γ'.netFlow (P k) (P (k + 1)) = Γ.netFlow (P k) (P (k + 1)) + m := by
  classical
  have e := h.step (P k) (P (k + 1))
  have t := polygonTurns_side h.injective h.three_le k
  simp only [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole] at t
  rw [t, mul_one] at e
  exact e

/-- Pigments that the colouring of the second web has along a side are those of the first and of
the membrane. -/
theorem pigmentFlow_side (c : Colouring N h.foam) (i : Fin N) (k : Fin n) :
    Γ'.pigmentFlow ((h.slab D).topPigments c) i (P k) (P (k + 1)) =
      Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P k) (P (k + 1)) +
        if i ∈ c.1 h.membraneFacet then 1 else 0 := by
  rw [h.isPigmentStep D c i (P k) (P (k + 1)), polygonTurns_side h.injective h.three_le]

section Two

variable {u v : Fin n}
  (hflow : ∀ k, Γ'.netFlow (P k) (P (k + 1)) = if k = u ∨ k = v then 2 else 1) (hm : m = 2)
  (huv : u ≠ v) (hu : u + 1 ≠ v) (hv : v + 1 ≠ u)
include h hflow hm huv hu hv

/-- **The two runs.**  The first web has one pigment `a` backwards before `u` and after `v`, one
pigment `b` after `u` and before `v`, and no other pigment along a side. -/
theorem exists_runs {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) :
    ∃ a b : Fin N,
      (∀ i, Γ.pigmentFlow γ i (P (u - 1)) (P u) = -if i = a then 1 else 0) ∧
      (∀ i, Γ.pigmentFlow γ i (P (u + 1)) (P (u + 1 + 1)) = -if i = b then 1 else 0) ∧
      (∀ i, Γ.pigmentFlow γ i (P (v - 1)) (P v) = -if i = b then 1 else 0) ∧
      (∀ i, Γ.pigmentFlow γ i (P (v + 1)) (P (v + 1 + 1)) = -if i = a then 1 else 0) ∧
      ∀ k i, Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0 → i = a ∨ i = b := by
  subst hm
  have hbot : ∀ k, Γ.netFlow (P k) (P (k + 1)) = if k = u ∨ k = v then 0 else -1 := fun k => by
    have := h.netFlow_side k
    rw [hflow k] at this
    split_ifs at this ⊢ <;> omega
  have hne : ∀ w : Fin n, ¬ (w + 1 = w) := fun w => (fin_succ_ne h.three_le w).1
  have hrun : ∀ k, k ≠ u → k ≠ v → k - 1 ≠ u → k - 1 ≠ v →
      (fun i => Γ.pigmentFlow γ i (P (k - 1)) (P (k - 1 + 1))) =
        fun i => Γ.pigmentFlow γ i (P k) (P (k + 1)) := by
    intro k h1 h2 h3 h4
    funext i
    have e := turnFlow_eq_zero h.injective h.three_le hγ h.valence h.joins_side (k := k) (by
      have := hbot (k - 1)
      rw [sub_add_cancel] at this
      rw [this, hbot k, if_neg (by tauto), if_neg (by tauto)]) i
    rw [sub_add_cancel]
    simp only [turnFlow] at e
    omega
  have e₁ := eq_of_run (f := fun k i => Γ.pigmentFlow γ i (P k) (P (k + 1))) huv hv hrun
  have e₂ := eq_of_run (f := fun k i => Γ.pigmentFlow γ i (P k) (P (k + 1))) huv.symm hu
    fun k h1 h2 h3 h4 => hrun k h2 h1 h4 h3
  simp only [sub_add_cancel, funext_iff] at e₁ e₂
  obtain ⟨a, ha⟩ := exists_pigment_back hγ (p := P (v + 1)) (q := P (v + 1 + 1))
    (by rw [hbot, if_neg (by simp [hne, hv])])
  obtain ⟨b, hb⟩ := exists_pigment_back hγ (p := P (u + 1)) (q := P (u + 1 + 1))
    (by rw [hbot, if_neg (by simp [hne, hu])])
  refine ⟨a, b, fun i => (e₁.1 i).trans (ha i), hb, fun i => (e₂.1 i).trans (hb i), ha,
    fun k i hi => ?_⟩
  by_cases hk : k = u ∨ k = v
  · exact absurd (pigmentFlow_eq_zero_of_netFlow hγ (by rw [hbot, if_pos hk]) i) hi
  rw [not_or] at hk
  rcases e₁.2 k hk.1 hk.2 with e | e
  · rw [e i, hb i] at hi
    exact Or.inr (by simpa using hi)
  · rw [e i, ha i] at hi
    exact Or.inl (by simpa using hi)

omit huv hu hv in
/-- A membrane with the pigments of the runs gives a colouring. -/
theorem exists_colouring_of_runs {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {S : Finset (Fin N)} {a b : Fin N}
    (hab : ∀ k i, Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0 → i = a ∨ i = b)
    (hS : S.card = m) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ c : Colouring N h.foam, (h.slab D).bottomPigments c = γ ∧ c.1 h.membraneFacet = S :=
  h.exists_colouring_of_mem D hγ hS (fun k => by
      have := h.netFlow_side k
      rw [hflow k, hm] at this
      split_ifs at this <;> omega)
    fun k i hi => by rcases hab k i hi with rfl | rfl <;> assumption

variable (c : Colouring N h.foam) {a b : Fin N}
  (ha : ∀ i, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P (u - 1)) (P u) =
    -if i = a then 1 else 0)
  (hb : ∀ i, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P (u + 1)) (P (u + 1 + 1)) =
    -if i = b then 1 else 0)
include ha hb

omit huv hu hv in
/-- The pigments of the runs are in the membrane. -/
theorem mem_membrane_of_runs : a ∈ c.1 h.membraneFacet ∧ b ∈ c.1 h.membraneFacet := by
  have hle : ∀ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0 ∧ 0 ≤ Γ'.netFlow (P k) (P (k + 1)) :=
    fun k => by
      have := h.netFlow_side k
      rw [hflow k, hm] at this
      rw [hflow k]
      split_ifs at this ⊢ <;> omega
  constructor
  · refine mem_of_pigmentFlow_ne_zero ((h.slab D).isColouring_bottomPigments c)
      ((h.slab D).isColouring_topPigments c) (h.isPigmentStep D c) (hle (u - 1)).1 (hle _).2 ?_
    rw [sub_add_cancel, ha]
    simp
  · refine mem_of_pigmentFlow_ne_zero ((h.slab D).isColouring_bottomPigments c)
      ((h.slab D).isColouring_topPigments c) (h.isPigmentStep D c) (hle (u + 1)).1 (hle _).2 ?_
    rw [hb]
    simp

open Classical in
/-- **The surfaces.**  One pigment of the membrane and one outside give a surface of Euler
characteristic one less the runs that have the first. -/
theorem eulerChar_bichrome_of_runs {i j : Fin N} (hi : i ∈ c.1 h.membraneFacet)
    (hj : j ∉ c.1 h.membraneFacet) :
    eulerChar (h.slab D).vertex (c.bichrome i j) =
      1 - (if i = a then 1 else 0) - if i = b then 1 else 0 := by
  obtain ⟨hamem, hbmem⟩ := h.mem_membrane_of_runs D hflow hm c ha hb
  set γ := (h.slab D).bottomPigments c
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments c
  obtain ⟨a', b', ha', hb', hvb, hva, -⟩ := h.exists_runs hflow hm huv hu hv hγ
  obtain rfl : a = a' := by simpa [ha'] using ha a
  obtain rfl : b = b' := by simpa [hb'] using hb b
  have hz : ∀ w, w = u ∨ w = v → ∀ x, Γ.pigmentFlow γ x (P w) (P (w + 1)) = 0 := fun w hw x =>
    pigmentFlow_eq_zero_of_netFlow hγ (by
      have := h.netFlow_side w
      rw [hflow w, if_pos hw, hm] at this
      omega) x
  have t : ∀ x, turnFlow Γ γ P x u = (-if x = a then 1 else 0) ∧
      turnFlow Γ γ P x (u + 1) = (if x = b then 1 else 0) ∧
      turnFlow Γ γ P x v = (-if x = b then 1 else 0) ∧
      turnFlow Γ γ P x (v + 1) = (if x = a then 1 else 0) := fun x => by
    simp [turnFlow, ha' x, hb' x, hvb x, hva x, hz u (Or.inl rfl) x, hz v (Or.inr rfl) x]
  have hout : ∀ k, k ∉ ({u, u + 1, v, v + 1} : Finset (Fin n)) →
      ∀ x, turnFlow Γ γ P x k = 0 := by
    intro k hk x
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine turnFlow_eq_zero h.injective h.three_le hγ h.valence h.joins_side ?_ x
    have e₀ := h.netFlow_side (k - 1)
    have e₁ := h.netFlow_side k
    have hk' : ¬ (k - 1 = u ∨ k - 1 = v) := by
      rintro (e | e) <;> rw [sub_eq_iff_eq_add] at e
      exacts [hk.2.1 e, hk.2.2.2 e]
    rw [hflow, if_neg hk', sub_add_cancel] at e₀
    rw [hflow, if_neg (by tauto)] at e₁
    omega
  have e := h.two_mul_eulerChar_bichrome D c i j
  rw [if_neg (by simp [hi, hj])] at e
  have hne : ∀ w : Fin n, w ≠ w + 1 := fun w => ((fin_succ_ne h.three_le w).1 ·.symm)
  have hcard : ((Finset.univ.filter fun k => turnFlow Γ γ P i k ≠ turnFlow Γ γ P j k).card : ℤ) =
      2 * ((if i = a then 1 else 0) + if i = b then 1 else 0) := by
    rw [Finset.natCast_card_filter, ← Finset.sum_subset
      (Finset.subset_univ ({u, u + 1, v, v + 1} : Finset (Fin n)))
      fun k _ hk => by simp [hout k hk]]
    rw [Finset.sum_insert (by simp [huv, hne, hv.symm]),
      Finset.sum_insert (by simp [hu, huv, add_left_inj]), Finset.sum_pair (hne v)]
    have hja : j ≠ a := fun e => hj (e ▸ hamem)
    have hjb : j ≠ b := fun e => hj (e ▸ hbmem)
    obtain ⟨t₁, t₂, t₃, t₄⟩ := t i
    obtain ⟨s₁, s₂, s₃, s₄⟩ := t j
    rw [t₁, t₂, t₃, t₄, s₁, s₂, s₃, s₄, if_neg hja, if_neg hjb]
    split_ifs <;> omega
  rw [hcard] at e
  linarith

open Classical in
/-- **The squares of the numbers.**  They are one if the runs differ, and otherwise a quotient of
the two products over the other pigments. -/
theorem squareWeight_sq_of_runs :
    (a ≠ b → c.1 h.membraneFacet = {a, b} ∧ c.squareWeight ^ 2 = 1) ∧
      (a = b → ∃ e, e ≠ a ∧ c.1 h.membraneFacet = {a, e} ∧ c.squareWeight ^ 2 =
        (∏ j ∈ ({a, e} : Finset (Fin N))ᶜ, LinkPoly.FoamEvaluation.diagonal ℤ a j /
          LinkPoly.FoamEvaluation.diagonal ℤ e j) ^ 2) := by
  obtain ⟨hamem, hbmem⟩ := h.mem_membrane_of_runs D hflow hm c ha hb
  have hcard : (c.1 h.membraneFacet).card = 2 := (h.card_membrane c).trans hm
  have hsq := h.squareWeight_sq D c
  have hχ := fun i j => h.eulerChar_bichrome_of_runs D hflow hm huv hu hv c ha hb (i := i) (j := j)
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · have hS : c.1 h.membraneFacet = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hamem (Finset.singleton_subset_iff.2 hbmem))
      (by rw [hcard, Finset.card_pair hab])).symm
    refine ⟨hS, hsq.trans ?_⟩
    rw [Finset.prod_eq_one fun s hs => ?_, one_pow]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [hχ s j hs (Finset.mem_compl.1 hj)]
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [hab]
    · simp [Ne.symm hab]
  · subst hab
    obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.1 hcard
    obtain ⟨e, hea, hS⟩ : ∃ e, e ≠ a ∧ c.1 h.membraneFacet = {a, e} := by
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hamem
      rcases hamem with rfl | rfl
      exacts [⟨y, hxy.symm, hS⟩, ⟨x, hxy, hS.trans (Finset.pair_comm _ _)⟩]
    refine ⟨e, hea, hS, hsq.trans ?_⟩
    rw [hS, Finset.prod_pair hea.symm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ∉ c.1 h.membraneFacet := hS ▸ Finset.mem_compl.1 hj
    rw [hχ a j hamem hj', hχ e j (by simp [hS]) hj']
    simp [hea, div_eq_mul_inv]

omit ha hb

/-- **Colourings from the second web.**  Its colouring comes from one of the step if the pigments
along the two thick sides are the same. -/
theorem exists_colouring_of_equal_sides {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hγ' : Γ'.IsColouring γ')
    (heq : ∀ i, Γ'.pigmentFlow γ' i (P u) (P (u + 1)) = Γ'.pigmentFlow γ' i (P v) (P (v + 1))) :
    ∃ c : Colouring N h.foam, (h.slab D).topPigments c = γ' := by
  classical
  have hsign := fun k i => pigmentFlow_nonneg hγ' (p := P k) (q := P (k + 1))
    (by rw [hflow]; split_ifs <;> omega) i
  have hside : ∀ k, Γ'.Joins (P k) (P (k + 1)) ∨ Γ.Joins (P k) (P (k + 1)) :=
    fun k => (h.joins_side k).symm
  have hrun : ∀ k, k ≠ u → k ≠ v → k - 1 ≠ u → k - 1 ≠ v →
      (fun i => Γ'.pigmentFlow γ' i (P (k - 1)) (P (k - 1 + 1))) =
        fun i => Γ'.pigmentFlow γ' i (P k) (P (k + 1)) := by
    intro k h1 h2 h3 h4
    funext i
    have e := turnFlow_eq_zero h.injective h.three_le hγ' h.symm.valence hside (k := k) (by
      have := hflow (k - 1)
      rw [sub_add_cancel] at this
      rw [this, hflow k, if_neg (by tauto), if_neg (by tauto)]) i
    rw [sub_add_cancel]
    simp only [turnFlow] at e
    omega
  have e₁ := eq_of_run (f := fun k i => Γ'.pigmentFlow γ' i (P k) (P (k + 1))) huv hv hrun
  simp only [sub_add_cancel, funext_iff] at e₁
  have hafter : ∀ w, w = u ∨ w = v → ∀ i, Γ'.pigmentFlow γ' i (P (w + 1)) (P (w + 1 + 1)) ≤
      Γ'.pigmentFlow γ' i (P w) (P (w + 1)) := fun w hw i => by
    have e := turnFlow_nonneg h.injective h.three_le hγ' h.symm.valence hside (k := w + 1) (by
      rw [add_sub_cancel_right, hflow, hflow w, if_pos hw]
      split_ifs <;> omega) i
    simp only [turnFlow, add_sub_cancel_right] at e
    omega
  have hmem : ∀ k i, Γ'.pigmentFlow γ' i (P k) (P (k + 1)) ≠ 0 →
      Γ'.pigmentFlow γ' i (P u) (P (u + 1)) = 1 := by
    intro k i hi
    have := hsign u i
    have := hafter u (Or.inl rfl) i
    have := hafter v (Or.inr rfl) i
    have := heq i
    have := hsign k i
    by_cases h1 : k = u
    · subst h1
      omega
    by_cases h2 : k = v
    · subst h2
      omega
    rcases e₁.2 k h1 h2 with e | e <;> have := e i <;> omega
  have hS : (Finset.univ.filter fun i => Γ'.pigmentFlow γ' i (P u) (P (u + 1)) = 1).card = m := by
    rw [hm, ← Int.natCast_inj, Finset.natCast_card_filter, Nat.cast_ofNat]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((Γ'.sum_pigmentFlow γ' hγ'.1 _ _).trans ((hflow u).trans (if_pos (Or.inl rfl))))
    rcases hsign u i with e | e <;> simp [e]
  obtain ⟨c, hc, -⟩ := h.exists_colouring_of_top D hγ' hS
    (fun k => by rw [hflow]; split_ifs <;> omega)
    fun k i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hmem k i hi⟩
  exact ⟨c, hc⟩

end Two

section Plain

variable (hflow : ∀ k, Γ'.netFlow (P k) (P (k + 1)) = 1) (hm : m = 1)
include h hflow hm

/-- Without thick sides every pigment gives a colouring. -/
theorem exists_colouring_of_plain {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (a : Fin N) :
    ∃ c : Colouring N h.foam, (h.slab D).bottomPigments c = γ ∧ c.1 h.membraneFacet = {a} := by
  have hz : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 := fun k => by
    have := h.netFlow_side k
    rw [hflow k, hm] at this
    omega
  exact h.exists_colouring_of_mem D hγ (by simp [hm]) (fun k => (hz k).le)
    fun k i hi => absurd (pigmentFlow_eq_zero_of_netFlow hγ (hz k) i) hi

/-- Every colouring of the second web comes from one. -/
theorem exists_colouring_of_plain_top {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hγ' : Γ'.IsColouring γ') :
    ∃ c : Colouring N h.foam, (h.slab D).topPigments c = γ' := by
  classical
  have hsign := fun k i => pigmentFlow_nonneg hγ' (p := P k) (q := P (k + 1))
    (by rw [hflow]; omega) i
  have hconst : ∀ k i, Γ'.pigmentFlow γ' i (P k) (P (k + 1)) =
      Γ'.pigmentFlow γ' i (P 0) (P (0 + 1)) := fun k i => by
    refine eq_of_forall_succ (f := fun l => Γ'.pigmentFlow γ' i (P l) (P (l + 1))) (fun l => ?_) k
    have e := turnFlow_eq_zero h.injective h.three_le hγ' h.symm.valence
      (fun w => (h.joins_side w).symm) (k := l) (by
        have := hflow (l - 1)
        rw [sub_add_cancel] at this
        rw [this, hflow l]) i
    simp only [sub_add_cancel, turnFlow] at e ⊢
    omega
  have hS : (Finset.univ.filter fun i => Γ'.pigmentFlow γ' i (P 0) (P (0 + 1)) = 1).card = m := by
    rw [hm, ← Int.natCast_inj, Finset.natCast_card_filter, Nat.cast_one]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((Γ'.sum_pigmentFlow γ' hγ'.1 _ _).trans (hflow 0))
    rcases hsign 0 i with e | e <;> rw [e] <;> rfl
  obtain ⟨c, hc, -⟩ := h.exists_colouring_of_top D hγ' hS (fun k => by rw [hflow]; omega)
    fun k i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, by
      rw [← hconst k i]
      exact (hsign k i).resolve_left hi⟩
  exact ⟨c, hc⟩

open Classical in
/-- The squares of the numbers without thick sides. -/
theorem squareWeight_sq_of_plain (c : Colouring N h.foam) :
    ∃ a, c.1 h.membraneFacet = {a} ∧
      (∀ k i, Γ'.pigmentFlow ((h.slab D).topPigments c) i (P k) (P (k + 1)) =
        if i = a then 1 else 0) ∧
      c.squareWeight ^ 2 =
        ((∏ j ∈ ({a} : Finset (Fin N))ᶜ, LinkPoly.FoamEvaluation.diagonal ℤ a j)⁻¹) ^ 2 := by
  obtain ⟨a, hS⟩ := Finset.card_eq_one.1 ((h.card_membrane c).trans hm)
  have hz : ∀ k i, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P k) (P (k + 1)) = 0 :=
    fun k i => pigmentFlow_eq_zero_of_netFlow ((h.slab D).isColouring_bottomPigments c) (by
      have := h.netFlow_side k
      rw [hflow k, hm] at this
      omega) i
  refine ⟨a, hS, fun k i => by simp [h.pigmentFlow_side D c, hz, hS],
    (h.squareWeight_sq D c).trans ?_⟩
  rw [hS, Finset.prod_singleton, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have e := h.two_mul_eulerChar_bichrome D c a j
  rw [hS, if_neg (by simpa using hj)] at e
  have ht : ∀ x k, turnFlow Γ ((h.slab D).bottomPigments c) P x k = 0 := fun x k => by
    have := hz (k - 1) x
    rw [sub_add_cancel] at this
    simp [turnFlow, this, hz k x]
  simp only [ht, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty] at e
  rw [show eulerChar (h.slab D).vertex (c.bichrome a j) = 1 by simpa using e, zpow_neg_one]

end Plain

end IsCycleStep

end GlFoam
