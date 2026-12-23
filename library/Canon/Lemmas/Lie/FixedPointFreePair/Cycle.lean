/-
The simple weights of a pair of automorphisms without common fixed vectors form a cycle.
-/
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.Lie.FixedPointFreePair.Simple

/-!
# The cycle of simple weights

The second automorphism is transitive on the simple weights, since the sum of an orbit is fixed by
both automorphisms and hence zero.  So they have one norm and one degree and every row of their
Cartan matrix sums to zero: the diagram is that of an affine special linear algebra, a cycle.

## Main definitions

* `LieAlgebra.FixedPointFreePair.cycleMatrix`: the Cartan matrix of a cycle.

## Main results

* `LieAlgebra.FixedPointFreePair.exists_iterate_eq`: transitivity.
* `LieAlgebra.FixedPointFreePair.exists_cycle`: the simple weights form a cycle.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra.FixedPointFreePair

/-- The Cartan matrix of a cycle. -/
def cycleMatrix {n : ℕ} (i k : ZMod n) : ℤ :=
  2 * (if i = k then 1 else 0) - (if i = k + 1 then 1 else 0) - (if i = k - 1 then 1 else 0)

/-- A finite nonempty connected symmetric relation in which every point has just two neighbours is
a cycle. -/
theorem exists_zmod_cycle {α : Type*} {S : Set α} (hS : S.Finite) (R : α → α → Prop)
    {nb₁ nb₂ : α → α} (hirr : ∀ a ∈ S, ¬R a a) (hsymm : ∀ a ∈ S, ∀ b ∈ S, R a b → R b a)
    (hnb : ∀ a ∈ S, nb₁ a ∈ S ∧ nb₂ a ∈ S ∧ nb₁ a ≠ nb₂ a)
    (hR : ∀ a ∈ S, ∀ b ∈ S, R a b ↔ b = nb₁ a ∨ b = nb₂ a)
    (hconn : ∀ C ⊆ S, C.Nonempty → (∀ a ∈ C, ∀ b ∈ S, R a b → b ∈ C) → S ⊆ C) {a₀ : α}
    (ha₀ : a₀ ∈ S) :
    ∃ (N : ℕ) (v : ZMod (N + 2) → α), Function.Injective v ∧ Set.range v = S ∧
      ∀ i, ∀ b ∈ S, R (v i) b ↔ b = v (i - 1) ∨ b = v (i + 1) := by
  classical
  let other : α → α → α := fun p c => if nb₁ c = p then nb₂ c else nb₁ c
  let w : ℕ → α × α := fun n => (fun x => (x.2, other x.1 x.2))^[n] (a₀, nb₁ a₀)
  let u : ℕ → α := fun n => (w n).1
  have hu2 : ∀ n, u (n + 2) = other (u n) (u (n + 1)) := fun n => by
    simp only [u, w, Function.iterate_succ_apply']
  have hwalk : ∀ n, u n ∈ S ∧ u (n + 1) ∈ S ∧ R (u n) (u (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨ha₀, (hnb a₀ ha₀).1, (hR a₀ ha₀ _ (hnb a₀ ha₀).1).2 (Or.inl rfl)⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨hm1, hm2, -⟩ := hnb _ h2
      refine ⟨h2, ?_⟩
      rw [hu2 n]
      simp only [other]
      split_ifs
      · exact ⟨hm2, (hR _ h2 _ hm2).2 (Or.inr rfl)⟩
      · exact ⟨hm1, (hR _ h2 _ hm1).2 (Or.inl rfl)⟩
  have hback : ∀ n, u (n + 2) ≠ u n := fun n => by
    rw [hu2 n]
    obtain ⟨-, h2, -⟩ := hwalk n
    simp only [other]
    split_ifs with h
    · exact fun e => (hnb _ h2).2.2 (h.trans e.symm)
    · exact h
  -- the two neighbours of a point are determined by any two distinct ones
  have htwo : ∀ {a x y : α}, a ∈ S → x ∈ S → y ∈ S → R a x → R a y → x ≠ y →
      ∀ b ∈ S, R a b ↔ b = x ∨ b = y := by
    intro a x y ha hx hy hax hay hxy b hb
    rw [hR a ha b hb]
    rcases (hR a ha x hx).1 hax with rfl | rfl <;> rcases (hR a ha y hy).1 hay with rfl | rfl
    · exact absurd rfl hxy
    · exact Iff.rfl
    · exact or_comm
    · exact absurd rfl hxy
  have hex : ∃ k, ∃ i < k, u k = u i := by
    have : ¬Function.Injective u := fun h =>
      Set.infinite_range_of_injective h (hS.subset (Set.range_subset_iff.2 fun n => (hwalk n).1))
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.1 this
    rcases hne.lt_or_gt with h | h
    · exact ⟨j, i, h, he.symm⟩
    · exact ⟨i, j, h, he⟩
  set k := Nat.find hex with hk
  obtain ⟨i, hik, hui⟩ := Nat.find_spec hex
  rw [← hk] at hik hui
  have hinj : ∀ a < k, ∀ b < k, u a = u b → a = b := by
    intro a ha b hb he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Nat.find_min hex (hk ▸ hb) ⟨a, h, he.symm⟩
    · exact Nat.find_min hex (hk ▸ ha) ⟨b, h, he⟩
  have hstep : ∀ n, u (n + 1) ≠ u n := fun n e => by
    obtain ⟨h1, -, h3⟩ := hwalk n
    exact hirr _ h1 (e ▸ h3)
  -- the first repetition is the starting point
  have hi0 : i = 0 := by
    by_contra hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hk1 : k - 1 + 1 = k := by omega
    obtain ⟨h1, -, h3⟩ := hwalk (k - 1)
    rw [hk1, hui] at h3
    obtain ⟨hj0, hj1, hjR⟩ := hwalk j
    obtain ⟨-, hj2, hjR'⟩ := hwalk (j + 1)
    rcases ((htwo hj1 hj0 hj2 (hsymm _ hj0 _ hj1 hjR) hjR' (hback j).symm) _ h1).1
      (hsymm _ h1 _ hj1 h3) with h | h
    · have := hinj _ (by omega) _ (by omega) h
      omega
    · rcases Nat.lt_or_ge (j + 1 + 1) k with hlt | hge
      · have := hinj _ (by omega) _ hlt h
        exact hback (j + 1) (by rw [← hui, show j + 1 + 2 = k by omega])
      · exact hstep (j + 1) (by rw [← hui, show j + 1 + 1 = k by omega])
  subst hi0
  have hk3 : 3 ≤ k := by
    have h1 : k ≠ 1 := fun e => hstep 0 (by simpa [e] using hui)
    have h2 : k ≠ 2 := fun e => hback 0 (by simpa [e] using hui)
    omega
  obtain ⟨N, hN⟩ : ∃ N, k = N + 2 := ⟨k - 2, by omega⟩
  have : Fact (1 < N + 2) := ⟨by omega⟩
  let v : ZMod (N + 2) → α := fun i => u i.val
  have hvS : ∀ i, v i ∈ S := fun i => (hwalk _).1
  have hlt : ∀ i : ZMod (N + 2), i.val < k := fun i => by rw [hN]; exact ZMod.val_lt i
  have hsucc : ∀ i : ZMod (N + 2), v (i + 1) = u (i.val + 1) := fun i => by
    simp only [v]
    rw [ZMod.val_add, ZMod.val_one]
    rcases Nat.lt_or_ge (i.val + 1) (N + 2) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have : i.val + 1 = N + 2 := by have := hlt i; omega
      rw [this, Nat.mod_self, ← hN, hui]
  have hvinj : Function.Injective v := fun a b h =>
    ZMod.val_injective _ (hinj _ (hlt a) _ (hlt b) h)
  have hadj : ∀ i, R (v i) (v (i + 1)) := fun i => by rw [hsucc]; exact (hwalk _).2.2
  have hiff : ∀ i, ∀ b ∈ S, R (v i) b ↔ b = v (i - 1) ∨ b = v (i + 1) := fun i => by
    refine htwo (hvS i) (hvS _) (hvS _) ?_ (hadj i) (hvinj.ne fun e => ?_)
    · exact hsymm _ (hvS _) _ (hvS _) (by simpa using hadj (i - 1))
    · have h2 : ((2 : ℕ) : ZMod (N + 2)) = 0 := by
        push_cast
        linear_combination -e
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd two_pos h2
      omega
  refine ⟨N, v, hvinj, Set.Subset.antisymm (Set.range_subset_iff.2 hvS)
    (hconn _ (Set.range_subset_iff.2 hvS) (Set.range_nonempty v) ?_), hiff⟩
  rintro _ ⟨i, rfl⟩ b hb h
  rcases (hiff i b hb).1 h with rfl | rfl <;> exact Set.mem_range_self _

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  (P : FixedPointFreePair g)

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- A finite set of weights that the second automorphism maps into itself sums to zero, as the sum
is fixed by both automorphisms. -/
theorem sum_eq_zero_of_mapsTo {T : Finset (g × ℤ)} (hfix : ∀ x ∈ T, x.1 ∈ P.fixed)
    (hmaps : ∀ x ∈ T, (P.B x.1, x.2) ∈ T) : ∑ x ∈ T, x.1 = 0 := by
  classical
  have hinj : Function.Injective fun x : g × ℤ => (P.B x.1, x.2) := fun x y h =>
    Prod.ext (P.B.injective (show P.B x.1 = P.B y.1 from (Prod.ext_iff.1 h).1)) (Prod.ext_iff.1 h).2
  have himg : T.image (fun x : g × ℤ => (P.B x.1, x.2)) = T := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hmaps) (by rw [Finset.card_image_of_injective _ hinj])
  refine P.eq_zero _ (P.mem_fixed.1 (sum_mem hfix)) ?_
  conv_rhs => rw [← himg, Finset.sum_image hinj.injOn]
  exact map_sum P.B.toLinearEquiv (fun x : g × ℤ => x.1) T

/-- The second automorphism is transitive on the simple weights. -/
theorem exists_iterate_eq {a b : g × ℤ} (ha : P.IsSimpleWeight a) (hb : P.IsSimpleWeight b) :
    ∃ k : ℕ, (fun x : g × ℤ => (P.B x.1, x.2))^[k] a = b := by
  classical
  set φ : g × ℤ → g × ℤ := fun x => (P.B x.1, x.2) with hφ
  set O : Set (g × ℤ) := Set.range fun k : ℕ => φ^[k] a with hO
  have hOs : ∀ x ∈ O, P.IsSimpleWeight x := by
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact ha
    | succ k ih =>
      change P.IsSimpleWeight (φ^[k + 1] a)
      rw [Function.iterate_succ_apply']
      exact ih.map
  have hOfin : O.Finite := P.finite_setOf_isSimpleWeight.subset hOs
  set T := hOfin.toFinset with hT
  have hmaps : ∀ x ∈ T, φ x ∈ T := fun x hx => by
    obtain ⟨k, rfl⟩ := hOfin.mem_toFinset.1 hx
    exact hOfin.mem_toFinset.2 ⟨k + 1, Function.iterate_succ_apply' φ k a⟩
  have hsum : ∑ x ∈ T, x.1 = 0 :=
    P.sum_eq_zero_of_mapsTo (fun x hx => (hOs x (hOfin.mem_toFinset.1 hx)).2.1.1.1) hmaps
  refine P.mem_of_orthogonal (C := O) ⟨a, 0, rfl⟩ hOs (fun x hxO y hy hyO => ?_) hb
  have hint : ∀ z ∈ T, (killingForm ℂ g z.1 y.1).re ≤ 0 ∧ (killingForm ℂ g z.1 y.1).im = 0 := fun z
      hz => by
    have hzO := hOfin.mem_toFinset.1 hz
    obtain ⟨c, hc, hc'⟩ := hy.exists_int_nonpos (hOs z hzO) fun e => hyO (e ▸ hzO)
    obtain ⟨r, hr, hr'⟩ := P.exists_killingForm_self hy.2.1.1 hy.1
    have hre := congrArg Complex.re hc'
    have him := congrArg Complex.im hc'
    simp [hr'] at hre him
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc
    exact ⟨by nlinarith, him⟩
  have h0 : ∑ z ∈ T, killingForm ℂ g z.1 y.1 = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, hsum, map_zero, LinearMap.zero_apply]
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun z hz => (hint z hz).1).1
    (by rw [← Complex.re_sum, h0, Complex.zero_re]) x (hOfin.mem_toFinset.2 hxO)
  rw [LieModule.traceForm_comm]
  exact Complex.ext hzero (hint x (hOfin.mem_toFinset.2 hxO)).2

/-- All simple weights have the same norm. -/
theorem killingForm_self_eq {a b : g × ℤ} (ha : P.IsSimpleWeight a) (hb : P.IsSimpleWeight b) :
    killingForm ℂ g b.1 b.1 = killingForm ℂ g a.1 a.1 := by
  obtain ⟨k, rfl⟩ := P.exists_iterate_eq ha hb
  clear hb
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact killingForm_of_equiv_apply P.B _ _

/-- All simple weights have the same degree. -/
theorem degree_eq {a b : g × ℤ} (ha : P.IsSimpleWeight a) (hb : P.IsSimpleWeight b) :
    b.2 = a.2 := by
  obtain ⟨k, rfl⟩ := P.exists_iterate_eq ha hb
  clear hb
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

/-- The simple weights form a cycle. -/
theorem exists_cycle : ∃ (N : ℕ) (v : ZMod (N + 2) → g × ℤ), Function.Injective v ∧
    (∀ i, P.IsSimpleWeight (v i)) ∧ (∀ q, P.IsSimpleWeight q → q ∈ Set.range v) ∧
    ∀ i k, 2 * killingForm ℂ g (v i).1 (v k).1 = cycleMatrix i k * killingForm ℂ g (v 0).1 (v 0).1
        := by
  classical
  obtain ⟨q₀, hq₀⟩ := P.exists_isSimpleWeight
  set r := killingForm ℂ g q₀.1 q₀.1 with hr
  have hr0 : r ≠ 0 := P.killingForm_self_ne_zero hq₀.2.1.1 hq₀.1
  have hnorm : ∀ q, P.IsSimpleWeight q → killingForm ℂ g q.1 q.1 = r := fun q hq =>
    P.killingForm_self_eq hq₀ hq
  set S : Set (g × ℤ) := {q | P.IsSimpleWeight q} with hS
  set T := P.finite_setOf_isSimpleWeight.toFinset with hT
  have hTmem : ∀ x, x ∈ T ↔ P.IsSimpleWeight x := fun x => Set.Finite.mem_toFinset _
  have hex : ∀ a b : g × ℤ, ∃ c : ℤ, P.IsSimpleWeight a → P.IsSimpleWeight b →
      2 * killingForm ℂ g b.1 a.1 = c * r ∧ (a ≠ b → c ≤ 0) := fun a b => by
    by_cases h : P.IsSimpleWeight a ∧ P.IsSimpleWeight b
    · obtain ⟨ha, hb⟩ := h
      by_cases e : a = b
      · exact ⟨2, fun _ _ => ⟨by rw [← e, hnorm a ha, Int.cast_ofNat], fun h => absurd e h⟩⟩
      · obtain ⟨c, hc, hc'⟩ := ha.exists_int_nonpos hb e
        exact ⟨c, fun _ _ => ⟨by rw [hc', hnorm a ha], fun _ => hc⟩⟩
    · exact ⟨0, fun ha hb => absurd ⟨ha, hb⟩ h⟩
  choose c hc using hex
  have hcancel : ∀ {x y : ℤ}, (x : ℂ) * r = y * r → x = y := fun h =>
    Int.cast_injective (mul_right_cancel₀ hr0 h)
  have hdiag : ∀ a ∈ S, c a a = 2 := fun a ha => hcancel (by
    rw [← (hc a a ha ha).1, hnorm a ha, Int.cast_ofNat])
  have hsymm : ∀ a ∈ S, ∀ b ∈ S, c a b = c b a := fun a ha b hb => hcancel (by
    rw [← (hc a b ha hb).1, ← (hc b a hb ha).1, LieModule.traceForm_comm])
  have hrow : ∀ a ∈ S, ∑ b ∈ T.erase a, -c a b = 2 := fun a ha => by
    have h : ∑ b ∈ T, c a b = 0 := hcancel (by
      rw [Int.cast_sum, Finset.sum_mul, Finset.sum_congr rfl fun b hb =>
        ((hc a b ha ((hTmem b).1 hb)).1).symm, ← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum,
        P.sum_eq_zero_of_mapsTo (fun x hx => ((hTmem x).1 hx).2.1.1.1)
          (fun x hx => (hTmem _).2 ((hTmem x).1 hx).map), map_zero, LinearMap.zero_apply, mul_zero,
        Int.cast_zero,
        zero_mul])
    rw [← Finset.add_sum_erase T _ ((hTmem a).2 ha), hdiag a ha] at h
    rw [Finset.sum_neg_distrib]
    linarith
  -- the neighbours of a simple weight
  have hnbr : ∀ a ∈ S, ∃ b b', b ∈ S ∧ b' ∈ S ∧ b ≠ a ∧ b' ≠ a ∧ ∀ d ∈ S, d ≠ a →
      -c a d = (if d = b then 1 else 0) + (if d = b' then 1 else 0) := fun a ha => by
    have hnonneg : ∀ d ∈ T.erase a, 0 ≤ -c a d := fun d hd =>
      neg_nonneg.2 ((hc a d ha ((hTmem d).1 (Finset.mem_of_mem_erase hd))).2
        (Finset.ne_of_mem_erase hd).symm)
    obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hrow a ha ▸ (two_ne_zero : (2 : ℤ) ≠ 0))
    have hbS := (hTmem b).1 (Finset.mem_of_mem_erase hb)
    have hrest : ∑ d ∈ (T.erase a).erase b, -c a d = 2 - -c a b := by
      rw [← hrow a ha, ← Finset.add_sum_erase (T.erase a) (fun d => -c a d) hb, add_sub_cancel_left]
    have hb1 : 1 ≤ -c a b := by have := hnonneg b hb; omega
    have hb2 : -c a b ≤ 2 := hrow a ha ▸ Finset.single_le_sum hnonneg hb
    obtain h1 | h2 : -c a b = 1 ∨ -c a b = 2 := by omega
    · obtain ⟨b', hb', hb'0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ d ∈ (T.erase a).erase b, -c a d ≠ 0 by rw [hrest, h1]; norm_num)
      have hb'1 : 1 ≤ -c a b' := by
        have := hnonneg b' (Finset.mem_of_mem_erase hb'); omega
      have hb'2 : -c a b' ≤ 1 := by
        have := Finset.single_le_sum (fun d hd => hnonneg d (Finset.mem_of_mem_erase hd)) hb'
        omega
      refine ⟨b, b', hbS, (hTmem b').1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb')),
        Finset.ne_of_mem_erase hb, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb'),
        fun d hd hda => ?_⟩
      have hne := Finset.ne_of_mem_erase hb'
      by_cases hdb : d = b
      · subst hdb; rw [if_pos rfl, if_neg hne.symm, h1, add_zero]
      by_cases hdb' : d = b'
      · subst hdb'; rw [if_neg hdb, if_pos rfl, zero_add]; omega
      rw [if_neg hdb, if_neg hdb', add_zero]
      have hle := Finset.add_le_sum
        (fun d hd => hnonneg d (Finset.mem_of_mem_erase hd)) hb'
        (show d ∈ (T.erase a).erase b from Finset.mem_erase.2
          ⟨hdb, Finset.mem_erase.2 ⟨hda, (hTmem d).2 hd⟩⟩) (Ne.symm hdb')
      have := hnonneg d (Finset.mem_erase.2 ⟨hda, (hTmem d).2 hd⟩)
      omega
    · refine ⟨b, b, hbS, hbS, Finset.ne_of_mem_erase hb, Finset.ne_of_mem_erase hb,
        fun d hd hda => ?_⟩
      by_cases hdb : d = b
      · subst hdb; rw [if_pos rfl, h2]; rfl
      rw [if_neg hdb, add_zero]
      have hmem : d ∈ (T.erase a).erase b :=
        Finset.mem_erase.2 ⟨hdb, Finset.mem_erase.2 ⟨hda, (hTmem d).2 hd⟩⟩
      have := Finset.single_le_sum (fun d hd => hnonneg d (Finset.mem_of_mem_erase hd)) hmem
      have := hnonneg d (Finset.mem_of_mem_erase hmem)
      omega
  choose! nb₁ nb₂ hnb using hnbr
  have hconn : ∀ C ⊆ S, C.Nonempty →
      (∀ a ∈ C, ∀ b ∈ S, b ≠ a ∧ c a b ≠ 0 → b ∈ C) → S ⊆ C := fun C hC hne hcl q hq =>
    P.mem_of_orthogonal hne hC (fun a haC b hb hbC => by
      have hba : b ≠ a := fun e => hbC (e ▸ haC)
      have h0 : c a b = 0 := by_contra fun h => hbC (hcl a haC b hb ⟨hba, h⟩)
      have h := (hc a b (hC haC) hb).1
      rw [h0, Int.cast_zero, zero_mul, mul_eq_zero] at h
      exact h.resolve_left two_ne_zero) hq
  by_cases hdouble : ∃ a ∈ S, nb₁ a = nb₂ a
  · -- two weights with entries `-2`
    obtain ⟨a, ha, hab⟩ := hdouble
    obtain ⟨hbS, -, hba, -, hd⟩ := hnb a ha
    set b := nb₁ a with hb
    have hcab : c a b = -2 := by
      have := hd b hbS hba
      rw [← hab, if_pos rfl] at this
      omega
    have hdb : ∀ d ∈ S, d ≠ b → d ≠ a → c b d = 0 := fun d hd' hdb hda => by
      obtain ⟨-, -, -, -, hd₂⟩ := hnb b hbS
      have h1 := hd₂ a ha hba.symm
      have h2 := hd₂ d hd' hdb
      rw [hsymm b hbS a ha, hcab] at h1
      obtain ⟨e1, e2⟩ : a = nb₁ b ∧ a = nb₂ b := by
        split_ifs at h1 <;> first | omega | exact ⟨‹_›, ‹_›⟩
      rw [← e1, ← e2, if_neg hda] at h2
      omega
    have hall : S ⊆ ({a, b} : Set (g × ℤ)) := by
      refine hconn _ (Set.insert_subset ha (Set.singleton_subset_iff.2 hbS)) ⟨a, Or.inl rfl⟩ ?_
      rintro x (rfl | rfl) d hd' ⟨hdx, hne⟩
      · refine Or.inr (by_contra fun hdb' : d ≠ b => hne ?_)
        have := hd d hd' hdx
        rw [← hab, if_neg hdb'] at this
        omega
      · exact Or.inl (by_contra fun hda => hne (hdb d hd' hdx hda))
    refine ⟨0, ![a, b], ?_, ?_, ?_, ?_⟩
    · intro i k h
      fin_cases i <;> fin_cases k <;> first | rfl | simp [hba, hba.symm] at h
    · intro i
      fin_cases i
      exacts [ha, hbS]
    · intro q hq
      rcases hall hq with rfl | rfl
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(1 : Fin 2), rfl⟩
    · intro i k
      have h1 := (hc a b ha hbS).1
      have h2 := (hc b a hbS ha).1
      rw [hcab] at h1
      rw [hsymm b hbS a ha, hcab] at h2
      have hM : ∀ i k : ZMod (0 + 2), cycleMatrix i k = if i = k then 2 else -2 := by decide
      rw [hM]
      fin_cases i <;> fin_cases k <;> simp [hnorm a ha, hnorm b hbS, h1, h2] <;> intro h <;>
        first | exact absurd rfl h | exact absurd h zero_ne_one | exact absurd h one_ne_zero
  · push Not at hdouble
    have hiff : ∀ a ∈ S, ∀ d ∈ S, (d ≠ a ∧ c a d ≠ 0) ↔ d = nb₁ a ∨ d = nb₂ a := by
      intro a ha d hd'
      obtain ⟨-, -, h1, h2, hd⟩ := hnb a ha
      constructor
      · rintro ⟨hda, hne⟩
        have := hd d hd' hda
        split_ifs at this <;> first | tauto | omega
      · rintro (rfl | rfl)
        · refine ⟨h1, fun h => ?_⟩
          have := hd _ hd' h1
          rw [h, if_pos rfl] at this
          split_ifs at this <;> omega
        · refine ⟨h2, fun h => ?_⟩
          have := hd _ hd' h2
          rw [h, if_pos rfl] at this
          split_ifs at this <;> omega
    obtain ⟨N, v, hinj, hrange, hv⟩ := exists_zmod_cycle P.finite_setOf_isSimpleWeight
      (fun a d => d ≠ a ∧ c a d ≠ 0) (fun a _ h => h.1 rfl)
      (fun a ha b hb h => ⟨h.1.symm, fun e => h.2 (hsymm a ha b hb ▸ e)⟩)
      (fun a ha => ⟨(hnb a ha).1, (hnb a ha).2.1, hdouble a ha⟩) hiff hconn hq₀
    have hvS : ∀ i, P.IsSimpleWeight (v i) := fun i => by
      have : v i ∈ Set.range v := Set.mem_range_self i
      rwa [hrange] at this
    refine ⟨N, v, hinj, hvS, fun q hq => hrange ▸ hq, fun i k => ?_⟩
    rw [hnorm _ (hvS 0), (hc (v k) (v i) (hvS k) (hvS i)).1]
    congr 2
    by_cases hik : i = k
    · subst hik
      rw [hdiag _ (hvS i), cycleMatrix, if_pos rfl]
      have : Fact (1 < N + 2) := ⟨by omega⟩
      have h1 : i ≠ i + 1 := fun e => one_ne_zero (α := ZMod (N + 2)) (left_eq_add.1 e)
      rw [if_neg h1, if_neg fun e => h1 (by rw [eq_sub_iff_add_eq] at e; exact e.symm)]
      rfl
    have hne : v i ≠ v k := hinj.ne hik
    obtain ⟨-, -, -, -, hd⟩ := hnb _ (hvS k)
    have hd' := hd _ (hvS i) hne
    have hiff1 := hiff _ (hvS k) _ (hvS i)
    have hiff2 := hv k _ (hvS i)
    have hkey : (v i = nb₁ (v k) ∨ v i = nb₂ (v k)) ↔ (i = k - 1 ∨ i = k + 1) := by
      rw [← hiff1, hiff2]
      simp [hinj.eq_iff]
    have hpm : ¬(i = k + 1 ∧ i = k - 1) := fun ⟨e1, e2⟩ => by
      have hz : nb₁ (v k) = v i := by
        have h := ((hiff _ (hvS k) _ (hnb _ (hvS k)).1).2 (Or.inl rfl))
        rcases (hv k _ (hnb _ (hvS k)).1).1 h with h' | h'
        · rw [h', e2]
        · rw [h', e1]
      have hz' : nb₂ (v k) = v i := by
        have h := ((hiff _ (hvS k) _ (hnb _ (hvS k)).2.1).2 (Or.inr rfl))
        rcases (hv k _ (hnb _ (hvS k)).2.1).1 h with h' | h'
        · rw [h', e2]
        · rw [h', e1]
      exact hdouble _ (hvS k) (hz.trans hz'.symm)
    have hd2 := hdouble _ (hvS k)
    rw [cycleMatrix, if_neg hik]
    by_cases h : v i = nb₁ (v k) ∨ v i = nb₂ (v k)
    · have hc1 : c (v k) (v i) = -1 := by
        rcases h with e | e
        · rw [if_pos e, if_neg fun e' => hd2 (e.symm.trans e')] at hd'
          omega
        · rw [if_neg fun e' => hd2 (e'.symm.trans e), if_pos e] at hd'
          omega
      rw [hc1]
      rcases hkey.1 h with e | e
      · rw [if_neg fun e' => hpm ⟨e', e⟩, if_pos e]; rfl
      · rw [if_pos e, if_neg fun e' => hpm ⟨e, e'⟩]; rfl
    · have hc0 : c (v k) (v i) = 0 := by
        rw [if_neg fun e => h (Or.inl e), if_neg fun e => h (Or.inr e)] at hd'
        omega
      rw [hkey] at h
      rw [hc0, if_neg fun e => h (Or.inr e), if_neg fun e => h (Or.inl e)]
      rfl

end LieAlgebra.FixedPointFreePair
