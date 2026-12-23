/-
Shortest cyclic spellings and their Whitehead graph.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CutVertex
import Canon.Lemmas.GroupTheory.FreeGroup.Twist
import Mathlib.Data.Nat.Periodic

/-!
# Cyclic spellings

A cyclic spelling of an element of a free group is a periodic sequence of letters without
cancelling neighbours whose product over a period is a conjugate.  If it cannot be shortened by
an automorphism keeping the classes of all letters, then no vertex cuts the graph of its
neighbours and all the letters.

## Main definitions

* `FreeGroup.KeepsClasses`, `FreeGroup.CyclicSpelling`

## Main results

* `FreeGroup.exists_cyclicSpelling`
* `FreeGroup.CyclicSpelling.false_of_cut`
* `FreeGroup.CyclicSpelling.exists_split`: the cut vertex lemma for a spelling.
-/

namespace FreeGroup

universe u

variable {α : Type u}

/-- An automorphism sending each letter to a conjugate. -/
def KeepsClasses (σ : FreeGroup α ≃* FreeGroup α) : Prop := ∀ i, IsConj (σ (of i)) (of i)

theorem KeepsClasses.trans {σ τ : FreeGroup α ≃* FreeGroup α} (hσ : KeepsClasses σ)
    (hτ : KeepsClasses τ) : KeepsClasses (σ.trans τ) := fun i =>
  IsConj.trans (τ.toMonoidHom.map_isConj (hσ i)) (hτ i)

theorem keepsClasses_refl : KeepsClasses (MulEquiv.refl (FreeGroup α)) := fun _ => IsConj.refl _

theorem exponentSum_apply [DecidableEq α] {σ : FreeGroup α ≃* FreeGroup α} (hσ : KeepsClasses σ)
    (i : α) (g : FreeGroup α) : exponentSum i (σ g) = exponentSum i g :=
  DFunLike.congr_fun (ext_hom ((exponentSum i).comp σ.toMonoidHom) (exponentSum i)
    fun j => exponentSum_eq_of_isConj (hσ j) i) g

/-- A periodic sequence of letters without cancelling neighbours spelling a conjugate of `w`. -/
structure CyclicSpelling (w : FreeGroup α) (n : ℕ) (x : ℕ → α × Bool) : Prop where
  intro ::
  pos : 0 < n
  periodic : Function.Periodic x n
  reduced : ∀ j, x (j + 1) ≠ ((x j).1, !(x j).2)
  isConj : IsConj w ((List.range n).map fun j => mk [x j]).prod

/-- Two letters of one index are equal or inverse. -/
theorem eq_or_eq_not {v z : α × Bool} (h : v.1 = z.1) : v = z ∨ v = (z.1, !z.2) := by
  obtain ⟨i, s⟩ := v
  obtain ⟨k, t⟩ := z
  obtain rfl : i = k := h
  cases s <;> cases t <;> simp

/-- A product of letters is the element of their word. -/
theorem prod_map_mk_singleton (L : List (α × Bool)) : (L.map fun a => mk [a]).prod = mk L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.prod_cons, ih, mul_mk]; rfl

/-- Each element other than one has a cyclic spelling no longer than itself. -/
theorem exists_cyclicSpelling [DecidableEq α] {z : FreeGroup α} (hz : z ≠ 1) :
    ∃ n x, CyclicSpelling z n x ∧ n ≤ z.norm := by
  set L := reduceCyclically z.toWord with hL
  have hred : IsCyclicallyReduced L := reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hsplit := reduceCyclically.conj_conjugator_reduceCyclically z.toWord
  rw [← hL] at hsplit
  have hconj : IsConj z (mk L) := by
    refine isConj_iff.2 ⟨(mk (reduceCyclically.conjugator z.toWord))⁻¹, ?_⟩
    conv_lhs => arg 1; arg 2; rw [← mk_toWord (x := z), ← hsplit]
    rw [← mul_mk, ← mul_mk, ← inv_mk]
    group
  have hne : L ≠ [] := fun h => hz (by
    rw [h, ← one_eq_mk] at hconj
    exact isConj_one_left.1 hconj)
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨L.length, fun j => L[j % L.length]'(Nat.mod_lt _ hpos),
    ⟨hpos, fun j => by simp, fun j h => ?_, ?_⟩, ?_⟩
  · set i := j % L.length with hi
    have hi' : i < L.length := Nat.mod_lt _ hpos
    have hkey : L[i].1 = (L[(j + 1) % L.length]'(Nat.mod_lt _ hpos)).1 →
        L[i].2 = (L[(j + 1) % L.length]'(Nat.mod_lt _ hpos)).2 := by
      by_cases hlast : i + 1 < L.length
      · simp only [show (j + 1) % L.length = i + 1 by
          rw [Nat.add_mod_eq_ite]
          simp [← hi, Nat.one_mod_eq_one.2 (show L.length ≠ 1 by omega)]
          omega]
        exact List.isChain_iff_getElem.1 hred.1 i hlast
      · have hj : (j + 1) % L.length = 0 := by
          rw [← Nat.mod_add_mod, ← hi, show i + 1 = L.length by omega, Nat.mod_self]
        simp only [hj]
        refine hred.2 _ ?_ _ ?_
        · rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
          exact ⟨by omega, by congr 1; omega⟩
        · rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_some_iff]
          exact ⟨hpos, rfl⟩
    simp only [Prod.ext_iff] at h
    rw [hkey h.1.symm] at h
    exact absurd h.2 (by simp)
  · refine hconj.trans ?_
    rw [show ((List.range L.length).map fun j => mk [L[j % L.length]'(Nat.mod_lt _ hpos)]) =
      L.map fun a => mk [a] from List.ext_getElem (by simp) fun i h₁ h₂ => by
        simp only [List.getElem_map, List.getElem_range]
        simp [Nat.mod_eq_of_lt (show i < L.length by simpa using h₂)],
      prod_map_mk_singleton]
  · have h := congrArg List.length hsplit
    simp only [List.length_append] at h
    rw [norm]
    omega

namespace CyclicSpelling

variable {w : FreeGroup α} {n : ℕ} {x : ℕ → α × Bool}

theorem mod_apply (h : CyclicSpelling w n x) (j : ℕ) : x (j % n) = x j := h.periodic.map_mod_nat j

theorem exponentSum_eq [DecidableEq α] (h : CyclicSpelling w n x) (i : α) :
    (exponentSum i w).toAdd =
      ∑ j ∈ (Finset.range n).filter (fun j => (x j).1 = i), signOf (x j) := by
  rw [exponentSum_eq_of_isConj h.isConj i, Finset.sum_filter]
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, _root_.map_mul, toAdd_mul, ih,
      Finset.sum_range_succ]
    simp [exponentSum_mk]

variable [DecidableEq α]

/-- In a shortest spelling no vertex cuts the graph of the neighbours and all the letters. -/
theorem false_of_cut (h : CyclicSpelling w n x) (hocc : ∀ i, ∃ j < n, (x j).1 = i)
    (hmin : ∀ σ, KeepsClasses σ → ∀ y, IsConj (σ w) y → n ≤ y.norm)
    {z : α × Bool} {A : Set (α × Bool)} {a b : α × Bool} (ha : a ∈ A) (hb : b ∉ A)
    (haz : a ≠ z) (hbz : b ≠ z)
    (hstep : ∀ j, x j ≠ z → ((x (j + 1)).1, !(x (j + 1)).2) ≠ z →
      (x j ∈ A ↔ ((x (j + 1)).1, !(x (j + 1)).2) ∈ A))
    (hpair : ∀ i t, (i, t) ≠ z → (i, !t) ≠ z → ((i, t) ∈ A ↔ (i, !t) ∈ A)) : False := by
  classical
  wlog hz' : (z.1, !z.2) ∉ A generalizing A a b with H
  · exact H (A := Aᶜ) hb (not_not.2 ha) hbz haz (fun j h₁ h₂ => not_congr (hstep j h₁ h₂))
      (fun i t h₁ h₂ => not_congr (hpair i t h₁ h₂)) hz'
  wlog hzA : z ∉ A generalizing A with H
  · exact H (A := A \ {z}) ⟨ha, haz⟩ (fun h => hb h.1)
      (fun j h₁ h₂ => by simp [h₁, h₂, hstep j h₁ h₂])
      (fun i t h₁ h₂ => by simp [h₁, h₂, hpair i t h₁ h₂]) (fun h => hz' h.1) fun h => h.2 rfl
  have hnot : ∀ v : α × Bool, v.1 = z.1 → v ∉ A := fun v hv => by
    obtain hv' | hv' := eq_or_eq_not hv
    exacts [hv' ▸ hzA, hv' ▸ hz']
  have hinv : ∀ v : α × Bool, v ∈ A ↔ (v.1, !v.2) ∈ A := fun v => by
    by_cases hv : v.1 = z.1
    · exact iff_of_false (hnot v hv) (hnot _ hv)
    · exact hpair v.1 v.2 (fun h => hv (by rw [← h])) fun h => hv (by rw [← h])
  let xi : ℕ → α × Bool := fun j => ((x j).1, !(x j).2)
  -- the twist by the cut vertex
  let f : α × Bool → ℤ := fun v => if v ∈ A then signOf z else 0
  have hf : ∀ t, f (z.1, t) = 0 := fun t => if_neg (hnot (z.1, t) rfl)
  let σ := twist z.1 f hf
  have hσ : KeepsClasses σ := fun i => isConj_twist_of hf (by
    simp only [f]
    exact if_congr (hinv (i, false)) rfl rfl)
  let a' : ℕ → ℤ := fun j => if x j ∈ A ∨ xi (j + 1) ∈ A then signOf z else 0
  let q : ℕ → FreeGroup α := fun j => of z.1 ^ a' (j + n - 1)
  let E : ℕ → FreeGroup α := fun j => q j * σ (mk [x j]) * (q (j + 1))⁻¹
  have ha' : Function.Periodic a' n := fun j => by
    simp only [a', xi, show j + n + 1 = j + 1 + n by omega, h.periodic _]
  have hq1 : ∀ j, q (j + 1) = of z.1 ^ a' j := fun j => by
    have := h.pos
    simp only [q, show j + 1 + n - 1 = j + n by omega, ha' j]
  have hq0 : q n = q 0 := by
    have := h.pos
    simp only [q, show n + n - 1 = 0 + n - 1 + n by omega, ha' _]
  have hmk : mk [z] = of z.1 ^ signOf z := mk_eq_of_zpow z
  have hmk' : mk [(z.1, !z.2)] = of z.1 ^ (-signOf z) := by
    rw [mk_eq_of_zpow, signOf_not]
  have hprev : ∀ j, xi (j + n - 1 + 1) = xi j := fun j => by
    have := h.pos
    simp only [xi, show j + n - 1 + 1 = j + n by omega, h.periodic _]
  -- what a letter becomes
  have hE : ∀ j, (E j).norm ≤ 1 ∧
      ((x j = z ∧ xi (j + 1) ∈ A) ∨ (xi j = z ∧ x (j + n - 1) ∈ A) → E j = 1) := by
    intro j
    have hpv := hprev j
    by_cases hj : (x j).1 = z.1
    · have hxA : x j ∉ A := hnot _ hj
      have hxiA : xi j ∉ A := hnot _ hj
      have hσx : σ (mk [x j]) = mk [x j] := by
        simp [σ, twist_mk, f, hxA, show ((x j).1, !(x j).2) ∉ A from hxiA]
      rcases eq_or_eq_not hj with hz | hz
      · have hqj : q j = 1 := by
          refine (congrArg _ (if_neg ?_)).trans (zpow_zero _)
          rintro (hp | hp)
          · have hxz : xi (j + n - 1 + 1) ≠ z := by
              rw [hpv]; simp [xi, hz, Prod.ext_iff]
            exact hxiA (hpv ▸ (hstep _ (fun e => hzA (e ▸ hp)) hxz).1 hp)
          · exact hxiA (hpv ▸ hp)
        simp only [E]
        rw [hqj, one_mul, hσx, hq1, hz, hmk]
        simp only [a', ← zpow_neg, ← zpow_add]
        simp only [hxA, false_or]
        by_cases hn : xi (j + 1) ∈ A
        · simp [hn]
        · have hxi : xi j ≠ z := by simp [xi, hz, Prod.ext_iff]
          rcases signOf_eq z with e | e <;> simp [hn, e, hxi]
      · have hqj : q (j + 1) = 1 := by
          rw [hq1]
          refine (congrArg _ (if_neg ?_)).trans (zpow_zero _)
          rintro (hp | hp)
          · exact hxA hp
          · exact hxA ((hstep j (by rw [hz]; simp [Prod.ext_iff]) fun e => hzA (e ▸ hp)).2 hp)
        have hxiz : xi j = z := by simp [xi, hz]
        simp only [E]
        rw [hqj, inv_one, mul_one, hσx, hz, hmk']
        simp only [q, ← zpow_add, a', hpv, hxiz, hzA, or_false]
        by_cases hn : x (j + n - 1) ∈ A
        · simp [hn]
        · have hne : ((z.1, !z.2) : α × Bool) ≠ z := by simp [Prod.ext_iff]
          rcases signOf_eq z with e | e <;> simp [hn, e, hne]
    · have hne : x j ≠ z := fun e => hj (congrArg Prod.fst e)
      have hne' : xi j ≠ z := fun e => hj (show (x j).1 = z.1 by rw [← e])
      have hnext : a' j = f (x j) := by
        refine if_congr ⟨fun hp => hp.elim id fun hp => ?_, Or.inl⟩ rfl rfl
        exact (hstep j hne fun e => hzA (e ▸ hp)).2 hp
      have hlast : a' (j + n - 1) = f (xi j) := by
        refine if_congr ⟨fun hp => hp.elim (fun hp => ?_) (fun hp => hpv ▸ hp),
          fun hp => Or.inr (hpv.symm ▸ hp)⟩ rfl rfl
        exact hpv ▸ (hstep _ (fun e => hzA (e ▸ hp))
          (show xi (j + n - 1 + 1) ≠ z by rw [hpv]; exact hne')).1 hp
      have hEj : E j = mk [x j] := by
        simp only [E, σ, twist_mk, q, hq1, hnext, hlast, xi]
        group
      refine ⟨by rw [hEj, norm, toWord_mk, IsReduced.singleton.reduce_eq]; rfl, ?_⟩
      rintro (⟨e, -⟩ | ⟨e, -⟩)
      exacts [absurd e hne, absurd e hne']
  -- some letter vanishes
  obtain ⟨k, hk, hEk⟩ : ∃ k < n, E k = 1 := by
    suffices ∃ j, (x j = z ∧ xi (j + 1) ∈ A) ∨ (xi (j + 1) = z ∧ x j ∈ A) by
      obtain ⟨j, hj⟩ := this
      have hmod := Nat.mod_lt j h.pos
      rcases hj with ⟨e, hA⟩ | ⟨e, hA⟩
      · refine ⟨j % n, hmod, (hE _).2 (.inl ⟨by rw [h.mod_apply, e], ?_⟩)⟩
        show ((x (j % n + 1)).1, !(x (j % n + 1)).2) ∈ A
        rwa [← h.mod_apply (j % n + 1), Nat.mod_add_mod, h.mod_apply]
      · refine ⟨(j + 1) % n, Nat.mod_lt _ h.pos, (hE _).2 (.inr ⟨?_, ?_⟩)⟩
        · simpa [xi, h.mod_apply] using e
        · have h₁ : ((j + 1) % n + n - 1) % n = j % n := by
            rw [Nat.add_sub_assoc h.pos, Nat.mod_add_mod, show j + 1 + (n - 1) = j + n by
              have := h.pos; omega, Nat.add_mod_right]
          rwa [← h.mod_apply, h₁, h.mod_apply]
    by_contra hno
    simp only [not_exists, not_or, not_and] at hno
    have hall : ∀ j, x j ∈ A ↔ x 0 ∈ A := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        refine Iff.trans ?_ ih
        rw [hinv]
        by_cases h₁ : x j = z
        · exact iff_of_false ((hno j).1 h₁) (h₁ ▸ hzA)
        by_cases h₂ : xi (j + 1) = z
        · exact iff_of_false (fun hp => hzA (h₂ ▸ hp)) ((hno j).2 h₂)
        exact (hstep j h₁ h₂).symm
    have key : ∀ v : α × Bool, v ∈ A ↔ x 0 ∈ A := fun v => by
      obtain ⟨j, -, hj⟩ := hocc v.1
      refine Iff.trans ?_ (hall j)
      obtain hv | hv : v = x j ∨ v = xi j := eq_or_eq_not hj.symm
      · rw [hv]
      · rw [hv]; exact (hinv _).symm
    exact hb ((key b).2 ((key a).1 ha))
  have hle := hmin σ hσ ((List.range n).map E).prod (by
    refine (σ.toMonoidHom.map_isConj h.isConj).trans ?_
    show IsConj (σ _) _
    rw [map_list_prod, List.map_map]
    exact exists_conj_prod_of_telescope n _ E q hq0 fun j _ => by
      simp only [E, Function.comp_apply]
      group)
  refine absurd (hle.trans (norm_prod_le_sum n E)) (not_le.2 ?_)
  calc ∑ j ∈ Finset.range n, (E j).norm < ∑ _j ∈ Finset.range n, 1 :=
        Finset.sum_lt_sum (fun j _ => (hE j).1) ⟨k, Finset.mem_range.2 hk, by simp [hEk]⟩
    _ = n := by simp

variable [Fintype α]

/-- The cut vertex lemma for a spelling that, with the other letters than `l`, is a basis up to
conjugation. -/
theorem exists_split [Nontrivial α] (h : CyclicSpelling w n x) (l : α)
    (e : FreeGroup α ≃* FreeGroup α) (he : ∀ i, IsConj (e (of i)) (if i = l then w else of i)) :
    ∃ P : Set (α × Bool), P.Subsingleton ∧ ∃ A : Set (α × Bool), ∃ a b,
      a ∈ A ∧ b ∉ A ∧ a ∉ P ∧ b ∉ P ∧
      (∀ j, x j ∉ P → ((x (j + 1)).1, !(x (j + 1)).2) ∉ P →
        (x j ∈ A ↔ ((x (j + 1)).1, !(x (j + 1)).2) ∈ A)) ∧
      ∀ i t, i ≠ l → (i, t) ∉ P → (i, !t) ∉ P → ((i, t) ∈ A ↔ (i, !t) ∈ A) := by
  let L : α → List (α × Bool) := fun i =>
    if i = l then (List.range n).map x else [(i, true)]
  have hred : ∀ i, IsCyclicallyReduced (L i) := fun i => by
    simp only [L]
    split_ifs
    · refine ⟨List.isChain_iff_getElem.2 fun k hk => ?_, fun p hp q hq hpq => ?_⟩
      · simp only [List.getElem_map, List.getElem_range]
        exact fun hfst => by
          by_contra hne
          exact h.reduced k (Prod.ext hfst.symm (by
            revert hne; cases (x k).2 <;> cases (x (k + 1)).2 <;> simp))
      · simp only [List.getLast?_map, List.head?_map, List.getLast?_range, List.head?_range,
          if_neg h.pos.ne', Option.map_some, Option.mem_def, Option.some.injEq] at hp hq
        subst hp hq
        by_contra hne
        refine h.reduced (n - 1) ?_
        rw [show n - 1 + 1 = 0 + n by have := h.pos; omega, h.periodic]
        exact Prod.ext hpq.symm (by revert hne; cases (x (n-1)).2 <;> cases (x 0).2 <;> simp)
    · exact IsCyclicallyReduced.singleton
  have hL : ∀ i, ∃ u, mk (L i) = u * e (of i) * u⁻¹ := fun i => by
    have hc : IsConj (e (of i)) (mk (L i)) := by
      refine (he i).trans ?_
      simp only [L]
      split_ifs
      · refine h.isConj.trans ?_
        rw [← prod_map_mk_singleton, List.map_map]
        rfl
      · exact IsConj.refl _
    obtain ⟨u, hu⟩ := isConj_iff.1 hc
    exact ⟨u, hu.symm⟩
  -- neighbours and pairs are edges
  have hedge : ∀ (G : SimpleGraph (α × Bool)), G = whiteheadGraph (Set.range L) →
      (∀ j, x j = ((x (j + 1)).1, !(x (j + 1)).2) ∨ G.Adj (x j) ((x (j + 1)).1, !(x (j + 1)).2)) ∧
      ∀ i t, i ≠ l → G.Adj (i, t) (i, !t) := by
    rintro G rfl
    refine ⟨fun j => or_iff_not_imp_left.2 fun hne => ?_, fun i t hi => ?_⟩
    · refine ⟨hne, .inl ⟨_, ⟨l, rfl⟩, ?_⟩⟩
      simp only [L, if_pos, Bool.not_not, Prod.mk.eta]
      have hn := h.pos
      have hLL : (List.range n).map x ++ (List.range n).map x = (List.range (n + n)).map x := by
        rw [List.range_add, List.map_append, List.map_map]
        congr 1
        exact List.map_congr_left fun k _ => by
          simp [Nat.add_comm n k, h.periodic k]
      rw [hLL]
      set k := j % n
      have hk : k < n := Nat.mod_lt _ hn
      refine ⟨(List.range k).map x, ((List.range (n + n - (k + 2))).map fun m => x (k + 2 + m)), ?_⟩
      rw [show n + n = k + 2 + (n + n - (k + 2)) by omega, List.range_add (n := k + 2),
        List.map_append, List.map_map, show k + 2 = k + 1 + 1 from rfl, List.range_succ,
        List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append, Nat.add_sub_cancel_left, Function.comp_def]
      rw [show x k = x j from h.mod_apply j, show x (k + 1) = x (j + 1) by
        rw [← h.mod_apply (k + 1), Nat.mod_add_mod, h.mod_apply]]
    · refine ⟨by simp, ?_⟩
      have : ∀ s, s = true → ∃ W ∈ Set.range L, [((i, s) : α × Bool), (i, !!s)] <:+: W ++ W := by
        rintro s rfl
        exact ⟨_, ⟨i, rfl⟩, by simp [L, hi]⟩
      cases t
      · exact .inr (this true rfl)
      · exact .inl (this true rfl)
  set G := whiteheadGraph (Set.range L) with hG
  obtain ⟨hw, hpair⟩ := hedge G hG
  rcases not_connected_or_cut_vertex e L hred hL with hcon | ⟨p, hp⟩
  · have : ¬ G.Preconnected := fun hpre => hcon { preconnected := hpre, nonempty := ⟨(l, true)⟩ }
    simp only [SimpleGraph.Preconnected, not_forall] at this
    obtain ⟨a, b, hab⟩ := this
    refine ⟨∅, Set.subsingleton_empty, {v | G.Reachable a v}, a, b, .refl _, hab, id, id,
      fun j _ _ => ?_, fun i t hi _ _ => ?_⟩
    · rcases hw j with he | he
      · rw [← he]
      · exact ⟨fun hr => hr.trans he.reachable, fun hr => hr.trans he.symm.reachable⟩
    · exact ⟨fun hr => hr.trans (hpair i t hi).reachable,
        fun hr => hr.trans (hpair i t hi).symm.reachable⟩
  · simp only [SimpleGraph.Preconnected, not_forall] at hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hp
    let A : Set (α × Bool) := {v | ∃ hv : v ∈ ({p}ᶜ : Set (α × Bool)),
      (G.induce {p}ᶜ).Reachable ⟨a, ha⟩ ⟨v, hv⟩}
    have hiff : ∀ u v, u ∉ ({p} : Set (α × Bool)) → v ∉ ({p} : Set (α × Bool)) → G.Adj u v →
        (u ∈ A ↔ v ∈ A) := by
      intro u v hu hv hadj
      have hadj' : (G.induce {p}ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      exact ⟨fun ⟨_, hr⟩ => ⟨hv, hr.trans hadj'.reachable⟩,
        fun ⟨_, hr⟩ => ⟨hu, hr.trans hadj'.symm.reachable⟩⟩
    refine ⟨{p}, Set.subsingleton_singleton, A, a, b, ⟨ha, .refl _⟩, fun ⟨_, hr⟩ => hab hr, ha, hb,
      fun j h₁ h₂ => ?_, fun i t hi h₁ h₂ => hiff _ _ h₁ h₂ (hpair i t hi)⟩
    rcases hw j with he | he
    · rw [← he]
    · exact hiff _ _ h₁ h₂ he

end CyclicSpelling

end FreeGroup
