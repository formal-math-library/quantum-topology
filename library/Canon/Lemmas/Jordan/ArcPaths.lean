/-
Arcs with some free ends, and every other end shared by exactly two of them.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Theta
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paths and cycles of arcs

Finitely many arcs meet only at common ends.  An end in a given set `E` belongs to one arc alone,
any other end to exactly two.  Their union is that of disjoint arcs with both ends and nothing
else in `E` and of disjoint Jordan curves missing `E`: two arcs at an end off `E` either close up
or join to a longer one.  If the distance of the ends of each arc is bounded by its weight, the
sum of these distances for the longer arcs is at most the sum of the weights, and less by `g` if
two neighbours span that much less than their weights.

## Main results

* `Jordan.exists_paths_of_arcs`, `Jordan.exists_paths_of_arcs_saving`
-/

open Set

namespace Jordan

variable {X : Type*}

open Classical in
/-- `1` if `x` is `p` or `q`, else `0`. -/
private noncomputable def endCount (p q x : X) : ℕ :=
  if x = p ∨ x = q then 1 else 0

private theorem endCount_of_mem {p q x : X} (h : x = p ∨ x = q) : endCount p q x = 1 := if_pos h

private theorem endCount_of_not_mem {p q x : X} (h : ¬(x = p ∨ x = q)) : endCount p q x = 0 :=
  if_neg h

variable [TopologicalSpace X] {ι : Type*} {E : Set X} {δ : X → X → ℝ} {I : Finset ι}
  {A : ι → Set X} {a b : ι → X} {w : ι → ℝ}

open Classical in
/-- Weighted arcs meeting only at ends, one arc at each end in `E` and two at any other. -/
private structure IsArcNet (E : Set X) (δ : X → X → ℝ) (I : Finset ι) (A : ι → Set X)
    (a b : ι → X) (w : ι → ℝ) : Prop where
  arc : ∀ i ∈ I, IsArc (A i) (a i) (b i)
  meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ A i ∩ A j, x = a i ∨ x = b i
  free : ∀ i ∈ I, ∀ x ∈ A i ∩ E, x = a i ∨ x = b i
  degree : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) →
    ∑ l ∈ I, endCount (a l) (b l) x = if x ∈ E then 1 else 2
  weight : ∀ i ∈ I, δ (a i) (b i) ≤ w i

/-- Two arcs at an end leave no room for a third. -/
private theorem IsArcNet.eq_or_eq (h : IsArcNet E δ I A a b w) {i j k : ι} {x : X}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hij : j ≠ i)
    (hxi : x = a i ∨ x = b i) (hxj : x = a j ∨ x = b j) (hxk : x = a k ∨ x = b k) :
    k = i ∨ k = j := by
  classical
  by_contra hne
  rw [not_or] at hne
  have hle : ∑ l ∈ I, endCount (a l) (b l) x ≤ 2 :=
    (h.degree i hi x hxi).le.trans (by split <;> omega)
  rw [← Finset.add_sum_erase I _ hi, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, hj⟩),
    endCount_of_mem hxi, endCount_of_mem hxj] at hle
  have := Finset.single_le_sum (f := fun l => endCount (a l) (b l) x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, hk⟩⟩)
  rw [endCount_of_mem hxk] at this
  omega

/-- An end shared by two arcs is off `E`. -/
private theorem IsArcNet.not_mem (h : IsArcNet E δ I A a b w) {i j : ι} {x : X} (hi : i ∈ I)
    (hj : j ∈ I) (hij : j ≠ i) (hxi : x = a i ∨ x = b i) (hxj : x = a j ∨ x = b j) : x ∉ E := by
  classical
  intro hxE
  have := h.degree i hi x hxi
  rw [if_pos hxE, ← Finset.add_sum_erase I _ hi, endCount_of_mem hxi] at this
  have hle := Finset.single_le_sum (f := fun l => endCount (a l) (b l) x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hij, hj⟩)
  rw [endCount_of_mem hxj] at hle
  omega

open Classical in
/-- Two arcs with one common end are joined. -/
private theorem IsArcNet.join (h : IsArcNet E δ I A a b w) {i j : ι} {p q m : X} (hi : i ∈ I)
    (hj : j ∈ I) (hji : j ≠ i) (hpq : p ≠ q)
    (hendi : ∀ x, (x = a i ∨ x = b i) ↔ (x = p ∨ x = m))
    (hendj : ∀ x, (x = a j ∨ x = b j) ↔ (x = q ∨ x = m))
    (hpi : IsArc (A i) p m) (hqj : IsArc (A j) q m) {c : ℝ} (hc : δ p q ≤ c) :
    IsArcNet E δ (I.erase j) (Function.update A i (A i ∪ A j)) (Function.update a i p)
        (Function.update b i q) (Function.update w i c) ∧
      ⋃ k ∈ I.erase j, Function.update A i (A i ∪ A j) k = ⋃ k ∈ I, A k ∧
      ∑ k ∈ I.erase j, Function.update w i c k + (w i + w j) = (∑ k ∈ I, w k) + c := by
  set J := I.erase j
  have hJ : ∀ k, k ∈ J ↔ k ∈ I ∧ k ≠ j := fun k => by
    simp only [J, Finset.mem_erase]
    tauto
  have hiJ : i ∈ J := (hJ i).2 ⟨hi, hji.symm⟩
  have hp : p = a i ∨ p = b i := (hendi p).2 (Or.inl rfl)
  have hq : q = a j ∨ q = b j := (hendj q).2 (Or.inl rfl)
  have hmi : m = a i ∨ m = b i := (hendi m).2 (Or.inr rfl)
  have hmj : m = a j ∨ m = b j := (hendj m).2 (Or.inr rfl)
  have hne : ∀ k ∈ I, k ≠ i → k ≠ j → ∀ x, (x = a k ∨ x = b k) → x ≠ m :=
    fun k hk hki hkj x hx e =>
      (h.eq_or_eq hi hj hk hji (e ▸ hmi) (e ▸ hmj) hx).elim hki hkj
  have hold : ∀ k, k ≠ i → Function.update A i (A i ∪ A j) k = A k ∧
      Function.update a i p k = a k ∧ Function.update b i q k = b k := fun k hk =>
    ⟨Function.update_of_ne hk _ _, Function.update_of_ne hk _ _, Function.update_of_ne hk _ _⟩
  have hij : A i ∩ A j = {m} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2
      ⟨hpi.right_mem, hqj.right_mem⟩)
    rcases (hendi x).1 (h.meet i hi j hj hji.symm x hx) with h1 | h1
    · exact ((hendj x).1 (h.meet j hj i hi hji x hx.symm)).elim
        (fun h2 => absurd (h1.symm.trans h2) hpq) id
    · exact h1
  -- a point of the new arc which is an old end other than `m` is a new end
  have hends : ∀ x, x ≠ m → (x = a i ∨ x = b i) ∨ (x = a j ∨ x = b j) →
      x = p ∨ x = q := fun x hxm h => h.elim
    (fun h => Or.inl (((hendi x).1 h).resolve_right hxm))
    fun h => Or.inr (((hendj x).1 h).resolve_right hxm)
  refine ⟨⟨fun k hk => ?_, fun k hk l hl hkl x hx => ?_, fun k hk x hx => ?_,
    fun k hk x hx => ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      exact hpi.union hqj.symm hij
    · rw [(hold k hki).1, (hold k hki).2.1, (hold k hki).2.2]
      exact h.arc k ((hJ k).1 hk).1
  · obtain ⟨hkI, hkj⟩ := (hJ k).1 hk
    obtain ⟨hlI, hlj⟩ := (hJ l).1 hl
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, (hold l hkl.symm).1] at hx
      simp only [Function.update_self]
      rcases hx with ⟨hx | hx, hxl⟩
      · exact hends x (hne l hlI hkl.symm hlj x (h.meet l hlI k hi hkl.symm x ⟨hxl, hx⟩))
          (Or.inl (h.meet k hi l hlI hkl x ⟨hx, hxl⟩))
      · exact hends x (hne l hlI hkl.symm hlj x (h.meet l hlI j hj hlj x ⟨hxl, hx⟩))
          (Or.inr (h.meet j hj l hlI hlj.symm x ⟨hx, hxl⟩))
    · rw [(hold k hki).1] at hx
      rw [(hold k hki).2.1, (hold k hki).2.2]
      by_cases hli : l = i
      · subst hli
        rw [Function.update_self] at hx
        exact hx.2.elim (fun h' => h.meet k hkI l hi hki x ⟨hx.1, h'⟩)
          fun h' => h.meet k hkI j hj hkj x ⟨hx.1, h'⟩
      · exact h.meet k hkI l hlI hkl x ⟨hx.1, (hold l hli).1 ▸ hx.2⟩
  · by_cases hki : k = i
    · subst hki
      rw [Function.update_self] at hx
      simp only [Function.update_self]
      refine hends x (fun e => h.not_mem hi hj hji hmi hmj (e ▸ hx.2)) ?_
      exact hx.1.elim (fun h' => Or.inl (h.free k hi x ⟨h', hx.2⟩))
        fun h' => Or.inr (h.free j hj x ⟨h', hx.2⟩)
    · rw [(hold k hki).2.1, (hold k hki).2.2]
      exact h.free k ((hJ k).1 hk).1 x ((hold k hki).1 ▸ hx)
  · obtain ⟨hkI, hkj⟩ := (hJ k).1 hk
    obtain ⟨hxm, l, hl, hxl⟩ : x ≠ m ∧ ∃ l ∈ I, x = a l ∨ x = b l := by
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self] at hx
        rcases hx with rfl | rfl
        exacts [⟨hpi.ne, k, hi, hp⟩, ⟨hqj.ne, j, hj, hq⟩]
      · rw [(hold k hki).2.1, (hold k hki).2.2] at hx
        exact ⟨hne k hkI hki hkj x hx, k, hkI, hx⟩
    have he : endCount (Function.update a i p i) (Function.update b i q i) x =
        endCount (a i) (b i) x + endCount (a j) (b j) x := by
      simp only [Function.update_self]
      by_cases hxp : x = p
      · rw [endCount_of_mem (Or.inl hxp), endCount_of_mem (hxp ▸ hp), endCount_of_not_mem
          fun h' => hpq (hxp.symm.trans (((hendj x).1 h').resolve_right hxm))]
      · rw [endCount_of_not_mem fun h' => hxp (((hendi x).1 h').resolve_right hxm), zero_add]
        by_cases hxq : x = q
        · rw [endCount_of_mem (Or.inr hxq), endCount_of_mem (hxq ▸ hq)]
        · rw [endCount_of_not_mem fun h' => h'.elim hxp hxq,
            endCount_of_not_mem fun h' => hxq (((hendj x).1 h').resolve_right hxm)]
    rw [← h.degree l hl x hxl, ← Finset.add_sum_erase J _ hiJ, ← Finset.add_sum_erase I _ hj,
      ← Finset.add_sum_erase J _ hiJ, he, Finset.sum_congr rfl fun k' hk' => by
        rw [(hold k' (Finset.mem_erase.1 hk').1).2.1, (hold k' (Finset.mem_erase.1 hk').1).2.2]]
    ring
  · by_cases hki : k = i
    · subst hki
      simpa only [Function.update_self] using hc
    · rw [(hold k hki).2.1, (hold k hki).2.2, Function.update_of_ne hki]
      exact h.weight k ((hJ k).1 hk).1
  · ext x
    simp only [mem_iUnion₂, hJ]
    constructor
    · rintro ⟨k, ⟨hk, -⟩, h'⟩
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self] at h'
        exact h'.elim (fun h' => ⟨_, hk, h'⟩) fun h' => ⟨j, hj, h'⟩
      · exact ⟨k, hk, (hold k hki).1 ▸ h'⟩
    · rintro ⟨k, hk, h'⟩
      by_cases hkj : k = j
      · exact ⟨i, ⟨hi, hji.symm⟩, by rw [Function.update_self]; exact Or.inr (hkj ▸ h')⟩
      by_cases hki : k = i
      · exact ⟨i, ⟨hi, hji.symm⟩, by rw [Function.update_self]; exact Or.inl (hki ▸ h')⟩
      · exact ⟨k, ⟨hk, hkj⟩, (hold k hki).1.symm ▸ h'⟩
  · rw [← Finset.add_sum_erase I _ hj, ← Finset.add_sum_erase J _ hiJ,
      ← Finset.add_sum_erase J _ hiJ, Function.update_self,
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.1 hk).1 _ _]
    ring

open Classical in
/-- Paths and cycles of a net of `n` arcs. -/
private theorem exists_paths_of_card [T2Space X] (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (hnn : ∀ x y, 0 ≤ δ x y) (n : ℕ) :
    ∀ (I : Finset ι) (A : ι → Set X) (a b : ι → X) (w : ι → ℝ), I.card = n →
      IsArcNet E δ I A a b w →
      ∃ J ⊆ I, ∃ (B : ι → Set X) (p q : ι → X) (𝒞 : Set (Set X)), 𝒞.Finite ∧
        (∀ C ∈ 𝒞, IsJordanCurve C ∧ Disjoint C E) ∧
        (∀ k ∈ J, IsArc (B k) (p k) (q k) ∧ B k ∩ E = {p k, q k}) ∧ InjOn B J ∧
        (B '' J ∪ 𝒞).PairwiseDisjoint id ∧ ⋃₀ (B '' J ∪ 𝒞) = ⋃ i ∈ I, A i ∧
        ∑ k ∈ J, δ (p k) (q k) ≤ ∑ i ∈ I, w i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro I A a b w hn hA
  by_cases hfree : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) → x ∈ E
  · -- the arcs are disjoint
    have key : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) := fun i hi j hj hij =>
      disjoint_left.2 fun x hxi hxj =>
        have h1 := hA.meet i hi j hj hij x ⟨hxi, hxj⟩
        hA.not_mem hi hj hij.symm h1 (hA.meet j hj i hi hij.symm x ⟨hxj, hxi⟩) (hfree i hi x h1)
    have hinj : InjOn A I := fun i hi j hj h => by_contra fun hij =>
      disjoint_left.1 (key i hi j hj hij) (hA.arc i hi).left_mem (h ▸ (hA.arc i hi).left_mem)
    refine ⟨I, subset_rfl, A, a, b, ∅, finite_empty, by simp, fun i hi => ⟨hA.arc i hi, ?_⟩, hinj,
      ?_, ?_, Finset.sum_le_sum hA.weight⟩
    · refine Subset.antisymm (fun x hx => hA.free i hi x hx) ?_
      rintro x (rfl | rfl)
      exacts [⟨(hA.arc i hi).left_mem, hfree i hi _ (Or.inl rfl)⟩,
        ⟨(hA.arc i hi).right_mem, hfree i hi _ (Or.inr rfl)⟩]
    · rw [union_empty]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      exact key i hi j hj fun h => hne (h ▸ rfl)
    · rw [union_empty, sUnion_image]
      simp
  push Not at hfree
  obtain ⟨i, hi, m, hmi, hmE⟩ := hfree
  have hdm := hA.degree i hi m hmi
  rw [if_neg hmE, ← Finset.add_sum_erase I _ hi, endCount_of_mem hmi] at hdm
  obtain ⟨j, hj₀, hmj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := I.erase i) (f := fun l => endCount (a l) (b l) m) (by omega)
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj₀
  replace hmj : m = a j ∨ m = b j := by_contra fun h => hmj (endCount_of_not_mem h)
  -- the arcs at `m`, read from their other ends
  have orient : ∀ k ∈ I, (m = a k ∨ m = b k) → ∃ p, IsArc (A k) p m ∧ δ p m ≤ w k ∧
      ∀ x, (x = a k ∨ x = b k) ↔ (x = p ∨ x = m) := by
    intro k hk h
    rcases h with rfl | rfl
    · exact ⟨b k, (hA.arc k hk).symm, hsymm (b k) (a k) ▸ hA.weight k hk, fun x => or_comm⟩
    · exact ⟨a k, hA.arc k hk, hA.weight k hk, fun x => Iff.rfl⟩
  obtain ⟨p, hpi, hwi, hendi⟩ := orient i hi hmi
  obtain ⟨q, hqj, hwj, hendj⟩ := orient j hj hmj
  by_cases hloop : p = q
  · -- a circle of two arcs
    subst hloop
    set J := (I.erase i).erase j
    have hJ : ∀ k, k ∈ J ↔ k ∈ I ∧ k ≠ i ∧ k ≠ j := fun k => by
      simp only [J, Finset.mem_erase]
      tauto
    have hboth : ∀ x, (x = p ∨ x = m) → (x = a i ∨ x = b i) ∧ (x = a j ∨ x = b j) := fun x hx =>
      ⟨(hendi x).2 hx, (hendj x).2 hx⟩
    have hno : ∀ k ∈ J, ∀ x, (x = p ∨ x = m) → ¬(x = a k ∨ x = b k) := fun k hk x hx hxk =>
      ((hJ k).1 hk).2.1 <| (hA.eq_or_eq hi hj ((hJ k).1 hk).1 hji (hboth x hx).1 (hboth x hx).2
        hxk).resolve_right ((hJ k).1 hk).2.2
    have hsum : ∀ f : ι → ℝ, ∑ l ∈ I, f l = f i + f j + ∑ l ∈ J, f l := fun f => by
      rw [← Finset.add_sum_erase I f hi, ← Finset.add_sum_erase _ f
        (Finset.mem_erase.2 ⟨hji, hj⟩)]
      ring
    obtain ⟨J', hsub, B, p', q', 𝒞, hfin, hcur, hB, hinj, hdis, hun, hs⟩ := ih J.card
      (hn ▸ Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem hi)) J A a b w rfl
      ⟨fun k hk => hA.arc k ((hJ k).1 hk).1,
      fun k hk l hl => hA.meet k ((hJ k).1 hk).1 l ((hJ l).1 hl).1,
      fun k hk => hA.free k ((hJ k).1 hk).1,
      fun k hk x hx => by
        rw [← hA.degree k ((hJ k).1 hk).1 x hx, ← Finset.add_sum_erase I _ hi,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hji, hj⟩),
          endCount_of_not_mem fun h => hno k hk x ((hendi x).1 h) hx,
          endCount_of_not_mem fun h => hno k hk x ((hendj x).1 h) hx, zero_add, zero_add],
      fun k hk => hA.weight k ((hJ k).1 hk).1⟩
    have hCE : Disjoint (A i ∪ A j) E := disjoint_left.2 fun x hx hxE => by
      have : x = p ∨ x = m := hx.elim (fun h => (hendi x).1 (hA.free i hi x ⟨h, hxE⟩))
        fun h => (hendj x).1 (hA.free j hj x ⟨h, hxE⟩)
      exact hA.not_mem hi hj hji (hboth x this).1 (hboth x this).2 hxE
    refine ⟨J', hsub.trans fun k hk => ((hJ k).1 hk).1, B, p', q', insert (A i ∪ A j) 𝒞,
      hfin.insert _, ?_, hB, hinj, ?_, ?_, hs.trans ?_⟩
    · rintro C (rfl | hC)
      · refine ⟨hpi.isJordanCurve_union hqj.symm (Subset.antisymm
          (fun x hx => (hendi x).1 (hA.meet i hi j hj hji.symm x hx)) ?_), hCE⟩
        rintro x (rfl | rfl)
        exacts [⟨hpi.left_mem, hqj.left_mem⟩, ⟨hpi.right_mem, hqj.right_mem⟩]
      · exact hcur C hC
    · rw [union_insert]
      refine hdis.insert fun C hC _ => ?_
      refine disjoint_left.2 fun x hx hxC => ?_
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hun.le (mem_sUnion_of_mem hxC hC))
      obtain ⟨hkI, hki, hkj⟩ := (hJ k).1 hk
      rcases hx with hx | hx
      · exact hno k hk x ((hendi x).1 (hA.meet i hi k hkI (Ne.symm hki) x ⟨hx, hxk⟩))
          (hA.meet k hkI i hi hki x ⟨hxk, hx⟩)
      · exact hno k hk x ((hendj x).1 (hA.meet j hj k hkI (Ne.symm hkj) x ⟨hx, hxk⟩))
          (hA.meet k hkI j hj hkj x ⟨hxk, hx⟩)
    · rw [union_insert, sUnion_insert, hun]
      ext x
      simp only [mem_union, mem_iUnion₂, hJ]
      constructor
      · rintro ((h | h) | ⟨k, hk, h⟩)
        exacts [⟨i, hi, h⟩, ⟨j, hj, h⟩, ⟨k, hk.1, h⟩]
      · rintro ⟨k, hk, h⟩
        by_cases hki : k = i
        · exact Or.inl (Or.inl (hki ▸ h))
        by_cases hkj : k = j
        · exact Or.inl (Or.inr (hkj ▸ h))
        · exact Or.inr ⟨k, ⟨hk, hki, hkj⟩, h⟩
    · rw [hsum w]
      linarith [(hnn p m).trans hwi, (hnn p m).trans hwj]
  · -- two arcs joined
    obtain ⟨hnet, hunion, hweight⟩ := hA.join hi hj hji hloop hendi hendj hpi hqj
      (c := w i + w j) (by linarith [htri p m q, hsymm q m, hwi, hwj])
    obtain ⟨J', hsub, B, p', q', 𝒞, hfin, hcur, hB, hinj, hdis, hun, hs⟩ :=
      ih _ (hn ▸ Finset.card_erase_lt_of_mem hj) _ _ _ _ _ rfl hnet
    exact ⟨J', hsub.trans (Finset.erase_subset _ _), B, p', q', 𝒞, hfin, hcur, hB, hinj, hdis,
      hun.trans hunion, hs.trans (by linarith)⟩

open Classical in
private theorem isArcNet_of_hend (harc : ∀ i ∈ I, IsArc (A i) (a i) (b i))
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ A i ∩ A j, x = a i ∨ x = b i)
    (hE : ∀ i ∈ I, ∀ x ∈ A i ∩ E, x = a i ∨ x = b i)
    (hend : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) → (x ∈ E ∧ ∀ j ∈ I, x ∈ A j → j = i) ∨
      (x ∉ E ∧ ∃! j, j ∈ I ∧ j ≠ i ∧ (x = a j ∨ x = b j)))
    (hw : ∀ i ∈ I, δ (a i) (b i) ≤ w i) : IsArcNet E δ I A a b w := by
  refine ⟨harc, hmeet, hE, fun i hi x hx => ?_, hw⟩
  rw [← Finset.add_sum_erase I _ hi, endCount_of_mem hx]
  rcases hend i hi x hx with ⟨hxE, h⟩ | ⟨hxE, j, ⟨hj, hji, hxj⟩, hu⟩
  · have hzero : ∀ k ∈ I.erase i, endCount (a k) (b k) x = 0 := fun k hk => by
      obtain ⟨hki, hkI⟩ := Finset.mem_erase.1 hk
      refine endCount_of_not_mem fun hxk => hki (h k hkI ?_)
      rcases hxk with rfl | rfl
      exacts [(harc k hkI).left_mem, (harc k hkI).right_mem]
    rw [if_pos hxE, Finset.sum_eq_zero hzero, add_zero]
  · rw [if_neg hxE, Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hji, hj⟩) fun k hk hkj =>
      endCount_of_not_mem fun hxk => hkj (hu k ⟨Finset.mem_of_mem_erase hk,
        (Finset.mem_erase.1 hk).1, hxk⟩), endCount_of_mem hxj]

/-- **Paths and cycles of arcs**: their union is that of disjoint arcs with both ends and nothing
else in `E` and of disjoint Jordan curves missing `E`; the sum of the distances of the ends of the
former is at most the sum of the weights. -/
theorem exists_paths_of_arcs [T2Space X] (harc : ∀ i ∈ I, IsArc (A i) (a i) (b i))
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ A i ∩ A j, x = a i ∨ x = b i)
    (hE : ∀ i ∈ I, ∀ x ∈ A i ∩ E, x = a i ∨ x = b i)
    (hend : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) → (x ∈ E ∧ ∀ j ∈ I, x ∈ A j → j = i) ∨
      (x ∉ E ∧ ∃! j, j ∈ I ∧ j ≠ i ∧ (x = a j ∨ x = b j)))
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hnn : ∀ x y, 0 ≤ δ x y) (hw : ∀ i ∈ I, δ (a i) (b i) ≤ w i) :
    ∃ J ⊆ I, ∃ (B : ι → Set X) (p q : ι → X) (𝒞 : Set (Set X)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, IsJordanCurve C ∧ Disjoint C E) ∧
      (∀ k ∈ J, IsArc (B k) (p k) (q k) ∧ B k ∩ E = {p k, q k}) ∧ InjOn B J ∧
      (B '' J ∪ 𝒞).PairwiseDisjoint id ∧ ⋃₀ (B '' J ∪ 𝒞) = ⋃ i ∈ I, A i ∧
      ∑ k ∈ J, δ (p k) (q k) ≤ ∑ i ∈ I, w i :=
  exists_paths_of_card hsymm htri hnn _ I A a b w rfl (isArcNet_of_hend harc hmeet hE hend hw)

open Classical in
/-- **Paths and cycles of arcs with a saving**: if two neighbours, with other ends `x ≠ z`, span
less than their weights by `g`, then the longer arcs save `g`. -/
theorem exists_paths_of_arcs_saving [T2Space X] (harc : ∀ i ∈ I, IsArc (A i) (a i) (b i))
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ A i ∩ A j, x = a i ∨ x = b i)
    (hE : ∀ i ∈ I, ∀ x ∈ A i ∩ E, x = a i ∨ x = b i)
    (hend : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) → (x ∈ E ∧ ∀ j ∈ I, x ∈ A j → j = i) ∨
      (x ∉ E ∧ ∃! j, j ∈ I ∧ j ≠ i ∧ (x = a j ∨ x = b j)))
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hnn : ∀ x y, 0 ≤ δ x y) (hw : ∀ i ∈ I, δ (a i) (b i) ≤ w i) {i j : ι} (hi : i ∈ I)
    (hj : j ∈ I) (hij : i ≠ j) {x y z : X} (hxy : x = a i ∧ y = b i ∨ x = b i ∧ y = a i)
    (hyz : y = a j ∧ z = b j ∨ y = b j ∧ z = a j) (hxz : x ≠ z) {g : ℝ}
    (hg : δ x z + g ≤ w i + w j) :
    ∃ J ⊆ I, ∃ (B : ι → Set X) (p q : ι → X) (𝒞 : Set (Set X)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, IsJordanCurve C ∧ Disjoint C E) ∧
      (∀ k ∈ J, IsArc (B k) (p k) (q k) ∧ B k ∩ E = {p k, q k}) ∧ InjOn B J ∧
      (B '' J ∪ 𝒞).PairwiseDisjoint id ∧ ⋃₀ (B '' J ∪ 𝒞) = ⋃ i ∈ I, A i ∧
      ∑ k ∈ J, δ (p k) (q k) + g ≤ ∑ i ∈ I, w i := by
  have hA := isArcNet_of_hend harc hmeet hE hend hw
  have hi' : IsArc (A i) x y ∧ ∀ c, (c = a i ∨ c = b i) ↔ (c = x ∨ c = y) := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨harc i hi, fun c => Iff.rfl⟩, ⟨(harc i hi).symm, fun c => or_comm⟩]
  have hj' : IsArc (A j) z y ∧ ∀ c, (c = a j ∨ c = b j) ↔ (c = z ∨ c = y) := by
    rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨(harc j hj).symm, fun c => or_comm⟩, ⟨harc j hj, fun c => Iff.rfl⟩]
  obtain ⟨hnet, hunion, hweight⟩ := hA.join hi hj hij.symm hxz hi'.2 hj'.2 hi'.1 hj'.1
    (c := w i + w j - g) (by linarith)
  obtain ⟨J, hsub, B, p, q, 𝒞, hfin, hcur, hB, hinj, hdis, hun, hs⟩ :=
    exists_paths_of_card hsymm htri hnn _ _ _ _ _ _ rfl hnet
  exact ⟨J, hsub.trans (Finset.erase_subset _ _), B, p, q, 𝒞, hfin, hcur, hB, hinj, hdis,
    hun.trans hunion, by linarith⟩

end Jordan
