/-
Connection of the standard basis by non-zero pairings.
-/
import Canon.Lemmas.Greene.JustRightBridge
import Canon.Lemmas.Greene.IntersectionGraph.Cycle

/-!
# The pairing graph of a standard basis

The pairing graph of the standard vectors of index `1, …, m` of a changemaker: two are joined if
their pairing is not zero.  Every index is joined, through smaller ones, to `1` or to the first
index of norm at least three (Greene, Lemma 5.1), so there are at most two components.

## Main definitions

* `Greene.IsChangemaker.PairReach σ m i j`: a chain of non-zero pairings inside `1, …, m`.
* `Greene.IsChangemaker.PairingConnected σ m`: any two such indices are joined.

## Main statements

* `Greene.IsChangemaker.pairReach_pred_one_or_first`: the two roots.
* `Greene.IsJustRightUpTo.reach_of_pairReach`: agreement with `JustRight.Reach`.
* `Greene.IsChangemaker.exists_isJustRightUpTo`: vectors without gap are just right.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace IsChangemaker

/-- Two indices up to `m` whose standard vectors pair non-trivially. -/
def PairStep (σ : Fin (n + 1) → ℤ) (m : ℕ) (i j : Idx n) : Prop :=
  standardVector σ i ⬝ᵥ standardVector σ j ≠ 0 ∧ i ≠ j ∧ ((i : Fin (n + 1)) : ℕ) ≤ m ∧
    ((j : Fin (n + 1)) : ℕ) ≤ m

/-- A chain of non-zero pairings inside the indices up to `m`. -/
def PairReach (σ : Fin (n + 1) → ℤ) (m : ℕ) (i j : Idx n) : Prop :=
  Relation.ReflTransGen (PairStep σ m) i j

/-- Any two indices up to `m` are joined by non-zero pairings. -/
def PairingConnected (σ : Fin (n + 1) → ℤ) (m : ℕ) : Prop :=
  ∀ i j : Idx n, ((i : Fin (n + 1)) : ℕ) ≤ m → ((j : Fin (n + 1)) : ℕ) ≤ m → PairReach σ m i j

/-- A chain can be read backwards. -/
theorem PairReach.symm {m : ℕ} {i j : Idx n} (h : PairReach σ m i j) : PairReach σ m j i := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
    exact .head ⟨by rw [dotProduct_comm]; exact hl.1, hl.2.1.symm, hl.2.2.2, hl.2.2.1⟩ ih

/-- Chains compose. -/
theorem PairReach.trans {m : ℕ} {i j l : Idx n} (h : PairReach σ m i j)
    (h' : PairReach σ m j l) : PairReach σ m i l := Relation.ReflTransGen.trans h h'

/-- Chains grow with the segment. -/
theorem PairReach.mono {m m' : ℕ} (hm : m ≤ m') {i j : Idx n} (h : PairReach σ m i j) :
    PairReach σ m' i j := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih => exact .tail ih ⟨hl.1, hl.2.1, hl.2.2.1.trans hm, hl.2.2.2.trans hm⟩

/-- A chain of unbreakable vectors below `l` is a chain in the graph avoiding `l`. -/
theorem PairReach.connects (M : LinearModel σ) (h : IsChangemaker σ) {m : ℕ} {i j l : Idx n}
    (hu : ∀ x : Idx n, ((x : Fin (n + 1)) : ℕ) ≤ m → h.Unbreakable x)
    (hl : m < ((l : Fin (n + 1)) : ℕ)) (hr : PairReach σ m i j) :
    M.Connects h (fun x => x ≠ l) i j := by
  induction hr with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    exact .tail ih ⟨(M.adj_iff h hab.2.1 (hu a hab.2.2.1) (hu b hab.2.2.2)).2 hab.1,
      fun e => by rw [← e] at hl; exact absurd hab.2.2.1 (by omega),
      fun e => by rw [← e] at hl; exact absurd hab.2.2.2 (by omega)⟩

/-- The first index of the support of a vector that is not tight pairs with it to `-1`. -/
theorem dotProduct_min_maxSet {a j : Fin (n + 1)} (hj : ¬ IsTightAt σ j)
    (haj : a ∈ maxSet σ j) (hmin : ∀ x ∈ maxSet σ j, a ≤ x) :
    standardVector σ a ⬝ᵥ standardVector σ j = -1 := by
  have hlt := lt_of_mem_maxSet haj
  rw [dotProduct_comm, dotProduct_standardVector_of_not_isTightAt hj, standardVector_of_gt hlt,
    sum_eq_single a]
  · simp
  · exact fun x hx hne => standardVector_of_gt ((hmin x hx).lt_of_ne hne.symm)
  · exact fun hna => absurd haj hna

variable (h : IsChangemaker σ)
include h

/-- Below the first vector of norm at least three a vector has no gap: with an index its support
has every later one before that vector. -/
theorem mem_maxSet_of_small {j a x : Fin (n + 1)} (hj : ¬ IsTightAt σ j) (ha : a ∈ maxSet σ j)
    (hax : a ≤ x) (hxj : x < j)
    (hsmall : ∀ y : Fin (n + 1), a < y → y ≤ x → standardVector σ y ⬝ᵥ standardVector σ y = 2) :
    x ∈ maxSet σ j := by
  rw [Fin.le_def] at hax
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hax
  induction d generalizing x with
  | zero => exact (Fin.ext (by omega) : a = x) ▸ ha
  | succ d ih =>
    rw [Fin.lt_def] at hxj
    have hy : (a : ℕ) + d < n + 1 := by have := x.isLt; omega
    have hmem := ih (x := ⟨(a : ℕ) + d, hy⟩) (by simp) (by rw [Fin.lt_def]; simp; omega)
      (fun z hz hz' => hsmall z hz (by rw [Fin.le_def] at hz' ⊢; simp at hz'; omega))
      rfl
    by_contra hx
    have h3 := h.three_le_dotProduct_self_of_gappy hj hmem (by simp; omega) (Fin.lt_def.2 hxj) hx
    have h2 := hsmall x (by rw [Fin.lt_def]; omega) le_rfl
    omega

/-- A tight vector pairs with the first basis vector, when that is not tight, to `1`. -/
theorem dotProduct_one_of_isTightAt {t o : Fin (n + 1)} (ho : (o : ℕ) = 1) (hto : o < t)
    (ht : IsTightAt σ t) (hot : ¬ IsTightAt σ o) :
    standardVector σ o ⬝ᵥ standardVector σ t = 1 := by
  have hsub : maxSet σ o = {0} := by
    ext x
    rw [mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ h.mem_maxSet_of_succ
      (by rw [Fin.val_zero, ho]) hot⟩
    have := Fin.lt_def.1 (lt_of_mem_maxSet hx)
    exact Fin.ext (by rw [Fin.val_zero]; omega)
  have h0 : (0 : Fin (n + 1)) < t := by
    rw [Fin.lt_def, Fin.val_zero]; rw [Fin.lt_def] at hto; omega
  rw [dotProduct_standardVector_of_not_isTightAt hot, hsub, sum_singleton,
    standardVector_of_isTightAt ht, standardVector_of_isTightAt ht, if_neg hto.ne,
    if_neg (fun e : o = 0 => by rw [e] at ho; simp at ho), if_pos hto, if_neg h0.ne, if_pos rfl]
  norm_num

/-- A vector supported from `0` pairs with the first vector of norm at least three. -/
theorem dotProduct_first_pos {s j : Fin (n + 1)} (hs0 : s ≠ 0) (hsj : s < j)
    (h3 : 3 ≤ standardVector σ s ⬝ᵥ standardVector σ s)
    (hsmall : ∀ y : Fin (n + 1), y ≠ 0 → y < s → standardVector σ y ⬝ᵥ standardVector σ y = 2)
    (h0 : (0 : Fin (n + 1)) ∈ maxSet σ j) (hj : ¬ IsTightAt σ j) :
    1 ≤ standardVector σ s ⬝ᵥ standardVector σ j := by
  have hall : ∀ x, x < s → x ∈ maxSet σ j := fun x hx =>
    h.mem_maxSet_of_small hj h0 (Fin.zero_le x) (hx.trans hsj) fun y hy hyx =>
      hsmall y hy.ne' (hyx.trans_lt hx)
  by_cases hst : IsTightAt σ s
  · rw [dotProduct_standardVector_of_isTightAt hs0 hst,
      standardVector_of_mem_maxSet hj h0]
    have hs1 : standardVector σ j s ≤ 1 := standardVector_le_one (Or.inl hj)
    have := Finset.sum_nonneg (s := Iio s) fun x hx =>
      standardVector_nonneg (σ := σ) ((mem_Iio.1 hx).trans hsj).ne
    have h0s : (0 : Fin (n + 1)) ∈ Iio s := mem_Iio.2 (Fin.pos_iff_ne_zero.2 hs0)
    rw [← add_sum_erase _ _ h0s, standardVector_of_mem_maxSet hj h0]
    have := Finset.sum_nonneg (s := (Iio s).erase 0) fun x hx =>
      standardVector_nonneg (σ := σ) ((mem_Iio.1 (mem_of_mem_erase hx)).trans hsj).ne
    omega
  · rw [dotProduct_standardVector_eq_card hst hj hsj,
      inter_eq_left.2 fun x hx => hall x (lt_of_mem_maxSet hx)]
    rw [dotProduct_self_of_not_isTightAt hst] at h3
    split_ifs <;> omega

/-- An index is joined to `1` through smaller ones unless its chain of first support indices ends
at the first vector of norm at least three. -/
theorem pairReach_pred_one_or_first {o s : Idx n} (ho : ((o : Fin (n + 1)) : ℕ) = 1)
    (h3 : 3 ≤ standardVector σ s ⬝ᵥ standardVector σ s)
    (hsmall : ∀ y : Fin (n + 1), y ≠ 0 → y < s → standardVector σ y ⬝ᵥ standardVector σ y = 2)
    (j : Idx n) :
    PairReach σ ((j : Fin (n + 1)) : ℕ) j o ∨ PairReach σ ((j : Fin (n + 1)) : ℕ) j s := by
  obtain ⟨⟨jv, hjv⟩, hj0⟩ := j
  induction jv using Nat.strong_induction_on with
  | _ jv ih =>
    have hjv1 : 1 ≤ jv := by
      rcases Nat.eq_zero_or_pos jv with rfl | hp
      · exact absurd rfl hj0
      · exact hp
    set j : Idx n := ⟨⟨jv, hjv⟩, hj0⟩ with hjdef
    by_cases hjo : j = o
    · exact Or.inl (hjo ▸ .refl)
    by_cases hjs : j = s
    · exact Or.inr (hjs ▸ .refl)
    have hoj : (o : Fin (n + 1)) < j := by
      rw [Fin.lt_def]
      have : jv ≠ 1 := fun e => hjo (Subtype.ext (Fin.ext (by rw [ho]; exact e)))
      simp [hjdef]
      omega
    by_cases hjt : IsTightAt σ (j : Fin (n + 1))
    · by_cases hot : IsTightAt σ (o : Fin (n + 1))
      · left
        refine .single ⟨?_, fun e => hjo e, le_rfl, (Fin.lt_def.1 hoj).le⟩
        rw [dotProduct_comm, dotProduct_of_isTightAt_of_isTightAt o.2 hot hjt hoj]
        omega
      · left
        refine .single ⟨?_, fun e => hjo e, le_rfl, (Fin.lt_def.1 hoj).le⟩
        rw [dotProduct_comm, h.dotProduct_one_of_isTightAt ho hoj hjt hot]
        norm_num
    obtain ⟨p, hp⟩ := IsChangemaker.exists_pred j.2
    have hne : (maxSet σ (j : Fin (n + 1))).Nonempty := ⟨p, h.mem_maxSet_of_succ hp hjt⟩
    obtain ⟨a, ha, hmin⟩ : ∃ a ∈ maxSet σ (j : Fin (n + 1)),
        ∀ x ∈ maxSet σ (j : Fin (n + 1)), a ≤ x :=
      ⟨_, min'_mem _ hne, fun x hx => min'_le _ x hx⟩
    have haj := lt_of_mem_maxSet ha
    by_cases ha0 : a = 0
    · subst ha0
      right
      have hsj : (s : Fin (n + 1)) < j := by
        rcases lt_trichotomy (s : Fin (n + 1)) j with e | e | e
        · exact e
        · exact absurd (Subtype.ext e).symm hjs
        · exfalso
          have h2 := hsmall j j.2 e
          rw [dotProduct_self_of_not_isTightAt hjt] at h2
          obtain ⟨b, hb⟩ := card_eq_one.1
            (show (maxSet σ (j : Fin (n + 1))).card = 1 by omega)
          have h1 := h.mem_maxSet_of_succ hp hjt
          rw [hb, mem_singleton] at h1 ha
          rw [Fin.lt_def] at hoj
          have : (p : ℕ) = 0 := by rw [h1, ← ha]; simp
          omega
      refine .single ⟨?_, fun e => hjs e, le_rfl, (Fin.lt_def.1 hsj).le⟩
      have := h.dotProduct_first_pos s.2 hsj h3 hsmall ha hjt
      rw [dotProduct_comm]
      omega
    · have hstep : PairReach σ ((j : Fin (n + 1)) : ℕ) j ⟨a, ha0⟩ := by
        refine .single ⟨?_, fun e => haj.ne (congrArg Subtype.val e).symm, le_rfl,
          (Fin.lt_def.1 haj).le⟩
        rw [dotProduct_comm, dotProduct_min_maxSet hjt ha hmin]
        norm_num
      exact (ih a (Fin.lt_def.1 haj) a.isLt ha0).imp
        (fun r => hstep.trans (r.mono (Fin.lt_def.1 haj).le))
        fun r => hstep.trans (r.mono (Fin.lt_def.1 haj).le)

/-- Standard vectors without gap are just right. -/
theorem exists_isJustRightUpTo {m : ℕ} (hm : m ≤ n)
    (hnt : ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≤ m → ¬ IsTightAt σ j)
    (hint : ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≤ m →
      ∀ a ∈ maxSet σ j, ∀ x, a ≤ x → x < j → x ∈ maxSet σ j) :
    ∃ low, IsJustRightUpTo σ low m := by
  classical
  refine ⟨fun jv => if hjv : jv < n + 1 then
    if hne : (maxSet σ ⟨jv, hjv⟩).Nonempty then (((maxSet σ ⟨jv, hjv⟩).min' hne : Fin (n + 1)) : ℕ)
      else 0 else 0, hm, fun j hj hjm => ?_⟩
  obtain ⟨p, hp⟩ := IsChangemaker.exists_pred hj
  have hne : (maxSet σ j).Nonempty := ⟨p, h.mem_maxSet_of_succ hp (hnt j hj hjm)⟩
  have hval : (⟨(j : ℕ), j.isLt⟩ : Fin (n + 1)) = j := rfl
  simp only [j.isLt, dif_pos, hval, hne]
  have hmem := min'_mem _ hne
  refine ⟨hnt j hj hjm, lt_of_mem_maxSet hmem, fun i => ⟨fun hi => ⟨min'_le _ i hi,
    lt_of_mem_maxSet hi⟩, fun hi => hint j hj hjm _ hmem i hi.1 hi.2⟩⟩

end IsChangemaker

namespace IsJustRightUpTo

variable {low : ℕ → ℕ} {m : ℕ}

/-- For just right vectors, chains of non-zero pairings are connections of the just right
graph. -/
theorem reach_of_pairReach (hR : IsJustRightUpTo σ low m) (M : LinearModel σ)
    (h : IsChangemaker σ) {l : ℕ} (hl : l ≤ m) {a b : Idx n}
    (hr : IsChangemaker.PairReach σ l a b) :
    JustRight.Reach low l ((a : Fin (n + 1)) : ℕ) ((b : Fin (n + 1)) : ℕ) := by
  induction hr with
  | refl => exact .refl
  | @tail c d _ e ih =>
    obtain ⟨e1, e2, e3, e4⟩ := e
    have hc : 1 ≤ ((c : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 c.2)
    have hd : 1 ≤ ((d : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 d.2)
    exact .tail ih ⟨hc, e3, hd, e4, (hR.adj_iff M h ⟨hc, e3.trans hl⟩ ⟨hd, e4.trans hl⟩).1
      ((M.adj_iff h e2 (hR.unbreakable h ⟨hc, e3.trans hl⟩)
        (hR.unbreakable h ⟨hd, e4.trans hl⟩)).2 e1)⟩

/-- For just right vectors, connections of the just right graph are chains of non-zero
pairings. -/
theorem pairReach_of_reach (hR : IsJustRightUpTo σ low m) (M : LinearModel σ)
    (h : IsChangemaker σ) {l : ℕ} (hl : l ≤ m) {a b : ℕ} (hr : JustRight.Reach low l a b)
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) :
    IsChangemaker.PairReach σ l (hR.idx a ha) (hR.idx b hb) := by
  induction hr with
  | refl => exact .refl
  | @tail c d _ e ih =>
    obtain ⟨hc1, hcl, hd1, hdl, hcd⟩ := e
    have hc : 1 ≤ c ∧ c ≤ m := ⟨hc1, hcl.trans hl⟩
    have hadj := (hR.adj_iff M h hc hb).2 hcd
    exact .tail (ih hc)
      ⟨(M.adj_iff h hadj.ne (hR.unbreakable h hc) (hR.unbreakable h hb)).1 hadj, hadj.ne, hcl, hdl⟩

end IsJustRightUpTo

end Greene
