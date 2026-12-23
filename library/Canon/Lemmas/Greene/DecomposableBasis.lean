/-
Disconnected segments of a standard basis have only just right vectors.
-/
import Canon.Lemmas.Greene.DecomposableStructure
import Canon.Lemmas.Greene.PairingConnected

/-!
# A decomposable changemaker lattice

Section 5 of Greene's paper on the lens space realisation problem: if the standard vectors of
index `1, …, m` of a changemaker lattice isometric to a sum of linear lattices have disconnected
pairing graph, then they are all just right and they are built by expansions from `A_{s,m}`,
`B_m`, `C_{s,m}` or the empty basis.

## Main statements

* `Greene.IsChangemaker.exists_first_of_not_pairingConnected`: Lemma 5.1.
* `Greene.IsChangemaker.exists_justRight_of_not_pairingConnected`: Lemma 5.2.
* `Greene.IsChangemaker.exists_decomposableShape_of_not_pairingConnected`: Proposition 5.7.
-/

open Finset

namespace Greene.IsChangemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Greene, Lemma 5.1.** A disconnected segment has a first vector `v_s` of norm at least three,
which is `-e_s + e_{s-1} + ⋯ + e_0` and is not joined to `v_1`; every index is joined to `1` or to
`s` through smaller ones. -/
theorem exists_first_of_not_pairingConnected (h : IsChangemaker σ) {m : ℕ} (hmn : m ≤ n)
    (hd : ¬ PairingConnected σ m) :
    ∃ o s : Idx n, ((o : Fin (n + 1)) : ℕ) = 1 ∧ ((o : Fin (n + 1)) : ℕ) < (s : Fin (n + 1)) ∧
      ((s : Fin (n + 1)) : ℕ) ≤ m ∧ ¬ IsTightAt σ (s : Fin (n + 1)) ∧
      maxSet σ (s : Fin (n + 1)) = Iio (s : Fin (n + 1)) ∧
      (∀ y : Fin (n + 1), y ≠ 0 → y < s → standardVector σ y ⬝ᵥ standardVector σ y = 2) ∧
      (∀ j : Idx n, PairReach σ ((j : Fin (n + 1)) : ℕ) j o ∨
        PairReach σ ((j : Fin (n + 1)) : ℕ) j s) ∧
      ¬ PairReach σ m o s := by
  classical
  by_cases hm1 : m = 0
  · refine absurd (fun i j hi _ => ?_) hd
    exact absurd (Fin.ext (by rw [Fin.val_zero]; omega)) i.2
  let o : Idx n := ⟨⟨1, by omega⟩, fun e => by
    have := congrArg Fin.val e
    simp at this⟩
  have ho : ((o : Fin (n + 1)) : ℕ) = 1 := rfl
  by_cases hex : ∃ j : ℕ, ∃ x : Idx n, ((x : Fin (n + 1)) : ℕ) = j ∧ j ≤ m ∧
      3 ≤ standardVector σ x ⬝ᵥ standardVector σ x
  swap
  · -- all vectors of norm two: a path
    refine absurd (fun i j hi hj => ?_) hd
    have key : ∀ (v : ℕ) (x : Idx n), ((x : Fin (n + 1)) : ℕ) = v → v ≤ m → PairReach σ m x o := by
      intro v
      induction v with
      | zero => exact fun x hx _ => absurd (Fin.ext hx) x.2
      | succ v ih =>
        intro x hx hxm
        by_cases hx1 : x = o
        · exact hx1 ▸ .refl
        have h2x : standardVector σ x ⬝ᵥ standardVector σ x = 2 := by
          have := h.two_le_dotProduct_self x.2
          have : ¬ 3 ≤ standardVector σ x ⬝ᵥ standardVector σ x :=
            fun h3 => hex ⟨_, x, rfl, hx ▸ hxm, h3⟩
          omega
        obtain ⟨p, hp⟩ := exists_pred x.2
        have hp0 : p ≠ 0 := fun e => hx1 (Subtype.ext (Fin.ext (by
          rw [← hp, e, Fin.val_zero, ho])))
        have hlt : p < (x : Fin (n + 1)) := by rw [Fin.lt_def]; omega
        refine .head ⟨?_, fun e => hlt.ne (congrArg Subtype.val e).symm, by omega, ?_⟩
          (ih ⟨p, hp0⟩ (by show (p : ℕ) = v; omega) (by omega))
        · rw [h.dotProduct_of_norm_eq_two hp h2x, standardVector_self, standardVector_of_gt hlt]
          norm_num
        · show (p : ℕ) ≤ m
          omega
    exact (key _ i rfl hi).trans (key _ j rfl hj).symm
  obtain ⟨s, hs, hsm, hs3⟩ := Nat.find_spec hex
  have hsmall : ∀ y : Fin (n + 1), y ≠ 0 → y < s →
      standardVector σ y ⬝ᵥ standardVector σ y = 2 := fun y hy hys => by
    have := h.two_le_dotProduct_self hy
    rw [Fin.lt_def, hs] at hys
    have hmin := Nat.find_min hex hys
    have : ¬ 3 ≤ standardVector σ y ⬝ᵥ standardVector σ y :=
      fun h3 => hmin ⟨⟨y, hy⟩, rfl, by omega, h3⟩
    omega
  rw [← hs] at hsm
  have hroot := h.pairReach_pred_one_or_first ho hs3 hsmall
  have hnr : ¬ PairReach σ m o s := fun hr => hd fun i j hi hj => by
    have key : ∀ x : Idx n, ((x : Fin (n + 1)) : ℕ) ≤ m → PairReach σ m x o := fun x hx =>
      (hroot x).elim (·.mono hx) fun r => (r.mono hx).trans hr.symm
    exact (key i hi).trans (key j hj).symm
  have hos : (o : Fin (n + 1)) < s := by
    rw [Fin.lt_def, ho]
    have := Fin.val_ne_zero_iff.2 s.2
    by_contra hc
    have hse : s = o := Subtype.ext (Fin.ext (by rw [ho]; omega))
    exact hnr (hse ▸ .refl)
  have ho2 := hsmall _ o.2 hos
  have hot := not_isTightAt_of_norm_eq_two o.2 ho2
  have hst : ¬ IsTightAt σ (s : Fin (n + 1)) := fun ht => hnr <| .single
    ⟨by rw [h.dotProduct_one_of_isTightAt ho hos ht hot]; norm_num,
      fun e => hos.ne (congrArg Subtype.val e), by omega, hsm⟩
  obtain ⟨p, hp⟩ := exists_pred s.2
  have hne : (maxSet σ (s : Fin (n + 1))).Nonempty := ⟨p, h.mem_maxSet_of_succ hp hst⟩
  have hamem := min'_mem _ hne
  have ha0 : (maxSet σ (s : Fin (n + 1))).min' hne = 0 := by
    by_contra ha0
    have hlt := lt_of_mem_maxSet hamem
    have hltv := Fin.lt_def.1 hlt
    let a : Idx n := ⟨_, ha0⟩
    have r1 : PairReach σ m s a := by
      refine .single ⟨?_, fun e => hlt.ne (congrArg Subtype.val e).symm, hsm, hltv.le.trans hsm⟩
      rw [dotProduct_comm, dotProduct_min_maxSet hst hamem fun x hx => min'_le _ x hx]
      norm_num
    have r2 : PairReach σ m a o := by
      rcases hroot a with r | r
      · exact r.mono (hltv.le.trans hsm)
      · -- a chain of smaller indices cannot reach the larger index `s`
        rcases Relation.ReflTransGen.cases_tail r with e | ⟨c, -, hc⟩
        · exact absurd (congrArg Subtype.val e).symm hlt.ne
        · exact absurd hc.2.2.2 (not_le.2 hltv)
    exact hnr (r1.trans r2).symm
  rw [ha0] at hamem
  refine ⟨o, s, ho, hos, hsm, hst, ?_, hsmall, hroot, hnr⟩
  ext x
  rw [mem_Iio]
  exact ⟨lt_of_mem_maxSet, fun hx => h.mem_maxSet_of_small hst hamem (Fin.zero_le x) hx
    fun y hy hyx => hsmall y hy.ne' (hyx.trans_lt hx)⟩

/-- **Greene, Lemma 5.2.** The vectors of a disconnected segment are just right. -/
theorem exists_justRight_of_not_pairingConnected (M : LinearModel σ) (h : IsChangemaker σ) {m : ℕ}
    (hmn : m ≤ n) (hd : ¬ PairingConnected σ m) : ∃ low, IsJustRightUpTo σ low m := by
  classical
  obtain ⟨o, s, ho, hos, hsm, hst, hsset, hsmall, hroot, hnr⟩ :=
    h.exists_first_of_not_pairingConnected hmn hd
  have hot := not_isTightAt_of_norm_eq_two o.2 (hsmall _ o.2 hos)
  have hnt : ∀ j : Fin (n + 1), j ≠ 0 → (j : ℕ) ≤ m → ¬ IsTightAt σ j := fun j hj hjm ht => by
    rcases lt_trichotomy j s with e | e | e
    · exact not_isTightAt_of_norm_eq_two hj (hsmall j hj e) ht
    · exact hst (e ▸ ht)
    · refine hnr (PairReach.trans (.single (b := (⟨j, hj⟩ : Idx n))
        ⟨?_, fun e' => (Fin.lt_def.2 hos |>.trans e).ne (congrArg Subtype.val e'), by omega, hjm⟩)
        (.single ⟨?_, fun e' => e.ne (congrArg Subtype.val e').symm, hjm, hsm⟩))
      · rw [h.dotProduct_one_of_isTightAt ho (Fin.lt_def.2 hos |>.trans e) ht hot]
        norm_num
      · rw [dotProduct_standardVector_of_isTightAt hj ht,
          standardVector_of_gt (σ := σ) e, standardVector_of_not_isTightAt hst 0]
        have hs0 : (0 : Fin (n + 1)) < s := Fin.pos_iff_ne_zero.2 s.2
        rw [if_neg hs0.ne, if_pos (hsset ▸ mem_Iio.2 hs0)]
        have hsum : ∑ i ∈ Iio j, standardVector σ (s : Fin (n + 1)) i =
            (((s : Fin (n + 1)) : ℕ) : ℤ) - 1 := by
          rw [← add_sum_erase _ _ (mem_Iio.2 e), standardVector_self, ← sum_subset
            (s₁ := Iio (s : Fin (n + 1))) (fun x hx => mem_erase.2 ⟨(mem_Iio.1 hx).ne,
              mem_Iio.2 ((mem_Iio.1 hx).trans e)⟩) fun x hx hx' => standardVector_of_gt
                (lt_of_le_of_ne (not_lt.1 fun e' => hx' (mem_Iio.2 e'))
                  (mem_erase.1 hx).1.symm),
            sum_congr rfl (fun x hx => standardVector_of_mem_maxSet hst (hsset ▸ hx)), sum_const,
            nsmul_one, Fin.card_Iio]
          ring
        rw [hsum]
        have := Fin.lt_def.1 (show (o : Fin (n + 1)) < s from hos)
        omega
  refine h.exists_isJustRightUpTo hmn hnt fun j => ?_
  obtain ⟨jv, hjv⟩ := j
  induction jv using Nat.strong_induction_on with
  | _ jv ih =>
    intro hj hjm a ha x hax hxj
    obtain ⟨j, hje⟩ : ∃ j : Fin (n + 1), j = ⟨jv, hjv⟩ := ⟨_, rfl⟩
    rw [← hje] at hj hjm ha hxj ⊢
    have hjv' : (j : ℕ) = jv := congrArg Fin.val hje
    have hjt := hnt j hj hjm
    by_contra hx
    -- a least gappy index `k`
    have hexk : ∃ k : ℕ, ∃ y z : Fin (n + 1), (y : ℕ) = k ∧ (z : ℕ) = k + 1 ∧ y ∈ maxSet σ j ∧
        z < j ∧ z ∉ maxSet σ j := by
      by_contra hnone
      refine hx ?_
      have up : ∀ d (y : Fin (n + 1)), (y : ℕ) = (a : ℕ) + d → y < j → y ∈ maxSet σ j := by
        intro d
        induction d with
        | zero => exact fun y hy _ => (Fin.ext hy : y = a) ▸ ha
        | succ d ihd =>
          intro y hy hyj
          by_contra hyn
          have hyj' := Fin.lt_def.1 hyj
          refine hnone ⟨(a : ℕ) + d, ⟨(a : ℕ) + d, by omega⟩, y, rfl, by omega,
            ihd _ rfl (by rw [Fin.lt_def]; show (a : ℕ) + d < j; omega), hyj, hyn⟩
      obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hax)
      exact up d x hd' hxj
    obtain ⟨k, l, hk, hl, hkm, hlj, hln⟩ := Nat.find_spec hexk
    have hkl : k < l := by rw [Fin.lt_def]; omega
    have hl0 : l ≠ 0 := ((Fin.zero_le k).trans_lt hkl).ne'
    have hl3 := h.three_le_dotProduct_self_of_gappy hjt hkm (by omega) hlj hln
    have hlj' := Fin.lt_def.1 hlj
    have hlt' := hnt l hl0 (by omega)
    have hju := h.unbreakable_of_not_isTightAt (j := (⟨j, hj⟩ : Idx n)) hjt
    have hlu := h.unbreakable_of_not_isTightAt (j := (⟨l, hl0⟩ : Idx n)) hlt'
    -- the support of `v_l` is an interval containing `k - 1` and `k`
    have hk0 : k ≠ 0 := fun e => by
      rw [dotProduct_self_of_not_isTightAt hlt'] at hl3
      have hsub : maxSet σ l ⊆ {0} := fun y hy => mem_singleton.2 (Fin.ext (by
        have := Fin.lt_def.1 (lt_of_mem_maxSet hy)
        rw [e, Fin.val_zero] at hk
        rw [Fin.val_zero]
        omega))
      have := card_le_card hsub
      rw [card_singleton] at this
      omega
    have hkv := Fin.val_ne_zero_iff.2 hk0
    obtain ⟨p, hp⟩ := exists_pred hk0
    have hkl' := h.mem_maxSet_of_succ (i := k) (j := l) (by omega) hlt'
    have hpl : p ∈ maxSet σ l := by
      rw [dotProduct_self_of_not_isTightAt hlt'] at hl3
      obtain ⟨b, hb, hbk⟩ : ∃ b ∈ maxSet σ l, b ≠ k := by
        by_contra hnone
        have := card_le_card (show maxSet σ l ⊆ {k} from fun y hy => mem_singleton.2 (by
          by_contra hy'
          exact hnone ⟨y, hy, hy'⟩))
        rw [card_singleton] at this
        omega
      have hbl := Fin.lt_def.1 (lt_of_mem_maxSet hb)
      have hbk' := Fin.val_ne_of_ne hbk
      have hbp : b ≤ p := by rw [Fin.le_def]; omega
      have hpl' : p < l := by rw [Fin.lt_def]; omega
      have hlm : (l : ℕ) ≤ m := by omega
      exact ih (l : ℕ) (by omega) l.isLt hl0 hlm b hb p hbp hpl'
    have hdot := dotProduct_standardVector_eq_card hlt' hjt hlj
    rw [if_neg hln] at hdot
    have habs := (M.abuts_iff_dotProduct_ne_zero h (i := (⟨l, hl0⟩ : Idx n)) (j := ⟨j, hj⟩)
      (fun e => hlj.ne (congrArg Subtype.val e)) hlu hju).2
    have habs : |standardVector σ l ⬝ᵥ standardVector σ j| ≤ 1 := habs
    rw [abs_le] at habs
    -- `k` is the first index of the support
    have hpj : p ∉ maxSet σ j := fun hpj => by
      have hpk : p ≠ k := fun e => by rw [e] at hp; omega
      have := card_le_card (show {p, k} ⊆ maxSet σ l ∩ maxSet σ j by
        simp [insert_subset_iff, hpl, hkl', hpj, hkm])
      rw [card_pair hpk] at this
      omega
    have hmin : ∀ y ∈ maxSet σ j, k ≤ y := by
      by_contra hnone
      simp only [not_forall, not_le] at hnone
      obtain ⟨y, hy, hyk⟩ := hnone
      have hyk' := Fin.lt_def.1 hyk
      have hyp : y ≠ p := fun e => hpj (e ▸ hy)
      have hyp' := Fin.val_ne_of_ne hyp
      have up : ∀ d (z : Fin (n + 1)), (z : ℕ) = (y : ℕ) + d → (z : ℕ) ≤ p → z ∈ maxSet σ j := by
        intro d
        induction d with
        | zero => exact fun z hz _ => (Fin.ext hz : z = y) ▸ hy
        | succ d ihd =>
          intro z hz hzp
          by_contra hzn
          exact Nat.find_min hexk (m := (y : ℕ) + d) (by omega) ⟨⟨(y : ℕ) + d, by omega⟩, z, rfl,
            by omega, ihd _ rfl (by show (y : ℕ) + d ≤ p; omega), by rw [Fin.lt_def]; omega, hzn⟩
      exact hpj (up ((p : ℕ) - y) p (by omega) le_rfl)
    have hkj := lt_of_mem_maxSet hkm
    have hkI : k ≠ 0 := hk0
    have hkt := hnt k hk0 (by omega)
    have hku := h.unbreakable_of_not_isTightAt (j := (⟨k, hk0⟩ : Idx n)) hkt
    have hjk : standardVector σ k ⬝ᵥ standardVector σ j = -1 := dotProduct_min_maxSet hjt hkm hmin
    have hjl : standardVector σ l ⬝ᵥ standardVector σ j ≠ 0 := by
      have : 0 < (maxSet σ l ∩ maxSet σ j).card :=
        card_pos.2 ⟨k, mem_inter.2 ⟨hkl', hkm⟩⟩
      omega
    have hadjk : (M.graph h).Adj (⟨j, hj⟩ : Idx n) ⟨k, hk0⟩ :=
      (M.adj_iff h (fun e => hkj.ne (congrArg Subtype.val e).symm) hju hku).2 (by
        rw [dotProduct_comm, hjk]; norm_num)
    have hadjl : (M.graph h).Adj (⟨j, hj⟩ : Idx n) ⟨l, hl0⟩ :=
      (M.adj_iff h (fun e => hlj.ne (congrArg Subtype.val e).symm) hju hlu).2 (by
        rw [dotProduct_comm]; exact hjl)
    have hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j := by
      obtain ⟨q, hq⟩ := exists_pred hj
      have hqm := h.mem_maxSet_of_succ hq hjt
      have hqk : q ≠ k := fun e => by rw [e] at hq; omega
      have := card_le_card (show {q, k} ⊆ maxSet σ j by simp [insert_subset_iff, hqm, hkm])
      rw [card_pair hqk] at this
      rw [dotProduct_self_of_not_isTightAt hjt]
      omega
    have hnadj : ¬ (M.graph h).Adj (⟨k, hk0⟩ : Idx n) ⟨l, hl0⟩ := fun hadj => by
      by_cases hk3 : 3 ≤ standardVector σ k ⬝ᵥ standardVector σ k
      · exact M.not_heavy_triangle h hju hku hlu hj3 hk3 hl3 hadjk hadjl hadj
      · have h2 := h.two_le_dotProduct_self hk0
        have hne := (M.adj_iff h (fun e => hkl.ne (congrArg Subtype.val e)) hku hlu).1 hadj
        rw [h.dotProduct_of_norm_eq_two hp (by omega), standardVector_of_mem_maxSet hlt' hpl,
          standardVector_of_mem_maxSet hlt' hkl'] at hne
        exact hne rfl
    -- `k` and `l` have one root, hence would be adjacent
    have hub : ∀ y : Idx n, ((y : Fin (n + 1)) : ℕ) ≤ jv - 1 → h.Unbreakable y := fun y hy =>
      h.unbreakable_of_not_isTightAt (hnt y y.2 (by omega))
    have hkJ : PairReach σ m (⟨k, hk0⟩ : Idx n) ⟨j, hj⟩ := .single
      ⟨by rw [hjk]; norm_num, fun e => hkj.ne (congrArg Subtype.val e),
        show (k : ℕ) ≤ m by omega, hjm⟩
    have hJl : PairReach σ m (⟨j, hj⟩ : Idx n) ⟨l, hl0⟩ := .single
      ⟨by rw [dotProduct_comm]; exact hjl, fun e => hlj.ne (congrArg Subtype.val e).symm, hjm,
        show (l : ℕ) ≤ m by omega⟩
    have hle : ∀ {u v : Idx n}, PairReach σ (k : ℕ) u v → PairReach σ (jv - 1) u v :=
      fun r => r.mono (by omega)
    have hle' : ∀ {u v : Idx n}, PairReach σ (l : ℕ) u v → PairReach σ (jv - 1) u v :=
      fun r => r.mono (by omega)
    have hone : PairReach σ (jv - 1) (⟨k, hk0⟩ : Idx n) ⟨l, hl0⟩ := by
      rcases hroot ⟨k, hk0⟩ with r | r <;> rcases hroot ⟨l, hl0⟩ with r' | r'
      · exact (hle r).trans (hle' r').symm
      · exact absurd (((r.mono (by show (k : ℕ) ≤ m; omega)).symm.trans (hkJ.trans hJl)).trans
          (r'.mono (by show (l : ℕ) ≤ m; omega))) hnr
      · exact absurd (((r'.mono (by show (l : ℕ) ≤ m; omega)).symm.trans
          (hJl.symm.trans hkJ.symm)).trans (r.mono (by show (k : ℕ) ≤ m; omega))) hnr
      · exact (hle r).trans (hle' r').symm
    exact hnadj (M.adj_of_connects h (P := fun y => y ≠ (⟨j, hj⟩ : Idx n)) (fun _ hy => hy) hadjk
      hadjl (fun e => hkl.ne (congrArg Subtype.val e))
      (hone.connects M h hub (show jv - 1 < (j : ℕ) by omega)))

/-- **Greene, Proposition 5.7.** A disconnected segment of the standard basis of a changemaker
lattice isometric to a sum of linear lattices is built by expansions from `A_{s,m}`, `B_m`,
`C_{s,m}` or the empty basis. -/
theorem exists_decomposableShape_of_not_pairingConnected (M : LinearModel σ) (h : IsChangemaker σ)
    {m : ℕ} (hmn : m ≤ n) (hd : ¬ PairingConnected σ m) :
    ∃ low, IsJustRightUpTo σ low m ∧ JustRight.IsDecomposableShape low m := by
  obtain ⟨low, hR⟩ := exists_justRight_of_not_pairingConnected M h hmn hd
  refine ⟨low, hR, (hR.isIntersectionGraph M h).isDecomposableShape fun hc => hd fun i j hi hj => ?_⟩
  have hi1 : 1 ≤ ((i : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 i.2)
  have hj1 : 1 ≤ ((j : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 j.2)
  exact hR.pairReach_of_reach M h le_rfl (hc _ _ hi1 hi hj1 hj) ⟨hi1, hi⟩ ⟨hj1, hj⟩

end Greene.IsChangemaker
