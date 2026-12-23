/-
Every ladder decomposes into ladders of cups above caps.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Kills
import Canon.Lemmas.FoamCategories.Sl2.NormalLadders

/-!
# Decomposing ladders

Conjugated by sorting, each rung is nothing, a cap or a cup, so each ladder is the sum of shifts
of one ladder of cups above caps. The identity of such a ladder has no torsion.

## Main results

* `FoamCat.Sl2.exists_reduces`: every ladder, conjugated by sorting, reduces to cups above caps.
* `FoamCat.Sl2.NormalLadder.eq_zero_of_smul_one`: no torsion.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {ℓ ℓ' s t u : Labels m} {P Q C v w : List (Rung m)}

/-- The ladder is, up to shifts and multiplicities, one ladder of cups above caps. -/
inductive Reduces : Labels m → Labels m → List (Rung m) → Prop
  /-- An isomorphic ladder of cups above caps. -/
  | normal {s t : Labels m} {w N : List (Rung m)} (hN : NormalLadder s t N)
      (h : LadderIso (some s) w N) : Reduces s t w
  /-- Twice a ladder that reduces. -/
  | split {s t : Labels m} {w v : List (Rung m)} (h : SplitsTwo (some s) w v)
      (hv : Reduces s t v) : Reduces s t w

/-- Isomorphic ladders reduce alike. -/
theorem Reduces.of_iso (h : Reduces s t v) (hi : LadderIso (some s) w v) : Reduces s t w := by
  cases h with
  | normal hN h' => exact .normal hN (hi.trans h')
  | split h' hv => exact .split (h'.of_iso hi (LadderIso.refl _ _)) hv

/-- A cap on top keeps reducing. -/
theorem Reduces.cap (h : Reduces s t w) (hC : IsCap t u C) : Reduces s u (C ++ w) := by
  induction h with
  | normal hN h' =>
    rcases exists_push hN hC with ⟨N', hN', hi⟩ | ⟨N', hN', hsp, -⟩
    · exact .normal hN' ((h'.whisk_left C).trans hi)
    · exact .split (hsp.of_iso (h'.whisk_left C) (LadderIso.refl _ _))
        (.normal hN' (LadderIso.refl _ _))
  | split h' _ ih => exact .split (h'.whisk_left C) ih

/-- A cup on top keeps reducing. -/
theorem Reduces.cup (h : Reduces s t w) (hC : IsCap u t C) : Reduces s u (revWord C ++ w) := by
  induction h with
  | normal hN h' => exact .normal (.cup hC hN) (h'.whisk_left _)
  | split h' _ ih => exact .split (h'.whisk_left _) ih

omit [FoamRelations m] in
/-- A rung that acts between given labels determines them. -/
theorem act_unique {l : Rung m} {ν : Labels m} (h : l.act (some ℓ) = some ℓ')
    (h' : l.act (some ℓ) = some ν) : ℓ' = ν :=
  Option.some.inj (h.symm.trans h')

/-- **A rung conjugated by sorting** is nothing, a cap or a cup. -/
theorem rung_cases {l : Rung m} (hl : l.act (some ℓ) = some ℓ') (hP : Sorting ℓ s P)
    (hQ : Sorting ℓ' t Q) :
    (s = t ∧ LadderIso (some ℓ) (Q ++ [l]) P) ∨
      (∃ C, IsCap s t C ∧ LadderIso (some ℓ) (Q ++ [l]) (C ++ P)) ∨
        ∃ C, IsCap t s C ∧ LadderIso (some ℓ) (Q ++ [l]) (revWord C ++ P) := by
  obtain ⟨b1, b2⟩ := act_bounds hl
  obtain ⟨d1, d2⟩ := act_data hl
  have hk : l.label = 1 ∨ l.label = 2 := by cases l <;> simp [Rung.label]
  have := (ℓ l.step.source).isLt
  obtain ⟨i, hi⟩ : ∃ i, l.step = upStep i ∨ l.step = (upStep i).reverse := by
    rcases hs : l.step with ⟨e, i⟩
    exact ⟨i, (Int.units_eq_one_or e).imp (fun h => by rw [h]) (fun h => by rw [h]; rfl)⟩
  by_cases hd : (ℓ l.step.source : ℕ) = ℓ l.step.target + l.label
  · left
    rcases hi with hi | hi <;> rw [hi] at b1 b2 d1 d2 hd
    · have hdesc : IsDescent ℓ i := by rw [IsDescent]; omega
      have el : swapRung ℓ (upStep i) = l := by
        cases l <;> simp only [Rung.step] at hi <;> subst hi <;>
          simp only [Rung.label] at hd <;> simp [swapRung, hd]
      obtain rfl := act_unique (el ▸ act_swapRung hdesc) hl
      have hQ' := Sorting.step i hdesc hQ
      rw [el] at hQ'
      exact hP.unique hQ' |>.imp id LadderIso.symm
    · simp only [Step.source_reverse, Step.target_reverse] at hd b1 b2 d1 d2
      have hdesc : IsDescent ℓ' i := by rw [IsDescent]; omega
      have el : swapRung ℓ' (upStep i) = l.rev := by
        cases l <;> simp only [Rung.step] at hi <;> subst hi <;>
          simp only [Rung.label] at d1 d2 hd <;> simp [swapRung, Rung.rev] <;> omega
      obtain rfl := act_unique (el ▸ act_swapRung hdesc) (act_rev hl)
      have hQ' := Sorting.step i hdesc hP
      rw [el] at hQ'
      obtain ⟨rfl, hQQ⟩ := hQ.unique hQ'
      refine ⟨rfl, ?_⟩
      have a1 := hQQ.whisk_right [l] (wordAct_singleton hl)
      have a2 := (inversePair_rung hl (by
        rw [hi, Step.source_reverse, Step.target_reverse]; exact hd)).iso.whisk_left P
      simp only [List.append_assoc, List.append_nil] at a1 a2
      exact a1.trans a2
  right
  cases l with
  | double a =>
    simp only [Rung.step, Rung.label] at b1 b2 hd
    omega
  | single a =>
    simp only [Rung.step, Rung.label] at b1 b2 d1 d2 hd hi
    obtain ⟨h0, h2⟩ | ⟨h0, h2⟩ : ((ℓ a.source : ℕ) = 1 ∧ (ℓ a.target : ℕ) = 1) ∨
        ((ℓ a.source : ℕ) = 2 ∧ (ℓ a.target : ℕ) = 0) := by omega
    · have s1 : ℓ a.source = 1 := Fin.ext h0
      have t1 : ℓ a.target = 1 := Fin.ext h2
      obtain rfl := act_unique hl (act_single_melt s1 t1)
      left
      rcases hi with rfl | rfl
      · obtain ⟨C, hC, h, -⟩ := exists_slide t1 s1 hP hQ
        exact ⟨C, ⟨_, hC⟩, h⟩
      -- a rung to the right between labels `1`: a rung labelled `2` turns it to the left
      obtain ⟨m0, m2, mk⟩ := meltLabels_apply ℓ (upStep i).reverse
      rw [Step.source_reverse] at m0 mk s1
      rw [Step.target_reverse] at m2 mk t1
      have hdesc : IsDescent (meltLabels ℓ (upStep i).reverse) i := by simp [IsDescent, m0, m2]
      have hsw : swapLabels (meltLabels ℓ (upStep i).reverse) (upStep i) =
          meltLabels ℓ (upStep i) := by
        obtain ⟨n0, n2, nk⟩ := meltLabels_apply ℓ (upStep i)
        funext k
        rcases eq_or_ne k (upStep i).target with rfl | k1
        · simp [swapLabels, m2, n2]
        rcases eq_or_ne k (upStep i).source with rfl | k2
        · simp [swapLabels, m0, n0]
        simp [swapLabels, Equiv.swap_apply_of_ne_of_ne k2 k1, mk k k1 k2, nk k k2 k1]
      obtain ⟨t', Q₀, hQ₀⟩ := exists_sorting (meltLabels ℓ (upStep i))
      have hQ' := Sorting.step i hdesc (hsw ▸ hQ₀)
      rw [show swapRung (meltLabels ℓ (upStep i).reverse) (upStep i) = .double (upStep i) by
        simp [swapRung, m0, m2]] at hQ'
      obtain ⟨rfl, hQQ⟩ := hQ.unique hQ'
      obtain ⟨C, hC, h, -⟩ := exists_slide s1 t1 hP hQ₀
      refine ⟨C, ⟨_, hC⟩, ?_⟩
      have a1 := hQQ.whisk_right [.single (upStep i).reverse] (wordAct_singleton hl)
      have a2 := (ladderIso_raiseThin (a := upStep i) t1 s1).whisk_left Q₀
      simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2
      exact a1.trans (a2.trans h)
    · right
      have e1 : ℓ' a.source = 1 := Fin.ext (by simp; omega)
      have e2 : ℓ' a.target = 1 := Fin.ext (by simp; omega)
      have hrev : (Rung.single a.reverse).act (some ℓ') = some ℓ := act_rev hl
      obtain rfl : ℓ = meltLabels ℓ' a.reverse :=
        act_unique hrev (act_single_melt (by rwa [Step.source_reverse])
          (by rwa [Step.target_reverse]))
      rcases hi with rfl | rfl
      · obtain ⟨m0, m2, mk⟩ := meltLabels_apply ℓ' (upStep i).reverse
        rw [Step.source_reverse] at m0 mk
        rw [Step.target_reverse] at m2 mk
        set ν := meltLabels ℓ' (upStep i).reverse with hν
        have hdesc : IsDescent ν i := by simp [IsDescent, m0, m2]
        have hsw : swapLabels ν (upStep i) = meltLabels ℓ' (upStep i) := by
          obtain ⟨n0, n2, nk⟩ := meltLabels_apply ℓ' (upStep i)
          funext k
          rcases eq_or_ne k (upStep i).target with rfl | k1
          · simp [swapLabels, m2, n2]
          rcases eq_or_ne k (upStep i).source with rfl | k2
          · simp [swapLabels, m0, n0]
          simp [swapLabels, Equiv.swap_apply_of_ne_of_ne k2 k1, mk k k1 k2, nk k k2 k1]
        obtain ⟨s', P₀, hP₀⟩ := exists_sorting (meltLabels ℓ' (upStep i))
        have hP' := Sorting.step i hdesc (hsw ▸ hP₀)
        have el : swapRung ν (upStep i) = .double (upStep i) := by simp [swapRung, m0, m2]
        rw [el] at hP'
        obtain ⟨rfl, hPP⟩ := hP.unique hP'
        obtain ⟨C, hC, -, h⟩ := exists_slide e2 e1 hQ hP₀
        refine ⟨C, ⟨_, hC⟩, ?_⟩
        have a1 := ladderIso_lowerThin (a := (upStep i).reverse) (ℓ := ν)
          (by rw [Step.source_reverse]; exact m0) (by rw [Step.target_reverse]; exact m2)
        rw [Step.reverse_reverse] at a1
        have a1' := a1.symm.whisk_left Q
        have hact := act_swapRung hdesc
        rw [el, hsw] at hact
        have a2 := h.whisk_right (x := some ν) [.double (upStep i)] (wordAct_singleton hact)
        have a3 := hPP.symm.whisk_left (revWord C)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at a1' a2 a3
        exact a1'.trans (a2.trans a3)
      · rw [Step.source_reverse] at e1
        rw [Step.target_reverse] at e2
        rw [Step.reverse_reverse] at hP ⊢
        obtain ⟨C, hC, -, h⟩ := exists_slide e1 e2 hQ hP
        exact ⟨C, ⟨_, hC⟩, h⟩

/-- **Every ladder, conjugated by sorting, reduces.** -/
theorem exists_reduces {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ')
    (hP : Sorting ℓ s P) (hQ : Sorting ℓ' t Q) : Reduces s t (Q ++ w ++ revWord P) := by
  induction w generalizing ℓ' t Q with
  | nil =>
    obtain rfl := Option.some.inj hw
    obtain ⟨rfl, hiso⟩ := hQ.unique hP
    refine .normal (.caps (.nil hP.isSorted)) ?_
    rw [List.append_nil]
    exact (hiso.whisk_right _ hP.inversePair.act').trans hP.inversePair.iso'
  | cons l w ih =>
    rcases hν : wordAct Rung.act w (some ℓ) with _ | ν
    · rw [wordAct_cons, hν] at hw
      simp at hw
    rw [wordAct_cons, hν] at hw
    obtain ⟨u, R, hR⟩ := exists_sorting ν
    have h := ih hν hR
    have hy : wordAct Rung.act (w ++ revWord P) (some s) = some ν :=
      wordAct_append_of_eq hP.inversePair.act' hν
    rcases rung_cases hw hR hQ with ⟨rfl, hi⟩ | ⟨C, hC, hi⟩ | ⟨C, hC, hi⟩
    · refine h.of_iso ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append]
        using hi.whisk_right _ hy
    · refine (h.cap hC).of_iso ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append]
        using hi.whisk_right _ hy
    · refine (h.cup hC).of_iso ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append]
        using hi.whisk_right _ hy

omit [FoamRelations m] in
/-- Every sequence of labels is that of a colouring by two pigments. -/
theorem exists_labels_eq (ℓ : Labels m) : ∃ R : Colouring m, Colouring.labels R = ℓ := by
  refine ⟨fun c j => if c then decide (ℓ j = 2) else decide (ℓ j ≠ 0), funext fun j => Fin.ext ?_⟩
  rw [Colouring.labels_val, Colouring.number]
  generalize ℓ j = k
  fin_cases k <;> rfl

/-- Torsion of the identity passes to a summand. -/
theorem SplitsTwo.smul_one_mem {x : Option (Labels m)} (h : SplitsTwo x v w) {n : ℤ}
    (hn : n • (1 : Cell m) ∈ foamIdeal x v v) : n • (1 : Cell m) ∈ foamIdeal x w w := by
  obtain ⟨p, hp, q, hq, -, -, -, -, h1, -⟩ := h
  have e : n • (1 : Cell m) = q * (n • 1) * p - n • (q * p - 1) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_sub]
    abel
  rw [e]
  exact sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hq.1 hn) hp.1)
    (Submodule.smul_mem _ n h1)

/-- **The identity of cups above caps has no torsion.** -/
theorem NormalLadder.eq_zero_of_smul_one (h : NormalLadder s t w) {n : ℤ}
    (hn : n • (1 : Cell m) ∈ foamIdeal (some s) w w) : n = 0 := by
  induction h with
  | @cup t t' C w hC hw ih =>
    refine ih ((hC.circle.whisk_right (x := some s) w hw.act).smul_one_mem ?_)
    have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := some s) C [] hn
    simp only [map_zsmul, map_one, List.append_nil, ← List.append_assoc] at h'
    exact h'
  | caps h =>
    induction h with
    | @nil s hs =>
      by_contra hne
      obtain ⟨R, hR⟩ := exists_labels_eq s
      have hpath : IsPath Colouring.fits Colouring.rungMove (some s) ([] : List (Rung m)) [R] :=
        ⟨⟨R, rfl⟩, R, rfl, congrArg some hR.symm⟩
      exact Colouring.smul_one_notMem_relations hpath hne hn
    | @cons s s' t C w hC hw ih =>
      refine ih ?_
      rw [← List.append_nil w]
      refine (hC.circle.whisk_left w).smul_one_mem ?_
      have hx := wordAct_revWord hC.act
      rw [← hx] at hn
      have h' := whisk_mem_ideal (R := FoamRelations.rel) (a := some s') [] (revWord C) hn
      simp only [map_zsmul, map_one, List.nil_append, List.append_assoc] at h' ⊢
      exact h'

/-- A ladder that reduces ends at the given labels, and its identity is not zero. -/
theorem Reduces.live (h : Reduces s t w) :
    wordAct Rung.act w (some s) = some t ∧ (1 : Cell m) ∉ foamIdeal (some s) w w := by
  induction h with
  | @normal w N hN hi =>
    obtain ⟨α, hα, β, hβ, -, h2⟩ := hi
    have hN1 : (1 : Cell m) ∉ foamIdeal (some s) N N := fun e =>
      one_ne_zero (hN.eq_zero_of_smul_one (n := 1) (by rwa [one_smul]))
    refine ⟨?_, fun e => hN1 ?_⟩
    · rcases eq_zero_or_act_eq hα.1 with rfl | h
      · exact absurd (by simpa using neg_mem h2) hN1
      · exact h.trans hN.act
    · have e' : (1 : Cell m) = β * 1 * α - (β * α - 1) := by simp
      rw [e']
      exact sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hβ.1 e) hα.1) h2
  | @split w v hsp _ ih =>
    refine ⟨?_, fun e => ih.2 ?_⟩
    · obtain ⟨p, hp, q, -, -, -, -, -, h1, -⟩ := hsp
      rcases eq_zero_or_act_eq hp.1 with rfl | h
      · exact absurd (by simpa using neg_mem h1) ih.2
      · exact h.trans ih.1
    · have h := hsp.smul_one_mem (n := 1) (by rwa [one_smul])
      rwa [one_smul] at h

end FoamCat.Sl2
