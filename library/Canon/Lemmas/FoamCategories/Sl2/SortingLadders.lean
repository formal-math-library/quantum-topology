/-
Ladders that sort labels.
-/
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves

/-!
# Sorting labels by invertible ladders

Exchanging neighbouring labels in the wrong order, by rungs labelled by their difference, leads
from any labels to decreasing ones. All ladders obtained in this way from given labels are
isomorphic and have the same end, and a thin rung between two neighbouring labels `1` slides
through them to such a rung on decreasing labels.

## Main definitions and results

* `FoamCat.Sl2.Sorting`: the ladders that sort, with `exists_sorting` and `Sorting.unique`.
* `FoamCat.Sl2.IsCap`: a rung joining two labels `1` in sorted labels, followed by sorting.
* `FoamCat.Sl2.exists_slide`: a thin rung between labels `1` slides to one of these, with as many
  labels `1` before it.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ s t : Labels m} {P Q : List (Rung m)}

/-- The two labels at a node increase to the right. -/
def IsDescent (ℓ : Labels m) (i : Fin (m - 1)) : Prop :=
  (ℓ (upStep i).target : ℕ) < ℓ (upStep i).source

/-- The labels decrease to the right. -/
def IsSorted (ℓ : Labels m) : Prop :=
  ∀ i, ¬IsDescent ℓ i

/-- The ladders that sort the labels `ℓ` to `s` by exchanging neighbours in the wrong order. -/
inductive Sorting : Labels m → Labels m → List (Rung m) → Prop
  /-- Sorted labels stay. -/
  | nil {ℓ : Labels m} (h : IsSorted ℓ) : Sorting ℓ ℓ []
  /-- The lowest rung exchanges two labels in the wrong order. -/
  | step {ℓ s : Labels m} {Q : List (Rung m)} (i : Fin (m - 1)) (h : IsDescent ℓ i)
      (hQ : Sorting (swapLabels ℓ (upStep i)) s Q) :
      Sorting ℓ s (Q ++ [swapRung ℓ (upStep i)])

/-- The sum of the labels weighted by their positions. -/
def sortMeasure (ℓ : Labels m) : ℤ :=
  ∑ j : Fin m, ((j : ℕ) : ℤ) * (ℓ j : ℕ)

/-- Sorting lowers the sum of the labels weighted by their positions. -/
theorem sortMeasure_swapLabels_lt {i : Fin (m - 1)} (h : IsDescent ℓ i) :
    (sortMeasure (swapLabels ℓ (upStep i))).toNat < (sortMeasure ℓ).toNat := by
  obtain ⟨e, hd⟩ := swapRung_data h
  have hk := act_apply (act_swapRung h)
  simp only [e] at hk
  have hw : sortMeasure (swapLabels ℓ (upStep i)) =
      sortMeasure ℓ - (swapRung ℓ (upStep i)).label := by
    simp only [sortMeasure, hk, mul_add, mul_sub, mul_ite, mul_zero, mul_one,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [Step.source, Step.target, Step.left, Step.right]
    ring
  have h0 : ∀ ν : Labels m, 0 ≤ sortMeasure ν := fun ν => Finset.sum_nonneg fun j _ => by positivity
  have := h0 (swapLabels ℓ (upStep i))
  unfold IsDescent at h
  omega

/-- Every sequence of labels can be sorted. -/
theorem exists_sorting (ℓ : Labels m) : ∃ s Q, Sorting ℓ s Q := by
  induction h : (sortMeasure ℓ).toNat using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    by_cases hs : IsSorted ℓ
    · exact ⟨ℓ, [], .nil hs⟩
    obtain ⟨i, hi⟩ := not_forall_not.1 hs
    obtain ⟨s, Q, hQ⟩ := ih _ (h ▸ sortMeasure_swapLabels_lt hi) _ rfl
    exact ⟨s, _, .step i hi hQ⟩

/-- Sorting ends sorted. -/
theorem Sorting.isSorted (h : Sorting ℓ s Q) : IsSorted s := by
  induction h with
  | nil h => exact h
  | step _ _ _ ih => exact ih

variable [FoamRelations m] in
/-- Sorting ladders are invertible. -/
theorem Sorting.inversePair (h : Sorting ℓ s Q) :
    InversePair (some ℓ) (some s) Q (revWord Q) := by
  induction h with
  | nil _ => exact InversePair.nil _
  | step i hi _ ih =>
    rw [revWord_append, revWord_singleton]
    exact (inversePair_swapRung hi).comp ih

/-- The number of labels `1`. -/
def ones (ℓ : Labels m) : ℕ :=
  (Finset.univ.filter fun j => ℓ j = 1).card

/-- Sorting keeps the number of labels `1`. -/
theorem Sorting.ones_eq (h : Sorting ℓ s Q) : ones s = ones ℓ := by
  induction h with
  | nil _ => rfl
  | @step ℓ s Q i _ _ ih =>
    rw [ih, ones, ones]
    refine Finset.card_equiv (Equiv.swap (upStep i).source (upStep i).target) fun j => ?_
    erw [Finset.mem_filter, Finset.mem_filter]
    simp [swapLabels]

/-- The number of labels `1` on the uprights before the upright `i`. -/
def onesBefore (ℓ : Labels m) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m => (j : ℕ) < i ∧ ℓ j = 1).card

/-- An upright labelled `1` counts once. -/
theorem onesBefore_succ (ℓ : Labels m) (i : Fin m) :
    onesBefore ℓ (i + 1) = onesBefore ℓ i + if ℓ i = 1 then 1 else 0 := by
  rw [onesBefore, onesBefore, Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_ite_eq' i fun j => if ℓ j = 1 then 1 else 0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := Fin.ext_iff (a := j) (b := i)
  split_ifs <;> omega

/-- Exchanging labels on one side of the upright `i`. -/
theorem onesBefore_swapLabels {a : Step m} {i : ℕ} (h : (a.source : ℕ) < i ↔ (a.target : ℕ) < i) :
    onesBefore (swapLabels ℓ a) i = onesBefore ℓ i := by
  refine Finset.card_equiv (Equiv.swap a.source a.target) fun j => ?_
  erw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, swapLabels, Function.comp_apply]
  refine and_congr_left fun _ => ?_
  by_cases h₁ : j = a.source
  · simp [h₁, h]
  by_cases h₂ : j = a.target
  · simp [h₂, h]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The uprights of different nodes. -/
theorem apart_or_neighbours {i j : Fin (m - 1)} (h : i ≠ j) :
    Apart (upStep i) (upStep j) ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := by
  have := Fin.val_ne_of_ne h
  simp only [Apart]
  omega

/-- Exchanging labels apart from a step changes nothing at it. -/
theorem swapLabels_apart {a b : Step m} (h : Apart a b) :
    swapLabels ℓ a b.source = ℓ b.source ∧ swapLabels ℓ a b.target = ℓ b.target := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne
  simp [swapLabels, Equiv.swap_apply_of_ne_of_ne n1.symm n3.symm,
    Equiv.swap_apply_of_ne_of_ne n2.symm n4.symm]

/-- Exchanges apart commute. -/
theorem swapLabels_comm {a b : Step m} (h : Apart a b) :
    swapLabels (swapLabels ℓ a) b = swapLabels (swapLabels ℓ b) a := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne
  funext k
  simp only [swapLabels, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

variable [FoamRelations m]

/-- Two neighbouring exchanges of labels can be completed to isomorphic ladders. -/
theorem exists_braid {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (hi : IsDescent ℓ i)
    (hj : IsDescent ℓ j) :
    ∃ u R, ∃ A B : List (Rung m), Sorting (swapLabels ℓ (upStep i)) u (R ++ A) ∧
      Sorting (swapLabels ℓ (upStep j)) u (R ++ B) ∧
      LadderIso (some ℓ) (A ++ [swapRung ℓ (upStep i)]) (B ++ [swapRung ℓ (upStep j)]) := by
  have hab := source_eq_target hij
  have := (ℓ (upStep j).source).isLt
  unfold IsDescent at hi hj
  rw [hab] at hi
  have h0 : ℓ (upStep i).target = 0 := Fin.ext (by simp; omega)
  have h1 : ℓ (upStep j).target = 1 := Fin.ext (by simp; omega)
  have h2 : ℓ (upStep j).source = 2 := Fin.ext (by simp; omega)
  have n1 : (upStep i).target ≠ (upStep j).target := by
    simp [Step.target, Step.left, Fin.ext_iff]; omega
  have n2 : (upStep i).target ≠ (upStep j).source := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]; omega
  have n3 : (upStep j).source ≠ (upStep j).target := (upStep j).source_ne_target
  set ν := swapLabels ℓ (upStep i) with hν
  set η := swapLabels ℓ (upStep j) with hη
  have a1 : IsDescent ν j := by
    simp [IsDescent, hν, swapLabels, hab, Equiv.swap_apply_def, n3, n2.symm,
      h0, h2]
  have b1 : IsDescent η i := by
    simp [IsDescent, hη, swapLabels, hab, Equiv.swap_apply_def, n1, n2,
      h0, h2]
  set μ := swapLabels ν (upStep j) with hμ
  set θ := swapLabels η (upStep i) with hθ
  have a2 : IsDescent μ i := by
    simp [IsDescent, hμ, hν, swapLabels, hab, Equiv.swap_apply_def, n1, n2, n3, n2.symm,
      h1, h2]
  have b2 : IsDescent θ j := by
    simp [IsDescent, hθ, hη, swapLabels, hab, Equiv.swap_apply_def, n1, n2, n3, n2.symm,
      h0, h1]
  have hend : swapLabels μ (upStep i) = swapLabels θ (upStep j) := by
    funext k
    simp only [hμ, hν, hθ, hη, swapLabels, hab, Function.comp_apply]
    by_cases k1 : k = (upStep i).target
    · simp [Equiv.swap_apply_def, k1, n1, n2, n3, n2.symm]
    by_cases k2 : k = (upStep j).target
    · simp [Equiv.swap_apply_def, k2, n1, n2, n3, n2.symm]
    by_cases k3 : k = (upStep j).source
    · simp [Equiv.swap_apply_def, k3, n1, n2, n3, n2.symm]
    simp [Equiv.swap_apply_def, k1, k2, k3]
  obtain ⟨u, R, hR⟩ := exists_sorting (swapLabels μ (upStep i))
  refine ⟨u, R, [swapRung μ (upStep i), swapRung ν (upStep j)],
    [swapRung θ (upStep j), swapRung η (upStep i)], ?_, ?_, ?_⟩
  · simpa using Sorting.step j a1 (Sorting.step i a2 hR)
  · simpa using Sorting.step i b1 (Sorting.step j b2 (hend ▸ hR))
  have := ladderIso_braid hij h0 (hab ▸ h1) h2
  simpa [swapRung, hμ, hν, hθ, hη, swapLabels, hab, Equiv.swap_apply_def, n1, n2, n3,
    n1.symm, n2.symm, n3.symm, h0, h1, h2] using this

/-- **All sorting ladders of the same labels are isomorphic and end alike.** -/
theorem Sorting.unique {t : Labels m} (hP : Sorting ℓ s P) (hQ : Sorting ℓ t Q) :
    s = t ∧ LadderIso (some ℓ) P Q := by
  induction h : (sortMeasure ℓ).toNat using Nat.strong_induction_on generalizing ℓ s t P Q with
  | _ n ih =>
    cases hP with
    | nil hs =>
      cases hQ with
      | nil _ => exact ⟨rfl, LadderIso.refl _ _⟩
      | step i hi _ => exact absurd hi (hs i)
    | @step _ _ P' i hi hP' =>
      cases hQ with
      | nil hs => exact absurd hi (hs i)
      | @step _ _ Q' j hj hQ' =>
        have ihw := fun {ν : Labels m} (hν : (sortMeasure ν).toNat < n) {s t P Q}
          (hP : Sorting ν s P) (hQ : Sorting ν t Q) => ih _ hν hP hQ rfl
        have wi := h ▸ sortMeasure_swapLabels_lt hi
        have wj := h ▸ sortMeasure_swapLabels_lt hj
        rcases eq_or_ne i j with rfl | hne
        · obtain ⟨e, hiso⟩ := ihw wi hP' hQ'
          exact ⟨e, hiso.whisk_right _ (wordAct_singleton (act_swapRung hi))⟩
        -- it is enough to find two ladders that begin with the two rungs
        suffices key : ∃ u R, ∃ A B : List (Rung m),
            Sorting (swapLabels ℓ (upStep i)) u (R ++ A) ∧
            Sorting (swapLabels ℓ (upStep j)) u (R ++ B) ∧
            LadderIso (some ℓ) (A ++ [swapRung ℓ (upStep i)]) (B ++ [swapRung ℓ (upStep j)]) by
          obtain ⟨u, R, A, B, hA, hB, hAB⟩ := key
          obtain ⟨rfl, hi'⟩ := ihw wi hP' hA
          obtain ⟨rfl, hj'⟩ := ihw wj hQ' hB
          have e1 := hi'.whisk_right [swapRung ℓ (upStep i)] (wordAct_singleton (act_swapRung hi))
          have e2 := hj'.whisk_right [swapRung ℓ (upStep j)] (wordAct_singleton (act_swapRung hj))
          have e3 := hAB.whisk_left R
          simp only [List.append_assoc] at e1 e2 e3
          exact ⟨rfl, e1.trans (e3.trans e2.symm)⟩
        rcases apart_or_neighbours hne with hap | hij | hji
        · obtain ⟨ei1, ei2⟩ := swapLabels_apart (ℓ := ℓ) hap
          obtain ⟨ej1, ej2⟩ := swapLabels_apart (ℓ := ℓ) hap.symm
          have hj' : IsDescent (swapLabels ℓ (upStep i)) j := by
            rw [IsDescent, ei1, ei2]; exact hj
          have hi' : IsDescent (swapLabels ℓ (upStep j)) i := by
            rw [IsDescent, ej1, ej2]; exact hi
          obtain ⟨u, R, hR⟩ :=
            exists_sorting (swapLabels (swapLabels ℓ (upStep i)) (upStep j))
          refine ⟨u, R, _, _, .step j hj' hR, .step i hi' (swapLabels_comm hap ▸ hR), ?_⟩
          have ej : swapRung (swapLabels ℓ (upStep i)) (upStep j) = swapRung ℓ (upStep j) := by
            rw [swapRung, swapRung, ei1, ei2]
          have ei : swapRung (swapLabels ℓ (upStep j)) (upStep i) = swapRung ℓ (upStep i) := by
            rw [swapRung, swapRung, ej1, ej2]
          rw [ej, ei]
          exact ladderIso_apart (by rw [(swapRung_data hj).1, (swapRung_data hi).1]; exact hap.symm)
            (act_swapRung hi) (by rw [← ej]; exact act_swapRung hj')
        -- three uprights with the labels `0`, `1`, `2`
        · exact exists_braid hij hi hj
        · obtain ⟨u, R, A, B, hA, hB, hAB⟩ := exists_braid hji hj hi
          exact ⟨u, R, B, A, hB, hA, hAB.symm⟩

/-- A rung joining two labels `1` with `r` labels `1` before them in sorted labels, followed by
sorting. -/
def IsCapAt (r : ℕ) (s t : Labels m) (C : List (Rung m)) : Prop :=
  IsSorted s ∧ ∃ i Q, s (upStep i).target = 1 ∧ s (upStep i).source = 1 ∧
    Sorting (meltLabels s (upStep i)) t Q ∧ C = Q ++ [.single (upStep i)] ∧ onesBefore s i = r

/-- A rung joining two labels `1` in sorted labels, followed by sorting. -/
def IsCap (s t : Labels m) (C : List (Rung m)) : Prop :=
  ∃ r, IsCapAt r s t C

omit [FoamRelations m] in
/-- The labels after a thin rung between labels `1`, at its uprights and elsewhere. -/
theorem meltLabels_apply (ℓ : Labels m) (a : Step m) :
    meltLabels ℓ a a.source = 0 ∧ meltLabels ℓ a a.target = 2 ∧
      ∀ k, k ≠ a.source → k ≠ a.target → meltLabels ℓ a k = ℓ k := by
  refine ⟨?_, ?_, fun k h1 h2 => ?_⟩ <;> simp [meltLabels, a.source_ne_target, *]

/-- **A thin rung between two labels `1` slides through sorting**, and as many labels `1` stay
before it. -/
theorem exists_slide {i : Fin (m - 1)} (ht1 : ℓ (upStep i).target = 1)
    (hs1 : ℓ (upStep i).source = 1) (hP : Sorting ℓ s P)
    (hQ : Sorting (meltLabels ℓ (upStep i)) t Q) :
    ∃ C, IsCapAt (onesBefore ℓ i) s t C ∧ LadderIso (some ℓ) (Q ++ [.single (upStep i)]) (C ++ P) ∧
      LadderIso (some (meltLabels ℓ (upStep i))) (P ++ [.single (upStep i).reverse])
        (revWord C ++ Q) := by
  induction h : (sortMeasure ℓ).toNat using Nat.strong_induction_on generalizing ℓ i P Q s t with
  | _ n ih =>
    cases hP with
    | nil hsort =>
      refine ⟨_, ⟨hsort, i, Q, ht1, hs1, hQ, rfl, rfl⟩, by simpa using LadderIso.refl _ _, ?_⟩
      have e := hQ.inversePair.iso.whisk_left [.single (upStep i).reverse]
      simpa [Rung.rev] using e.symm
    | @step _ _ P' j hj hP' =>
      set M := meltLabels ℓ (upStep i) with hM
      obtain ⟨m0, m2, mk⟩ := meltLabels_apply ℓ (upStep i)
      have hE : (Rung.single (upStep i)).act (some ℓ) = some M := act_single_melt hs1 ht1
      have hF : wordAct Rung.act [.single (upStep i).reverse] (some M) = some ℓ := act_rev hE
      have hij : i ≠ j := by
        rintro rfl
        simp [IsDescent, ht1, hs1] at hj
      rcases apart_or_neighbours hij with hap | hji | hji
      · obtain ⟨n1, n2, n3, n4⟩ := hap.ne
        obtain ⟨e1, e2⟩ := swapLabels_apart (ℓ := ℓ) hap.symm
        set ν := swapLabels ℓ (upStep j) with hν
        have f1 : M (upStep j).source = ℓ (upStep j).source := mk _ n1.symm n3.symm
        have f2 : M (upStep j).target = ℓ (upStep j).target := mk _ n2.symm n4.symm
        have hjM : IsDescent M j := by rw [IsDescent, f1, f2]; exact hj
        have el : swapRung M (upStep j) = swapRung ℓ (upStep j) := by
          rw [swapRung, swapRung, f1, f2]
        have hMν : swapLabels M (upStep j) = meltLabels ν (upStep i) := by
          funext k
          simp only [hM, hν, meltLabels, swapLabels, Function.comp_apply, Equiv.swap_apply_def,
            Function.update_apply]
          split_ifs <;> simp_all
        obtain ⟨t', Q', hQ'⟩ := exists_sorting (meltLabels ν (upStep i))
        have hQ2 : Sorting M t' (Q' ++ [swapRung M (upStep j)]) := .step j hjM (hMν ▸ hQ')
        obtain ⟨rfl, hQQ⟩ := hQ.unique hQ2
        obtain ⟨C, hC, hc1, hc2⟩ := ih _ (h ▸ sortMeasure_swapLabels_lt hj) (e2.trans ht1)
          (e1.trans hs1) hP' hQ' rfl
        have er : onesBefore ν i = onesBefore ℓ i := onesBefore_swapLabels (by
          simp only [Apart, Step.source, Step.target, Step.left, Step.right, if_true] at hap ⊢
          omega)
        refine ⟨C, er ▸ hC, ?_, ?_⟩
        · have a1 := hQQ.whisk_right [.single (upStep i)] (wordAct_singleton hE)
          have a2 : LadderIso (some ℓ) (Q' ++ [swapRung ℓ (upStep j), .single (upStep i)])
              (Q' ++ [.single (upStep i), swapRung ℓ (upStep j)]) :=
            (ladderIso_apart (by rw [(swapRung_data hj).1]; exact hap.symm) hE
              (by rw [← el]; exact act_swapRung hjM)).whisk_left Q'
          have a3 := hc1.whisk_right [swapRung ℓ (upStep j)] (wordAct_singleton (act_swapRung hj))
          rw [el] at a1
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 ⊢
          exact a1.trans (a2.trans a3)
        · have hjF : wordAct Rung.act [swapRung ℓ (upStep j)] (some ℓ) = some ν := act_swapRung hj
          have a1 : LadderIso (some M)
              (P' ++ [swapRung ℓ (upStep j), .single (upStep i).reverse])
              (P' ++ [.single (upStep i).reverse, swapRung ℓ (upStep j)]) :=
            (ladderIso_apart (by rw [(swapRung_data hj).1]; exact hap.symm)
              (show (Rung.single (upStep i).reverse).act (some M) = some ℓ from hF)
              (act_swapRung hj)).whisk_left P'
          have a2 := hc2.whisk_right [swapRung M (upStep j)]
            (wordAct_singleton (hMν ▸ act_swapRung hjM))
          have a3 := hQQ.symm.whisk_left (revWord C)
          rw [el] at a2 a3
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 ⊢
          exact a1.trans (a2.trans a3)
      · -- the rung to exchange is to the right: the labels `1, 1, 2`
        have hab := source_eq_target hji
        have := (ℓ (upStep j).source).isLt
        unfold IsDescent at hj
        rw [hab] at hs1
        rw [hs1] at hj
        have h2 : ℓ (upStep j).source = 2 := Fin.ext (by simp at hj ⊢; omega)
        have n1 : (upStep i).target ≠ (upStep j).target := by
          simp [Step.target, Step.left, Fin.ext_iff]; omega
        have n2 : (upStep i).target ≠ (upStep j).source := by
          simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]; omega
        have n3 : (upStep j).source ≠ (upStep j).target := (upStep j).source_ne_target
        set ν := swapLabels ℓ (upStep j) with hν
        have dν : IsDescent ν i := by
          simp [IsDescent, hν, swapLabels, hab, Equiv.swap_apply_def, n1, n2, ht1, h2]
        set μ := swapLabels ν (upStep i) with hμ
        have dM : IsDescent M j := by
          simp [IsDescent, hM, meltLabels, hab, n2.symm, n3, n1.symm, h2]
        have hMμ : swapLabels M (upStep j) = meltLabels μ (upStep j) := by
          funext k
          simp only [hM, hν, hμ, meltLabels, swapLabels, hab, Function.comp_apply,
            Equiv.swap_apply_def, Function.update_apply]
          split_ifs <;> simp_all
        obtain ⟨s', R, hR⟩ := exists_sorting μ
        obtain ⟨t', Q', hQ'⟩ := exists_sorting (meltLabels μ (upStep j))
        obtain ⟨rfl, hQQ⟩ := hQ.unique (.step j dM (hMμ ▸ hQ'))
        obtain ⟨rfl, hPP⟩ := hP'.unique (.step i dν hR)
        have mu1 : μ (upStep j).target = 1 := by
          simp [hμ, hν, swapLabels, hab, Equiv.swap_apply_def, n1, n2, ht1]
        have mu2 : μ (upStep j).source = 1 := by
          simp [hμ, hν, swapLabels, hab, Equiv.swap_apply_def, n2.symm, n3, hs1]
        obtain ⟨C, hC, hc1, hc2⟩ := ih _ (h ▸ (sortMeasure_swapLabels_lt dν).trans
          (sortMeasure_swapLabels_lt (ℓ := ℓ) (i := j) (by rw [IsDescent, hs1, h2]; decide)))
          mu1 mu2 hR hQ' rfl
        have el : swapRung M (upStep j) = .double (upStep j) := by
          simp [swapRung, hM, meltLabels, hab, n2.symm, n3, n1.symm, h2]
        have el1 : swapRung ℓ (upStep j) = .single (upStep j) := by simp [swapRung, hs1, h2]
        have el2 : swapRung ν (upStep i) = .single (upStep i) := by
          simp [swapRung, hν, swapLabels, hab, Equiv.swap_apply_def, n1, n2, ht1, h2]
        have hjP : wordAct Rung.act [.single (upStep j)] (some ℓ) = some ν := by
          rw [← el1]
          exact act_swapRung (by rw [hs1, h2]; decide)
        have hiP : (Rung.single (upStep i)).act (some ν) = some μ := el2 ▸ act_swapRung dν
        rw [el1] at *
        rw [el2] at hPP
        have er : onesBefore μ j = onesBefore ℓ i := by
          rw [hji, ← onesBefore_swapLabels (ℓ := ℓ) (a := upStep j) (i := i), ← hν,
            ← onesBefore_swapLabels (ℓ := ν) (a := upStep i) (i := i), ← hμ]
          · refine (onesBefore_succ μ (upStep i).target).trans ?_
            rw [show μ (upStep i).target = 2 by simp [hμ, hν, swapLabels, hab, h2]]
            rfl
          all_goals simp [Step.source, Step.target, Step.left, Step.right]; try omega
        refine ⟨C, er ▸ hC, ?_, ?_⟩
        · have a1 := hQQ.whisk_right [.single (upStep i)] (wordAct_singleton hE)
          have a2 := (ladderIso_slideRight hji ht1 (hab ▸ hs1) h2).symm.whisk_left Q'
          have a3 := hc1.whisk_right (x := some ℓ) [.single (upStep i), .single (upStep j)]
            (wordAct_append_of_eq (u := [_]) (v := [_]) hjP (wordAct_singleton hiP))
          have a4 := (hPP.whisk_right [.single (upStep j)] hjP).symm.whisk_left C
          rw [el] at a1
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 a4 ⊢
          exact a1.trans (a2.trans (a3.trans a4))
        · have a1 := (hPP.whisk_right [.single (upStep j), .single (upStep i).reverse] (x := some M)
            (wordAct_append_of_eq (u := [_]) (v := [_]) hF hjP))
          have a2 := (ladderIso_slideRight' (ℓ := M) hji m2 m0
            ((mk _ (hab ▸ n3) n2.symm).trans h2)).whisk_left R
          have a3 := hc2.whisk_right (x := some M) [swapRung M (upStep j)]
            (wordAct_singleton (hMμ ▸ act_swapRung dM))
          have a4 := hQQ.symm.whisk_left (revWord C)
          rw [el] at a3 a4
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 a4 ⊢
          exact a1.trans (a2.trans (a3.trans a4))
      · -- the rung to exchange is to the left: the labels `0, 1, 1`
        have hab := source_eq_target hji
        unfold IsDescent at hj
        rw [hab, ht1] at hj
        have h0 : ℓ (upStep j).target = 0 := Fin.ext (by simp at hj ⊢; omega)
        have n1 : (upStep j).target ≠ (upStep i).target := by
          simp [Step.target, Step.left, Fin.ext_iff]; omega
        have n2 : (upStep j).target ≠ (upStep i).source := by
          simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]; omega
        have n3 : (upStep i).source ≠ (upStep i).target := (upStep i).source_ne_target
        set ν := swapLabels ℓ (upStep j) with hν
        have dν : IsDescent ν i := by
          simp [IsDescent, hν, swapLabels, hab, Equiv.swap_apply_def, n2.symm, n3, hs1, h0]
        set μ := swapLabels ν (upStep i) with hμ
        have dM : IsDescent M j := by
          simp [IsDescent, hM, meltLabels, hab, n1, n2, h0]
        have hMμ : swapLabels M (upStep j) = meltLabels μ (upStep j) := by
          funext k
          simp only [hM, hν, hμ, meltLabels, swapLabels, hab, Function.comp_apply,
            Equiv.swap_apply_def, Function.update_apply]
          split_ifs <;> simp_all
        obtain ⟨s', R, hR⟩ := exists_sorting μ
        obtain ⟨t', Q', hQ'⟩ := exists_sorting (meltLabels μ (upStep j))
        obtain ⟨rfl, hQQ⟩ := hQ.unique (.step j dM (hMμ ▸ hQ'))
        obtain ⟨rfl, hPP⟩ := hP'.unique (.step i dν hR)
        have mu1 : μ (upStep j).target = 1 := by
          simp [hμ, hν, swapLabels, hab, Equiv.swap_apply_def, n1, n2, ht1]
        have mu2 : μ (upStep j).source = 1 := by
          simp [hμ, hν, swapLabels, hab, Equiv.swap_apply_def, n3, n2.symm, hs1]
        have dj : IsDescent ℓ j := by rw [IsDescent, hab, ht1, h0]; decide
        obtain ⟨C, hC, hc1, hc2⟩ := ih _ (h ▸ (sortMeasure_swapLabels_lt dν).trans
          (sortMeasure_swapLabels_lt dj)) mu1 mu2 hR hQ' rfl
        have el : swapRung M (upStep j) = .double (upStep j) := by
          simp [swapRung, hM, meltLabels, hab, n1, n2, h0]
        have el1 : swapRung ℓ (upStep j) = .single (upStep j) := by simp [swapRung, hab, ht1, h0]
        have el2 : swapRung ν (upStep i) = .single (upStep i) := by
          simp [swapRung, hν, swapLabels, hab, Equiv.swap_apply_def, n2.symm, n3, hs1, h0]
        have hjP : wordAct Rung.act [.single (upStep j)] (some ℓ) = some ν := by
          rw [← el1]
          exact act_swapRung dj
        have hiP : (Rung.single (upStep i)).act (some ν) = some μ := el2 ▸ act_swapRung dν
        rw [el1] at *
        rw [el2] at hPP
        have er : onesBefore μ j = onesBefore ℓ i := by
          rw [hji, hμ, onesBefore_swapLabels, hν, onesBefore_swapLabels]
          · refine ((onesBefore_succ ℓ (upStep j).target).trans ?_).symm
            rw [h0]
            rfl
          all_goals simp [Step.source, Step.target, Step.left, Step.right]; try omega
        refine ⟨C, er ▸ hC, ?_, ?_⟩
        · have a1 := hQQ.whisk_right [.single (upStep i)] (wordAct_singleton hE)
          have a2 := (ladderIso_slideLeft hji h0 (hab ▸ ht1) hs1).symm.whisk_left Q'
          have a3 := hc1.whisk_right (x := some ℓ) [.single (upStep i), .single (upStep j)]
            (wordAct_append_of_eq (u := [_]) (v := [_]) hjP (wordAct_singleton hiP))
          have a4 := (hPP.whisk_right [.single (upStep j)] hjP).symm.whisk_left C
          rw [el] at a1
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 a4 ⊢
          exact a1.trans (a2.trans (a3.trans a4))
        · have a1 := (hPP.whisk_right [.single (upStep j), .single (upStep i).reverse] (x := some M)
            (wordAct_append_of_eq (u := [_]) (v := [_]) hF hjP))
          have a2 := (ladderIso_slideLeft' (ℓ := M) hji
            ((mk _ n2 n1).trans h0) (hab ▸ m2) m0).whisk_left R
          have a3 := hc2.whisk_right (x := some M) [swapRung M (upStep j)]
            (wordAct_singleton (hMμ ▸ act_swapRung dM))
          have a4 := hQQ.symm.whisk_left (revWord C)
          rw [el] at a3 a4
          simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 a4 ⊢
          exact a1.trans (a2.trans (a3.trans a4))

end FoamCat.Sl2
