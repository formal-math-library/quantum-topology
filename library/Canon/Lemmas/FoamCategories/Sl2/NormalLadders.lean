/-
The foams of lowest degree between ladders of cups above caps.
-/
import Canon.Lemmas.FoamCategories.Sl2.SortingLadders

/-!
# Ladders of cups above caps

Between sorted labels a cap joins two neighbouring labels `1` and a cup is its reverse. A cap
meeting a cup gives a circle, nothing, or a cup above a cap, so a cap on a ladder of cups above
caps reduces to such a ladder. By adjunction, foams between these ladders have no negative
degrees, those of degree zero are the multiples of one, and vanish unless the ladders are
isomorphic.

## Main definitions and results

* `FoamCat.Sl2.NormalLadder`: the ladders of cups above caps.
* `FoamCat.Sl2.cap_cup`: a cap meeting a cup.
* `FoamCat.Sl2.exists_push`: a cap on a ladder of cups above caps.
* `FoamCat.Sl2.normalLadder_hom`: the foams of degree at most zero between such ladders.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {s t u s' t' : Labels m} {C C' : List (Rung m)} {d : ℤ}

/-- The inverses of isomorphic invertible ladders are isomorphic. -/
theorem InversePair.inverse_iso {x y : Option (Labels m)} {Q Q' P P' : List (Rung m)}
    (hQ : InversePair x y Q Q') (hP : InversePair x y P P') (h : LadderIso x Q P) :
    LadderIso y Q' P' := by
  have a1 := hP.iso'.whisk_left Q'
  have a2 := (h.whisk_right P' hP.act').whisk_left Q'
  have a3 := hQ.iso.whisk_right P' hP.act'
  simp only [List.append_nil, List.nil_append, List.append_assoc] at a1 a2 a3
  exact a1.symm.trans (a2.symm.trans a3)

/-- The labels over a cap. -/
theorem IsCap.act (h : IsCap s t C) : wordAct Rung.act C (some s) = some t := by
  obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := h
  exact wordAct_append_of_eq (wordAct_singleton (act_single_melt h2 h1)) hQ.inversePair.act

omit [FoamRelations m] in
/-- A cap ends at sorted labels. -/
theorem IsCap.isSorted (h : IsCap s t C) : IsSorted t := by
  obtain ⟨_, -, i, Q, -, -, hQ, rfl, -⟩ := h
  exact hQ.isSorted

omit [FoamRelations m] in
/-- A cap removes two labels `1`. -/
theorem IsCap.ones_add_two (h : IsCap s t C) : ones t + 2 = ones s := by
  obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := h
  obtain ⟨m0, m2, mk⟩ := meltLabels_apply s (upStep i)
  have hne := (upStep i).source_ne_target
  rw [hQ.ones_eq, ones, ones]
  have e : (Finset.univ.filter fun j => s j = 1) =
      insert (upStep i).source (insert (upStep i).target
        (Finset.univ.filter fun j => meltLabels s (upStep i) j = 1)) := by
    ext j
    rcases eq_or_ne j (upStep i).source with rfl | hs
    · simp [h2]
    rcases eq_or_ne j (upStep i).target with rfl | ht
    · simp [h1]
    simp [hs, ht, mk j hs ht]
  rw [e, Finset.card_insert_of_notMem (by simp [hne, m0]),
    Finset.card_insert_of_notMem (by simp [m2])]

/-- A cap above its cup is a circle. -/
theorem IsCap.circle (h : IsCap s t C) : SplitsTwo (some t) (C ++ revWord C) [] := by
  obtain ⟨_, -, i, Q, -, -, hQ, rfl, -⟩ := h
  obtain ⟨m0, m2, -⟩ := meltLabels_apply s (upStep i)
  have h1 := ((splitsTwo_circle (a := upStep i) (ℓ := meltLabels s (upStep i)) m0 m2).whisk_right
    (x := some t) (revWord Q) hQ.inversePair.act').whisk_left Q
  simp only [revWord_append, revWord_singleton, Rung.rev, List.append_assoc, List.cons_append,
    List.nil_append] at h1 ⊢
  exact h1.of_iso (LadderIso.refl _ _) hQ.inversePair.iso'.symm

/-- Opposite rungs at different nodes exchange. -/
theorem ladderIso_up_down {i j : Fin (m - 1)} (h : i ≠ j) (x : Option (Labels m)) :
    LadderIso x [.single (upStep i), .single (upStep j).reverse]
      [.single (upStep j).reverse, .single (upStep i)] :=
  ladderIso_exchange _ _ h fun e => absurd e.1 (by simp [Step.reverse])

omit [FoamRelations m] in
/-- After joining two of three neighbouring labels `1`, the third exchanges with them to the same
labels from either side. -/
theorem neighbour_melts {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (h0 : s (upStep i).target = 1) (h2 : s (upStep j).source = 1) :
    IsDescent (meltLabels s (upStep j)) i ∧ IsDescent (meltLabels s (upStep i)) j ∧
      swapLabels (meltLabels s (upStep j)) (upStep i) =
        swapLabels (meltLabels s (upStep i)) (upStep j) ∧
      swapRung (meltLabels s (upStep j)) (upStep i) = .single (upStep i) ∧
      swapRung (meltLabels s (upStep i)) (upStep j) = .single (upStep j) := by
  have hab := source_eq_target hij
  obtain ⟨a0, a2, ak⟩ := meltLabels_apply s (upStep i)
  obtain ⟨b0, b2, bk⟩ := meltLabels_apply s (upStep j)
  have n3 := (upStep j).source_ne_target
  have n1 : (upStep i).target ≠ (upStep j).target := hab ▸ (upStep i).source_ne_target.symm
  have n2 : (upStep i).target ≠ (upStep j).source := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  rw [hab] at a0 ak
  have b1 := (bk _ n2 n1).trans h0
  have a1 := (ak _ n3 n2.symm).trans h2
  refine ⟨by simp [IsDescent, hab, b1, b2], by simp [IsDescent, a0, a1], funext fun k => ?_,
    by simp [swapRung, hab, b1, b2], by simp [swapRung, a0, a1]⟩
  simp only [swapLabels, hab, Function.comp_apply]
  by_cases k1 : k = (upStep i).target
  · simp [Equiv.swap_apply_def, k1, n1, n2, a2, b2]
  by_cases k2 : k = (upStep j).target
  · simp [k2, b1, a1]
  by_cases k3 : k = (upStep j).source
  · simp [Equiv.swap_apply_def, k3, n2.symm, n3, b0, a0]
  simp [Equiv.swap_apply_def, k1, k2, k3, bk k k3 k2, ak k k2 k1]

/-- **A cap meeting a cup** is a circle, nothing, or a cup above a cap; then the caps and the cups
exchange. -/
theorem cap_cup (hC : IsCap s t C) (hC' : IsCap s t' C') :
    (t = t' ∧ LadderIso (some s) C C' ∧ LadderIso (some t) (revWord C) (revWord C') ∧
      SplitsTwo (some t) (C ++ revWord C') []) ∨
    (t = t' ∧ LadderIso (some t') (C ++ revWord C') []) ∨
    ∃ u D D', IsCap t' u D ∧ IsCap t u D' ∧
      LadderIso (some t') (C ++ revWord C') (revWord D' ++ D) ∧
      LadderIso (some s) (D ++ C') (D' ++ C) ∧
      LadderIso (some u) (revWord C' ++ revWord D) (revWord C ++ revWord D') := by
  have hcirc := hC'.circle
  obtain ⟨_, hsort, i, Q, hi1, hi2, hQ, rfl, -⟩ := hC
  obtain ⟨_, -, j, Q', hj1, hj2, hQ', rfl, -⟩ := hC'
  simp only [revWord_append, revWord_singleton, Rung.rev] at hcirc ⊢
  have hE : (Rung.single (upStep i)).act (some s) = some (meltLabels s (upStep i)) :=
    act_single_melt hi2 hi1
  rcases eq_or_ne i j with rfl | hne
  · obtain ⟨rfl, hiso⟩ := hQ.unique hQ'
    have hiC : LadderIso (some s) (Q ++ [.single (upStep i)]) (Q' ++ [.single (upStep i)]) :=
      hiso.whisk_right _ (wordAct_singleton hE)
    refine Or.inl ⟨rfl, hiC,
      (hQ.inversePair.inverse_iso hQ'.inversePair hiso).whisk_left _, ?_⟩
    exact hcirc.of_iso (hiC.whisk_right _ (wordAct_append_of_eq hQ'.inversePair.act'
      (wordAct_singleton (act_rev (l := .single (upStep i)) hE)))) (LadderIso.refl _ _)
  have hE' : (Rung.single (upStep j)).act (some s) = some (meltLabels s (upStep j)) :=
    act_single_melt hj2 hj1
  set ν := meltLabels s (upStep j) with hν
  set ν₁ := meltLabels s (upStep i) with hν₁
  obtain ⟨-, -, kν⟩ := meltLabels_apply s (upStep j)
  obtain ⟨-, -, kν₁⟩ := meltLabels_apply s (upStep i)
  have e1 : LadderIso (some t') (Q ++ [.single (upStep i)] ++ ([.single (upStep j).reverse] ++
      revWord Q')) (Q ++ [.single (upStep j).reverse] ++ ([.single (upStep i)] ++ revWord Q')) := by
    have := ((ladderIso_up_down hne (some ν)).whisk_right (x := some t') (revWord Q')
      hQ'.inversePair.act').whisk_left Q
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  rcases apart_or_neighbours hne with hap | hnb
  · right; right
    obtain ⟨n1, n2, n3, n4⟩ := hap.ne
    have p1 : ν (upStep i).target = 1 := (kν _ n3 n4).trans hi1
    have p2 : ν (upStep i).source = 1 := (kν _ n1 n2).trans hi2
    have q1 : ν₁ (upStep j).target = 1 := (kν₁ _ n2.symm n4.symm).trans hj1
    have q2 : ν₁ (upStep j).source = 1 := (kν₁ _ n1.symm n3.symm).trans hj2
    have hμ : meltLabels ν (upStep i) = meltLabels ν₁ (upStep j) := by
      funext k
      simp only [hν, hν₁, meltLabels, Function.update_apply]
      split_ifs <;> simp_all
    obtain ⟨u, R, hR⟩ := exists_sorting (meltLabels ν (upStep i))
    obtain ⟨D, hD, d1, d2⟩ := exists_slide p1 p2 hQ' hR
    obtain ⟨D', hD', d1', d2'⟩ := exists_slide q1 q2 hQ (hμ ▸ hR)
    rw [← hμ] at d2'
    have hEi : wordAct Rung.act [.single (upStep i)] (some ν) = some (meltLabels ν (upStep i)) :=
      act_single_melt p2 p1
    have hFi : wordAct Rung.act [.single (upStep i).reverse] (some (meltLabels ν (upStep i))) =
        some ν := act_rev (l := .single (upStep i)) hEi
    have hFj : wordAct Rung.act [.single (upStep j).reverse] (some (meltLabels ν (upStep i))) =
        some ν₁ := act_rev (l := .single (upStep j)) (hμ.symm ▸ act_single_melt q2 q1)
    refine ⟨u, D, D', ⟨_, hD⟩, ⟨_, hD'⟩, ?_, ?_, ?_⟩
    · have a2 := d2'.whisk_right (x := some t') ([.single (upStep i)] ++ revWord Q')
        (wordAct_append_of_eq hQ'.inversePair.act' hEi)
      have a3 := (d1.whisk_right (x := some t') (revWord Q') hQ'.inversePair.act').whisk_left
        (revWord D')
      have a4 := hQ'.inversePair.iso'.whisk_left (revWord D' ++ D)
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        at e1 a2 a3 a4 ⊢
      exact e1.trans (a2.trans (a3.trans a4))
    · have a1 := d1.symm.whisk_right (x := some s) [.single (upStep j)] (wordAct_singleton hE')
      have a2 : LadderIso (some s) (R ++ [.single (upStep i), .single (upStep j)])
          (R ++ [.single (upStep j), .single (upStep i)]) :=
        (ladderIso_apart hap hE' (act_single_melt p2 p1)).whisk_left R
      have a3 := d1'.whisk_right (x := some s) [.single (upStep i)] (wordAct_singleton hE)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3 ⊢
      exact a1.trans (a2.trans a3)
    · have hRu := hR.inversePair.act'
      -- reversing a slide
      have key : ∀ {k : Fin (m - 1)} {ρ : Labels m} {v : Labels m} {P A : List (Rung m)},
          Sorting ρ v P → wordAct Rung.act [.single (upStep k).reverse]
            (some (meltLabels ν (upStep i))) = some ρ →
          LadderIso (some (meltLabels ν (upStep i))) (P ++ [.single (upStep k).reverse]) (A ++ R) →
          LadderIso (some u) (revWord P ++ A) ([.single (upStep k).reverse] ++ revWord R) := by
        intro k ρ v P A hP hk h
        have b1 := (h.whisk_right (x := some u) (revWord R) hRu).whisk_left (revWord P)
        have b2 := hR.inversePair.iso'.whisk_left (revWord P ++ A)
        have b3 := hP.inversePair.iso.whisk_right (x := some u)
          ([.single (upStep k).reverse] ++ revWord R) (wordAct_append_of_eq hRu hk)
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
          at b1 b2 b3 ⊢
        exact b2.symm.trans (b1.symm.trans b3)
      have a1 := (key hQ' hFi d2).whisk_left [.single (upStep j).reverse]
      have a2 : LadderIso (some u)
          ([.single (upStep j).reverse, .single (upStep i).reverse] ++ revWord R)
          ([.single (upStep i).reverse, .single (upStep j).reverse] ++ revWord R) := by
        have hdiff : (upStep j).reverse.2 ≠ (upStep i).reverse.2 := Ne.symm hne
        refine (ladderIso_exchange _ _ hdiff fun e => ?_).whisk_right _ hRu
        have hd : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := hap
        have he : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := e.2
        omega
      have a3 := (key hQ hFj d2').symm.whisk_left [.single (upStep i).reverse]
      simp only [List.cons_append, List.nil_append] at a1 a2 a3 ⊢
      exact a1.trans (a2.trans a3)
  · right; left
    obtain ⟨d1, d2, hμ, l1, l2⟩ : IsDescent ν i ∧ IsDescent ν₁ j ∧
        swapLabels ν (upStep i) = swapLabels ν₁ (upStep j) ∧
        swapRung ν (upStep i) = .single (upStep i) ∧
        swapRung ν₁ (upStep j) = .single (upStep j) := by
      rcases hnb with hij | hij
      · exact neighbour_melts hij hi1 hj2
      · obtain ⟨e1, e2, e3, e4, e5⟩ := neighbour_melts hij hj1 hi2
        exact ⟨e2, e1, e3.symm, e5, e4⟩
    obtain ⟨v, R, hR⟩ := exists_sorting (swapLabels ν (upStep i))
    have hR₁ : Sorting (swapLabels ν₁ (upStep j)) v R := hμ ▸ hR
    obtain ⟨rfl, hq'⟩ := hQ'.unique (.step i d1 hR)
    obtain ⟨rfl, hq⟩ := hQ.unique (.step j d2 hR₁)
    refine ⟨rfl, ?_⟩
    have hEi := wordAct_singleton (act_swapRung d1)
    have hjF : wordAct Rung.act [.single (upStep j).reverse] (some (swapLabels ν₁ (upStep j))) =
        some ν₁ := by
      have := act_rev (act_swapRung d2)
      rw [l2] at this
      exact this
    rw [l1] at hq' hEi
    rw [l2] at hq
    have a1 := hq.whisk_right (x := some t)
      ([.single (upStep j).reverse] ++ ([.single (upStep i)] ++ revWord Q'))
      (wordAct_append_of_eq (wordAct_append_of_eq hQ'.inversePair.act' hEi) (hμ ▸ hjF))
    have a2 := ((inversePair_swapRung d2).iso'.whisk_right (x := some t)
      ([.single (upStep i)] ++ revWord Q')
      (wordAct_append_of_eq hQ'.inversePair.act' (hμ ▸ hEi))).whisk_left R
    have a3 := hq'.symm.whisk_right (x := some t) (revWord Q') hQ'.inversePair.act'
    rw [l2] at a2
    simp only [Rung.rev, List.append_assoc, List.cons_append, List.nil_append] at e1 a1 a2 a3 ⊢
    exact e1.trans (a1.trans (a2.trans (a3.trans hQ'.inversePair.iso')))

/-- The ladders of caps. -/
inductive CapLadder : Labels m → Labels m → List (Rung m) → Prop
  /-- No caps. -/
  | nil {s : Labels m} (h : IsSorted s) : CapLadder s s []
  /-- A cap below. -/
  | cons {s s' t : Labels m} {C w : List (Rung m)} (hC : IsCap s s' C) (h : CapLadder s' t w) :
      CapLadder s t (w ++ C)

/-- The ladders of cups above caps. -/
inductive NormalLadder : Labels m → Labels m → List (Rung m) → Prop
  /-- Caps only. -/
  | caps {s t : Labels m} {w : List (Rung m)} (h : CapLadder s t w) : NormalLadder s t w
  /-- A cup on top. -/
  | cup {s t t' : Labels m} {C w : List (Rung m)} (hC : IsCap t t' C) (h : NormalLadder s t' w) :
      NormalLadder s t (revWord C ++ w)

/-- The labels over caps. -/
theorem CapLadder.act {w : List (Rung m)} (h : CapLadder s t w) :
    wordAct Rung.act w (some s) = some t := by
  induction h with
  | nil _ => rfl
  | cons hC _ ih => exact wordAct_append_of_eq hC.act ih

/-- The labels over cups above caps. -/
theorem NormalLadder.act {w : List (Rung m)} (h : NormalLadder s t w) :
    wordAct Rung.act w (some s) = some t := by
  induction h with
  | caps h => exact h.act
  | cup hC _ ih => exact wordAct_append_of_eq ih (wordAct_revWord hC.act)

omit [FoamRelations m] in
/-- A cap above caps. -/
theorem CapLadder.cap_top {w : List (Rung m)} (h : CapLadder s t w) (hC : IsCap t t' C) :
    CapLadder s t' (C ++ w) := by
  induction h with
  | nil _ => simpa using CapLadder.cons hC (.nil hC.isSorted)
  | cons hC' _ ih => simpa only [List.append_assoc] using CapLadder.cons hC' (ih hC)

omit [FoamRelations m] in
/-- A cap below cups above caps. -/
theorem NormalLadder.cap_bottom {w : List (Rung m)} (h : NormalLadder s' t w)
    (hC : IsCap s s' C) : NormalLadder s t (w ++ C) := by
  induction h with
  | caps h => exact .caps (.cons hC h)
  | cup hC' _ ih => simpa only [List.append_assoc] using NormalLadder.cup hC' ih

/-- **A cap on cups above caps** gives cups above caps, or twice that with opposite shifts when
the ladder begins with the matching cup. -/
theorem exists_push {w : List (Rung m)} (h : NormalLadder s t w) (hC : IsCap t t' C) :
    (∃ w', NormalLadder s t' w' ∧ LadderIso (some s) (C ++ w) w') ∨
      ∃ w', NormalLadder s t' w' ∧ SplitsTwo (some s) (C ++ w) w' ∧
        LadderIso (some s) w (revWord C ++ w') := by
  induction h generalizing t' C with
  | caps h => exact Or.inl ⟨_, .caps (h.cap_top hC), LadderIso.refl _ _⟩
  | @cup t t₀ C' w hC' hw ih =>
    rcases cap_cup hC hC' with ⟨rfl, -, hr, hsp⟩ | ⟨rfl, hi⟩ | ⟨u, D, D', hD, hD', e1, -, e3⟩
    · refine Or.inr ⟨w, hw, ?_, hr.symm.whisk_right w hw.act⟩
      have := hsp.whisk_right (x := some s) w hw.act
      simpa only [List.append_assoc, List.nil_append] using this
    · refine Or.inl ⟨w, hw, ?_⟩
      have := hi.whisk_right (x := some s) w hw.act
      simpa only [List.append_assoc, List.nil_append] using this
    have a1 := e1.whisk_right (x := some s) w hw.act
    simp only [List.append_assoc] at a1
    rcases ih hD with ⟨w', hw', hi⟩ | ⟨w', hw', hsp, hi⟩
    · exact Or.inl ⟨_, .cup hD' hw', a1.trans (hi.whisk_left (revWord D'))⟩
    refine Or.inr
      ⟨_, .cup hD' hw', (hsp.whisk_left (revWord D')).of_iso a1 (LadderIso.refl _ _), ?_⟩
    have a2 := hi.whisk_left (revWord C')
    have a3 := e3.whisk_right (x := some s) w' hw'.act
    simp only [List.append_assoc] at a2 a3
    exact a2.trans a3

/-- **A cup below caps** gives cups above caps, or twice caps with opposite shifts when the caps
end with the matching one. -/
theorem exists_push_below {w : List (Rung m)} (h : CapLadder s t w) (hC : IsCap s s' C) :
    (∃ w', NormalLadder s' t w' ∧ LadderIso (some s') (w ++ revWord C) w') ∨
      ∃ w', CapLadder s' t w' ∧ SplitsTwo (some s') (w ++ revWord C) w' ∧
        LadderIso (some s) w (w' ++ C) := by
  induction h generalizing s' C with
  | nil _ =>
    refine Or.inl ⟨revWord C ++ [], .cup hC (.caps (.nil hC.isSorted)), ?_⟩
    simpa using LadderIso.refl _ _
  | @cons s s₁ t C' w hC' hw ih =>
    rcases cap_cup hC' hC with ⟨rfl, hc, -, hsp⟩ | ⟨rfl, hi⟩ | ⟨u, D, D', hD, hD', e1, e2, -⟩
    · refine Or.inr ⟨w, hw, ?_, hc.whisk_left w⟩
      have := hsp.whisk_left w
      simpa only [List.append_assoc, List.append_nil] using this
    · refine Or.inl ⟨w, .caps hw, ?_⟩
      have := hi.whisk_left w
      simpa only [List.append_assoc, List.append_nil] using this
    have a1 := e1.whisk_left w
    simp only [← List.append_assoc] at a1
    rcases ih hD' with ⟨w', hw', hi⟩ | ⟨w', hw', hsp, hi⟩
    · refine Or.inl ⟨_, hw'.cap_bottom hD, a1.trans (hi.whisk_right D hD.act)⟩
    refine Or.inr ⟨_, .cons hD hw',
      (hsp.whisk_right D hD.act).of_iso a1 (LadderIso.refl _ _), ?_⟩
    have a2 := hi.whisk_right (x := some s) C' hC'.act
    have a3 := e2.symm.whisk_left w'
    simp only [List.append_assoc] at a2 a3 ⊢
    exact a2.trans a3

variable {S T : List (Rung m)}

/-- A cup at the top of the source moves to a cap at the top of the target. -/
theorem IsCap.vanishes_cup_source (hC : IsCap t t' C) (hS : wordAct Rung.act S (some s) = some t')
    (hT : wordAct Rung.act T (some s) = some t) :
    (Vanishes (some s) S (C ++ T) (d - 1) → Vanishes (some s) (revWord C ++ S) T d) ∧
      (Cyclic (some s) S (C ++ T) (d - 1) → Cyclic (some s) (revWord C ++ S) T d) := by
  obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
  have hy := wordAct_append_of_eq hS hQ.inversePair.act'
  obtain ⟨m0, m2, -⟩ := meltLabels_apply t (upStep i)
  have hd : unitShift (upStep i).reverse (meltLabels t (upStep i)) = -1 := by
    rw [unitShift, Step.source_reverse, Step.target_reverse, m0, m2]; simp
  have hT' : wordAct Rung.act ([.single (upStep i)] ++ T) (some s) =
      some (meltLabels t (upStep i)) := wordAct_append_of_eq hT (act_single_melt h2 h1)
  constructor <;> intro h <;>
    simp only [revWord_append, revWord_singleton, Rung.rev, List.append_assoc, List.cons_append,
      List.nil_append] at h hT' ⊢
  · rw [vanishes_cons_iff hy, hd, Step.reverse_reverse]
    exact (hQ.inversePair.symm.vanishes_append_left_iff hS hT').2
      (by simpa [← sub_eq_add_neg] using h)
  · refine Cyclic.cons hy ?_
    rw [hd, Step.reverse_reverse]
    exact hQ.inversePair.symm.cyclic_append_left hS hT' (h.of_eq (by ring))

/-- A cup at the top of the target moves to a cap at the top of the source. -/
theorem IsCap.vanishes_cup_target (hC : IsCap t t' C) (hS : wordAct Rung.act S (some s) = some t)
    (hT : wordAct Rung.act T (some s) = some t')
    (h : Vanishes (some s) (C ++ S) T (d - 1)) : Vanishes (some s) S (revWord C ++ T) d := by
  obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
  simp only [revWord_append, revWord_singleton, Rung.rev, List.append_assoc, List.cons_append,
    List.nil_append] at h ⊢
  have hd : unitShift (upStep i) t = 1 := by rw [unitShift, h1, h2]; simp
  have hy : wordAct Rung.act (.single (upStep i) :: S) (some s) =
      some (meltLabels t (upStep i)) :=
    wordAct_append_of_eq (u := [_]) hS (act_single_melt h2 h1)
  have h' := (hQ.inversePair.vanishes_append_left_iff hy hT).1 h
  have := (vanishes_cons_iff (a := upStep i) hS).1 h'
  rwa [hd, sub_add_cancel] at this

/-- A cap at the bottom of the source moves to a cup at the bottom of the target. -/
theorem IsCap.vanishes_cap_source (hC : IsCap s s' C) :
    (Vanishes (some s') S (T ++ revWord C) (d - 1) → Vanishes (some s) (S ++ C) T d) ∧
      (Cyclic (some s') S (T ++ revWord C) (d - 1) → Cyclic (some s) (S ++ C) T d) := by
  obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
  have hd : unitShift (upStep i) s = 1 := by rw [unitShift, h1, h2]; simp
  constructor <;> intro h <;>
    simp only [revWord_append, revWord_singleton, Rung.rev] at h ⊢ <;>
    rw [← List.append_assoc] at h ⊢
  · rw [vanishes_concat_iff (act_single_melt h2 h1), hd]
    exact hQ.inversePair.vanishes_append_right_iff.2 h
  · refine Cyclic.concat (act_single_melt h2 h1) ?_
    rw [hd]
    exact hQ.inversePair.cyclic_append_right h

/-- What vanishes is cyclic. -/
theorem Vanishes.cyclic {x : Option (Labels m)} (h : Vanishes x S T d) : Cyclic x S T d :=
  ⟨0, zero_mem _, fun _ hc => ⟨0, by simpa using h hc⟩⟩

/-- **Foams between cups above caps**: none of negative degree, in degree zero the multiples of
one, and none unless the ladders are isomorphic. -/
theorem normalLadder_hom (hS : NormalLadder s t S) (hT : NormalLadder s t T) :
    (∀ d < 0, Vanishes (some s) S T d) ∧ Cyclic (some s) S T 0 ∧
      (Vanishes (some s) S T 0 ∨ LadderIso (some s) S T) := by
  induction h : ones s + ones t using Nat.strong_induction_on generalizing s t S T with
  | _ n ih =>
    have of_le : (∀ d ≤ (0 : ℤ), Vanishes (some s) S T d) → (∀ d < 0, Vanishes (some s) S T d) ∧
        Cyclic (some s) S T 0 ∧ (Vanishes (some s) S T 0 ∨ LadderIso (some s) S T) :=
      fun hv => ⟨fun d hd => hv d hd.le, (hv 0 le_rfl).cyclic, Or.inl (hv 0 le_rfl)⟩
    cases hS with
    | @cup _ t' C S hC hS =>
      have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
      rcases exists_push hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, hi⟩
      · obtain ⟨i1, -, -⟩ := ih _ hlt hS hN rfl
        exact of_le fun d hd => (hC.vanishes_cup_source hS.act hT.act).1
          ((i1 _ (by omega)).of_iso (LadderIso.refl _ _) hi)
      obtain ⟨i1, i2, i3⟩ := ih _ hlt hS hN rfl
      refine ⟨fun d hd => (hC.vanishes_cup_source hS.act hT.act).1
        (hsp.vanishes_to (i1 _ (by omega)) (i1 _ (by omega))),
        (hC.vanishes_cup_source hS.act hT.act).2
          (hsp.cyclic_to (i2.of_eq (by ring)) (i1 _ (by omega))), ?_⟩
      rcases i3 with i3 | i3
      · exact Or.inl ((hC.vanishes_cup_source hS.act hT.act).1
          (hsp.vanishes_to (by simpa using i3) (i1 _ (by omega))))
      · exact Or.inr ((i3.whisk_left (revWord C)).trans hi.symm)
    | caps hS =>
      cases hT with
      | @cup _ t' C T hC hT =>
        have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
        obtain ⟨i1, -, -⟩ := ih _ hlt (.caps (hS.cap_top hC)) hT rfl
        exact of_le fun d hd => hC.vanishes_cup_target hS.act hT.act (i1 _ (by omega))
      | caps hT =>
        cases hS with
        | nil hs =>
          cases hT with
          | nil _ =>
            exact ⟨fun d hd => (rigid_nil _).2 d hd, (rigid_nil _).1.cyclic,
              Or.inr (LadderIso.refl _ _)⟩
          | @cons _ s' _ C w hC hw =>
            have h1 := hC.ones_add_two
            have h2 : ∀ {a b : Labels m} {v : List (Rung m)},
                CapLadder a b v → ones b ≤ ones a := by
              intro a b v hv
              induction hv with
              | nil _ => rfl
              | cons hC _ ih => have := hC.ones_add_two; omega
            have := h2 hw
            omega
        | @cons _ s' _ C S hC hS =>
          have hlt : ones s' + ones t < n := by have := hC.ones_add_two; omega
          rcases exists_push_below hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, hi⟩
          · obtain ⟨i1, -, -⟩ := ih _ hlt (.caps hS) hN rfl
            exact of_le fun d hd => hC.vanishes_cap_source.1
              ((i1 _ (by omega)).of_iso (LadderIso.refl _ _) hi)
          obtain ⟨i1, i2, i3⟩ := ih _ hlt (.caps hS) (.caps hN) rfl
          refine ⟨fun d hd => hC.vanishes_cap_source.1
            (hsp.vanishes_to (i1 _ (by omega)) (i1 _ (by omega))),
            hC.vanishes_cap_source.2
              (hsp.cyclic_to (i2.of_eq (by ring)) (i1 _ (by omega))), ?_⟩
          rcases i3 with i3 | i3
          · exact Or.inl (hC.vanishes_cap_source.1
              (hsp.vanishes_to (by simpa using i3) (i1 _ (by omega))))
          · exact Or.inr ((i3.whisk_right C hC.act).trans hi.symm)

end FoamCat.Sl2
