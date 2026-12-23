/-
Maxima sliding across a strand on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Crossings
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# Maxima slide across strands

* `HandleCalculus.FreeBP.OpsData.cap_slide`: a maximum slides across a strand.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The second chord is above every chord below it. -/
theorem above_second_cons {p q : ℕ} {a b : Chord} {t : List Chord} (hl : Good (a :: b :: t))
    (hb : Has b p) (ha : ¬ Has a q) : Above p q (a :: b :: t) := by
  refine List.pairwise_cons.2 ⟨fun v _ e => ha e.1, List.pairwise_cons.2 ⟨fun v hv e => ?_, ?_⟩⟩
  · exact ((List.pairwise_cons.1 (SwapData.good_tail hl).apart).1 v hv).not_has hb e.2
  · exact List.pairwise_of_forall_mem_list fun _ _ v hv e =>
      ((List.pairwise_cons.1 (SwapData.good_tail hl).apart).1 v hv).not_has hb e.2

/-- The far end of a relabelled chord. -/
theorem farEnd_relabel (m : ℕ) (u : Chord) (p : ℕ) :
    farEnd (relabel m u) (Equiv.swap m (m + 1) p) = Equiv.swap m (m + 1) (farEnd u p) := by
  simp only [farEnd, relabel, EmbeddingLike.apply_eq_iff_eq, apply_ite (Equiv.swap m (m + 1))]

/-- The two crossings under a sliding maximum, at a chord away from it. -/
theorem slide_reChord {i : ℕ} {u : Chord} (h₁ : ¬ Has u i) (h₂ : ¬ Has u (i + 1)) :
    reChord (genShift .cap (i + 1)) (relabel i (relabel (i + 1) u)) =
      reChord (genShift .cap i) u := by
  unfold Has at h₁ h₂
  simp only [reChord, relabel, genShift, Gen.arity, Gen.coarity, swap_succ_apply]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

/-- The joined chord under a sliding maximum. -/
theorem slide_join {i x y : ℕ} (hx : x ≠ i ∧ x ≠ i + 1) (hy : y ≠ i ∧ y ≠ i + 1) (hne : x ≠ y) :
    reChord (genShift .cap (i + 1))
        (min (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) x))
          (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) y)),
         max (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) x))
          (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) y))) =
      reChord (genShift .cap i) (min x y, max x y) := by
  have key : ∀ p, p ≠ i ∧ p ≠ i + 1 →
      Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) p) = if p = i + 2 then i else p := by
    intro p hp
    split_ifs with h
    · subst h
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hp.2 h, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2]
  have shift : ∀ p, p ≠ i ∧ p ≠ i + 1 →
      genShift .cap (i + 1) (if p = i + 2 then i else p) = genShift .cap i p := fun p hp => by
    simp only [genShift, Gen.arity, Gen.coarity]
    split_ifs <;> omega
  rw [key x hx, key y hy]
  simp only [reChord]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' : (if x = i + 2 then i else x) ≤ if y = i + 2 then i else y := by
      split_ifs <;> omega
    rw [min_eq_left h', max_eq_right h', min_eq_left h.le, max_eq_right h.le, shift x hx,
      shift y hy]
  · have h' : (if y = i + 2 then i else y) ≤ if x = i + 2 then i else x := by
      split_ifs <;> omega
    rw [min_eq_right h', max_eq_left h', min_eq_right h.le, max_eq_left h.le, shift x hx,
      shift y hy]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A morphism of two factors before a joining, among powers. -/
theorem twoMap_joinMap (f : X ⊗ X ⟶ X ⊗ X) (g : X ⊗ X ⟶ X) :
    twoMap f ≫ joinMap g = joinMap (f ≫ g) := by
  simp [twoMap, joinMap]

namespace OpsData

variable (d : OpsData X) {A : C}

/-- A maximum at the top chord. -/
theorem genOp_close_top {i : ℕ} {l : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid ((i, i + 1) :: l, x)) :
    d.genOp .cap i ((d.swapData A).cls ((i, i + 1) :: l, x)) =
      (d.swapData A).cls (l.map (reChord (genShift .cap i)), place 0 (removeMap d.close) x) :=
  d.genOp_close_cls (pre := []) hx

/-- A maximum at the chord below the top one. -/
theorem genOp_close_second {i : ℕ} {c : Chord} {l : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (c :: (i, i + 1) :: l, x)) :
    d.genOp .cap i ((d.swapData A).cls (c :: (i, i + 1) :: l, x)) =
      (d.swapData A).cls (reChord (genShift .cap i) c :: l.map (reChord (genShift .cap i)),
        place 1 (removeMap d.close) x) :=
  d.genOp_close_cls (pre := [c]) hx

/-- A maximum at the two top chords. -/
theorem genOp_merge_top {i : ℕ} {a b : Chord} (ha : Has a i) (hb : Has b (i + 1))
    {l : List Chord} {x : Elem A X} (hx : (d.swapData A).Valid (a :: b :: l, x)) :
    d.genOp .cap i ((d.swapData A).cls (a :: b :: l, x)) =
      (d.swapData A).cls (reChord (genShift .cap i) (joinChord i a b) ::
        l.map (reChord (genShift .cap i)), place 0 (joinMap (d.merge i a b)) x) :=
  d.genOp_merge_cls ha hb (pre := []) hx

/-- A maximum at the two chords below the top one. -/
theorem genOp_merge_second {i : ℕ} {a b c : Chord} (ha : Has a i) (hb : Has b (i + 1))
    {l : List Chord} {x : Elem A X} (hx : (d.swapData A).Valid (c :: a :: b :: l, x)) :
    d.genOp .cap i ((d.swapData A).cls (c :: a :: b :: l, x)) =
      (d.swapData A).cls (reChord (genShift .cap i) c ::
        reChord (genShift .cap i) (joinChord i a b) :: l.map (reChord (genShift .cap i)),
        place 1 (joinMap (d.merge i a b)) x) :=
  d.genOp_merge_cls ha hb (pre := [c]) hx

/-- A maximum at a closed chord slides across a strand. -/
theorem slide_close (o : Bool) {i : ℕ} {a : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid ((i, i + 1) :: a, x)) (hc : ∃ c ∈ a, Has c (i + 2)) :
    d.genOp .cap (i + 1) ((d.swapData A).cross o i ((d.swapData A).cross o (i + 1)
        ((d.swapData A).cls ((i, i + 1) :: a, x)))) =
      d.genOp .cap i ((d.swapData A).cls ((i, i + 1) :: a, x)) := by
  have hr : ∀ u ∈ a, reChord (genShift .cap (i + 1)) (relabel i (relabel (i + 1) u)) =
      reChord (genShift .cap i) u := fun u hu => by
    obtain ⟨h₁, h₂, -⟩ := hv.good.avoid hu
    exact slide_reChord (by unfold Has; omega) (by unfold Has; omega)
  have hn₁ : relabel (i + 1) (i, i + 1) = (i, i + 2) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hn₂ : relabel i (i, i + 2) = (i + 1, i + 1 + 1) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  cases o with
  | true =>
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := true) (i := i + 1) _ hv
      (hv.good.not_mem_of_has List.mem_cons_self (Or.inr rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons hv.good (Or.inr rfl))
    simp only [List.map_cons, hn₁] at g₁ v₁
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := true) (i := i) _ v₁
      (v₁.good.not_mem_of_has List.mem_cons_self (Or.inl rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons v₁.good (Or.inl rfl))
    simp only [List.map_cons, hn₂, List.map_map] at g₂ v₂
    rw [g₁, g₂, d.genOp_close_top v₂, d.genOp_close_top hv]
    simp only [List.map_map]
    exact congrArg (fun l => (d.swapData A).cls (l, _)) (List.map_congr_left hr)
  | false =>
    obtain ⟨c, hca, hc⟩ := hc
    obtain ⟨y, hy, e⟩ := (d.swapData A).exists_cls_perm
      (((List.perm_cons_erase hca).cons _).trans (List.Perm.swap c (i, i + 1) _)) [] (x := x) hv
    simp only [List.nil_append] at hy e
    rw [← e]
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := false) (i := i + 1) _ hy
      (hy.good.not_mem_of_has (u := (i, i + 1)) (by simp) (Or.inr rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons hy.good hc)
    simp only [List.map_cons, hn₁] at g₁ v₁
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := false) (i := i) _ v₁
      (v₁.good.not_mem_of_has (u := (i, i + 2)) (by simp) (Or.inl rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons v₁.good ((has_relabel_left (i + 1) c).2 hc))
    simp only [List.map_cons, hn₂, List.map_map] at g₂ v₂
    rw [g₁, g₂, d.genOp_close_second v₂, d.genOp_close_second hy]
    simp only [List.map_map]
    rw [hr c hca]
    exact congrArg (fun l => (d.swapData A).cls (reChord _ c :: l, _))
      (List.map_congr_left fun u hu => hr u (List.mem_of_mem_erase hu))

/-- A maximum joining two chords slides across a strand of a third one. -/
theorem slide_merge (o : Bool) {i : ℕ} {a b : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (a :: b :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hc : ∃ c ∈ l, Has c (i + 2)) :
    d.genOp .cap (i + 1) ((d.swapData A).cross o i ((d.swapData A).cross o (i + 1)
        ((d.swapData A).cls (a :: b :: l, x)))) =
      d.genOp .cap i ((d.swapData A).cls (a :: b :: l, x)) := by
  have hab := SwapData.good_head hv.good
  obtain ⟨c, hcl, hc⟩ := hc
  have hca : ¬ Has a (i + 2) := fun h =>
    ((List.pairwise_cons.1 hv.good.apart).1 c (by simp [hcl])).not_has h hc
  have hcb : ¬ Has b (i + 2) := fun h =>
    ((List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1 c hcl).not_has h hc
  have ha₁ : ¬ Has a (i + 1) := fun h => hab.apart.not_has h hb
  have hb₁ : ¬ Has b i := fun h => hab.apart.not_has ha h
  obtain ⟨hfa, hfb, hne, hai, hbi⟩ := farEnd_spec hab ha hb
  have hr : ∀ u ∈ l, reChord (genShift .cap (i + 1)) (relabel i (relabel (i + 1) u)) =
      reChord (genShift .cap i) u := fun u hu =>
    slide_reChord (((List.pairwise_cons.1 hv.good.apart).1 u (by simp [hu])).not_has ha)
      (((List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1 u hu).not_has hb)
  have h₁a : Has (relabel (i + 1) a) i :=
    (has_relabel_of_ne a (by omega) (by omega)).2 ha
  have h₁b : Has (relabel (i + 1) b) (i + 1 + 1) := (has_relabel_right (i + 1) b).2 hb
  have h₂a : Has (relabel i (relabel (i + 1) a)) (i + 1) := (has_relabel_right i _).2 h₁a
  have h₂b : Has (relabel i (relabel (i + 1) b)) (i + 1 + 1) :=
    (has_relabel_of_ne _ (by omega) (by omega)).2 h₁b
  have hn : a ≠ (i + 1, i + 1 + 1) ∧ b ≠ (i + 1, i + 1 + 1) :=
    ⟨fun e => ha₁ (e ▸ Or.inl rfl), fun e => hcb (e ▸ Or.inr rfl)⟩
  have hp₁ : IsPair (relabel (i + 1) a) (relabel (i + 1) b) := isPair_relabel hab hn.1 hn.2
  have hn' : relabel (i + 1) a ≠ (i, i + 1) ∧ relabel (i + 1) b ≠ (i, i + 1) :=
    ⟨fun e => hca ((has_relabel_left (i + 1) a).1 (e ▸ Or.inr rfl)),
      fun e => hcb ((has_relabel_left (i + 1) b).1 (e ▸ Or.inr rfl))⟩
  have hp₂ := isPair_relabel hp₁ hn'.1 hn'.2
  have hm : d.merge (i + 1) (relabel i (relabel (i + 1) a)) (relabel i (relabel (i + 1) b)) =
      d.merge i a b := by
    have s₁ := sameConfig_relabel (i := i + 1) hab (fun e => ha₁ e.1) (fun e => hca e.1)
    have s₂ := sameConfig_relabel (i := i) hp₁
      (fun e => hcb ((has_relabel_left (i + 1) b).1 e.2))
      (fun e => hca ((has_relabel_left (i + 1) a).1 e.1))
    refine (d.merge_congr hab hp₂ ha hb h₂a h₂b ?_ ?_
      ⟨s₁.1.trans s₂.1, s₁.2.1.trans s₂.2.1, s₁.2.2.1.trans s₂.2.2.1,
        s₁.2.2.2.trans s₂.2.2.2⟩).symm
    · have := hab.left
      unfold Has at ha ha₁
      simp only [relabel, swap_succ_apply]
      split_ifs <;> omega
    · have := hab.right
      unfold Has at hb hb₁ hcb
      simp only [relabel, swap_succ_apply]
      split_ifs <;> omega
  have hj : reChord (genShift .cap (i + 1))
      (joinChord (i + 1) (relabel i (relabel (i + 1) a)) (relabel i (relabel (i + 1) b))) =
        reChord (genShift .cap i) (joinChord i a b) := by
    have e₁ := farEnd_relabel (i + 1) a i
    have e₂ := farEnd_relabel i (relabel (i + 1) a) i
    have e₃ := farEnd_relabel (i + 1) b (i + 1)
    have e₄ := farEnd_relabel i (relabel (i + 1) b) (i + 1 + 1)
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at e₁
    rw [Equiv.swap_apply_left] at e₂ e₃
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at e₄
    simp only [joinChord]
    rw [e₂, e₁, e₄, e₃]
    exact slide_join hai hbi hne
  cases o with
  | true =>
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := true) (i := i + 1) _ hv
      (hv.good.not_mem_of_has (u := b) (by simp) hb (Or.inl rfl) (Ne.symm hn.2))
      (above_second_cons hv.good hb hca)
    simp only [List.map_cons] at g₁ v₁
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := true) (i := i) _ v₁
      (v₁.good.not_mem_of_has List.mem_cons_self h₁a (Or.inl rfl) (Ne.symm hn'.1))
      (SwapData.above_of_cons v₁.good h₁a)
    simp only [List.map_cons, List.map_map] at g₂ v₂
    rw [g₁, g₂, d.genOp_merge_top h₂a h₂b v₂, d.genOp_merge_top ha hb hv, hm, hj]
    simp only [List.map_map]
    exact congrArg (fun l => (d.swapData A).cls (reChord _ _ :: l, _)) (List.map_congr_left hr)
  | false =>
    obtain ⟨y, hy, e⟩ := (d.swapData A).exists_cls_perm
      (((((List.perm_cons_erase hcl).cons b).trans (List.Perm.swap c b _)).cons a).trans
        (List.Perm.swap c a _)) [] (x := x) hv
    simp only [List.nil_append] at hy e
    rw [← e]
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := false) (i := i + 1) _ hy
      (hy.good.not_mem_of_has (u := b) (by simp) hb (Or.inl rfl) (Ne.symm hn.2))
      (SwapData.above_of_cons hy.good hc)
    simp only [List.map_cons] at g₁ v₁
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := false) (i := i) _ v₁
      (v₁.good.not_mem_of_has (u := relabel (i + 1) a) (by simp) h₁a (Or.inl rfl) (Ne.symm hn'.1))
      (SwapData.above_of_cons v₁.good ((has_relabel_left (i + 1) c).2 hc))
    simp only [List.map_cons, List.map_map] at g₂ v₂
    rw [g₁, g₂, d.genOp_merge_second h₂a h₂b v₂,
      d.genOp_merge_second ha hb hy, hm, hj]
    simp only [List.map_map]
    rw [hr c hcl]
    exact congrArg (fun l => (d.swapData A).cls (reChord _ c :: reChord _ _ :: l, _))
      (List.map_congr_left fun u hu => hr u (List.mem_of_mem_erase hu))

/-- The other chords under a maximum sliding across a chord it joins. -/
theorem slide_rest {i : ℕ} {a b : Chord} {l : List Chord} (hl : Good (a :: b :: l))
    (ha : Has a i) (hb : Has b (i + 1)) (hab : Has a (i + 2) ∨ Has b (i + 2)) :
    ∀ u ∈ l, reChord (genShift .cap (i + 1)) (relabel i u) = reChord (genShift .cap i) u ∧
      reChord (genShift .cap (i + 1)) (relabel (i + 1) u) = reChord (genShift .cap i) u := by
  intro u hu
  have h₁ := (List.pairwise_cons.1 hl.apart).1 u (by simp [hu])
  have h₂ := (List.pairwise_cons.1 (SwapData.good_tail hl).apart).1 u hu
  have h₃ := h₁.not_has ha
  have h₄ := h₂.not_has hb
  have h₅ : ¬ Has u (i + 2) := by
    rcases hab with h | h
    · exact h₁.not_has h
    · exact h₂.not_has h
  unfold Has at h₃ h₄ h₅
  simp only [reChord, relabel, genShift, Gen.arity, Gen.coarity, swap_succ_apply]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only <;> split_ifs <;> omega

/-- A maximum slides across the right chord that it joins. -/
theorem slide_right (hd : OpsLaws d) (o : Bool) {i : ℕ} {a : Chord} {l : List Chord}
    {x : Elem A X} (hv : (d.swapData A).Valid (a :: (i + 1, i + 1 + 1) :: l, x)) (ha : Has a i) :
    d.genOp .cap (i + 1) ((d.swapData A).cross o i ((d.swapData A).cross o (i + 1)
        ((d.swapData A).cls (a :: (i + 1, i + 1 + 1) :: l, x)))) =
      d.genOp .cap i ((d.swapData A).cls (a :: (i + 1, i + 1 + 1) :: l, x)) := by
  have hab : IsPair a (i + 1, i + 1 + 1) := SwapData.good_head hv.good
  have hne : a ≠ (i + 1, i + 1 + 1) := hab.apart.ne
  have hr := fun u hu => (slide_rest hv.good ha (Or.inl rfl) (Or.inr (Or.inr rfl)) u hu).1
  have hai : a ≠ (i, i + 1) := fun e => hab.apart.not_has (e ▸ Or.inr rfl) (Or.inl rfl)
  have hb : relabel i (i + 1, i + 1 + 1) = (i, i + 2) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have ha' : Has (relabel i a) (i + 1) := (has_relabel_right i a).2 ha
  have hj : reChord (genShift .cap (i + 1)) (joinChord (i + 1) (relabel i a) (i, i + 2)) =
      reChord (genShift .cap i) (joinChord i a (i + 1, i + 1 + 1)) := by
    have e := farEnd_relabel i a i
    rw [Equiv.swap_apply_left] at e
    have h : farEnd a i ≠ i ∧ farEnd a i ≠ i + 1 ∧ farEnd a i ≠ i + 2 := by
      have := hab.left
      have := hab.apart
      unfold ChordApart Has farEnd at *
      split_ifs <;> omega
    have e₁ : farEnd (i, i + 2) (i + 1 + 1) = i := if_neg (show ¬ i = i + 1 + 1 by omega)
    have e₂ : farEnd (i + 1, i + 1 + 1) (i + 1) = i + 1 + 1 := by simp [farEnd]
    simp only [joinChord, e, Equiv.swap_apply_of_ne_of_ne h.1 h.2.1, e₁, e₂, reChord, genShift,
      Gen.arity, Gen.coarity, min_def, max_def]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_flip (o := o) (i := i + 1) _ hv (by simp)
  simp only [List.idxOf_cons_ne _ hne, List.idxOf_cons_self] at g₁ v₁
  rw [g₁, d.genOp_merge_top ha (Or.inl rfl) hv]
  cases o with
  | true =>
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := true) (i := i) _ v₁
      (v₁.good.not_mem_of_has List.mem_cons_self ha (Or.inl rfl) hai.symm)
      (SwapData.above_of_cons v₁.good ha)
    simp only [List.map_cons, hb] at g₂ v₂
    rw [g₂, d.genOp_merge_top ha' (Or.inr rfl) v₂, hj]
    simp only [List.map_map]
    rw [List.map_congr_left (f := reChord (genShift .cap (i + 1)) ∘ relabel i) hr]
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    have hx : 2 ≤ x.1 := by
      have : x.1 = (a :: (i + 1, i + 1 + 1) :: l).length := hv.len
      simp only [List.length_cons] at this
      omega
    show place 0 (joinMap _) (place (0 + 1) (oneMap (d.flipMap true)) x) = _
    rw [ExchangeData.place_flip_back _ (show 0 + 2 ≤ x.1 by omega),
      place_place _ _ (show 0 + 2 ≤ x.1 by omega), twoMap_joinMap,
      hd.slide_right_over hab ha]
  | false =>
    have x₁ := SwapData.cls_exchange (S := d.swapData A) (pre := []) v₁
    have v₁' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) v₁
    simp only [List.nil_append, List.length_nil] at x₁ v₁'
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_map (o := false) (i := i) _ v₁'
      (v₁'.good.not_mem_of_has List.mem_cons_self (Or.inl rfl) (Or.inr rfl) (by simp))
      (SwapData.above_of_cons v₁'.good (Or.inl rfl))
    simp only [List.map_cons, hb] at g₂ v₂
    have x₂ := SwapData.cls_exchange (S := d.swapData A) (pre := []) v₂
    have v₂' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) v₂
    simp only [List.nil_append, List.length_nil] at x₂ v₂'
    rw [x₁, g₂, x₂, d.genOp_merge_top ha' (Or.inr rfl) v₂', hj]
    simp only [List.map_map]
    rw [List.map_congr_left (f := reChord (genShift .cap (i + 1)) ∘ relabel i) hr]
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    have hx : 0 + 2 ≤ x.1 := by
      have : x.1 = (a :: (i + 1, i + 1 + 1) :: l).length := hv.len
      simp only [List.length_cons] at this
      omega
    show place 0 (joinMap _) (place 0 (twoMap (d.exch _ _)) (place 0 (twoMap (d.exch _ _))
      (place (0 + 1) (oneMap (d.flipMap false)) x))) = _
    rw [ExchangeData.place_flip_back _ hx, place_place _ _ hx, twoMap_comp,
      place_place _ _ hx, twoMap_comp, place_place _ _ hx, twoMap_joinMap]
    simp only [Category.assoc]
    rw [hd.slide_right_under hab ha]

/-- A maximum slides across the left chord that it joins. -/
theorem slide_left (hd : OpsLaws d) (o : Bool) {i : ℕ} {b : Chord} {l : List Chord}
    {x : Elem A X} (hv : (d.swapData A).Valid ((i, i + 1 + 1) :: b :: l, x))
    (hb : Has b (i + 1)) :
    d.genOp .cap (i + 1) ((d.swapData A).cross o i ((d.swapData A).cross o (i + 1)
        ((d.swapData A).cls ((i, i + 1 + 1) :: b :: l, x)))) =
      d.genOp .cap i ((d.swapData A).cls ((i, i + 1 + 1) :: b :: l, x)) := by
  have hab : IsPair (i, i + 1 + 1) b := SwapData.good_head hv.good
  have hr := fun u hu => (slide_rest hv.good (Or.inl rfl) hb (Or.inl (Or.inr rfl)) u hu).2
  have hbi : b ≠ (i + 1, i + 1 + 1) := fun e => hab.apart.2.2.2 (by rw [e])
  have ha : relabel (i + 1) (i, i + 1 + 1) = (i, i + 1) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hb' : Has (relabel (i + 1) b) (i + 1 + 1) := (has_relabel_right (i + 1) b).2 hb
  have hj : reChord (genShift .cap (i + 1)) (joinChord (i + 1) (i, i + 1) (relabel (i + 1) b)) =
      reChord (genShift .cap i) (joinChord i (i, i + 1 + 1) b) := by
    have e := farEnd_relabel (i + 1) b (i + 1)
    rw [Equiv.swap_apply_left] at e
    have h : farEnd b (i + 1) ≠ i ∧ farEnd b (i + 1) ≠ i + 1 ∧ farEnd b (i + 1) ≠ i + 1 + 1 := by
      have := hab.right
      have := hab.apart
      unfold ChordApart Has farEnd at *
      split_ifs <;> omega
    have e₁ : farEnd (i, i + 1) (i + 1) = i := by simp [farEnd]
    have e₂ : farEnd (i, i + 1 + 1) i = i + 1 + 1 := by simp [farEnd]
    simp only [joinChord, e, Equiv.swap_apply_of_ne_of_ne h.2.1 h.2.2, e₁, e₂, reChord, genShift,
      Gen.arity, Gen.coarity, min_def, max_def]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hx : 0 + 2 ≤ x.1 := by
    have : x.1 = ((i, i + 1 + 1) :: b :: l).length := hv.len
    simp only [List.length_cons] at this
    omega
  rw [d.genOp_merge_top (Or.inl rfl) hb hv]
  cases o with
  | true =>
    have x₁ := SwapData.cls_exchange (S := d.swapData A) (pre := []) hv
    have hv' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) hv
    simp only [List.nil_append, List.length_nil] at x₁ hv'
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := true) (i := i + 1) _ hv'
      (hv'.good.not_mem_of_has List.mem_cons_self hb (Or.inl rfl) hbi.symm)
      (SwapData.above_of_cons hv'.good hb)
    simp only [List.map_cons, ha] at g₁ v₁
    have hne : relabel (i + 1) b ≠ (i, i + 1) := fun e => by
      rw [← ha] at e
      exact hab.apart.ne (relabel_injective _ e).symm
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_flip (o := true) (i := i) _ v₁ (by simp)
    simp only [List.idxOf_cons_ne _ hne, List.idxOf_cons_self] at g₂ v₂
    have x₂ := SwapData.cls_exchange (S := d.swapData A) (pre := []) v₂
    have v₂' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) v₂
    simp only [List.nil_append, List.length_nil] at x₂ v₂'
    rw [x₁, g₁, g₂, x₂, d.genOp_merge_top (Or.inr rfl) hb' v₂', hj]
    simp only [List.map_map]
    rw [List.map_congr_left (f := reChord (genShift .cap (i + 1)) ∘ relabel (i + 1)) hr]
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    show place 0 (joinMap _) (place 0 (twoMap (d.exch _ _))
      (place (0 + 1) (oneMap (d.flipMap true)) (place 0 (twoMap (d.exch _ _)) x))) = _
    rw [ExchangeData.place_flip_back _ (by rw [ExchangeData.place_fst_endo]; exact hx),
      place_place _ _ hx, twoMap_comp,
      place_place _ _ hx, twoMap_comp, place_place _ _ hx, twoMap_joinMap]
    simp only [Category.assoc]
    rw [hd.slide_left_over hab hb]
  | false =>
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := false) (i := i + 1) _ hv
      (hv.good.not_mem_of_has List.mem_cons_self (Or.inr rfl) (Or.inr rfl) (by simp))
      (SwapData.above_of_cons hv.good (Or.inr rfl))
    simp only [List.map_cons, ha] at g₁ v₁
    obtain ⟨g₂, v₂⟩ := SwapData.cross_cls_flip (o := false) (i := i) _ v₁ (by simp)
    simp only [List.idxOf_cons_self] at g₂ v₂
    rw [g₁, g₂, d.genOp_merge_top (Or.inr rfl) hb' v₂, hj]
    simp only [List.map_map]
    rw [List.map_congr_left (f := reChord (genShift .cap (i + 1)) ∘ relabel (i + 1)) hr]
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    show place 0 (joinMap _) (place 0 (oneMap (d.flipMap false)) x) = _
    rw [ExchangeData.place_flip_front _ hx, place_place _ _ hx, twoMap_joinMap,
      hd.slide_left_under hab hb]

/-- A maximum slides across a strand. -/
theorem cap_slide (hd : OpsLaws d) (o : Bool) (i : ℕ) (s : d.St A)
    (hi : i + 2 < (d.layeredOps A).size s) :
    (d.layeredOps A).cap (i + 1)
        ((d.layeredOps A).cross o i ((d.layeredOps A).cross o (i + 1) s)) =
      (d.layeredOps A).cap i s := by
  have h₁ : i + 1 + (Gen.cross o).arity ≤ (d.layeredOps A).size s := hi
  have n₁ : (d.swapData A).ends (d.act (.cross o) (i + 1) s).1 = (d.layeredOps A).size s :=
    (d.size_act _ _ s h₁).trans (Nat.add_sub_cancel _ _)
  have h₂ : i + (Gen.cross o).arity ≤ (d.layeredOps A).size (d.act (.cross o) (i + 1) s) := by
    change i + 2 ≤ (d.swapData A).ends _
    rw [n₁]; omega
  have h₃ : i + 1 + Gen.cap.arity ≤
      (d.swapData A).ends (d.act (.cross o) i (d.act (.cross o) (i + 1) s)).1 := by
    rw [show (d.swapData A).ends (d.act (.cross o) i (d.act (.cross o) (i + 1) s)).1 = _ from
      (d.size_act _ _ _ h₂).trans (Nat.add_sub_cancel _ _)]
    change i + 1 + 2 ≤ (d.swapData A).ends _
    rw [n₁]; omega
  refine Subtype.ext ?_
  show (d.act .cap (i + 1) (d.act (.cross o) i (d.act (.cross o) (i + 1) s))).1 =
    (d.act .cap i s).1
  rw [d.act_val h₃, d.act_val h₂, d.act_val h₁,
    d.act_val (show i + Gen.cap.arity ≤ _ from Nat.le_of_lt hi)]
  rcases d.cap_repr s (Nat.lt_of_succ_lt hi) with
    ⟨l, x, hv, hr, e, -⟩ | ⟨a, b, l, x, hv, hr, ha, hb, -, e, -⟩
  · rw [← e]
    refine d.slide_close o hv ?_
    refine mem_rest_of_avoid hr hv.good ?_ (by simp [Has])
    rw [← SwapData.ends_cls (d.swapData A) _ x, e]
    exact hi
  · rw [← e]
    have hab := SwapData.good_head hv.good
    have hlt : i + 2 < 2 * (a :: b :: l).length := by
      rw [← SwapData.ends_cls (d.swapData A) _ x, e]
      exact hi
    obtain ⟨c, hcl, hc⟩ := hr.exists_has hv.good hlt
    rcases List.mem_cons.1 hcl with rfl | hcl
    · obtain rfl : c = (i, i + 1 + 1) := by
        have := hab.left
        unfold Has at ha hc
        exact Prod.ext (by simp only; omega) (by simp only; omega)
      exact d.slide_left hd o hv hb
    · rcases List.mem_cons.1 hcl with rfl | hcl
      · obtain rfl : c = (i + 1, i + 1 + 1) := by
          have := hab.right
          unfold Has at hb hc
          exact Prod.ext (by simp only; omega) (by simp only; omega)
        exact d.slide_right hd o hv ha
      · exact d.slide_merge o hv ha hb ⟨c, hcl, hc⟩

end OpsData

end HandleCalculus.FreeBP
