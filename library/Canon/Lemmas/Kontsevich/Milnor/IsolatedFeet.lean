/-
The deframing of a chord diagram on strands with an isolated chord vanishes.
-/
import Canon.Lemmas.Jacobi.ChordSlide
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Kontsevich.Milnor.WordFeet
import Canon.Lemmas.Kontsevich.Milnor.FormBound

/-!
# Isolated chords and the deframing

The part of degree `d` of the Kontsevich integral of a string link is a sum, over the chord
diagrams on the strands, of an iterated integral times the deframing of the diagram
(`Kontsevich.stringLinkIntegral.deframed`). The iterated integral of a word of chords between
the edges of the string link diverges exactly when some chord joins the two edges at a critical
point and no other chord has a foot between that chord and the critical point. The two feet of
such a chord are neighbours on their strand, and this file shows that the deframing of such a
diagram vanishes: the divergent integrals do not enter the Kontsevich integral.

## Main results

* `Kontsevich.stringLinkIntegral.ofFeet_eq_of_slide`: a chord whose two feet are neighbours on a
  strand can be moved along the strand without changing the class of the chord diagram.
* `Kontsevich.stringLinkIntegral.deframed_eq_zero_of_adjacent`: the deframing of a chord diagram
  on strands in which the two feet of some chord are neighbours on a strand vanishes.
* `Kontsevich.Milnor.StringPicture.deframed_wordFeet_eq_zero_of_tip`: the deframing of the
  diagram of a word of chords of a string picture vanishes if the word has a chord between the
  two edges at a critical point and no chord nearer to the critical point with a foot on one of
  these two edges.
* `Kontsevich.Milnor.StringPicture.isGuarded_of_deframed_wordFeet_ne_zero`: a word whose diagram
  has a nonzero deframing is guarded.
-/

open Jacobi Jacobi.TangleDiagram

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

variable {m d : ℕ}

/-- Reordering the feet on each strand keeps the lists of feet of a chord diagram such lists. -/
theorem IsFeetCode.of_perm {W W' : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (h : ∀ i, (W' i).Perm (W i)) : IsFeetCode W' :=
  ⟨fun i => (h i).nodup_iff.mpr (hW.1 i),
    fun i i' hii' _ hf hf' => hW.2.1 i i' hii' ((h i).mem_iff.mp hf) ((h i').mem_iff.mp hf'),
    fun f => (hW.2.2 f).imp fun i hi => (h i).mem_iff.mpr hi⟩

/-- The two feet of a chord lie on one strand and nowhere else in the lists. -/
theorem IsFeetCode.fst_ne_of_mem {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {i : Fin m} {j : Fin d} {b : Bool} {U V : List (Fin d × Bool)}
    (h : W i = U ++ (j, b) :: (j, !b) :: V) {i' : Fin m} {f : Fin d × Bool} (hf : f ∈ W i')
    (hfi : i' ≠ i ∨ f ∈ U ∨ f ∈ V) : f.1 ≠ j := by
  rintro rfl
  have hmem : f = (f.1, b) ∨ f = (f.1, !b) := by
    obtain ⟨c, β⟩ := f
    cases b <;> cases β <;> simp
  have hnd := hW.1 i
  rw [h] at hnd
  have hfi0 : f ∈ W i := by
    rw [h]
    simp only [List.mem_append, List.mem_cons]
    tauto
  rcases hfi with hne | hU | hV
  · exact hW.2.1 i' i hne hf hfi0
  · have h1 := (List.nodup_append.mp hnd).2.2 f hU f
    simp only [List.mem_cons, ne_eq, not_true_eq_false, imp_false, not_or] at h1
    tauto
  · have h2 := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at h2
    rcases hmem with e | e
    · exact h2.1.2 (e ▸ hV)
    · exact h2.2.1 (e ▸ hV)

/-- A chord whose two feet are neighbours on a strand can be moved to the start of the strand,
its first foot first, without changing the class of the chord diagram. -/
theorem of_feetDiagram_eq_front {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {i : Fin m} {j : Fin d} {b : Bool} {U V : List (Fin d × Bool)}
    (h : W i = U ++ (j, b) :: (j, !b) :: V)
    (hW' : IsFeetCode (Function.update W i ((j, false) :: (j, true) :: (U ++ V)))) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) (feetDiagram W hW) =
      TangleSpace.of ℂ _ (feetDiagram _ hW') := by
  let F : TangleDiagram (Fin m) := feetDiagram W hW
  have hab : F.graph.pair (Sum.inr ((j, b) : Fin d × Bool)) = Sum.inr ((j, !b) : Fin d × Bool) :=
    rfl
  have hlegs : F.legs i = U ++ (j, b) :: (j, !b) :: V := h
  have hp : (([] : List (Fin d × Bool)) ++ U ++ (j, b) :: (j, !b) :: V).Perm (F.legs i) := by
    rw [hlegs, List.nil_append]
  have e := of_setLegs_chord_slide (k := ℂ) (κ := fun _ : Fin m => SiteKind.interval) F
    (Or.inl rfl) hab U V [] hp
  have e1 : ([] : List (Fin d × Bool)) ++ U ++ (j, b) :: (j, !b) :: V = F.legs i := by
    rw [hlegs, List.nil_append]
  have e2 : F.setLegs i (([] : List (Fin d × Bool)) ++ U ++ (j, b) :: (j, !b) :: V) = F :=
    (congrArg (F.setLegs i) e1).trans (setLegs_self F i)
  refine ((congrArg (TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)) e2).symm.trans
    e).trans ?_
  change TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
    (F.setLegs i ((j, b) :: (j, !b) :: (U ++ V))) = _
  have hp' : ((j, b) :: (j, !b) :: (U ++ V)).Perm (F.legs i) := by
    rw [hlegs]
    have h3 := List.perm_append_comm (l₁ := [(j, b), (j, !b)]) (l₂ := U)
    simpa using h3.append_right V
  have hG : (F.setLegs i ((j, b) :: (j, !b) :: (U ++ V))).legs i =
      (j, b) :: (j, !b) :: (U ++ V) := setLegs_legs_self F hp'
  -- the bijection of the feet that puts the first foot of the chord first
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : Equiv.Perm (Fin d × Bool), g (j, b) = (j, false) ∧
      g (j, !b) = (j, true) ∧ ∀ f : Fin d × Bool, f.1 ≠ j → g f = f := by
    cases b
    · exact ⟨Equiv.refl _, rfl, rfl, fun _ _ => rfl⟩
    · refine ⟨Equiv.swap (j, true) (j, false), Equiv.swap_apply_left _ _,
        Equiv.swap_apply_right _ _, fun f hf => Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩ <;>
      · rintro rfl
        exact hf rfl
  have hmap : ∀ (s : Fin m) (l : List (Fin d × Bool)), (∀ f ∈ l, f ∈ W s) →
      (s ≠ i ∨ ∀ f ∈ l, f ∈ U ∨ f ∈ V) → l.map g = l := by
    intro s l hl hs
    refine (List.map_congr_left fun f hf => ?_).trans (List.map_id l)
    refine hg3 f (hW.fst_ne_of_mem h (hl f hf) ?_)
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (hs f hf)
  refine (TangleSpace.of_iso (Iso.of_pair (D := F.setLegs i ((j, b) :: (j, !b) :: (U ++ V)))
    (E := feetDiagram _ hW') (Equiv.refl (Fin 0)) g ?_ ?_)).symm
  · rintro (⟨v, -⟩ | ⟨c, β⟩)
    · exact v.elim0
    · change (Sum.inr ((g (c, β)).1, !(g (c, β)).2) : HalfEdge (Fin 0) (Fin d × Bool)) =
        Sum.inr (g (c, !β))
      by_cases hc : c = j
      · subst hc
        rcases Bool.eq_or_eq_not β b with rfl | rfl
        · rw [hg1, hg2]
          rfl
        · rw [hg2, Bool.not_not, hg1]
          rfl
      · rw [hg3 (c, β) hc, hg3 (c, !β) hc]
  · intro s
    change (Function.update W i ((j, false) :: (j, true) :: (U ++ V)) s : List (Fin d × Bool)) =
      ((F.setLegs i ((j, b) :: (j, !b) :: (U ++ V))).legs s).map g
    by_cases hs : s = i
    · rw [hs, Function.update_self, hG, List.map_cons, List.map_cons, hg1, hg2,
        hmap i (U ++ V) (fun f hf => by
          rw [h]
          simp only [List.mem_append, List.mem_cons] at hf ⊢
          tauto) (Or.inr fun f hf => List.mem_append.mp hf)]
    · rw [Function.update_of_ne hs, setLegs_legs_of_ne F _ hs]
      exact (hmap s (W s) (fun f hf => hf) (Or.inl hs)).symm

/-- Moving a chord whose two feet are neighbours on a strand to the start of the strand does not
change the class of the chord diagram listed by the feet. -/
theorem ofFeet_eq_front {W : Fin m → List (Fin d × Bool)} {i : Fin m} {j : Fin d} {b : Bool}
    {U V : List (Fin d × Bool)} (h : W i = U ++ (j, b) :: (j, !b) :: V) :
    ofFeet W = ofFeet (Function.update W i ((j, false) :: (j, true) :: (U ++ V))) := by
  have hperm : ∀ s, (Function.update W i ((j, false) :: (j, true) :: (U ++ V)) s).Perm (W s) := by
    intro s
    by_cases hs : s = i
    · rw [hs, Function.update_self, h]
      have h0 : [(j, false), (j, true)].Perm [(j, b), (j, !b)] := by
        cases b
        · exact List.Perm.refl _
        · exact List.Perm.swap _ _ _
      have h3 := (List.perm_append_comm (l₁ := [(j, b), (j, !b)]) (l₂ := U)).append_right V
      have h4 := h0.append_right (U ++ V)
      simp only [List.cons_append, List.nil_append, List.append_assoc] at h3 h4
      exact h4.trans h3
    · rw [Function.update_of_ne hs]
  by_cases hW : IsFeetCode W
  · have hW' := hW.of_perm hperm
    rw [ofFeet, dif_pos hW, ofFeet, dif_pos hW']
    exact of_feetDiagram_eq_front hW h hW'
  · have hW' : ¬ IsFeetCode (Function.update W i ((j, false) :: (j, true) :: (U ++ V))) :=
      fun h' => hW (h'.of_perm fun s => (hperm s).symm)
    rw [ofFeet, dif_neg hW, ofFeet, dif_neg hW']

/-- Two families of lists of feet that differ by the place, on one strand, of a chord whose two
feet are neighbours, list chord diagrams with the same class. -/
theorem ofFeet_eq_of_slide {W₁ W₂ : Fin m → List (Fin d × Bool)} {i : Fin m} {j : Fin d}
    {b b' : Bool} {U V U' V' : List (Fin d × Bool)} (hoff : ∀ s, s ≠ i → W₂ s = W₁ s)
    (h₁ : W₁ i = U ++ (j, b) :: (j, !b) :: V) (h₂ : W₂ i = U' ++ (j, b') :: (j, !b') :: V')
    (hUV : U ++ V = U' ++ V') : ofFeet W₂ = ofFeet W₁ := by
  rw [ofFeet_eq_front h₁, ofFeet_eq_front h₂, hUV]
  congr 1
  funext s
  by_cases hs : s = i
  · rw [hs, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hs, Function.update_of_ne hs, hoff s hs]

/-- **The deframing kills the diagrams with an isolated chord.**  If the two feet of a chord
are neighbours on a strand of the chord diagram listed by `W`, then the deframing of the diagram
vanishes. -/
theorem deframed_eq_zero_of_adjacent {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {i : Fin m} {j : Fin d} {b : Bool} {A B : List (Fin d × Bool)}
    (h : W i = A ++ (j, b) :: (j, !b) :: B) : deframed W = 0 := by
  classical
  have hj : j ∈ selfChords W := by
    rw [selfChords, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, i, ?_, ?_⟩ <;> rw [h] <;> cases b <;> simp
  -- making the chord `j` isolated as well does not change the class
  have key : ∀ S : Finset (Fin d), j ∉ S →
      ofFeet (isolated W (insert j S)) = ofFeet (isolated W S) := by
    intro S hjS
    have hA : ∀ f ∈ A, f.1 ≠ j := fun f hf =>
      hW.fst_ne_of_mem h (i' := i) (by rw [h]; simp [hf]) (Or.inr (Or.inl hf))
    have hB : ∀ f ∈ B, f.1 ≠ j := fun f hf =>
      hW.fst_ne_of_mem h (i' := i) (by rw [h]; simp [hf]) (Or.inr (Or.inr hf))
    have hcongr : ∀ l : List (Fin d × Bool), (∀ f ∈ l, f.1 ≠ j) →
        (l.filter fun f => f.1 ∈ insert j S ∧ f.2 = false) =
            (l.filter fun f => f.1 ∈ S ∧ f.2 = false) ∧
          (l.filter fun f => f.1 ∉ insert j S) = l.filter fun f => f.1 ∉ S := by
      intro l hl
      constructor <;> refine List.filter_congr fun f hf => ?_ <;>
        simp [Finset.mem_insert, hl f hf]
    refine ofFeet_eq_of_slide (i := i) (j := j) (b := b) (b' := false)
      (U := ((A.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap fun f => [f, (f.1, true)]) ++
        ((B.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap fun f => [f, (f.1, true)]) ++
        A.filter fun f => f.1 ∉ S)
      (V := B.filter fun f => f.1 ∉ S)
      (U' := (A.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap fun f => [f, (f.1, true)])
      (V' := ((B.filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap fun f => [f, (f.1, true)]) ++
        (A.filter fun f => f.1 ∉ S) ++ B.filter fun f => f.1 ∉ S) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' : ∀ f ∈ W s, f.1 ≠ j := fun f hf => hW.fst_ne_of_mem h hf (Or.inl hs)
      rw [isolated, isolated, (hcongr (W s) hs').1, (hcongr (W s) hs').2]
    · rw [isolated, h]
      cases b <;>
        simp [List.filter_append, hjS]
    · rw [isolated, h]
      simp only [List.filter_append, List.filter_cons, (hcongr A hA).1, (hcongr A hA).2,
        (hcongr B hB).1, (hcongr B hB).2]
      cases b <;> simp
    · simp
  rw [deframed, ← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hjS : j ∉ S := fun hmem =>
    Finset.notMem_erase j _ (Finset.mem_powerset.mp hS hmem)
  rw [key S hjS, Finset.card_insert_of_notMem hjS, pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel]

end stringLinkIntegral

namespace Milnor

/-- In a list whose entries are pairwise related by an asymmetric relation, two entries `x`, `y`
with `x` related to `y` and no entry between them are neighbours. -/
theorem exists_append_cons_cons_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) (hasymm : ∀ a b, R a b → ¬ R b a) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : R x y) (hno : ∀ z ∈ l, R x z → R z y → False) : ∃ A B, l = A ++ x :: y :: B := by
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hx
  have hp := List.pairwise_append.mp hl
  have hne : y ≠ x := fun h => hasymm x y hxy (h ▸ hxy)
  have hyC : y ∈ C := by
    rcases List.mem_append.mp hy with hyA | hyxC
    · exact absurd (hp.2.2 y hyA x List.mem_cons_self) (hasymm x y hxy)
    · exact (List.mem_cons.mp hyxC).resolve_left hne
  have hxC := List.pairwise_cons.mp hp.2.1
  cases C with
  | nil => exact absurd hyC List.not_mem_nil
  | cons z C =>
    refine ⟨A, C, ?_⟩
    rcases List.mem_cons.mp hyC with rfl | hyC'
    · rfl
    · exact absurd ((List.pairwise_cons.mp hxC.2).1 y hyC')
        fun hzy => hno z (by simp) (hxC.1 z List.mem_cons_self) hzy

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {d : ℕ} {w : Fin d → Fin M.c × Fin M.c}

/-- **An unguarded chord at a critical point kills the deframing.**  Let the `j`-th chord of a
word of pairs of different edges of a string picture join the two edges `e` and `next e` at a
critical point, and let no chord nearer to the critical point (higher, at a maximum; lower, at a
minimum) have a foot on one of these two edges. Then the two feet of the chord are neighbours on
their string, and the deframing of the chord diagram of the word vanishes. -/
theorem deframed_wordFeet_eq_zero_of_tip (hw : ∀ j, (w j).1 ≠ (w j).2) {e : Fin M.c}
    (he : M.IsTip e) (halt : M.up (M.next e) = !M.up e) {j : Fin d} (hj : w j = (e, M.next e))
    (hfree : ∀ i, (if M.up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ M.next e ∧ (w i).2 ≠ M.next e) :
    stringLinkIntegral.deframed (M.wordFeet w) = 0 := by
  have h1 : M.footEdge w (j, false) = e := by rw [footEdge_false, hj]
  have h2 : M.footEdge w (j, true) = M.next e := by rw [footEdge_true, hj]
  have hlt : e < M.next e := Fin.lt_def.mpr (by rw [he.val_next]; exact Nat.lt_succ_self _)
  have hm1 : (j, false) ∈ M.wordFeet w (M.strand e) := mem_wordFeet.mpr (by rw [h1])
  have hm2 : (j, true) ∈ M.wordFeet w (M.strand e) :=
    mem_wordFeet.mpr (by rw [h2, he.strand_next])
  have hR : M.FootLT w (j, false) (j, true) := Or.inl (by rw [h1, h2]; exact hlt)
  -- the feet of a chord nearer to the critical point are not on the two edges
  have hfoot : ∀ z : Fin d × Bool, (if M.up e then z.1 < j else j < z.1) →
      M.footEdge w z ≠ e ∧ M.footEdge w z ≠ M.next e := by
    intro z hz
    have h := hfree z.1 hz
    obtain ⟨c, β⟩ := z
    cases β
    · exact ⟨h.1, h.2.2.1⟩
    · exact ⟨h.2.1, h.2.2.2⟩
  obtain ⟨A, B, hAB⟩ := exists_append_cons_cons_of_pairwise (pairwise_wordFeet hw (M.strand e))
    (fun _ _ h => h.asymm) hm1 hm2 hR (by
      intro z _ hz1 hz2
      rw [FootLT, h1] at hz1
      rw [FootLT, h2] at hz2
      rcases hz1 with hz1 | ⟨hz1, hc1⟩
      · rcases hz2 with hz2 | ⟨hz2, hc2⟩
        · have := Fin.lt_def.mp hz1
          have := Fin.lt_def.mp hz2
          have := he.val_next
          omega
        · rw [hz2, halt] at hc2
          refine (hfoot z ?_).2 hz2
          cases hu : M.up e <;> simp only [hu, Bool.not_true, Bool.not_false, if_true,
            Bool.false_eq_true, if_false] at hc2 ⊢ <;> exact hc2
      · exact (hfoot z hc1).1 hz1.symm)
  exact stringLinkIntegral.deframed_eq_zero_of_adjacent (isFeetCode_wordFeet w) (b := false) hAB

/-- **The words that enter the Kontsevich integral are guarded.**  In a string picture whose
directions alternate along the strings, if the deframing of the chord diagram of a word of
pairs of different edges does not vanish, then every chord of the word that joins the two edges
at a critical point has a guard. -/
theorem isGuarded_of_deframed_wordFeet_ne_zero
    (halt : ∀ e, M.IsTip e → M.up (M.next e) = !M.up e) (hw : ∀ j, (w j).1 ≠ (w j).2)
    (h : stringLinkIntegral.deframed (M.wordFeet w) ≠ 0) : M.IsGuarded w := by
  classical
  intro e j he hj
  by_contra hcon
  have hcon' : ∀ i, (if M.up e then i < j else j < i) →
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.next e ∨ (w i).2 = M.next e) →
        w i = (e, M.next e) := by
    intro i hi ht
    by_contra hne
    exact hcon ⟨i, hi, ht, hne⟩
  -- the chord between the two edges that is nearest to the critical point is isolated
  set T : Finset (Fin d) := Finset.univ.filter fun i => w i = (e, M.next e) with hT
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hmemT : ∀ i, i ∈ T ↔ w i = (e, M.next e) := fun i => by
    rw [hT, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  cases hu : M.up e
  · refine h (deframed_wordFeet_eq_zero_of_tip hw he (halt e he)
      ((hmemT _).mp (T.max'_mem ⟨j, hjT⟩)) fun i hi => ?_)
    rw [hu] at hi
    simp only [Bool.false_eq_true, if_false] at hi
    by_contra ht
    have hi' : w i = (e, M.next e) := hcon' i (by
      rw [hu]
      simp only [Bool.false_eq_true, if_false]
      exact lt_of_le_of_lt (T.le_max' j hjT) hi) (by tauto)
    exact absurd (T.le_max' i ((hmemT i).mpr hi')) (not_le.mpr hi)
  · refine h (deframed_wordFeet_eq_zero_of_tip hw he (halt e he)
      ((hmemT _).mp (T.min'_mem ⟨j, hjT⟩)) fun i hi => ?_)
    rw [hu] at hi
    simp only [if_true] at hi
    by_contra ht
    have hi' : w i = (e, M.next e) := hcon' i (by
      rw [hu]
      simp only [if_true]
      exact lt_of_lt_of_le hi (T.min'_le j hjT)) (by tauto)
    exact absurd (T.min'_le i ((hmemT i).mpr hi')) (not_le.mpr hi)

end StringPicture

end Milnor

end Kontsevich

end
