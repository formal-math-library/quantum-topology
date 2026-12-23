/-
A maximum and a crossing that meet a common chord.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Slide

/-!
# A maximum and a crossing at a common chord

* `HandleCalculus.FreeBP.OpsData.merge_renamed`: renaming two joined chords.
* `HandleCalculus.FreeBP.OpsData.cap_cross_shared`: a maximum commutes with a distant crossing of
  one of the chords that it joins.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The other end of a chord. -/
theorem farEnd_eq {u : Chord} {p q : ℕ} (hp : Has u p) (hq : Has u q) (h : p ≠ q) :
    farEnd u p = q := by
  unfold Has at hp hq
  unfold farEnd
  split_ifs <;> omega

/-- The far end of a renamed chord. -/
theorem farEnd_reChord {τ : ℕ → ℕ} {u : Chord} {p : ℕ} (h : τ u.1 = τ p → u.1 = p) :
    farEnd (reChord τ u) (τ p) = τ (farEnd u p) := by
  show (if τ u.1 = τ p then τ u.2 else τ u.1) = τ (if u.1 = p then u.2 else u.1)
  by_cases e : u.1 = p
  · rw [if_pos (congrArg τ e), if_pos e]
  · rw [if_neg (fun e' => e (h e')), if_neg e]

/-- The far ends are the ends of the joined chord. -/
theorem has_joinChord (i : ℕ) (a b : Chord) :
    Has (joinChord i a b) (farEnd a i) ∧ Has (joinChord i a b) (farEnd b (i + 1)) := by
  simp only [Has, joinChord]
  omega

/-- The positions away from two chords' common positions. -/
theorem avoid_pair {a b : Chord} {l : List Chord} (hl : Good (a :: b :: l)) {i : ℕ}
    (ha : Has a i) (hb : Has b (i + 1)) {u : Chord} (hu : u ∈ l) :
    ¬ Has u i ∧ ¬ Has u (i + 1) :=
  ⟨((List.pairwise_cons.1 hl.apart).1 u (List.mem_cons_of_mem _ hu)).not_has ha,
    ((List.pairwise_cons.1 (SwapData.good_tail hl).apart).1 u hu).not_has hb⟩

/-- Removing two positions commutes with exchanging two others. -/
theorem genShift_cap_swap {i k x : ℕ} (hik : i + 2 ≤ k ∨ k + 2 ≤ i)
    (hx : x ≠ i ∧ x ≠ i + 1) :
    Equiv.swap (genShift .cap i k) (genShift .cap i k + 1) (genShift .cap i x) =
      genShift .cap i (Equiv.swap k (k + 1) x) := by
  simp only [genShift, Gen.arity, Gen.coarity, swap_succ_apply]
  split_ifs <;> omega

/-- A renamed chord away from a maximum, crossed. -/
theorem relabel_shift_cap {i k : ℕ} (hik : i + 2 ≤ k ∨ k + 2 ≤ i) {u : Chord}
    (h₁ : ¬ Has u i) (h₂ : ¬ Has u (i + 1)) :
    relabel (genShift .cap i k) (reChord (genShift .cap i) u) =
      reChord (genShift .cap i) (relabel k u) := by
  unfold Has at h₁ h₂
  exact Prod.ext (genShift_cap_swap hik (by omega)) (genShift_cap_swap hik (by omega))

/-- A renamed end of a renamed chord. -/
theorem Has.reChord {u : Chord} {p : ℕ} (h : Has u p) (τ : ℕ → ℕ) :
    Has (FreeBP.reChord τ u) (τ p) :=
  h.imp (congrArg τ) (congrArg τ)

/-- The positions of a crossing after a maximum. -/
theorem genShift_cap_upper {i k : ℕ} (o : Bool) (hik : i + 2 ≤ k ∨ k + 2 ≤ i) :
    genShift .cap i (upper o k) = upper o (genShift .cap i k) ∧
      genShift .cap i (lower o k) = lower o (genShift .cap i k) := by
  refine ⟨?_, ?_⟩ <;> cases o <;>
    simp only [upper, lower, genShift, Gen.arity, Gen.coarity, if_true, if_false,
      Bool.false_eq_true] <;>
    split_ifs <;> omega

/-- A renamed chord without the lower strand does not join the two crossed positions. -/
theorem pair_ne_shift {o : Bool} {i k : ℕ} (hik : i + 2 ≤ k ∨ k + 2 ≤ i) {u : Chord}
    (h₁ : ¬ Has u i) (h₂ : ¬ Has u (i + 1)) (h : ¬ Has u (lower o k)) :
    ((genShift .cap i k, genShift .cap i k + 1) : Chord) ≠ reChord (genShift .cap i) u := by
  intro e
  apply h
  have hk : lower o k ≠ i ∧ lower o k ≠ i + 1 := by
    cases o <;> simp only [lower, if_true, if_false, Bool.false_eq_true] <;> omega
  have inj : ∀ y, y ≠ i ∧ y ≠ i + 1 →
      genShift .cap i y = genShift .cap i (lower o k) → y = lower o k := fun y hy e => by
    simp only [genShift, Gen.arity, Gen.coarity] at e
    split_ifs at e <;> omega
  have hh : Has (reChord (genShift .cap i) u) (genShift .cap i (lower o k)) := by
    rw [← e, (genShift_cap_upper o hik).2]
    cases o <;> simp [Has, lower]
  unfold Has at h₁ h₂
  rcases hh with h' | h'
  · exact Or.inl (inj _ (by omega) h')
  · exact Or.inr (inj _ (by omega) h')

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A joining before a flip, among powers. -/
theorem joinMap_oneMap (g : X ⊗ X ⟶ X) (f : X ⟶ X) :
    joinMap g ≫ oneMap f = joinMap (g ≫ f) := by
  simp [oneMap, joinMap]

namespace OpsData

variable (d : OpsData X) {A : C}

/-- A renaming monotone on the ends of two joined chords. -/
theorem merge_renamed {τ : ℕ → ℕ} {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1))
    (hτ : ∀ x y, (Has a x ∨ Has b x) → (Has a y ∨ Has b y) → x < y → τ x < τ y)
    (hi : τ (i + 1) = τ i + 1) :
    d.merge (τ i) (reChord τ a) (reChord τ b) = d.merge i a b ∧
      joinChord (τ i) (reChord τ a) (reChord τ b) = reChord τ (joinChord i a b) := by
  have inj : ∀ x y, (Has a x ∨ Has b x) → (Has a y ∨ Has b y) → τ x = τ y → x = y := by
    intro x y hx hy e
    rcases lt_trichotomy x y with h | h | h
    · have := hτ x y hx hy h
      omega
    · exact h
    · have := hτ y x hy hx h
      omega
  have mono : ∀ x y, (Has a x ∨ Has b x) → (Has a y ∨ Has b y) → (x < y ↔ τ x < τ y) := by
    intro x y hx hy
    refine ⟨hτ x y hx hy, fun h => ?_⟩
    rcases lt_trichotomy x y with h' | h' | h'
    · exact h'
    · subst h'
      omega
    · have := hτ y x hy hx h'
      omega
  have ea : ∀ {x}, Has a x → Has a x ∨ Has b x := Or.inl
  have eb : ∀ {x}, Has b x → Has a x ∨ Has b x := Or.inr
  obtain ⟨h₁, h₂, h₃⟩ := hab
  have hab' : IsPair (reChord τ a) (reChord τ b) :=
    ⟨hτ _ _ (ea (Or.inl rfl)) (ea (Or.inr rfl)) h₁, hτ _ _ (eb (Or.inl rfl)) (eb (Or.inr rfl)) h₂,
      fun e => h₃.1 (inj _ _ (ea (Or.inl rfl)) (eb (Or.inl rfl)) e),
      fun e => h₃.2.1 (inj _ _ (ea (Or.inl rfl)) (eb (Or.inr rfl)) e),
      fun e => h₃.2.2.1 (inj _ _ (ea (Or.inr rfl)) (eb (Or.inl rfl)) e),
      fun e => h₃.2.2.2 (inj _ _ (ea (Or.inr rfl)) (eb (Or.inr rfl)) e)⟩
  have hb' : Has (reChord τ b) (τ i + 1) := hi ▸ hb.reChord τ
  refine ⟨(d.merge_congr ⟨h₁, h₂, h₃⟩ hab' ha hb (ha.reChord τ) hb' ?_ ?_ ?_).symm, ?_⟩
  · exact ⟨congrArg τ, inj _ _ (ea (Or.inl rfl)) (ea ha)⟩
  · exact ⟨fun e => (congrArg τ e).trans hi,
      fun e => inj _ _ (eb (Or.inl rfl)) (eb hb) (e.trans hi.symm)⟩
  · exact ⟨mono _ _ (eb (Or.inl rfl)) (ea (Or.inl rfl)),
      mono _ _ (eb (Or.inl rfl)) (ea (Or.inr rfl)),
      mono _ _ (eb (Or.inr rfl)) (ea (Or.inl rfl)),
      mono _ _ (eb (Or.inr rfl)) (ea (Or.inr rfl))⟩
  · obtain ⟨hfa, hfb, hne, -, -⟩ := farEnd_spec ⟨h₁, h₂, h₃⟩ ha hb
    simp only [joinChord]
    rw [← hi, farEnd_reChord (inj _ _ (ea (Or.inl rfl)) (ea ha)),
      farEnd_reChord (inj _ _ (eb (Or.inl rfl)) (eb hb))]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hτ _ _ (ea hfa) (eb hfb) h
      rw [min_eq_left this.le, max_eq_right this.le, min_eq_left h.le, max_eq_right h.le]
      rfl
    · have := hτ _ _ (eb hfb) (ea hfa) h
      rw [min_eq_right this.le, max_eq_left this.le, min_eq_right h.le, max_eq_left h.le]
      rfl

/-- The joined chord, crossed at one of its ends. -/
theorem join_relabel {i k q : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (hq : q = k ∨ q = k + 1)
    (hqa : ¬ Has a q) (hqb : ¬ Has b q) :
    d.merge i (relabel k a) (relabel k b) = d.merge i a b ∧
      Has (relabel k a) i ∧ Has (relabel k b) (i + 1) ∧
      relabel (genShift .cap i k) (reChord (genShift .cap i) (joinChord i a b)) =
        reChord (genShift .cap i) (joinChord i (relabel k a) (relabel k b)) := by
  have hk : Equiv.swap k (k + 1) i = i ∧ Equiv.swap k (k + 1) (i + 1) = i + 1 :=
    ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  obtain ⟨hfa, hfb, -, hai, hbi⟩ := farEnd_spec hab ha hb
  have key := d.merge_renamed (τ := Equiv.swap k (k + 1)) hab ha hb (fun x y hx hy h => by
    have hx' : x ≠ q := fun e => hx.elim (e ▸ hqa) (e ▸ hqb)
    have hy' : y ≠ q := fun e => hy.elim (e ▸ hqa) (e ▸ hqb)
    simp only [swap_succ_apply]
    split_ifs <;> omega) (by rw [hk.1, hk.2])
  rw [hk.1] at key
  refine ⟨key.1, by rw [has_relabel, hk.1]; exact ha, by rw [has_relabel, hk.2]; exact hb, ?_⟩
  rw [relabel_shift_cap hik (by simp only [Has, joinChord]; omega)
    (by simp only [Has, joinChord]; omega)]
  exact congrArg (reChord _) key.2.symm

/-- A maximum commutes with a crossing of one of its chords under another chord. -/
theorem cap_cross_lower {o : Bool} {i k : ℕ} {a b : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (a :: b :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (hu : Has a (upper o k) ∨ Has b (upper o k))
    (hl : ∃ c ∈ l, Has c (lower o k)) :
    d.genOp (.cross o) (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: l, x))) =
      d.genOp .cap i (d.genOp (.cross o) k ((d.swapData A).cls (a :: b :: l, x))) := by
  obtain ⟨c, hc, hcl⟩ := hl
  have hab := SwapData.good_head hv.good
  have hqa : ¬ Has a (lower o k) := fun h =>
    ((List.pairwise_cons.1 hv.good.apart).1 c (by simp [hc])).not_has h hcl
  have hqb : ¬ Has b (lower o k) := fun h =>
    ((List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1 c hc).not_has h hcl
  obtain ⟨hm, ha', hb', hj⟩ :=
    d.join_relabel hab ha hb hik (by cases o <;> simp [lower]) hqa hqb
  obtain ⟨hgu, hgl⟩ := genShift_cap_upper o hik
  have hne : ∀ w : Chord, Has w (upper o k) → ¬ Has w (lower o k) → ((k, k + 1) : Chord) ≠ w := by
    intro w _ h e
    subst e
    cases o <;> simp [Has, lower] at h
  have hmem : (k, k + 1) ∉ a :: b :: l := by
    rcases hu with h | h
    · exact hv.good.not_mem_of_has (u := a) (by simp) h (by cases o <;> simp [Has, upper])
        (hne a h hqa)
    · exact hv.good.not_mem_of_has (u := b) (by simp) h (by cases o <;> simp [Has, upper])
        (hne b h hqb)
  have habove : Above (upper o k) (lower o k) (a :: b :: l) := by
    rcases hu with h | h
    · exact SwapData.above_of_cons hv.good h
    · exact above_second_cons hv.good h hqa
  obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := o) _ hv hmem habove
  simp only [List.map_cons] at g₁ v₁
  have f := (d.fits_merge (A := A) hv.good ha hb).valid (pre := []) (post := l) (x := x) hv
  simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
    List.tail_cons, List.length_nil] at f
  obtain ⟨hfa, hfb, -, hai, hbi⟩ := farEnd_spec hab ha hb
  have hJu : Has (reChord (genShift .cap i) (joinChord i a b)) (upper o (genShift .cap i k)) := by
    rw [← hgu]
    refine Has.reChord ?_ _
    have hki : upper o k ≠ i ∧ upper o k ≠ i + 1 := by
      cases o <;> simp only [upper, if_true, if_false, Bool.false_eq_true] <;> omega
    rcases hu with h | h
    · rw [← farEnd_eq ha h (Ne.symm hki.1)]
      exact (has_joinChord i a b).1
    · rw [← farEnd_eq hb h (Ne.symm hki.2)]
      exact (has_joinChord i a b).2
  have hJl : ¬ Has (joinChord i a b) (lower o k) := by
    intro e
    rcases e with e | e <;> simp only [joinChord] at e
    · rcases le_total (farEnd a i) (farEnd b (i + 1)) with h | h
      · exact hqa (e ▸ (min_eq_left h).symm ▸ hfa)
      · exact hqb (e ▸ (min_eq_right h).symm ▸ hfb)
    · rcases le_total (farEnd a i) (farEnd b (i + 1)) with h | h
      · exact hqb (e ▸ (max_eq_right h).symm ▸ hfb)
      · exact hqa (e ▸ (max_eq_left h).symm ▸ hfa)
  obtain ⟨g₂, -⟩ := SwapData.cross_cls_map (o := o) (i := genShift .cap i k) _ f
    (f.good.not_mem_of_has List.mem_cons_self hJu
      (by cases o <;> simp [Has, upper]) (pair_ne_shift hik (by
        simp only [Has, joinChord]; omega) (by simp only [Has, joinChord]; omega) hJl))
    (SwapData.above_of_cons f.good hJu)
  show (d.swapData A).cross o (genShift .cap i k)
      (d.genOp .cap i ((d.swapData A).cls (a :: b :: l, x))) =
    d.genOp .cap i ((d.swapData A).cross o k ((d.swapData A).cls (a :: b :: l, x)))
  rw [d.genOp_merge_top ha hb hv, g₂, g₁, d.genOp_merge_top ha' hb' v₁, hm]
  simp only [List.map_cons, hj, List.map_map]
  exact congrArg (fun m => (d.swapData A).cls (_ :: m, _)) (List.map_congr_left fun u hu' =>
    relabel_shift_cap hik (avoid_pair hv.good ha hb hu').1 (avoid_pair hv.good ha hb hu').2)

/-- A maximum commutes with a crossing of one of its chords over another chord. -/
theorem cap_cross_upper {o : Bool} {i k : ℕ} {a b c : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (c :: a :: b :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (hc : Has c (upper o k))
    (hl : Has a (lower o k) ∨ Has b (lower o k)) :
    d.genOp (.cross o) (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (c :: a :: b :: l, x))) =
      d.genOp .cap i (d.genOp (.cross o) k ((d.swapData A).cls (c :: a :: b :: l, x))) := by
  have hab := SwapData.good_head (SwapData.good_tail hv.good)
  have hg : Good (a :: b :: c :: l) := hv.good.of_perm
    ((List.Perm.swap a c _).trans ((List.Perm.swap b c _).cons a))
  have hca := (List.pairwise_cons.1 hv.good.apart).1 a (by simp)
  have hcb := (List.pairwise_cons.1 hv.good.apart).1 b (by simp)
  obtain ⟨hm, ha', hb', hj⟩ := d.join_relabel hab ha hb hik (q := upper o k)
    (by cases o <;> simp [upper]) (hca.not_has hc) (hcb.not_has hc)
  obtain ⟨hgu, hgl⟩ := genShift_cap_upper o hik
  obtain ⟨hc₁, hc₂⟩ := avoid_pair hg ha hb (u := c) List.mem_cons_self
  have hclow : ¬ Has c (lower o k) := fun e => hl.elim (hca.not_has e) (hcb.not_has e)
  have hmem : (k, k + 1) ∉ c :: a :: b :: l :=
    hv.good.not_mem_of_has List.mem_cons_self hc (by cases o <;> simp [Has, upper]) fun e => by
      subst e
      cases o <;> simp [Has, lower] at hclow
  obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := o) _ hv hmem (SwapData.above_of_cons hv.good hc)
  simp only [List.map_cons] at g₁ v₁
  have f := (d.fits_merge (A := A) hg ha hb).valid (pre := [c]) (post := l) (x := x) hv
  simp only [mergeRule, List.map_cons, List.map_nil, List.headI_cons,
    List.tail_cons, List.length_singleton, List.cons_append, List.nil_append] at f
  have hcu : Has (reChord (genShift .cap i) c) (upper o (genShift .cap i k)) :=
    hgu ▸ hc.reChord _
  obtain ⟨g₂, -⟩ := SwapData.cross_cls_map (o := o) (i := genShift .cap i k) _ f
    (f.good.not_mem_of_has List.mem_cons_self hcu (by cases o <;> simp [Has, upper])
      (pair_ne_shift hik hc₁ hc₂ hclow))
    (SwapData.above_of_cons f.good hcu)
  show (d.swapData A).cross o (genShift .cap i k)
      (d.genOp .cap i ((d.swapData A).cls (c :: a :: b :: l, x))) =
    d.genOp .cap i ((d.swapData A).cross o k ((d.swapData A).cls (c :: a :: b :: l, x)))
  rw [d.genOp_merge_second ha hb hv, g₂, g₁, d.genOp_merge_second ha' hb' v₁, hm]
  simp only [List.map_cons, hj, List.map_map, relabel_shift_cap hik hc₁ hc₂]
  exact congrArg (fun m => (d.swapData A).cls (_ :: _ :: m, _)) (List.map_congr_left fun u hu' =>
    have h := avoid_pair hg ha hb (u := u) (List.mem_cons_of_mem c hu')
    relabel_shift_cap hik h.1 h.2)

/-- A maximum commutes with a crossing of both chords that it joins. -/
theorem cap_cross_both (hd : OpsLaws d) {o : Bool} {i k : ℕ} {a b : Chord} {l : List Chord}
    {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: l, x)) (ha : Has a i)
    (hb : Has b (i + 1)) (hik : i + 2 ≤ k ∨ k + 2 ≤ i)
    (hk : Has a (upper o k) ∧ Has b (lower o k) ∨ Has b (upper o k) ∧ Has a (lower o k)) :
    d.genOp (.cross o) (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: l, x))) =
      d.genOp .cap i (d.genOp (.cross o) k ((d.swapData A).cls (a :: b :: l, x))) := by
  have hab := SwapData.good_head hv.good
  have hki : ∀ p, (p = k ∨ p = k + 1) → p ≠ i ∧ p ≠ i + 1 := fun p hp => by omega
  have hu : upper o k = k ∨ upper o k = k + 1 := by cases o <;> simp [upper]
  have hl : lower o k = k ∨ lower o k = k + 1 := by cases o <;> simp [lower]
  have hul : upper o k ≠ lower o k := by cases o <;> simp [upper, lower]
  have hfar : (farEnd a i = k ∧ farEnd b (i + 1) = k + 1) ∨
      (farEnd a i = k + 1 ∧ farEnd b (i + 1) = k) := by
    rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [farEnd_eq ha h₁ (hki _ hu).1.symm, farEnd_eq hb h₂ (hki _ hl).2.symm]
      omega
    · rw [farEnd_eq ha h₂ (hki _ hl).1.symm, farEnd_eq hb h₁ (hki _ hu).2.symm]
      omega
  have hJ : reChord (genShift .cap i) (joinChord i a b) =
      (genShift .cap i k, genShift .cap i k + 1) := by
    rcases hfar with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [joinChord, h₁, h₂, reChord, genShift, Gen.arity, Gen.coarity] <;>
      refine Prod.ext ?_ ?_ <;> simp <;> split_ifs <;> omega
  have hs : Equiv.swap k (k + 1) i = i ∧ Equiv.swap k (k + 1) (i + 1) = i + 1 :=
    ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  have hn : a ≠ (k, k + 1) ∧ b ≠ (k, k + 1) := by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp [Has] at ha hb <;> omega
  have hp := isPair_relabel hab hn.1 hn.2
  have ha' : Has (relabel k a) i := by rw [has_relabel, hs.1]; exact ha
  have hb' : Has (relabel k b) (i + 1) := by rw [has_relabel, hs.2]; exact hb
  have hJ' : reChord (genShift .cap i) (joinChord i (relabel k a) (relabel k b)) =
      (genShift .cap i k, genShift .cap i k + 1) := by
    have e₁ := farEnd_relabel k a i
    have e₂ := farEnd_relabel k b (i + 1)
    rw [hs.1] at e₁
    rw [hs.2] at e₂
    rcases hfar with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [joinChord, e₁, e₂, h₁, h₂, Equiv.swap_apply_left, Equiv.swap_apply_right, reChord,
        genShift, Gen.arity, Gen.coarity] <;>
      refine Prod.ext ?_ ?_ <;> simp <;> split_ifs <;> omega
  have hrest : ∀ u ∈ l, reChord (genShift .cap i) u = reChord (genShift .cap i) (relabel k u) := by
    intro u hu'
    have h₁ := (List.pairwise_cons.1 hv.good.apart).1 u (List.mem_cons_of_mem _ hu')
    have h₂ := (List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1 u hu'
    have hno : ¬ Has u k ∧ ¬ Has u (k + 1) := by
      rcases hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> cases o <;>
        simp only [upper, lower, if_true, if_false, Bool.false_eq_true] at e₁ e₂ <;>
        constructor <;> first
          | exact h₁.not_has e₁
          | exact h₁.not_has e₂
          | exact h₂.not_has e₁
          | exact h₂.not_has e₂
    unfold Has at hno
    simp only [relabel, reChord, Equiv.swap_apply_of_ne_of_ne (a := k) (b := k + 1)
      (x := u.1) (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne (a := k) (b := k + 1)
      (x := u.2) (by omega) (by omega)]
  have f := (d.fits_merge (A := A) hv.good ha hb).valid (pre := []) (post := l) (x := x) hv
  simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
    List.tail_cons, List.length_nil, hJ] at f
  obtain ⟨g₂, -⟩ := SwapData.cross_cls_flip (o := o) (i := genShift .cap i k) _ f (by simp)
  simp only [List.idxOf_cons_self] at g₂
  have hx : 0 + 2 ≤ x.1 := by
    have : x.1 = (a :: b :: l).length := hv.len
    simp only [List.length_cons] at this
    omega
  show (d.swapData A).cross o (genShift .cap i k)
      (d.genOp .cap i ((d.swapData A).cls (a :: b :: l, x))) =
    d.genOp .cap i ((d.swapData A).cross o k ((d.swapData A).cls (a :: b :: l, x)))
  rw [d.genOp_merge_top ha hb hv, hJ, g₂]
  have hrest' : l.map (reChord (genShift .cap i)) =
      (l.map (relabel k)).map (reChord (genShift .cap i)) := by
    rw [List.map_map]
    exact List.map_congr_left hrest
  have hnk : ∀ w : Chord, w ∈ a :: b :: l → Has w (upper o k) → (k, k + 1) ∉ a :: b :: l := by
    intro w hw hwu
    refine hv.good.not_mem_of_has hw hwu (by cases o <;> simp [Has, upper]) fun e => ?_
    have : w ≠ a → w ≠ b → False := fun h₁ h₂ => by
      rcases hk with ⟨e₁, -⟩ | ⟨e₁, -⟩
      · exact h₁ (hv.good.eq_of_has hw (by simp) hwu e₁)
      · exact h₂ (hv.good.eq_of_has hw (by simp) hwu e₁)
    by_cases h₁ : w = a
    · exact hn.1 (h₁ ▸ e.symm)
    · exact this h₁ fun h₂ => hn.2 (h₂ ▸ e.symm)
  rcases hk with ⟨hua, hlb⟩ | ⟨hub, hla⟩
  · obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := o) _ hv (hnk a (by simp) hua)
      (SwapData.above_of_cons hv.good hua)
    simp only [List.map_cons] at g₁ v₁
    rw [g₁, d.genOp_merge_top ha' hb' v₁, hJ', hrest']
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    show place 0 (oneMap (d.flipMap o)) (place 0 (joinMap _) x) = _
    rw [place_place _ _ hx, joinMap_oneMap, hd.merge_flip_left hab hik ha hb hua hlb]
  · have x₁ := SwapData.cls_exchange (S := d.swapData A) (pre := []) hv
    have hv' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) hv
    simp only [List.nil_append, List.length_nil] at x₁ hv'
    have hnk' : (k, k + 1) ∉ b :: a :: l := fun h =>
      hnk b (by simp) hub (by simpa [or_left_comm] using h)
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := o) _ hv' hnk'
      (SwapData.above_of_cons hv'.good hub)
    simp only [List.map_cons] at g₁ v₁
    have x₂ := SwapData.cls_exchange (S := d.swapData A) (pre := []) v₁
    have v₂ := SwapData.Valid.exchange (S := d.swapData A) (pre := []) v₁
    simp only [List.nil_append, List.length_nil] at x₂ v₂
    rw [x₁, g₁, x₂, d.genOp_merge_top ha' hb' v₂, hJ', hrest']
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    show place 0 (oneMap (d.flipMap o)) (place 0 (joinMap _) x) =
      place 0 (joinMap _) (place 0 (twoMap (d.exch _ _)) (place 0 (twoMap (d.exch _ _)) x))
    rw [place_place _ _ hx, joinMap_oneMap, place_place _ _ hx, twoMap_comp, place_place _ _ hx,
      twoMap_joinMap, hd.merge_flip_right hab hik ha hb hub hla]
    simp only [Category.assoc]

/-- A maximum commutes with a distant crossing that meets one of the chords it joins. -/
theorem cap_cross_shared (hd : OpsLaws d) {o : Bool} {i k : ℕ} {a b : Chord} {l : List Chord}
    {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: l, x)) (hr : Ranged (a :: b :: l))
    (ha : Has a i) (hb : Has b (i + 1)) (hik : i + 2 ≤ k ∨ k + 2 ≤ i)
    (hk : k + 1 < 2 * (a :: b :: l).length)
    (hs : ∃ p, (p = k ∨ p = k + 1) ∧ (Has a p ∨ Has b p)) :
    d.genOp (.cross o) (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: l, x))) =
      d.genOp .cap i (d.genOp (.cross o) k ((d.swapData A).cls (a :: b :: l, x))) := by
  have hab := SwapData.good_head hv.good
  have hu : upper o k < 2 * (a :: b :: l).length := by
    cases o <;> simp only [upper, if_true, if_false, Bool.false_eq_true] <;> omega
  have hl : lower o k < 2 * (a :: b :: l).length := by
    cases o <;> simp only [lower, if_true, if_false, Bool.false_eq_true] <;> omega
  obtain ⟨u, hum, huu⟩ := hr.exists_has hv.good hu
  obtain ⟨w, hwm, hwl⟩ := hr.exists_has hv.good hl
  have no_three : ∀ v : Chord, (Has v i ∨ Has v (i + 1)) → Has v k → Has v (k + 1) → False := by
    intro v h₁ h₂ h₃
    unfold Has at h₁ h₂ h₃
    omega
  have split : ∀ v : Chord, Has v (upper o k) → Has v (lower o k) → Has v k ∧ Has v (k + 1) := by
    intro v h₁ h₂
    cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] at h₁ h₂
    · exact ⟨h₂, h₁⟩
    · exact ⟨h₁, h₂⟩
  have hp : ∀ p, (p = k ∨ p = k + 1) → p = upper o k ∨ p = lower o k := fun p hp => by
    cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] <;> omega
  simp only [List.mem_cons] at hum hwm
  rcases hum with rfl | rfl | hum
  · rcases hwm with rfl | rfl | hwm
    · exact (no_three _ (Or.inl ha) (split _ huu hwl).1 (split _ huu hwl).2).elim
    · exact d.cap_cross_both hd hv ha hb hik (Or.inl ⟨huu, hwl⟩)
    · exact d.cap_cross_lower hv ha hb hik (Or.inl huu) ⟨w, hwm, hwl⟩
  · rcases hwm with rfl | rfl | hwm
    · exact d.cap_cross_both hd hv ha hb hik (Or.inr ⟨huu, hwl⟩)
    · exact (no_three _ (Or.inr hb) (split _ huu hwl).1 (split _ huu hwl).2).elim
    · exact d.cap_cross_lower hv ha hb hik (Or.inr huu) ⟨w, hwm, hwl⟩
  · obtain ⟨y, hy, e⟩ := (d.swapData A).exists_cls_perm
      (((((List.perm_cons_erase hum).cons b).trans (List.Perm.swap u b _)).cons a).trans
        (List.Perm.swap u a _)) [] (x := x) hv
    simp only [List.nil_append] at hy e
    rw [← e]
    refine d.cap_cross_upper hy ha hb hik huu ?_
    obtain ⟨p, hpk, hpab⟩ := hs
    rcases hp p hpk with rfl | rfl
    · rcases hpab with h | h
      · exact absurd h (((List.pairwise_cons.1 hy.good.apart).1 a (by simp)).not_has huu)
      · exact absurd h (((List.pairwise_cons.1 hy.good.apart).1 b (by simp)).not_has huu)
    · exact hpab

end OpsData

end HandleCalculus.FreeBP
