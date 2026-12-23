/-
Blocks of generators in layouts, and renamings that carry blocks.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Kind

/-!
# Carried blocks

* `HandleCalculus.FreeBP.BlockKind.exists_isGen`: every generator in range has a block.
* `HandleCalculus.FreeBP.OpsData.carried_gen`, `carried_dbl`, `carried_erase`: monotone renamings
  carry the values of blocks.
* `HandleCalculus.FreeBP.OpsData.exists_two_blocks`: two separate blocks may stand on top.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- Chords of a layout without repetition may be read first. -/
theorem exists_perm_append : ∀ {S l : List Chord}, S.Nodup → (∀ u ∈ S, u ∈ l) →
    ∃ R, l.Perm (S ++ R)
  | [], l, _, _ => ⟨l, List.Perm.refl l⟩
  | u :: S, l, hnd, hsub => by
    obtain ⟨hu, hS⟩ := List.nodup_cons.1 hnd
    obtain ⟨R, e⟩ := exists_perm_append hS fun w hw => hsub w (List.mem_cons_of_mem u hw)
    have hR : u ∈ R :=
      (List.mem_append.1 (e.mem_iff.1 (hsub u List.mem_cons_self))).resolve_left hu
    exact ⟨R.erase u, e.trans (((List.perm_cons_erase hR).append_left S).trans List.perm_middle)⟩

/-- A monotone renaming carries a minimum and a maximum. -/
theorem renamed_min_max {τ : ℕ → ℕ} {x y : ℕ} (h : x < y → τ x < τ y) (h' : y < x → τ y < τ x) :
    min (τ x) (τ y) = τ (min x y) ∧ max (τ x) (τ y) = τ (max x y) := by
  rcases lt_trichotomy x y with e | e | e
  · have := h e
    rw [min_eq_left this.le, max_eq_right this.le, min_eq_left e.le, max_eq_right e.le]
    exact ⟨rfl, rfl⟩
  · subst e
    simp
  · have := h' e
    rw [min_eq_right this.le, max_eq_left this.le, min_eq_right e.le, max_eq_left e.le]
    exact ⟨rfl, rfl⟩

namespace BlockKind

/-- The ends of the chords of a block. -/
def HasEnd (K : BlockKind) (x : ℕ) : Prop :=
  ∃ u ∈ K.block, Has u x

/-- The renaming of the other chords at a generator. -/
theorem IsGen.shift_eq {K : BlockKind} {g : Gen} {i : ℕ} (h : K.IsGen g i) :
    K.shift = genShift g i := by
  cases K <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- A moved block belongs to the moved generator. -/
theorem IsGen.move {K : BlockKind} {g : Gen} {i : ℕ} (h : K.IsGen g i) (τ : ℕ → ℕ) (i' : ℕ) :
    (K.move τ i').IsGen g i' := by
  cases K <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩

/-- A block of a generator meets its positions. -/
theorem IsGen.exists_window {K : BlockKind} {g : Gen} {i : ℕ} (h : K.IsGen g i) (hok : K.Ok) :
    ∀ u ∈ K.block, ∃ p, i ≤ p ∧ p < i + g.arity ∧ Has u p := by
  cases K with
  | flip o j =>
    obtain ⟨rfl, rfl⟩ := h
    intro u hu
    obtain rfl := List.mem_singleton.1 hu
    exact ⟨j, le_rfl, by simp [Gen.arity], Or.inl rfl⟩
  | close j =>
    obtain ⟨rfl, rfl⟩ := h
    intro u hu
    obtain rfl := List.mem_singleton.1 hu
    exact ⟨j, le_rfl, by simp [Gen.arity], Or.inl rfl⟩
  | cup j => exact fun u hu => absurd hu List.not_mem_nil
  | lam j => exact fun u hu => absurd hu List.not_mem_nil
  | pass o j a b =>
    obtain ⟨rfl, rfl⟩ := h
    intro u hu
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨upper o j, by cases o <;> simp [upper], by cases o <;> simp [upper, Gen.arity],
        hok.1⟩
    · exact ⟨lower o j, by cases o <;> simp [lower], by cases o <;> simp [lower, Gen.arity],
        hok.2⟩
  | merge j a b =>
    obtain ⟨rfl, rfl⟩ := h
    intro u hu
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨j, le_rfl, by simp [Gen.arity], hok.1⟩
    · exact ⟨j + 1, by omega, by simp [Gen.arity], hok.2⟩
  | dbl p q => exact h.elim
  | erase p q => exact h.elim

/-- A block of a generator in a layout holds every chord at its positions. -/
theorem IsGen.window_mem {K : BlockKind} {g : Gen} {i : ℕ} (h : K.IsGen g i) (hok : K.Ok)
    {l : List Chord} (hl : Good l) (hK : ∀ u ∈ K.block, u ∈ l) {u : Chord} (hu : u ∈ l) {p : ℕ}
    (h₁ : i ≤ p) (h₂ : p < i + g.arity) (hp : Has u p) : u ∈ K.block := by
  suffices H : ∃ w ∈ K.block, Has w p by
    obtain ⟨w, hw, hwp⟩ := H
    exact hl.eq_of_has hu (hK w hw) hp hwp ▸ hw
  cases K with
  | flip o j =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    exact ⟨_, List.mem_singleton.2 rfl, by simp only [Has]; omega⟩
  | close j =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    exact ⟨_, List.mem_singleton.2 rfl, by simp only [Has]; omega⟩
  | cup j =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    omega
  | lam j =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    omega
  | pass o j a b =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    rcases (show p = upper o j ∨ p = lower o j by
      cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] <;> omega)
      with rfl | rfl
    · exact ⟨a, by simp [block], hok.1⟩
    · exact ⟨b, by simp [block], hok.2⟩
  | merge j a b =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [Gen.arity] at h₂
    rcases (show p = j ∨ p = j + 1 by omega) with rfl | rfl
    · exact ⟨a, by simp [block], hok.1⟩
    · exact ⟨b, by simp [block], hok.2⟩
  | dbl p q => exact h.elim
  | erase p q => exact h.elim

/-- Every generator in range of a layout has a block there. -/
theorem exists_isGen (g : Gen) {i : ℕ} {l : List Chord} (hl : Good l) (hr : Ranged l)
    (h : i + g.arity ≤ 2 * l.length) :
    ∃ K : BlockKind, K.IsGen g i ∧ K.Ok ∧ (∀ u ∈ K.block, u ∈ l) ∧ K.block.Nodup := by
  have two : ∀ p r, p < 2 * l.length → r < 2 * l.length →
      (p = i ∧ r = i + 1 ∨ p = i + 1 ∧ r = i) →
      ((i, i + 1) ∈ l) ∨ ∃ a b, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ Has a p ∧ Has b r := by
    intro p r hp hr' hpr
    obtain ⟨a, ha, hap⟩ := hr.exists_has hl hp
    obtain ⟨b, hb, hbr⟩ := hr.exists_has hl hr'
    by_cases e : a = b
    · subst e
      have := hl.lt a ha
      refine Or.inl ?_
      rwa [show ((i, i + 1) : Chord) = a by
        unfold Has at hap hbr
        refine Prod.ext ?_ ?_ <;> simp only <;> omega]
    · exact Or.inr ⟨a, b, ha, hb, e, hap, hbr⟩
  cases g with
  | cup =>
    exact ⟨.cup i, ⟨rfl, rfl⟩, trivial, fun u hu => absurd hu List.not_mem_nil, List.nodup_nil⟩
  | lam =>
    exact ⟨.lam i, ⟨rfl, rfl⟩, trivial, fun u hu => absurd hu List.not_mem_nil, List.nodup_nil⟩
  | cap =>
    simp only [Gen.arity] at h
    rcases two i (i + 1) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) with
      hm | ⟨a, b, ha, hb, hab, hai, hbi⟩
    · exact ⟨.close i, ⟨rfl, rfl⟩, trivial, fun u hu => List.mem_singleton.1 hu ▸ hm,
        List.nodup_singleton _⟩
    · exact ⟨.merge i a b, ⟨rfl, rfl⟩, ⟨hai, hbi⟩, by simp [block, ha, hb], by simp [block, hab]⟩
  | cross o =>
    simp only [Gen.arity] at h
    rcases two (upper o i) (lower o i)
        (by cases o <;> simp only [upper, if_true, if_false, Bool.false_eq_true] <;> omega)
        (by cases o <;> simp only [lower, if_true, if_false, Bool.false_eq_true] <;> omega)
        (by cases o <;> simp [upper, lower]) with hm | ⟨a, b, ha, hb, hab, hai, hbi⟩
    · exact ⟨.flip o i, ⟨rfl, rfl⟩, trivial, fun u hu => List.mem_singleton.1 hu ▸ hm,
        List.nodup_singleton _⟩
    · exact ⟨.pass o i a b, ⟨rfl, rfl⟩, ⟨hai, hbi⟩, by simp [block, ha, hb],
        by simp [block, hab]⟩

end BlockKind

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The operation of a block of a generator. -/
theorem kindOp_of_isGen {K : BlockKind} {g : Gen} {i : ℕ} (h : K.IsGen g i) :
    d.kindOp (A := A) K = d.genOp g i := by
  cases K <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- A renaming which respects a generator carries its block. -/
theorem carried_gen {K : BlockKind} {g : Gen} {i : ℕ} (hK : K.IsGen g i) (hok : K.Ok)
    (hgood : Good K.block) (τ τ' : ℕ → ℕ) (i' : ℕ)
    (hw : ∀ k < g.arity, τ (i + k) = i' + k) (hw' : ∀ k < g.coarity, τ' (i + k) = i' + k)
    (hmono : ∀ x y, K.HasEnd x → K.HasEnd y → x < y → τ x < τ y)
    (hfar : ∀ x, K.HasEnd x → ¬(i ≤ x ∧ x < i + g.arity) →
      τ' (genShift g i x) = genShift g i' (τ x)) :
    d.Carried A τ τ' K (K.move τ i') := by
  cases K with
  | dbl p q => exact hK.elim
  | erase p q => exact hK.elim
  | cup j =>
    obtain ⟨rfl, rfl⟩ := hK
    refine ⟨trivial, rfl, ?_, fun k x => rfl⟩
    simp [BlockKind.out, BlockKind.move, reChord, show τ' j = i' from hw' 0 (by simp [Gen.coarity]),
      show τ' (j + 1) = i' + 1 from hw' 1 (by simp [Gen.coarity])]
  | lam j =>
    obtain ⟨rfl, rfl⟩ := hK
    refine ⟨trivial, rfl, ?_, fun k x => rfl⟩
    simp [BlockKind.out, BlockKind.move, reChord, show τ' j = i' from hw' 0 (by simp [Gen.coarity]),
      show τ' (j + 1) = i' + 1 from hw' 1 (by simp [Gen.coarity])]
  | close j =>
    obtain ⟨rfl, rfl⟩ := hK
    refine ⟨trivial, ?_, rfl, fun k x => rfl⟩
    simp [BlockKind.block, BlockKind.move, reChord,
      show τ j = i' from hw 0 (by simp [Gen.arity]),
      show τ (j + 1) = i' + 1 from hw 1 (by simp [Gen.arity])]
  | flip o j =>
    obtain ⟨rfl, rfl⟩ := hK
    refine ⟨trivial, ?_, ?_, fun k x => rfl⟩
    · simp [BlockKind.block, BlockKind.move, reChord,
        show τ j = i' from hw 0 (by simp [Gen.arity]),
        show τ (j + 1) = i' + 1 from hw 1 (by simp [Gen.arity])]
    · simp [BlockKind.out, BlockKind.move, reChord,
        show τ' j = i' from hw' 0 (by simp [Gen.coarity]),
        show τ' (j + 1) = i' + 1 from hw' 1 (by simp [Gen.coarity])]
  | pass o j a b =>
    obtain ⟨rfl, rfl⟩ := hK
    have t₀ : τ j = i' := hw 0 (by simp [Gen.arity])
    have t₁ : τ (j + 1) = i' + 1 := hw 1 (by simp [Gen.arity])
    have t₀' : τ' j = i' := hw' 0 (by simp [Gen.coarity])
    have t₁' : τ' (j + 1) = i' + 1 := hw' 1 (by simp [Gen.coarity])
    have hinj : ∀ x, (BlockKind.pass o j a b).HasEnd x → x ≠ j → x ≠ j + 1 →
        τ' x = τ x ∧ τ x ≠ i' ∧ τ x ≠ i' + 1 := by
      intro x hx h₁ h₂
      have e := hfar x hx (by simp only [Gen.arity]; omega)
      simp only [genShift, Gen.arity, Gen.coarity, Nat.add_sub_cancel, ite_self] at e
      have hj : (BlockKind.pass o j a b).HasEnd j := by
        obtain ⟨ha, hb⟩ := hok
        cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] at ha hb
        · exact ⟨b, by simp [BlockKind.block], hb⟩
        · exact ⟨a, by simp [BlockKind.block], ha⟩
      have hj' : (BlockKind.pass o j a b).HasEnd (j + 1) := by
        obtain ⟨ha, hb⟩ := hok
        cases o <;> simp only [upper, lower, if_true, if_false, Bool.false_eq_true] at ha hb
        · exact ⟨a, by simp [BlockKind.block], ha⟩
        · exact ⟨b, by simp [BlockKind.block], hb⟩
      refine ⟨e, ?_, ?_⟩
      · rcases Nat.lt_or_gt_of_ne h₁ with h | h
        · have := hmono x j hx hj h
          omega
        · have := hmono j x hj hx h
          omega
      · rcases Nat.lt_or_gt_of_ne h₂ with h | h
        · have := hmono x (j + 1) hx hj' h
          omega
        · have := hmono (j + 1) x hj' hx h
          omega
    have hswap : ∀ x, (BlockKind.pass o j a b).HasEnd x →
        τ' (Equiv.swap j (j + 1) x) = Equiv.swap i' (i' + 1) (τ x) := by
      intro x hx
      by_cases h₁ : x = j
      · subst h₁
        rw [Equiv.swap_apply_left, t₁', t₀, Equiv.swap_apply_left]
      by_cases h₂ : x = j + 1
      · subst h₂
        rw [Equiv.swap_apply_right, t₀', t₁, Equiv.swap_apply_right]
      obtain ⟨e, e₁, e₂⟩ := hinj x hx h₁ h₂
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne e₁ e₂, e]
    refine ⟨?_, rfl, ?_, fun k x => rfl⟩
    · obtain ⟨ha, hb⟩ := hok
      cases o <;>
        simp only [BlockKind.Ok, BlockKind.move, Has, reChord, upper, lower, if_true, if_false,
          Bool.false_eq_true] at ha hb ⊢ <;>
        exact ⟨ha.imp (fun e => by rw [e]; assumption) (fun e => by rw [e]; assumption),
          hb.imp (fun e => by rw [e]; assumption) (fun e => by rw [e]; assumption)⟩
    · simp only [BlockKind.out, BlockKind.move, List.map_cons, List.map_nil, relabel, reChord]
      rw [hswap a.1 ⟨a, by simp [BlockKind.block], Or.inl rfl⟩,
        hswap a.2 ⟨a, by simp [BlockKind.block], Or.inr rfl⟩,
        hswap b.1 ⟨b, by simp [BlockKind.block], Or.inl rfl⟩,
        hswap b.2 ⟨b, by simp [BlockKind.block], Or.inr rfl⟩]
  | merge j a b =>
    obtain ⟨rfl, rfl⟩ := hK
    obtain ⟨ha, hb⟩ := hok
    have t₀ : τ j = i' := hw 0 (by simp [Gen.arity])
    have t₁ : τ (j + 1) = i' + 1 := hw 1 (by simp [Gen.arity])
    have hab : IsPair a b := SwapData.good_head hgood
    obtain ⟨hfa, hfb, hne, hfai, hfbi⟩ := farEnd_spec hab ha hb
    have ea : ∀ x, Has a x → (BlockKind.merge j a b).HasEnd x :=
      fun x h => ⟨a, by simp [BlockKind.block], h⟩
    have eb : ∀ x, Has b x → (BlockKind.merge j a b).HasEnd x :=
      fun x h => ⟨b, by simp [BlockKind.block], h⟩
    have key : ∀ x y, (BlockKind.merge j a b).HasEnd x → (BlockKind.merge j a b).HasEnd y →
        (x < y ↔ τ x < τ y) := fun x y hx hy => by
      refine ⟨hmono x y hx hy, fun h => ?_⟩
      rcases lt_trichotomy x y with e | e | e
      · exact e
      · subst e
        omega
      · have := hmono y x hy hx e
        omega
    have inj : ∀ x y, (BlockKind.merge j a b).HasEnd x → (BlockKind.merge j a b).HasEnd y →
        x ≠ y → τ x ≠ τ y := fun x y hx hy h e => by
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have := hmono x y hx hy h
        omega
      · have := hmono y x hy hx h
        omega
    have fa : farEnd (reChord τ a) i' = τ (farEnd a j) := by
      have := hab.left
      have hne' := inj a.1 a.2 (ea _ (Or.inl rfl)) (ea _ (Or.inr rfl)) (by omega)
      rcases ha with e | e
      · simp [farEnd, reChord, e, t₀]
      · subst e
        simp [farEnd, reChord, ← t₀, hne', (show a.1 ≠ a.2 by omega)]
    have fb : farEnd (reChord τ b) (i' + 1) = τ (farEnd b (j + 1)) := by
      have := hab.right
      have hne' := inj b.1 b.2 (eb _ (Or.inl rfl)) (eb _ (Or.inr rfl)) (by omega)
      rcases hb with e | e
      · simp [farEnd, reChord, e, t₁]
      · simp [farEnd, reChord, ← t₁, ← e, hne', (show b.1 ≠ b.2 by omega)]
    have hab' : IsPair (reChord τ a) (reChord τ b) := by
      obtain ⟨h₁, h₂, h₃⟩ := hab
      exact ⟨hmono _ _ (ea _ (Or.inl rfl)) (ea _ (Or.inr rfl)) h₁,
        hmono _ _ (eb _ (Or.inl rfl)) (eb _ (Or.inr rfl)) h₂,
        inj _ _ (ea _ (Or.inl rfl)) (eb _ (Or.inl rfl)) h₃.1,
        inj _ _ (ea _ (Or.inl rfl)) (eb _ (Or.inr rfl)) h₃.2.1,
        inj _ _ (ea _ (Or.inr rfl)) (eb _ (Or.inl rfl)) h₃.2.2.1,
        inj _ _ (ea _ (Or.inr rfl)) (eb _ (Or.inr rfl)) h₃.2.2.2⟩
    have ha' : Has (reChord τ a) i' := ha.imp (fun e => by simp [reChord, e, t₀])
      fun e => by simp [reChord, e, t₀]
    have hb' : Has (reChord τ b) (i' + 1) := hb.imp (fun e => by simp [reChord, e, t₁])
      fun e => by simp [reChord, e, t₁]
    refine ⟨⟨ha', hb'⟩, rfl, ?_, fun k x => ?_⟩
    · obtain ⟨hmin, hmax⟩ := renamed_min_max (τ := τ) (x := farEnd a j) (y := farEnd b (j + 1))
        (hmono _ _ (ea _ hfa) (eb _ hfb)) (hmono _ _ (eb _ hfb) (ea _ hfa))
      simp only [BlockKind.out, BlockKind.move, List.map_cons, List.map_nil, reChord, joinChord]
      simp only [reChord] at fa fb
      rw [fa, fb, hmin, hmax]
      rcases le_total (farEnd a j) (farEnd b (j + 1)) with h | h <;>
        simp only [h, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
        rw [hfar _ (ea _ hfa) (by simp only [Gen.arity]; omega),
          hfar _ (eb _ hfb) (by simp only [Gen.arity]; omega)]
    · refine congrArg (fun f => place k (joinMap f) x) (d.merge_congr hab' hab ha' hb' ha hb ?_ ?_
        ?_)
      · refine ⟨fun e => ?_, fun e => ?_⟩
        · by_contra h
          exact inj a.1 j (ea _ (Or.inl rfl)) (ea _ ha) h (by simp only [reChord] at e; omega)
        · simp [reChord, e, t₀]
      · refine ⟨fun e => ?_, fun e => ?_⟩
        · by_contra h
          exact inj b.1 (j + 1) (eb _ (Or.inl rfl)) (eb _ hb) h
            (by simp only [reChord] at e; omega)
        · simp [reChord, e, t₁]
      · exact ⟨(key _ _ (eb _ (Or.inl rfl)) (ea _ (Or.inl rfl))).symm,
          (key _ _ (eb _ (Or.inl rfl)) (ea _ (Or.inr rfl))).symm,
          (key _ _ (eb _ (Or.inr rfl)) (ea _ (Or.inl rfl))).symm,
          (key _ _ (eb _ (Or.inr rfl)) (ea _ (Or.inr rfl))).symm⟩

/-- A renaming which respects a doubled chord carries its block. -/
theorem carried_dbl (p q : ℕ) (τ τ' : ℕ → ℕ) (i' : ℕ) (h₀ : τ' p = τ p) (h₁ : τ' (p + 1) = τ p + 1)
    (h₂ : τ' (q + 1) = τ q + 1) (h₃ : τ' (q + 2) = τ q + 2) :
    d.Carried A τ τ' (.dbl p q) ((BlockKind.dbl p q).move τ i') :=
  ⟨trivial, rfl, by simp [BlockKind.out, BlockKind.move, reChord, h₀, h₁, h₂, h₃],
    fun _ _ => rfl⟩

/-- A renaming carries an erased chord. -/
theorem carried_erase (p q : ℕ) (τ τ' : ℕ → ℕ) (i' : ℕ) :
    d.Carried A τ τ' (.erase p q) ((BlockKind.erase p q).move τ i') :=
  ⟨trivial, rfl, rfl, fun _ _ => rfl⟩

/-- A full state read with two separate blocks on top. -/
theorem exists_two_blocks {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (l, x))
    {K L : BlockKind} (hK : ∀ u ∈ K.block, u ∈ l) (hL : ∀ u ∈ L.block, u ∈ l)
    (hnd : (K.block ++ L.block).Nodup) :
    ∃ R y, (d.swapData A).Valid (K.block ++ L.block ++ R, y) ∧
      (d.swapData A).cls (K.block ++ L.block ++ R, y) = (d.swapData A).cls (l, x) ∧
      ∀ u ∈ R, u ∈ l ∧ u ∉ K.block ∧ u ∉ L.block := by
  obtain ⟨R, e⟩ := exists_perm_append hnd fun u hu => (List.mem_append.1 hu).elim (hK u) (hL u)
  obtain ⟨y, hy, e'⟩ := (d.swapData A).exists_cls_perm e [] (x := x) hv
  refine ⟨R, y, hy, e', fun u hu => ⟨e.mem_iff.2 (List.mem_append_right _ hu), ?_⟩⟩
  have := (List.nodup_append.1
    (show (K.block ++ L.block ++ R).Nodup from hy.good.nodup)).2.2
  exact ⟨fun h => this u (List.mem_append_left _ h) u hu rfl,
    fun h => this u (List.mem_append_right _ h) u hu rfl⟩

end OpsData

end HandleCalculus.FreeBP
