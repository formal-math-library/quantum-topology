/-
Operations on separate chords of layered states commute.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Carried

/-!
# Commutation of separate operations

* `HandleCalculus.FreeBP.OpsData.act_act_of_apart`: generators that meet no common chord.
* `HandleCalculus.FreeBP.OpsData.dbl_act`, `erase_act`: a doubled or erased chord apart from a
  generator.
* `HandleCalculus.FreeBP.OpsData.dbl_dbl`, `erase_dbl`, `erase_erase`: two distinct chords.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- An operation keeps the order of the positions outside it. -/
theorem genShift_lt {g : Gen} {i x y : ℕ} (hx : ¬(i ≤ x ∧ x < i + g.arity))
    (hy : ¬(i ≤ y ∧ y < i + g.arity)) (h : x < y) : genShift g i x < genShift g i y := by
  cases g <;> simp only [genShift, Gen.arity, Gen.coarity] at hx hy ⊢ <;> split_ifs <;> omega

/-- The renamings of two separate operations commute. -/
theorem genShift_genShift {g g' : Gen} {i j x : ℕ} (h : i + g.arity ≤ j)
    (hx : ¬(i ≤ x ∧ x < i + g.arity)) (hx' : ¬(j ≤ x ∧ x < j + g'.arity)) :
    genShift g' (j + g.coarity - g.arity) (genShift g i x) =
      genShift g i (genShift g' j x) := by
  cases g <;> cases g' <;> simp only [genShift, Gen.arity, Gen.coarity] at h hx hx' ⊢ <;>
    split_ifs <;> omega

/-- Doubling keeps the comparisons of other positions. -/
theorem dblShift_lt_iff {p q x y : ℕ} : dblShift p q x < dblShift p q y ↔ x < y := by
  refine ⟨fun h => ?_, dblShift_lt p q x y⟩
  rcases lt_trichotomy x y with e | e | e
  · exact e
  · subst e
    omega
  · have := dblShift_lt p q y x e
    omega

/-- Erasing keeps the comparisons of other positions. -/
theorem eraseShift_lt_iff {p q x y : ℕ} (hpq : p < q) (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q) :
    eraseShift p q x < eraseShift p q y ↔ x < y := by
  refine ⟨fun h => ?_, eraseShift_lt p q x y hx hy hpq⟩
  rcases lt_trichotomy x y with e | e | e
  · exact e
  · subst e
    omega
  · have := eraseShift_lt p q y x hy hx hpq e
    omega

/-- An operation keeps the comparisons of positions outside it. -/
theorem genShift_lt_iff {g : Gen} {i x y : ℕ} (hx : ¬(i ≤ x ∧ x < i + g.arity))
    (hy : ¬(i ≤ y ∧ y < i + g.arity)) : genShift g i x < genShift g i y ↔ x < y := by
  refine ⟨fun h => ?_, genShift_lt hx hy⟩
  rcases lt_trichotomy x y with e | e | e
  · exact e
  · subst e
    omega
  · have := genShift_lt hy hx e
    omega

/-- Doubling commutes with renaming at an operation apart from the doubled chord. -/
theorem genShift_dblShift {g : Gen} {i p q x : ℕ} (hpq : p < q) (hp : p < i ∨ i + g.arity ≤ p)
    (hq : q < i ∨ i + g.arity ≤ q) (hx : ¬(i ≤ x ∧ x < i + g.arity)) (hxq : x ≠ q) :
    genShift g (dblGap p q i) (dblShift p q x) =
      dblShift (genShift g i p) (genShift g i q) (genShift g i x) := by
  have h₁ := genShift_lt_iff hx (y := p) (by omega)
  have h₂ := genShift_lt_iff hx (y := q) (by omega)
  conv_rhs => rw [dblShift]
  simp only [h₁, h₂]
  simp only [genShift, dblShift, dblGap]
  cases g <;> simp only [Gen.arity, Gen.coarity] at hp hq hx ⊢ <;> split_ifs <;> omega

/-- Erasing commutes with renaming at an operation apart from the erased chord. -/
theorem genShift_eraseShift {g : Gen} {i p q x : ℕ} (hpq : p < q)
    (hp : p < i ∨ i + g.arity ≤ p) (hq : q < i ∨ i + g.arity ≤ q)
    (hx : ¬(i ≤ x ∧ x < i + g.arity)) (hxp : x ≠ p) (hxq : x ≠ q) :
    genShift g (eraseShift p q i) (eraseShift p q x) =
      eraseShift (genShift g i p) (genShift g i q) (genShift g i x) := by
  have h₁ := genShift_lt_iff (x := p) (y := x) (g := g) (i := i) (by omega) hx
  have h₂ := genShift_lt_iff (x := q) (y := x) (g := g) (i := i) (by omega) hx
  conv_rhs => rw [eraseShift]
  simp only [← not_lt, h₁, h₂]
  simp only [genShift, eraseShift]
  cases g <;> simp only [Gen.arity, Gen.coarity] at hp hq hx ⊢ <;> split_ifs <;> omega

/-- The renamings of two doublings commute. -/
theorem dblShift_dblShift {p q p' q' x : ℕ} :
    dblShift (dblShift p q p') (dblShift p q q') (dblShift p q x) =
      dblShift (dblShift p' q' p) (dblShift p' q' q) (dblShift p' q' x) := by
  conv_lhs => rw [dblShift]
  conv_rhs => rw [dblShift]
  simp only [dblShift_lt_iff]
  simp only [dblShift]
  split_ifs <;> omega

/-- The renamings of a doubling and an erasing commute. -/
theorem dblShift_eraseShift {p q p' q' x : ℕ} (hpq : p < q) (hpq' : p' < q')
    (h₁ : p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q') (hxp : x ≠ p) (hxq : x ≠ q) (hxp' : x ≠ p')
    (hxq' : x ≠ q') :
    eraseShift (dblShift p q p') (dblShift p q q') (dblShift p q x) =
      dblShift (eraseShift p' q' p) (eraseShift p' q' q) (eraseShift p' q' x) := by
  conv_lhs => rw [eraseShift]
  conv_rhs => rw [dblShift]
  simp only [← not_lt, dblShift_lt_iff,
    eraseShift_lt_iff hpq' ⟨hxp', hxq'⟩ (y := p) (by omega),
    eraseShift_lt_iff hpq' ⟨hxp', hxq'⟩ (y := q) (by omega)]
  simp only [dblShift, eraseShift]
  split_ifs <;> omega

/-- The renamings of two erasings commute. -/
theorem eraseShift_eraseShift {p q p' q' x : ℕ} (hpq : p < q) (hpq' : p' < q')
    (h₁ : p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q') (hxp : x ≠ p) (hxq : x ≠ q) (hxp' : x ≠ p')
    (hxq' : x ≠ q') :
    eraseShift (eraseShift p q p') (eraseShift p q q') (eraseShift p q x) =
      eraseShift (eraseShift p' q' p) (eraseShift p' q' q) (eraseShift p' q' x) := by
  conv_lhs => rw [eraseShift]
  conv_rhs => rw [eraseShift]
  simp only [← not_lt,
    eraseShift_lt_iff hpq (x := p') (y := x) (by omega) ⟨hxp, hxq⟩,
    eraseShift_lt_iff hpq (x := q') (y := x) (by omega) ⟨hxp, hxq⟩,
    eraseShift_lt_iff hpq' (x := p) (y := x) (by omega) ⟨hxp', hxq'⟩,
    eraseShift_lt_iff hpq' (x := q) (y := x) (by omega) ⟨hxp', hxq'⟩]
  simp only [eraseShift]
  split_ifs <;> omega

namespace BlockKind

/-- The blocks of separate operations share no chord. -/
theorem IsGen.disjoint {K L : BlockKind} {g g' : Gen} {i j : ℕ} (hK : K.IsGen g i) (hokK : K.Ok)
    (hL : L.IsGen g' j) (hokL : L.Ok) {l : List Chord} (hl : Good l)
    (hKl : ∀ u ∈ K.block, u ∈ l) (hij : i + g.arity ≤ j)
    (h : ∀ x y, i ≤ x → x < i + g.arity → j ≤ y → y < j + g'.arity → mateIn l x ≠ y) :
    ∀ u ∈ K.block, u ∉ L.block := by
  intro u hu hu'
  obtain ⟨p, h₁, h₂, hp⟩ := hK.exists_window hokK u hu
  obtain ⟨r, h₃, h₄, hr⟩ := hL.exists_window hokL u hu'
  refine h p r h₁ h₂ h₃ h₄ ?_
  have := hl.lt u (hKl u hu)
  rw [mateIn_of_mem hl (hKl u hu) hp]
  unfold Has at hp hr
  unfold farEnd
  split_ifs <;> omega

/-- An end of a chord off the block of a generator avoids its positions. -/
theorem IsGen.outside {K : BlockKind} {g : Gen} {i : ℕ} (hK : K.IsGen g i) (hok : K.Ok)
    {l : List Chord} (hl : Good l) (hKl : ∀ u ∈ K.block, u ∈ l) {u : Chord} (hu : u ∈ l)
    (hn : u ∉ K.block) {x : ℕ} (hx : Has u x) : ¬(i ≤ x ∧ x < i + g.arity) :=
  fun h => hn (hK.window_mem hok hl hKl hu h.1 h.2 hx)

end BlockKind

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- Operations of generators that meet no common chord commute. -/
theorem act_act_of_apart (g g' : Gen) (i j : ℕ) (s : d.St A) (h : i + g.arity ≤ j)
    (h' : j + g'.arity ≤ (d.layeredOps A).size s)
    (hsep : ∀ x y, i ≤ x → x < i + g.arity → j ≤ y → y < j + g'.arity →
      (d.layeredOps A).mate s x ≠ y) :
    (d.layeredOps A).act g' (j + g.coarity - g.arity) ((d.layeredOps A).act g i s) =
      (d.layeredOps A).act g i ((d.layeredOps A).act g' j s) := by
  have hs₁ := d.size_act g i s (by omega)
  have hs₂ := d.size_act g' j s h'
  refine Subtype.ext ?_
  change (d.act g' (j + g.coarity - g.arity) (d.act g i s)).1 = (d.act g i (d.act g' j s)).1
  change (d.swapData A).ends (d.act g i s).1 = (d.swapData A).ends s.1 + _ - _ at hs₁
  change (d.swapData A).ends (d.act g' j s).1 = (d.swapData A).ends s.1 + _ - _ at hs₂
  change j + g'.arity ≤ (d.swapData A).ends s.1 at h'
  rw [d.act_val (g := g') (s := d.act g i s) (by omega),
    d.act_val (g := g) (s := d.act g' j s) (by omega), d.act_val (g := g) (s := s) (by omega),
    d.act_val h']
  obtain ⟨q, l, x, hv, hr, rfl⟩ := s
  simp only [layeredOps, SwapData.mate_cls] at hsep
  rw [SwapData.ends_cls] at h'
  obtain ⟨K, hK, hokK, hKl, hKn⟩ := BlockKind.exists_isGen g (l := l) hv.good hr (i := i) (by omega)
  obtain ⟨L, hL, hokL, hLl, hLn⟩ := BlockKind.exists_isGen g' hv.good hr (i := j) h'
  have hdis := hK.disjoint hokK hL hokL hv.good hKl h hsep
  obtain ⟨R, y, hy, e, hR⟩ := d.exists_two_blocks (A := A) hv hKl hLl
    (List.nodup_append.2 ⟨hKn, hLn, fun u hu w hw e => hdis u hu (e ▸ hw)⟩)
  have hgood : ∀ u ∈ K.block, ∀ x, Has u x → ¬(j ≤ x ∧ x < j + g'.arity) := fun u hu x hx =>
    hL.outside hokL hv.good hLl (hKl u hu) (hdis u hu) hx
  have hgood' : ∀ u ∈ L.block, ∀ x, Has u x → ¬(i ≤ x ∧ x < i + g.arity) := fun u hu x hx =>
    hK.outside hokK hv.good hKl (hLl u hu) (fun h => hdis u h hu) hx
  have hK' := hK.move (genShift g' j) i
  have hL' := hL.move (genShift g i) (j + g.coarity - g.arity)
  have gK : Good K.block := ⟨fun u hu => hv.good.lt u (hKl u hu),
    (List.pairwise_append.1 (List.pairwise_append.1 hy.good.apart).1).1⟩
  have gL : Good L.block := ⟨fun u hu => hv.good.lt u (hLl u hu),
    (List.pairwise_append.1 (List.pairwise_append.1 hy.good.apart).1).2.1⟩
  have cK : d.Carried A L.shift (L.move (genShift g i) (j + g.coarity - g.arity)).shift K
      (K.move (genShift g' j) i) := by
    rw [hL.shift_eq, hL'.shift_eq]
    refine d.carried_gen hK hokK gK _ _ i (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
    · simp only [genShift]
      split_ifs <;> omega
    · simp only [genShift]
      split_ifs <;> omega
    · rintro a b ⟨u, hu, hua⟩ ⟨w, hw, hwb⟩ hab
      exact genShift_lt (hgood u hu a hua) (hgood w hw b hwb) hab
    · rintro a ⟨u, hu, hua⟩ ha
      exact genShift_genShift h ha (hgood u hu a hua)
  have cL : d.Carried A K.shift (K.move (genShift g' j) i).shift L
      (L.move (genShift g i) (j + g.coarity - g.arity)) := by
    rw [hK.shift_eq, hK'.shift_eq]
    refine d.carried_gen hL hokL gL _ _ _ (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
    · simp only [genShift]
      split_ifs <;> omega
    · simp only [genShift]
      split_ifs <;> omega
    · rintro a b ⟨u, hu, hua⟩ ⟨w, hw, hwb⟩ hab
      exact genShift_lt (hgood' u hu a hua) (hgood' w hw b hwb) hab
    · rintro a ⟨u, hu, hua⟩ ha
      exact (genShift_genShift h (hgood' u hu a hua) ha).symm
  have key := d.comm_of_blocks hokK hokL cK cL hy fun u hu => by
    obtain ⟨hul, hu₁, hu₂⟩ := hR u hu
    rw [hL'.shift_eq, hK.shift_eq, hK'.shift_eq, hL.shift_eq]
    refine Prod.ext ?_ ?_
    · exact genShift_genShift h (hK.outside hokK hv.good hKl hul hu₁ (Or.inl rfl))
        (hL.outside hokL hv.good hLl hul hu₂ (Or.inl rfl))
    · exact genShift_genShift h (hK.outside hokK hv.good hKl hul hu₁ (Or.inr rfl))
        (hL.outside hokL hv.good hLl hul hu₂ (Or.inr rfl))
  rw [d.kindOp_of_isGen hL', d.kindOp_of_isGen hK, d.kindOp_of_isGen hK',
    d.kindOp_of_isGen hL, e] at key
  exact key

/-- A left end after a generator apart from its chord. -/
theorem isLeftEnd_act {g : Gen} {i p : ℕ} {s : d.St A} (hp : (d.layeredOps A).IsLeftEnd s p)
    (hi : i + g.arity ≤ (d.layeredOps A).size s)
    (ha : Apart g i p ((d.layeredOps A).mate s p)) :
    (d.layeredOps A).IsLeftEnd ((d.layeredOps A).act g i s) (genShift g i p) ∧
      (d.layeredOps A).mate ((d.layeredOps A).act g i s) (genShift g i p) =
        genShift g i ((d.layeredOps A).mate s p) := by
  obtain ⟨h₁, h₂⟩ := hp
  have e := d.mate_act_apart g i s p hi (by omega) ha
  obtain ⟨a₁, a₂⟩ := ha
  refine ⟨⟨?_, ?_⟩, e⟩
  · rw [e]
    exact genShift_lt (by omega) (by omega) h₁
  · rw [e, d.size_act g i s hi]
    cases g <;> simp only [genShift, Gen.arity, Gen.coarity] at a₂ hi ⊢ <;> split_ifs <;> omega

/-- A chord of a layout at a left end. -/
theorem mem_of_isLeftEnd {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (l, x))
    (hr : Ranged l) {p : ℕ} (hp : p < mateIn l p) (hq : mateIn l p < 2 * l.length) :
    (p, mateIn l p) ∈ l := by
  obtain ⟨u, hu, hup⟩ := hr.exists_has hv.good (show p < 2 * l.length by omega)
  have := hv.good.lt u hu
  rw [mateIn_of_mem hv.good hu hup] at hp ⊢
  rwa [show ((p, farEnd u p) : Chord) = u by
    unfold Has farEnd at *
    refine Prod.ext ?_ ?_ <;> split_ifs at hp ⊢ <;> simp only <;> omega]

/-- Doubling a chord commutes with a generator apart from it. -/
theorem dbl_act (g : Gen) (i p : ℕ) (s : d.St A) (hp : (d.layeredOps A).IsLeftEnd s p)
    (hi : i + g.arity ≤ (d.layeredOps A).size s)
    (ha : Apart g i p ((d.layeredOps A).mate s p)) :
    (d.layeredOps A).dbl (genShift g i p) ((d.layeredOps A).act g i s) =
      (d.layeredOps A).act g (dblGap p ((d.layeredOps A).mate s p) i)
        ((d.layeredOps A).dbl p s) := by
  obtain ⟨hp', -⟩ := d.isLeftEnd_act hp hi ha
  have hs := d.size_dbl p s hp
  have hp₀ : p < (d.layeredOps A).mate s p := hp.1
  have hi' : dblGap p ((d.layeredOps A).mate s p) i + g.arity ≤
      (d.layeredOps A).size ((d.layeredOps A).dbl p s) := by
    rw [hs]
    simp only [dblGap]
    split_ifs <;> omega
  refine Subtype.ext ?_
  change (d.dblAct _ (d.act g i s)).1 = (d.act g _ (d.dblAct p s)).1
  rw [d.dblAct_val (p := genShift g i p) (s := d.act g i s) hp',
    d.act_val (s := d.dblAct p s) hi', d.act_val hi, d.dblAct_val hp]
  obtain ⟨st, l, x, hv, hr, rfl⟩ := s
  obtain ⟨hp₁, hp₂⟩ := hp
  simp only [layeredOps, SwapData.mate_cls, SwapData.ends_cls] at hp₁ hp₂ hi ha ⊢
  have hm := d.mem_of_isLeftEnd hv hr hp₁ hp₂
  generalize mateIn l p = q at hp₁ hp₂ ha hm ⊢
  obtain ⟨L, hL, hokL, hLl, hLn⟩ := BlockKind.exists_isGen g hv.good hr (i := i) hi
  obtain ⟨a₁, a₂⟩ := ha
  have hdis : (p, q) ∉ L.block := fun h => by
    obtain ⟨r, h₁, h₂, hh⟩ := hL.exists_window hokL _ h
    simp only [Has] at hh
    omega
  have hKl : ∀ u ∈ (BlockKind.dbl p q).block, u ∈ l := fun u hu => List.mem_singleton.1 hu ▸ hm
  obtain ⟨R, y, hy, e, hR⟩ := d.exists_two_blocks (A := A) hv hKl hLl
    (List.nodup_append.2 ⟨List.nodup_singleton _, hLn,
      fun u hu w hw e => hdis (List.mem_singleton.1 hu ▸ e ▸ hw)⟩)
  have hoff : ∀ u ∈ l, u ≠ (p, q) → ∀ a, Has u a → a ≠ p ∧ a ≠ q := fun u hu hne a hua => by
    have := (hv.good.isPair hu hm hne).apart
    unfold ChordApart Has at *
    omega
  have hL' := hL.move (dblShift p q) (dblGap p q i)
  have cK : d.Carried A L.shift (L.move (dblShift p q) (dblGap p q i)).shift (.dbl p q)
      ((BlockKind.dbl p q).move (genShift g i) 0) := by
    rw [hL.shift_eq, hL'.shift_eq]
    refine d.carried_dbl p q _ _ 0 ?_ ?_ ?_ ?_ <;> cases g <;>
      simp only [genShift, dblGap, Gen.arity, Gen.coarity] at a₁ a₂ ⊢ <;> split_ifs <;> omega
  have cL : d.Carried A (BlockKind.dbl p q).shift
      ((BlockKind.dbl p q).move (genShift g i) 0).shift L
      (L.move (dblShift p q) (dblGap p q i)) := by
    have gL : Good L.block := ⟨fun u hu => hv.good.lt u (hLl u hu),
      (List.pairwise_append.1 (List.pairwise_append.1 hy.good.apart).1).2.1⟩
    refine d.carried_gen hL hokL gL _ _ _ (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
    · simp only [BlockKind.shift, dblShift, dblGap]
      split_ifs <;> omega
    · cases g <;> simp only [BlockKind.move, BlockKind.shift, genShift, dblShift, dblGap,
        Gen.arity, Gen.coarity] at hk a₁ a₂ ⊢ <;> split_ifs <;> omega
    · exact fun a b _ _ h => dblShift_lt p q a b h
    · rintro a ⟨u, hu, hua⟩ h
      exact (genShift_dblShift hp₁ a₁ a₂ h
        (hoff u (hLl u hu) (fun e => hdis (e ▸ hu)) a hua).2).symm
  have key := d.comm_of_blocks (K := .dbl p q) trivial hokL cK cL hy fun u hu => by
    obtain ⟨hul, hu₁, hu₂⟩ := hR u hu
    have hne : u ≠ (p, q) := fun e => hu₁ (List.mem_singleton.2 e)
    rw [hL'.shift_eq, hL.shift_eq]
    exact Prod.ext
      (genShift_dblShift hp₁ a₁ a₂ (hL.outside hokL hv.good hLl hul hu₂ (Or.inl rfl))
        (hoff u hul hne u.1 (Or.inl rfl)).2)
      (genShift_dblShift hp₁ a₁ a₂ (hL.outside hokL hv.good hLl hul hu₂ (Or.inr rfl))
        (hoff u hul hne u.2 (Or.inr rfl)).2)
  rw [d.kindOp_of_isGen hL', d.kindOp_of_isGen hL, e] at key
  exact key.symm

/-- Erasing a chord commutes with a generator apart from it. -/
theorem erase_act (g : Gen) (i p : ℕ) (s : d.St A) (hp : (d.layeredOps A).IsLeftEnd s p)
    (hi : i + g.arity ≤ (d.layeredOps A).size s)
    (ha : Apart g i p ((d.layeredOps A).mate s p)) :
    (d.layeredOps A).erase (genShift g i p) ((d.layeredOps A).act g i s) =
      (d.layeredOps A).act g (eraseShift p ((d.layeredOps A).mate s p) i)
        ((d.layeredOps A).erase p s) := by
  obtain ⟨hp', -⟩ := d.isLeftEnd_act hp hi ha
  have hs := d.size_erase p s hp
  have hp₀ : p < (d.layeredOps A).mate s p := hp.1
  have hq₀ : (d.layeredOps A).mate s p < (d.layeredOps A).size s := hp.2
  obtain ⟨a₁, a₂⟩ := ha
  have hi' : eraseShift p ((d.layeredOps A).mate s p) i + g.arity ≤
      (d.layeredOps A).size ((d.layeredOps A).erase p s) := by
    rw [hs]
    cases g <;> simp only [eraseShift, Gen.arity] at a₁ a₂ hi ⊢ <;> split_ifs <;> omega
  refine Subtype.ext ?_
  change (d.eraseAct _ (d.act g i s)).1 = (d.act g _ (d.eraseAct p s)).1
  rw [d.eraseAct_val (p := genShift g i p) (s := d.act g i s) hp',
    d.act_val (s := d.eraseAct p s) hi', d.act_val hi, d.eraseAct_val hp]
  obtain ⟨st, l, x, hv, hr, rfl⟩ := s
  obtain ⟨hp₁, hp₂⟩ := hp
  simp only [layeredOps, SwapData.mate_cls, SwapData.ends_cls] at hp₁ hp₂ hi a₁ a₂ ⊢
  have hm := d.mem_of_isLeftEnd hv hr hp₁ hp₂
  generalize mateIn l p = q at hp₁ hp₂ a₁ a₂ hm ⊢
  obtain ⟨L, hL, hokL, hLl, hLn⟩ := BlockKind.exists_isGen g hv.good hr (i := i) hi
  have hdis : (p, q) ∉ L.block := fun h => by
    obtain ⟨r, h₁, h₂, hh⟩ := hL.exists_window hokL _ h
    simp only [Has] at hh
    omega
  have hKl : ∀ u ∈ (BlockKind.erase p q).block, u ∈ l := fun u hu =>
    List.mem_singleton.1 hu ▸ hm
  obtain ⟨R, y, hy, e, hR⟩ := d.exists_two_blocks (A := A) hv hKl hLl
    (List.nodup_append.2 ⟨List.nodup_singleton _, hLn,
      fun u hu w hw e => hdis (List.mem_singleton.1 hu ▸ e ▸ hw)⟩)
  have hoff : ∀ u ∈ l, u ≠ (p, q) → ∀ a, Has u a → a ≠ p ∧ a ≠ q := fun u hu hne a hua => by
    have := (hv.good.isPair hu hm hne).apart
    unfold ChordApart Has at *
    omega
  have hL' := hL.move (eraseShift p q) (eraseShift p q i)
  have cL : d.Carried A (BlockKind.erase p q).shift
      ((BlockKind.erase p q).move (genShift g i) 0).shift L
      (L.move (eraseShift p q) (eraseShift p q i)) := by
    have gL : Good L.block := ⟨fun u hu => hv.good.lt u (hLl u hu),
      (List.pairwise_append.1 (List.pairwise_append.1 hy.good.apart).1).2.1⟩
    refine d.carried_gen hL hokL gL _ _ _ (fun k hk => ?_) (fun k hk => ?_) ?_ ?_
    · simp only [BlockKind.shift, eraseShift]
      split_ifs <;> omega
    · cases g <;> simp only [BlockKind.move, BlockKind.shift, genShift, eraseShift,
        Gen.arity, Gen.coarity] at hk a₁ a₂ ⊢ <;> split_ifs <;> omega
    · rintro a b ⟨u, hu, hua⟩ ⟨w, hw, hwb⟩ hab
      exact eraseShift_lt p q a b (hoff u (hLl u hu) (fun e => hdis (e ▸ hu)) a hua)
        (hoff w (hLl w hw) (fun e => hdis (e ▸ hw)) b hwb) hp₁ hab
    · rintro a ⟨u, hu, hua⟩ h
      obtain ⟨h₁, h₂⟩ := hoff u (hLl u hu) (fun e => hdis (e ▸ hu)) a hua
      exact (genShift_eraseShift hp₁ a₁ a₂ h h₁ h₂).symm
  have key := d.comm_of_blocks (K := .erase p q) trivial hokL
    (K' := (BlockKind.erase p q).move (genShift g i) 0)
    (hL.shift_eq ▸ d.carried_erase p q L.shift (L.move (eraseShift p q) (eraseShift p q i)).shift 0)
    cL hy
    fun u hu => by
      obtain ⟨hul, hu₁, hu₂⟩ := hR u hu
      have hne : u ≠ (p, q) := fun e => hu₁ (List.mem_singleton.2 e)
      obtain ⟨h₁, h₂⟩ := hoff u hul hne u.1 (Or.inl rfl)
      obtain ⟨h₃, h₄⟩ := hoff u hul hne u.2 (Or.inr rfl)
      rw [hL'.shift_eq, hL.shift_eq]
      exact Prod.ext
        (genShift_eraseShift hp₁ a₁ a₂ (hL.outside hokL hv.good hLl hul hu₂ (Or.inl rfl)) h₁ h₂)
        (genShift_eraseShift hp₁ a₁ a₂ (hL.outside hokL hv.good hLl hul hu₂ (Or.inr rfl)) h₃ h₄)
  rw [d.kindOp_of_isGen hL', d.kindOp_of_isGen hL, e] at key
  exact key.symm

/-- A left end after a doubling of another chord. -/
theorem isLeftEnd_dbl {p p' : ℕ} {s : d.St A} (hp : (d.layeredOps A).IsLeftEnd s p)
    (hp' : (d.layeredOps A).IsLeftEnd s p') (hne : p ≠ p') :
    (d.layeredOps A).IsLeftEnd ((d.layeredOps A).dbl p s)
      (dblShift p ((d.layeredOps A).mate s p) p') := by
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  have hne' : p' ≠ (d.layeredOps A).mate s p := fun e => by
    have := (d.mate_spec s (x := p) (by omega)).2.1
    rw [← e] at this
    omega
  have e := (d.mate_dbl p s ⟨h₁, h₂⟩).2.2 p' (by omega) hne.symm hne'
  refine ⟨?_, ?_⟩
  · rw [e]
    exact dblShift_lt _ _ _ _ h₃
  · rw [e, d.size_dbl p s ⟨h₁, h₂⟩]
    simp only [dblShift]
    split_ifs <;> omega

/-- A left end after an erasure of another chord. -/
theorem isLeftEnd_erase {p p' : ℕ} {s : d.St A} (hp : (d.layeredOps A).IsLeftEnd s p)
    (hp' : (d.layeredOps A).IsLeftEnd s p') (hne : p ≠ p') :
    (d.layeredOps A).IsLeftEnd ((d.layeredOps A).erase p s)
      (eraseShift p ((d.layeredOps A).mate s p) p') := by
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  have hs := d.mate_spec s (x := p) (by omega)
  have hs' := d.mate_spec s (x := p') (by omega)
  have a₁ : p' ≠ (d.layeredOps A).mate s p := fun e => by
    have := hs.2.1
    rw [← e] at this
    omega
  have a₂ : (d.layeredOps A).mate s p' ≠ p := fun e => by
    have := hs'.2.1
    rw [e] at this
    omega
  have a₃ : (d.layeredOps A).mate s p' ≠ (d.layeredOps A).mate s p := fun e => by
    have := hs'.2.1
    rw [e, hs.2.1] at this
    omega
  have e := d.mate_erase p s ⟨h₁, h₂⟩ p' (by omega) hne.symm a₁
  refine ⟨?_, ?_⟩
  · rw [e]
    exact eraseShift_lt _ _ _ _ ⟨hne.symm, a₁⟩ ⟨a₂, a₃⟩ h₁ h₃
  · rw [e, d.size_erase p s ⟨h₁, h₂⟩]
    simp only [eraseShift]
    split_ifs <;> omega

/-- A full state read with two distinct chords on top, and its other chords. -/
theorem exists_two_chords {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (l, x))
    (hr : Ranged l) {p p' : ℕ} (hp : p < mateIn l p) (hq : mateIn l p < 2 * l.length)
    (hp' : p' < mateIn l p') (hq' : mateIn l p' < 2 * l.length) (hne : p ≠ p') :
    ChordApart (p, mateIn l p) (p', mateIn l p') ∧
    ∃ R y, (d.swapData A).Valid ([(p, mateIn l p)] ++ [(p', mateIn l p')] ++ R, y) ∧
      (d.swapData A).cls ([(p, mateIn l p)] ++ [(p', mateIn l p')] ++ R, y) =
        (d.swapData A).cls (l, x) ∧
      ∀ u ∈ R, ChordApart u (p, mateIn l p) ∧ ChordApart u (p', mateIn l p') := by
  have hm := d.mem_of_isLeftEnd hv hr hp hq
  have hm' := d.mem_of_isLeftEnd hv hr hp' hq'
  have hn : ((p, mateIn l p) : Chord) ≠ (p', mateIn l p') := fun e => hne (congrArg Prod.fst e)
  refine ⟨(hv.good.isPair hm hm' hn).apart, ?_⟩
  obtain ⟨R, y, hy, e, hR⟩ := d.exists_two_blocks (A := A) (K := .dbl p (mateIn l p))
    (L := .dbl p' (mateIn l p')) hv (fun u hu => List.mem_singleton.1 hu ▸ hm)
    (fun u hu => List.mem_singleton.1 hu ▸ hm') (by simp [BlockKind.block, hne])
  refine ⟨R, y, hy, e, fun u hu => ?_⟩
  obtain ⟨hul, h₁, h₂⟩ := hR u hu
  exact ⟨(hv.good.isPair hul hm fun e => h₁ (List.mem_singleton.2 e)).apart,
    (hv.good.isPair hul hm' fun e => h₂ (List.mem_singleton.2 e)).apart⟩

/-- Doublings of two chords commute. -/
theorem dbl_dbl (p p' : ℕ) (s : d.St A) (hp : (d.layeredOps A).IsLeftEnd s p)
    (hp' : (d.layeredOps A).IsLeftEnd s p') (hne : p ≠ p') :
    (d.layeredOps A).dbl (dblShift p ((d.layeredOps A).mate s p) p')
        ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).dbl (dblShift p' ((d.layeredOps A).mate s p') p)
        ((d.layeredOps A).dbl p' s) := by
  refine Subtype.ext ?_
  change (d.dblAct _ (d.dblAct p s)).1 = (d.dblAct _ (d.dblAct p' s)).1
  rw [d.dblAct_val (s := d.dblAct p s) (d.isLeftEnd_dbl hp hp' hne),
    d.dblAct_val (s := d.dblAct p' s) (d.isLeftEnd_dbl hp' hp hne.symm), d.dblAct_val hp,
    d.dblAct_val hp']
  obtain ⟨st, l, x, hv, hr, rfl⟩ := s
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  simp only [layeredOps, SwapData.mate_cls, SwapData.ends_cls] at h₁ h₂ h₃ h₄ ⊢
  obtain ⟨hap, R, y, hy, e, hR⟩ := d.exists_two_chords hv hr h₁ h₂ h₃ h₄ hne
  generalize mateIn l p = q at h₁ h₂ hap hy e hR ⊢
  generalize mateIn l p' = q' at h₃ h₄ hap hy e hR ⊢
  unfold ChordApart at hap hR
  simp only at hap hR
  have key := d.comm_of_blocks (K := .dbl p q) (L := .dbl p' q') trivial trivial
    (K' := (BlockKind.dbl p q).move (dblShift p' q') 0)
    (L' := (BlockKind.dbl p' q').move (dblShift p q) 0)
    (d.carried_dbl p q _ _ 0
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega))
    (d.carried_dbl p' q' _ _ 0
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift]; split_ifs <;> omega))
    hy fun u _ => Prod.ext dblShift_dblShift dblShift_dblShift
  simp only [BlockKind.block] at key
  rw [e] at key
  exact key

/-- A doubling commutes with an erasing of another chord. -/
theorem erase_dbl (p p' : ℕ) (s : d.St A) (hp : (d.layeredOps A).IsLeftEnd s p)
    (hp' : (d.layeredOps A).IsLeftEnd s p') (hne : p ≠ p') :
    (d.layeredOps A).erase (dblShift p ((d.layeredOps A).mate s p) p')
        ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).dbl (eraseShift p' ((d.layeredOps A).mate s p') p)
        ((d.layeredOps A).erase p' s) := by
  refine Subtype.ext ?_
  change (d.eraseAct _ (d.dblAct p s)).1 = (d.dblAct _ (d.eraseAct p' s)).1
  rw [d.eraseAct_val (s := d.dblAct p s) (d.isLeftEnd_dbl hp hp' hne),
    d.dblAct_val (s := d.eraseAct p' s) (d.isLeftEnd_erase hp' hp hne.symm), d.dblAct_val hp,
    d.eraseAct_val hp']
  obtain ⟨st, l, x, hv, hr, rfl⟩ := s
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  simp only [layeredOps, SwapData.mate_cls, SwapData.ends_cls] at h₁ h₂ h₃ h₄ ⊢
  obtain ⟨hap, R, y, hy, e, hR⟩ := d.exists_two_chords hv hr h₁ h₂ h₃ h₄ hne
  generalize mateIn l p = q at h₁ h₂ hap hy e hR ⊢
  generalize mateIn l p' = q' at h₃ h₄ hap hy e hR ⊢
  unfold ChordApart at hap hR
  simp only at hap hR
  have key := d.comm_of_blocks (K := .dbl p q) (L := .erase p' q') trivial trivial
    (K' := (BlockKind.dbl p q).move (eraseShift p' q') 0)
    (L' := (BlockKind.erase p' q').move (dblShift p q) 0)
    (d.carried_dbl p q _ _ 0
      (by simp only [BlockKind.move, BlockKind.shift, dblShift, eraseShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift, eraseShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift, eraseShift]; split_ifs <;> omega)
      (by simp only [BlockKind.move, BlockKind.shift, dblShift, eraseShift]; split_ifs <;> omega))
    (d.carried_erase p' q' _ _ 0)
    hy fun u hu => by
      obtain ⟨a, b⟩ := hR u hu
      exact Prod.ext
        (dblShift_eraseShift h₁ h₃ hap a.1 a.2.1 b.1 b.2.1)
        (dblShift_eraseShift h₁ h₃ hap a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2)
  simp only [BlockKind.block] at key
  rw [e] at key
  exact key

/-- Erasings of two chords commute. -/
theorem erase_erase (p p' : ℕ) (s : d.St A) (hp : (d.layeredOps A).IsLeftEnd s p)
    (hp' : (d.layeredOps A).IsLeftEnd s p') (hne : p ≠ p') :
    (d.layeredOps A).erase (eraseShift p ((d.layeredOps A).mate s p) p')
        ((d.layeredOps A).erase p s) =
      (d.layeredOps A).erase (eraseShift p' ((d.layeredOps A).mate s p') p)
        ((d.layeredOps A).erase p' s) := by
  refine Subtype.ext ?_
  change (d.eraseAct _ (d.eraseAct p s)).1 = (d.eraseAct _ (d.eraseAct p' s)).1
  rw [d.eraseAct_val (s := d.eraseAct p s) (d.isLeftEnd_erase hp hp' hne),
    d.eraseAct_val (s := d.eraseAct p' s) (d.isLeftEnd_erase hp' hp hne.symm),
    d.eraseAct_val hp, d.eraseAct_val hp']
  obtain ⟨st, l, x, hv, hr, rfl⟩ := s
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  simp only [layeredOps, SwapData.mate_cls, SwapData.ends_cls] at h₁ h₂ h₃ h₄ ⊢
  obtain ⟨hap, R, y, hy, e, hR⟩ := d.exists_two_chords hv hr h₁ h₂ h₃ h₄ hne
  generalize mateIn l p = q at h₁ h₂ hap hy e hR ⊢
  generalize mateIn l p' = q' at h₃ h₄ hap hy e hR ⊢
  unfold ChordApart at hap hR
  simp only at hap hR
  have key := d.comm_of_blocks (K := .erase p q) (L := .erase p' q') trivial trivial
    (K' := (BlockKind.erase p q).move (eraseShift p' q') 0)
    (L' := (BlockKind.erase p' q').move (eraseShift p q) 0)
    (d.carried_erase p q _ _ 0) (d.carried_erase p' q' _ _ 0)
    hy fun u hu => by
      obtain ⟨a, b⟩ := hR u hu
      exact Prod.ext
        (eraseShift_eraseShift h₁ h₃ hap a.1 a.2.1 b.1 b.2.1)
        (eraseShift_eraseShift h₁ h₃ hap a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2)
  simp only [BlockKind.block] at key
  rw [e] at key
  exact key

end OpsData

end HandleCalculus.FreeBP
