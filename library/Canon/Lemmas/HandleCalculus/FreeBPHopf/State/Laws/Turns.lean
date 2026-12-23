/-
Straightening zigzags, kinks and integral elements on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Carried
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# The laws of new chords meeting a maximum

These are the laws `zigzag_left`, `zigzag_right`, `kink_side`, `cap_lam`, `lam_absorb` and
`lam_turn` of `HandleCalculus.FreeBP.LayeredLaws` for the operations on layered states.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The chords joined by the two kinks agree. -/
theorem kink_join {i : ℕ} {c : Chord} (hp : IsPair c (i, i + 2)) :
    reChord (genShift .cap (i + 1)) (joinChord (i + 1) c (i, i + 2)) =
      reChord (genShift .cap i) (joinChord i (i, i + 2) c) := by
  obtain ⟨h₁, -, h₂⟩ := hp
  unfold ChordApart at h₂
  simp only [reChord, joinChord, farEnd, genShift, Gen.coarity, Gen.arity] at h₁ h₂ ⊢
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- An operation of a generator, computed with its block in any place. -/
theorem act_block {g : Gen} {i : ℕ} {K : BlockKind} (hK : K.IsGen g i) (hok : K.Ok) {s : d.St A}
    (hi : i + g.arity ≤ (d.swapData A).ends s.1) {pre post : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (pre ++ K.block ++ post, x))
    (e : s.1 = (d.swapData A).cls (pre ++ K.block ++ post, x)) :
    (d.act g i s).1 = (d.swapData A).cls (pre.map (reChord (genShift g i)) ++ K.out ++
        post.map (reChord (genShift g i)), d.kindMap K pre.length x) ∧
      (d.swapData A).Valid (pre.map (reChord (genShift g i)) ++ K.out ++
        post.map (reChord (genShift g i)), d.kindMap K pre.length x) := by
  rw [d.act_val hi, e, ← d.kindOp_of_isGen hK, ← hK.shift_eq]
  exact d.computes hok hv

/-- The number of ends of a state given by a layout. -/
theorem ends_of_layout {s : d.St A} {l : List Chord} {x : Elem A X}
    (e : s.1 = (d.swapData A).cls (l, x)) : (d.swapData A).ends s.1 = 2 * l.length := by
  rw [e, SwapData.ends_cls]

/-- A zigzag to the left straightens. -/
theorem zigzag_left (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i < (d.layeredOps A).size s) :
    (d.layeredOps A).cap (i + 1) ((d.layeredOps A).cup i s) = s := by
  refine Subtype.ext ?_
  show (d.act .cap (i + 1) (d.act .cup i s)).1 = s.1
  obtain ⟨q, hq⟩ := s
  obtain ⟨c, R, x, hv, hr, rfl, hc⟩ := hq.front hi
  have hlen : 1 ≤ x.1 := by
    have : x.1 = (c :: R).length := hv.len
    rw [List.length_cons] at this
    omega
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .cup) (i := i) (K := .cup i) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, hq⟩) (Nat.le_of_lt hi) (pre := []) (post := c :: R) (x := x) hv rfl
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.map_cons, List.singleton_append,
    List.length_nil, kindMap] at e₁ v₁
  have hc' : Has (reChord (genShift .cup i) c) (i + 2) := by
    simp only [Has, reChord, genShift, Gen.coarity, Gen.arity] at hc ⊢
    split_ifs <;> omega
  have hJ : reChord (genShift .cap (i + 1))
      (joinChord (i + 1) (i, i + 1) (reChord (genShift .cup i) c)) = c := by
    have := hv.good.lt c List.mem_cons_self
    simp only [Has, reChord, joinChord, farEnd, genShift, Gen.coarity, Gen.arity] at hc ⊢
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hR : (R.map (reChord (genShift .cup i))).map (reChord (genShift .cap (i + 1))) = R := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) fun u hu => ?_).trans (List.map_id R)
    have := hv.good.avoid hu
    simp only [Has] at hc
    simp only [Function.comp_apply, id, reChord, genShift, Gen.coarity, Gen.arity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  obtain ⟨e₂, -⟩ := d.act_block (g := .cap) (i := i + 1)
    (K := .merge (i + 1) (i, i + 1) (reChord (genShift .cup i) c)) ⟨rfl, rfl⟩
    ⟨Or.inr rfl, hc'⟩ (s := d.act .cup i ⟨_, hq⟩)
    (by
      rw [d.ends_of_layout e₁]
      have : i < 2 * (c :: R).length := hi
      simp only [List.length_cons, List.length_map, Gen.arity] at this ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup i))) v₁ e₁
  rw [e₂]
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, hJ, hR,
    List.length_nil, kindMap]
  have hp : IsPair (i, i + 1) (reChord (genShift .cup i) c) := SwapData.good_head v₁.good
  rw [← place_widen (insertMap d.unit) 1 (x := x) (show 0 + (1 + 0) ≤ x.1 by omega),
    place_place _ _ (show 0 + 1 ≤ x.1 by omega), atHead_insertMap, joinMap]
  simp [reassoc_of% (L.unit_merge hp hc'), place_id]

/-- A zigzag to the right straightens. -/
theorem zigzag_right (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i < (d.layeredOps A).size s) :
    (d.layeredOps A).cap i ((d.layeredOps A).cup (i + 1) s) = s := by
  refine Subtype.ext ?_
  show (d.act .cap i (d.act .cup (i + 1) s)).1 = s.1
  obtain ⟨q, hq⟩ := s
  obtain ⟨c, R, x, hv, hr, rfl, hc⟩ := hq.front hi
  have hlen : 1 ≤ x.1 := by
    have : x.1 = (c :: R).length := hv.len
    rw [List.length_cons] at this
    omega
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .cup) (i := i + 1) (K := .cup (i + 1)) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, hq⟩) hi (pre := [c]) (post := R) (x := x) hv rfl
  simp only [BlockKind.out, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_singleton, kindMap] at e₁ v₁
  have hc' : Has (reChord (genShift .cup (i + 1)) c) i := by
    simp only [Has, reChord, genShift, Gen.coarity, Gen.arity] at hc ⊢
    split_ifs <;> omega
  have hJ : reChord (genShift .cap i)
      (joinChord i (reChord (genShift .cup (i + 1)) c) (i + 1, i + 1 + 1)) = c := by
    have := hv.good.lt c List.mem_cons_self
    simp only [Has, reChord, joinChord, farEnd, genShift, Gen.coarity, Gen.arity] at hc ⊢
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hR : (R.map (reChord (genShift .cup (i + 1)))).map (reChord (genShift .cap i)) = R := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) fun u hu => ?_).trans (List.map_id R)
    have := hv.good.avoid hu
    simp only [Has] at hc
    simp only [Function.comp_apply, id, reChord, genShift, Gen.coarity, Gen.arity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  obtain ⟨e₂, -⟩ := d.act_block (g := .cap) (i := i)
    (K := .merge i (reChord (genShift .cup (i + 1)) c) (i + 1, i + 1 + 1)) ⟨rfl, rfl⟩
    ⟨hc', Or.inl rfl⟩ (s := d.act .cup (i + 1) ⟨_, hq⟩)
    (by
      rw [d.ends_of_layout e₁]
      have : i < 2 * (c :: R).length := hi
      simp only [List.length_cons, List.length_map, Gen.arity] at this ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup (i + 1)))) v₁ e₁
  rw [e₂]
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, hJ, hR,
    List.length_nil, kindMap]
  have hp : IsPair (reChord (genShift .cup (i + 1)) c) (i + 1, i + 1 + 1) :=
    SwapData.good_head v₁.good
  rw [show place 1 (insertMap d.unit) x = place (1 + 0) (insertMap d.unit) x from rfl,
    ← place_behind (insertMap d.unit) (show 1 + 0 + 0 ≤ x.1 by omega),
    place_place _ _ (show 0 + 1 ≤ x.1 by omega), behind_insertMap, joinMap]
  simp [reassoc_of% (L.merge_unit hp hc'), place_id]

/-- The kinks to either side agree. -/
theorem kink_side (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i < (d.layeredOps A).size s) :
    (d.layeredOps A).cap (i + 1)
        ((d.layeredOps A).cross true i ((d.layeredOps A).cup (i + 1) s)) =
      (d.layeredOps A).cap i
        ((d.layeredOps A).cross true (i + 1) ((d.layeredOps A).cup i s)) := by
  refine Subtype.ext ?_
  show (d.act .cap (i + 1) (d.act (.cross true) i (d.act .cup (i + 1) s))).1 =
    (d.act .cap i (d.act (.cross true) (i + 1) (d.act .cup i s))).1
  obtain ⟨q, hq⟩ := s
  obtain ⟨c, R, x, hv, hr, rfl, hc⟩ := hq.front hi
  replace hi : i < 2 * (c :: R).length := hi
  have hlen : 1 ≤ x.1 := by
    have : x.1 = (c :: R).length := hv.len
    rw [List.length_cons] at this
    omega
  have := hv.good.lt c List.mem_cons_self
  obtain ⟨c', hc'⟩ : ∃ c', c' = relabel i (reChord (genShift .cup (i + 1)) c) := ⟨_, rfl⟩
  have hc'' : relabel (i + 1) (reChord (genShift .cup i) c) = c' := by
    subst hc'
    simp only [Has, relabel, reChord, genShift, Gen.coarity, Gen.arity, swap_succ_apply] at hc ⊢
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  -- the left side
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .cup) (i := i + 1) (K := .cup (i + 1)) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, hq⟩) hi (pre := [c]) (post := R) (x := x) hv rfl
  simp only [BlockKind.out, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_singleton, kindMap] at e₁ v₁
  obtain ⟨e₂, v₂⟩ := d.act_block (g := .cross true) (i := i)
    (K := .pass true i (reChord (genShift .cup (i + 1)) c) (i + 1, i + 1 + 1)) ⟨rfl, rfl⟩
    (by
      refine ⟨?_, Or.inl rfl⟩
      simp only [upper, if_true, Has, reChord, genShift, Gen.coarity, Gen.arity] at hc ⊢
      split_ifs <;> omega)
    (s := d.act .cup (i + 1) ⟨_, hq⟩)
    (by
      rw [d.ends_of_layout e₁]
      simp only [List.length_cons, List.length_map, Gen.arity] at hi ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup (i + 1)))) v₁ e₁
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.cons_append,
    kindMap, map_shift_cross, ← hc', show relabel i (i + 1, i + 1 + 1) = ((i, i + 2) : Chord) by
      simp only [relabel, swap_succ_apply]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega] at e₂ v₂
  have hm : Has c' (i + 1) := by
    subst hc'
    simp only [Has, relabel, reChord, genShift, Gen.coarity, Gen.arity, swap_succ_apply] at hc ⊢
    split_ifs <;> omega
  obtain ⟨e₃, -⟩ := d.act_block (g := .cap) (i := i + 1) (K := .merge (i + 1) c' (i, i + 2))
    ⟨rfl, rfl⟩ ⟨hm, Or.inr rfl⟩ (s := d.act (.cross true) i (d.act .cup (i + 1) ⟨_, hq⟩))
    (by
      rw [d.ends_of_layout e₂]
      simp only [List.length_cons, List.length_map, Gen.arity] at hi ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup (i + 1)))) v₂ e₂
  -- the right side
  obtain ⟨f₁, w₁⟩ := d.act_block (g := .cup) (i := i) (K := .cup i) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, hq⟩) (Nat.le_of_lt hi) (pre := []) (post := c :: R) (x := x) hv rfl
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.map_cons, List.singleton_append,
    List.length_nil, kindMap] at f₁ w₁
  obtain ⟨f₂, w₂⟩ := d.act_block (g := .cross true) (i := i + 1)
    (K := .pass true (i + 1) (i, i + 1) (reChord (genShift .cup i) c)) ⟨rfl, rfl⟩
    (by
      refine ⟨Or.inr rfl, ?_⟩
      simp only [lower, if_true, Has, reChord, genShift, Gen.coarity, Gen.arity] at hc ⊢
      split_ifs <;> omega)
    (s := d.act .cup i ⟨_, hq⟩)
    (by
      rw [d.ends_of_layout f₁]
      simp only [List.length_cons, List.length_map, Gen.arity] at hi ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup i))) w₁ f₁
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.cons_append,
    kindMap, map_shift_cross, hc'', show relabel (i + 1) (i, i + 1) = ((i, i + 2) : Chord) by
      simp only [relabel, swap_succ_apply]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega] at f₂ w₂
  obtain ⟨f₃, -⟩ := d.act_block (g := .cap) (i := i) (K := .merge i (i, i + 2) c')
    ⟨rfl, rfl⟩ ⟨Or.inl rfl, hm⟩ (s := d.act (.cross true) (i + 1) (d.act .cup i ⟨_, hq⟩))
    (by
      rw [d.ends_of_layout f₂]
      simp only [List.length_cons, List.length_map, Gen.arity] at hi ⊢
      omega)
    (pre := []) (post := R.map (reChord (genShift .cup i))) w₂ f₂
  rw [e₃, f₃]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, List.map_map]
    congr 1
    · exact kink_join (SwapData.good_head v₂.good)
    · refine List.map_congr_left fun u hu => ?_
      have := hv.good.avoid hu
      simp only [Has] at hc
      simp only [Function.comp_apply, reChord, genShift, Gen.coarity, Gen.arity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · simp only [List.length_nil, kindMap]
    have hp : IsPair c' (i, i + 2) := SwapData.good_head v₂.good
    rw [show place 1 (insertMap d.unit) x = place (1 + 0) (insertMap d.unit) x from rfl,
      ← place_behind (insertMap d.unit) (show 1 + 0 + 0 ≤ x.1 by omega),
      ← place_widen (insertMap d.unit) 1 (x := x) (show 0 + (1 + 0) ≤ x.1 by omega),
      place_place _ _ (show 0 + 1 ≤ x.1 by omega), place_place _ _ (show 0 + 1 ≤ x.1 by omega),
      behind_insertMap, atHead_insertMap]
    refine congrArg (fun f => place 0 f x) ?_
    simp only [joinMap, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% (L.kink hp hm)]

/-- A closed integral element vanishes. -/
theorem cap_lam (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).cap i ((d.layeredOps A).lam i s) = s := by
  refine Subtype.ext ?_
  show (d.act .cap i (d.act .lam i s)).1 = s.1
  obtain ⟨q, l, x, hv, hr, rfl⟩ := s
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .lam) (i := i) (K := .lam i) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, l, x, hv, hr, rfl⟩) hi (pre := []) (post := l) (x := x) hv rfl
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, List.length_nil,
    kindMap] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.act_block (g := .cap) (i := i) (K := .close i) ⟨rfl, rfl⟩ trivial
    (s := d.act .lam i ⟨_, l, x, hv, hr, rfl⟩)
    (by
      rw [d.ends_of_layout e₁]
      change i ≤ 2 * l.length at hi
      simp only [List.length_cons, List.length_map, Gen.arity]
      omega)
    (pre := []) (post := l.map (reChord (genShift .lam i))) v₁ e₁
  rw [e₂]
  have hl : (l.map (reChord (genShift .lam i))).map (reChord (genShift .cap i)) = l := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) fun u _ => ?_).trans (List.map_id l)
    simp only [Function.comp_apply, id, reChord, genShift, Gen.coarity, Gen.arity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.length_nil, kindMap, hl]
  rw [place_place _ _ (show 0 + 0 ≤ x.1 by omega), insertMap, removeMap]
  refine congrArg (fun z => (d.swapData A).cls (l, z))
    ((congrArg (fun f => place 0 f x) ?_).trans (place_id 0 0 x))
  show (d.integral ≫ (powOne X).inv) ≫ (powOne X).hom ≫ d.close = 𝟙 (𝟙_ C)
  rw [Category.assoc, Iso.inv_hom_id_assoc, L.integral_close]

/-- An integral element absorbs a chord joined to it. -/
theorem lam_absorb (L : OpsLaws d) (i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hm : (d.layeredOps A).mate s i = i + 1) :
    (d.layeredOps A).cap (i + 2) ((d.layeredOps A).lam (i + 1) s) =
      (d.layeredOps A).lam i ((d.layeredOps A).erase i s) := by
  refine Subtype.ext ?_
  show (d.act .cap (i + 2) (d.act .lam (i + 1) s)).1 = (d.act .lam i (d.eraseAct i s)).1
  have hl : (d.layeredOps A).IsLeftEnd s i := ⟨by omega, by omega⟩
  obtain ⟨r, l, x, hv, hr, hg, e, hmr, e'⟩ := d.erase_repr s hl
  obtain rfl : r = i + 1 := hmr.symm.trans hm
  have hlen : 1 ≤ x.1 := by
    have : x.1 = ((i, i + 1) :: l).length := hv.len
    rw [List.length_cons] at this
    omega
  change i + 1 < (d.swapData A).ends s.1 at hi
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .lam) (i := i + 1) (K := .lam (i + 1)) ⟨rfl, rfl⟩ trivial
    (s := s) (Nat.le_of_lt hi) (pre := []) (post := (i, i + 1) :: l) (x := x) hv e.symm
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.map_cons, List.singleton_append,
    List.length_nil, kindMap, show reChord (genShift .lam (i + 1)) (i, i + 1) =
      ((i, i + 3) : Chord) by simp [reChord, genShift, Gen.coarity, Gen.arity]] at e₁ v₁
  have hn := d.ends_of_layout (s := s) e.symm
  obtain ⟨e₂, -⟩ := d.act_block (g := .cap) (i := i + 2)
    (K := .merge (i + 2) (i + 1, i + 1 + 1) (i, i + 3)) ⟨rfl, rfl⟩ ⟨Or.inr rfl, Or.inr rfl⟩
    (s := d.act .lam (i + 1) s)
    (by
      rw [d.ends_of_layout e₁]
      simp only [List.length_cons, List.length_map, Gen.arity] at hn ⊢
      omega)
    (pre := []) (post := l.map (reChord (genShift .lam (i + 1)))) v₁ e₁
  obtain ⟨e₃, -⟩ := d.act_block (g := .lam) (i := i) (K := .lam i) ⟨rfl, rfl⟩ trivial
    (s := d.eraseAct i s)
    (by
      rw [d.ends_of_layout e']
      simp only [List.length_cons, List.length_map, Gen.arity] at hn ⊢
      omega)
    (pre := []) (post := l.map (reChord (eraseShift i (i + 1))))
    (x := place 0 (removeMap d.counit) x)
    (by simpa [BlockKind.block, eraseRule] using
      (d.fits_erase (A := A) hv.good).valid (pre := []) (post := l) (x := x) hv) e'
  rw [e₂, e₃]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, List.map_map]
    congr 1
    · simp only [reChord, joinChord, farEnd, genShift, Gen.coarity, Gen.arity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · refine List.map_congr_left fun u hu => ?_
      have := hv.good.avoid hu
      simp only [Function.comp_apply, reChord, eraseShift, genShift, Gen.coarity, Gen.arity]
      refine Prod.ext ?_ ?_ <;> simp only at this ⊢ <;> split_ifs <;> omega
  · simp only [List.length_nil, kindMap]
    rw [← place_widen (insertMap d.integral) 1 (x := x) (show 0 + (1 + 0) ≤ x.1 by omega),
      place_place _ _ (show 0 + 1 ≤ x.1 by omega), place_place _ _ (show 0 + 1 ≤ x.1 by omega),
      atHead_insertMap]
    refine congrArg (fun f => place 0 f x) ?_
    simp only [joinMap, removeMap, insertMap, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% (L.integral_absorb i)]
    exact (Category.assoc _ _ _).symm

/-- An integral element turns around a minimum. -/
theorem lam_turn (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).cap i ((d.layeredOps A).lam (i + 1) ((d.layeredOps A).cup i s)) =
      (d.layeredOps A).lam i s := by
  refine Subtype.ext ?_
  show (d.act .cap i (d.act .lam (i + 1) (d.act .cup i s))).1 = (d.act .lam i s).1
  obtain ⟨q, l, x, hv, hr, rfl⟩ := s
  change i ≤ 2 * l.length at hi
  obtain ⟨e₁, v₁⟩ := d.act_block (g := .cup) (i := i) (K := .cup i) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, l, x, hv, hr, rfl⟩) hi (pre := []) (post := l) (x := x) hv rfl
  simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, List.length_nil,
    kindMap] at e₁ v₁
  obtain ⟨e₂, v₂⟩ := d.act_block (g := .lam) (i := i + 1) (K := .lam (i + 1)) ⟨rfl, rfl⟩ trivial
    (s := d.act .cup i ⟨_, l, x, hv, hr, rfl⟩)
    (by
      rw [d.ends_of_layout e₁]
      simp only [List.length_cons, List.length_map, Gen.arity]
      omega)
    (pre := [(i, i + 1)]) (post := l.map (reChord (genShift .cup i))) v₁ e₁
  simp only [BlockKind.out, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.length_singleton, kindMap, show reChord (genShift .lam (i + 1))
      (i, i + 1) = ((i, i + 3) : Chord) by simp [reChord, genShift, Gen.coarity, Gen.arity]]
    at e₂ v₂
  obtain ⟨e₃, -⟩ := d.act_block (g := .cap) (i := i)
    (K := .merge i (i, i + 3) (i + 1, i + 1 + 1)) ⟨rfl, rfl⟩ ⟨Or.inl rfl, Or.inl rfl⟩
    (s := d.act .lam (i + 1) (d.act .cup i ⟨_, l, x, hv, hr, rfl⟩))
    (by
      rw [d.ends_of_layout e₂]
      simp only [List.length_cons, List.length_map, Gen.arity]
      omega)
    (pre := []) (post := (l.map (reChord (genShift .cup i))).map (reChord (genShift .lam (i + 1))))
    v₂ e₂
  obtain ⟨f₁, -⟩ := d.act_block (g := .lam) (i := i) (K := .lam i) ⟨rfl, rfl⟩ trivial
    (s := ⟨_, l, x, hv, hr, rfl⟩) hi (pre := []) (post := l) (x := x) hv rfl
  rw [e₃, f₁]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [List.map_nil, List.nil_append, BlockKind.out, List.singleton_append, List.map_map]
    congr 1
    · simp only [reChord, joinChord, farEnd, genShift, Gen.coarity, Gen.arity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · refine List.map_congr_left fun u _ => ?_
      simp only [Function.comp_apply, reChord, genShift, Gen.coarity, Gen.arity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · simp only [List.length_nil, kindMap]
    have hl₁ := place_fst (A := A) (k := 0) (insertMap d.unit) (x := x) (by omega)
    rw [show place 1 (insertMap d.integral) (place 0 (insertMap d.unit) x) =
        place (1 + 0) (insertMap d.integral) (place 0 (insertMap d.unit) x) from rfl,
      ← place_behind (insertMap d.integral) (show 1 + 0 + 0 ≤ (place 0 (insertMap d.unit) x).1 by
        omega),
      place_place _ _ (show 0 + 0 ≤ x.1 by omega), place_place _ _ (show 0 + 0 ≤ x.1 by omega),
      behind_insertMap]
    refine congrArg (fun f => place 0 f x) ?_
    simp only [joinMap, Category.assoc, Iso.inv_hom_id_assoc]
    show (d.unit ≫ (powOne X).inv) ≫ (powOne X).hom ≫ (ρ_ X).inv ≫ X ◁ d.integral ≫
      d.merge i (i, i + 3) (i + 1, i + 1 + 1) ≫ (powOne X).inv = d.integral ≫ (powOne X).inv
    rw [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% (L.integral_turn i)]

end OpsData

end HandleCalculus.FreeBP
