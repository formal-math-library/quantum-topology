/-
Checked lists of moves on tables of glued tetrahedra.
-/
import Canon.Lemmas.Links2.Proofs.GluedTetrahedra.Moves
import Canon.Lemmas.Links2.Proofs.GluingMoves.FourMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Bipyramid
import Canon.Lemmas.Topology.TetrahedralGluing.IteratedArching

/-!
# Lists of moves on tables of glued tetrahedra

The proofs check lists of moves on tables of tetrahedra by computation.  A move exchanges two
tetrahedra or the corners of one, or is one of the 1–4, 4–1, 2–3 and 3–2 moves at the first
tetrahedra.  On tables of gluings without ideal corners each of the last four is the official move,
and the lists of moves connect exactly the gluings that are connected under the official moves.

## Main results

* `Published2.Links.GluedTetrahedra.apply_unstar_table_iff`: the 4–1 move.
* `Published2.Links.GluedTetrahedra.isBistellarEquivalent_iff`: lists of moves.
-/

noncomputable section

open Canon.GluedTetrahedra Equiv Published2.GluingMoves
open TetrahedralGluing (Patch isIso_reindex exists_eq_twoBipyramid)

namespace Published2.Links.GluedTetrahedra

/-! ### The moves as computed -/

/-- When starring is allowed, and what results. -/
theorem apply_star_iff {A B : Table} :
    Move.star.apply A = some B ↔ 1 ≤ A.length ∧ starBlock.rebuild A = B := by
  simp [Move.apply, Bool.cond_eq_ite, Block.rebuildFast_eq]

/-- The computation finds a table equal to itself. -/
theorem eqTable_self : ∀ A : Table, eqTable A A = true
  | [] => rfl
  | X :: A => by simp [eqTable, eqTable_self A]

/-- The computation decides whether tables are equal. -/
theorem eqTable_iff {A B : Table} : eqTable A B = true ↔ A = B :=
  ⟨eq_of_eqTable, fun h => h ▸ eqTable_self A⟩

/-- When undoing a starring is allowed, and what results. -/
theorem apply_unstar_iff {A B : Table} :
    Move.unstar.apply A = some B ↔
      unstarBlock.rebuild A = B ∧ 1 ≤ B.length ∧ starBlock.rebuild B = A := by
  simp only [Move.apply, forceTable_eq, Bool.cond_eq_ite, Block.rebuildFast_eq,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_iff,
    eqTable_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

/-- When cutting two tetrahedra into three is allowed, and what results. -/
theorem apply_twoThree_iff {A B : Table} :
    Move.twoThree.apply A = some B ↔ checkPair A = true ∧ twoThreeBlock.rebuild A = B := by
  simp [Move.apply, Bool.cond_eq_ite, Block.rebuildFast_eq]

/-- When undoing this is allowed, and what results. -/
theorem apply_threeTwo_iff {A B : Table} :
    Move.threeTwo.apply A = some B ↔
      threeTwoBlock.rebuild A = B ∧ checkPair B = true ∧ twoThreeBlock.rebuild B = A := by
  simp only [Move.apply, forceTable_eq, Bool.cond_eq_ite, Block.rebuildFast_eq,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, eqTable_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

/-- Outer faces are glued to outer faces exactly when the computation says so. -/
theorem checkClean_iff {B : Block} {A : Table} : B.checkClean A = true ↔ B.IsClean A := by
  refine ⟨B.isClean_of_checkClean, fun h => ?_⟩
  have key : ∀ s < A.length, ∀ c, (B.backFace s c).isSome →
      (bif Nat.ble B.oldSize ((A.getD s default).face c / 256) then true
        else (B.back ((A.getD s default).face c / 256)
          (permOf ((A.getD s default).face c % 256) c)).isSome) = true := fun s hs c hc => by
    have := h.2 s hs c hc
    rw [Block.backFace] at this
    rw [Bool.cond_eq_ite]
    by_cases h₁ : B.oldSize ≤ target A s c
    · rw [if_pos (by rwa [Nat.ble_eq])]
    · rw [if_pos (not_le.1 h₁)] at this
      rwa [if_neg (by rwa [Nat.ble_eq])]
  simp only [Block.checkClean, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
    Bool.or_eq_true, List.mem_range]
  refine ⟨⟨h.1, fun s hs c _ => ?_⟩, fun X hX => ?_⟩
  · by_cases hc : (B.back s c).isSome
    · exact .inr (key s (hs.trans_le h.1) c (by rwa [Block.backFace, if_pos hs]))
    · exact .inl (by simpa using hc)
  · obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hX
    have hA : A.getD (B.oldSize + i) default = A[B.oldSize + i] :=
      (List.getElem_eq_getD default).symm
    have := fun c => key (B.oldSize + i) (by omega) c (by
      rw [Block.backFace, if_neg (by omega)]
      rfl)
    rw [hA] at this
    exact ⟨⟨⟨this 0, this 1⟩, this 2⟩, this 3⟩

variable {τ : Type} {n N : ℕ} (e : τ ≃ Fin n)

/-- The first two tetrahedra can be cut into three, as computed, exactly when they are glued along
their last faces with the corners in order. -/
theorem checkPair_iff {K : TetrahedralGluing (τ ⊕ Fin 2)} {μ : Fin (2 + n) → ℕ} :
    checkPair (table (K.reindex (split e 2)) μ) = true ↔
      K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1 := by
  have hface := ((exists_eq_table_reindex_iff K (split e 2)).1 ⟨μ, rfl⟩).2
  have h0 : ((table (K.reindex (split e 2)) μ).getD 0 default).face 3 = entry 1 id ↔
      K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1 := by
    have := hface (.inr 0, 3)
    rw [show (split e 2 (.inr 0) : ℕ) = 0 from split_inr e 0] at this
    rw [this, ← entry_eq_entry_iff K (split e 2) (x := (.inr 0, 3)) (y := (.inr 1, 3))
      (p := 1) rfl, split_inr]
    exact eq_comm
  have h1 : ((table (K.reindex (split e 2)) μ).getD 1 default).face 3 = entry 0 id ↔
      K.partner (.inr 1, 3) = (.inr 0, 3) ∧ K.vertexMap (.inr 1, 3) = 1 := by
    have := hface (.inr 1, 3)
    rw [show (split e 2 (.inr 1) : ℕ) = 1 from split_inr e 1] at this
    rw [this, ← entry_eq_entry_iff K (split e 2) (x := (.inr 1, 3)) (y := (.inr 0, 3))
      (p := 1) rfl, split_inr]
    exact eq_comm
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq, checkClean_iff, h0, h1]
  refine ⟨fun h => h.1.2, fun h => ⟨⟨⟨?_, fun s hs c hc => ?_⟩, h⟩, ?_, ?_⟩⟩
  · rw [length_table]
    exact Nat.le_add_right _ _
  · rw [length_table] at hs
    obtain ⟨x, hx⟩ := (split e 2).surjective ⟨s, hs⟩
    obtain rfl : (split e 2 x : ℕ) = s := congrArg Fin.val hx
    rw [target_table, across_table]
    have hf : IsOuter (x, c) := by
      obtain t | i := x
      · simp [IsOuter]
      · rintro - rfl
        rw [Block.backFace, if_pos (by rw [split_inr]; exact i.isLt)] at hc
        exact absurd hc (by simp [twoThreeBlock])
    have := backFace_twoThree e (isOuter_partner h.1 hf)
    rw [← K.vertexMap_self] at this
    simp [TetrahedralGluing.reindex, this]
  · rw [← h.1, K.partner_partner]
  · have := K.vertexMap_partner (.inr 0, 3)
    rwa [h.1, h.2, inv_one] at this

/-! ### Renumberings -/

/-- No row of this table has an ideal corner. -/
theorem ideal_getD_table_zero (g : TetrahedralGluing (Fin N)) (i : ℕ) :
    ((table g 0).getD i default).ideal = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (table g 0)[i]? with
  | none => rfl
  | some X => exact ideal_table_zero g X (List.mem_of_getElem? h)

/-- The value of an exchange of two numbers. -/
theorem val_swap (i j x : Fin N) :
    (swap i j x : ℕ) = if (x : ℕ) = i then (j : ℕ) else if (x : ℕ) = j then i else x := by
  simp only [swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- Exchanging two rows of the table of a gluing exchanges the two tetrahedra. -/
theorem exchange_table (g : TetrahedralGluing (Fin N)) (i j : Fin N) :
    exchange (table g 0) i j = table (g.relabel (swap i j) 1) 0 := by
  have hl : (exchange (table g 0) i j).length = N := by simp [exchange]
  refine eq_table_zero ((exists_eq_table_iff_face _).2 ⟨hl, fun x a => ?_⟩) ?_
  · obtain ⟨y, rfl⟩ := (swap i j).surjective x
    have hget : (exchange (table g 0) i j).getD (swap i j y : ℕ) default = mapEntries
        (fun u f => entry (if u = i then j else if u = j then i else u) f)
          ((table g 0).getD y default) := by
      have hi := i.isLt
      have hj := j.isLt
      have hy := y.isLt
      rw [val_swap]
      simp only [exchange, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set,
        List.length_set, length_table]
      split_ifs <;> simp_all
    rw [hget, mapEntries, Cell.face_mk']
    change entry (if target (table g 0) y a = i then j else if target (table g 0) y a = j then i
      else target (table g 0) y a) (across (table g 0) y a) = _
    rw [target_table, across_table, ← val_swap]
    simp [TetrahedralGluing.relabel]
  · intro X hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
    rcases List.mem_or_eq_of_mem_set hY with hY | rfl
    · rcases List.mem_or_eq_of_mem_set hY with hY | rfl
      · exact ideal_table_zero g Y hY
      · exact ideal_getD_table_zero g j
    · exact ideal_getD_table_zero g i

/-- The entries after moving the corners of the tetrahedron `i`. -/
theorem face_twist {A : Table} {i x : ℕ} (hi : i < A.length) (hx : x < A.length)
    (ρ : Perm (Fin 4)) (b : Fin 4) :
    ((twist A i ρ ρ.symm).getD x default).face (if x = i then ρ b else b) =
      entry (target A x b) ((if target A x b = i then ρ else 1 : Perm (Fin 4)) ∘ across A x b ∘
        (if x = i then ρ.symm else 1 : Perm (Fin 4))) := by
  have hm : ∀ a, (mapEntries (fun u f => entry u (if u = i then ρ ∘ f else f))
      (A.getD x default)).face a = entry (target A x a)
        ((if target A x a = i then ρ else 1 : Perm (Fin 4)) ∘ across A x a) := fun a => by
    rw [mapEntries, Cell.face_mk']
    change entry (target A x a) (if target A x a = i then ρ ∘ across A x a else across A x a) = _
    split_ifs <;> rfl
  by_cases h : x = i
  · subst h
    let X := mapEntries (fun u f => entry u (if u = x then ρ ∘ f else f)) (A.getD x default)
    have hget : ∀ c, ((twist A x ρ ρ.symm).getD x default).face c =
        entry (X.face (ρ.symm c) / 256) (permOf (X.face (ρ.symm c) % 256) ∘ ρ.symm) := fun c => by
      rw [List.getD_eq_getElem?_getD, twist, List.getElem?_set_self (by simpa using hx),
        Option.getD_some, Cell.face_mk']
    have hp : ∀ u f, permOf (entry u f % 256) = f := fun u f => by
      rw [entry, encode_mod, permOf_encode]
    rw [hget, if_pos rfl, if_pos rfl, symm_apply_apply, hm, hp,
      show ∀ u f, entry u f / 256 = u from encode_div]
    rfl
  · have hget : (twist A i ρ ρ.symm).getD x default =
        mapEntries (fun u f => entry u (if u = i then ρ ∘ f else f)) (A.getD x default) := by
      simp only [twist, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_ne (Ne.symm h), List.getElem?_map, List.getElem?_eq_getElem hx]
      rfl
    rw [hget, if_neg h, if_neg h, hm]
    rfl

/-- Moving the corners of one row of the table of a gluing relabels the vertices of this
tetrahedron. -/
theorem twist_table (g : TetrahedralGluing (Fin N)) (i : Fin N) (ρ : Perm (Fin 4)) :
    twist (table g 0) i ρ ρ.symm =
      table (g.relabel (Equiv.refl _) fun x => if x = i then ρ else 1) 0 := by
  have hl : (twist (table g 0) i ρ ρ.symm).length = N := by simp [twist]
  refine eq_table_zero ((exists_eq_table_iff_face _).2 ⟨hl, fun x a => ?_⟩) fun X hX => ?_
  · obtain ⟨b, rfl⟩ := (if x = i then ρ else 1 : Perm (Fin 4)).surjective a
    have h := face_twist (A := table g 0) (i := i) (x := x) (by simp) (by simp) ρ b
    rw [target_table, across_table] at h
    simp only [← Fin.ext_iff] at h
    have hrel : ∀ (π : Fin N → Perm (Fin 4)) (f : Fin N × Fin 4),
        ((g.relabel (Equiv.refl _) π).partner (f.1, π f.1 f.2)).1 = (g.partner f).1 ∧
          (g.relabel (Equiv.refl _) π).vertexMap (f.1, π f.1 f.2) =
            π (g.partner f).1 * g.vertexMap f * (π f.1)⁻¹ := fun π f => by
      simp [TetrahedralGluing.relabel]
    obtain ⟨h₁, h₂⟩ := hrel (fun x => if x = i then ρ else 1) (x, b)
    rw [h₁, h₂]
    convert h using 2
    · split_ifs <;> rfl
    · simp only [Perm.coe_mul, Function.comp_assoc]
      split_ifs <;> rfl
  · obtain hX | rfl := List.mem_or_eq_of_mem_set hX
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
      exact ideal_table_zero g Y hY
    · simp only [mapEntries, Cell.ideal_mk', ideal_getD_table_zero, Nat.zero_testBit]
      rfl

/-! ### Single moves -/

/-- Numbering the tetrahedra anew and back. -/
theorem eq_reindex_symm {σ : Type} (g : TetrahedralGluing (Fin N)) (e : σ ≃ Fin N) :
    g = (g.reindex e.symm).reindex e :=
  Patch.gluing_ext (fun f => by simp [TetrahedralGluing.reindex])
    fun f => by simp [TetrahedralGluing.reindex]

/-- Every tetrahedron can be starred. -/
theorem exists_isStarring (K : TetrahedralGluing (τ ⊕ Unit)) :
    ∃ L : TetrahedralGluing (τ ⊕ Fin 4), IsStarring K L := by
  obtain ⟨C, hC⟩ := Patch.tetrahedron.exists_eq_assemble
    (K.relabel (GluingMoves.single τ).symm 1) fun i g hi => by simp [Patch.tetrahedron] at hi
  have hK : K = (Patch.tetrahedron.assemble C).relabel (GluingMoves.single τ) 1 := by
    rw [← hC, TetrahedralGluing.relabel_relabel]
    exact Patch.gluing_ext (fun f => by simp [TetrahedralGluing.relabel]) fun f => by
      simp [TetrahedralGluing.relabel]
  exact ⟨_, hK ▸ GluingMoves.isStarring_assemble C⟩

/-- Four tetrahedra glued as the cones over the faces of a tetrahedron arise by starring one. -/
theorem exists_isStarring_of_cones (L : TetrahedralGluing (τ ⊕ Fin 4))
    (h : ∀ k l : Fin 4, k ≠ l → L.partner (.inr k, l) = (.inr l, k) ∧
      L.vertexMap (.inr k, l) = swap k l) :
    ∃ K : TetrahedralGluing (τ ⊕ Unit), IsStarring K L := by
  obtain ⟨C, rfl⟩ := Patch.coneTetrahedra.exists_eq_assemble L fun i g hi => by
    obtain ⟨a, c⟩ := i
    have hac : a ≠ c := fun e => by simp [Patch.coneTetrahedra, e] at hi
    simp only [Patch.coneTetrahedra, hac.symm, if_false, Sum.inl.injEq] at hi
    subst hi
    exact ⟨(h a c hac).1, (h a c hac).2.trans (by simp [Patch.coneTetrahedra, hac.symm])⟩
  exact ⟨_, GluingMoves.isStarring_assemble C⟩

/-- Three tetrahedra glued round an edge arise by a 2–3 move. -/
theorem exists_isMove23_of_axis (L : TetrahedralGluing (τ ⊕ Fin 3))
    (h : ∀ k l : Fin 3, k ≠ l → L.partner (.inr k, l.castSucc) = (.inr l, k.castSucc) ∧
      L.vertexMap (.inr k, l.castSucc) = swap k.castSucc l.castSucc) :
    ∃ K : TetrahedralGluing (τ ⊕ Fin 2), K.IsMove23 L := by
  obtain ⟨C, rfl⟩ := Patch.threeBipyramid.exists_eq_assemble L fun i g hi => by
    have key : ∀ i g, Patch.threeBipyramid.partner (.inl i) = .inl g →
        ∃ k l : Fin 3, k ≠ l ∧ i = (k, l.castSucc) ∧ g = (l, k.castSucc) ∧
          Patch.threeBipyramid.map (.inl i) = swap k.castSucc l.castSucc := by
      decide +kernel
    obtain ⟨k, l, hkl, rfl, rfl, hm⟩ := key i g hi
    exact ⟨(h k l hkl).1, (h k l hkl).2.trans hm.symm⟩
  exact ⟨_, Patch.isMove23_bipyramid C⟩

/-- The inverse of a map of the corners is found by the computation. -/
theorem invOf_perm (ρ : Perm (Fin 4)) : invOf ρ = ρ.symm := by
  funext b
  revert ρ b
  decide +kernel

/-- Starring the first tetrahedron is the official 1–4 move. -/
theorem apply_star_table_iff {K : TetrahedralGluing (τ ⊕ Unit)}
    {L : TetrahedralGluing (τ ⊕ Fin 4)} :
    Move.star.apply (table (K.reindex (splitUnit e)) 0) = some (table (L.reindex (split e 4)) 0) ↔
      IsStarring K L := by
  rw [apply_star_iff, isStarring_iff e K L 0, length_table, and_iff_right (Nat.le_add_right _ _)]
  exact ⟨fun h => ⟨0, h⟩, fun h => eq_table_zero h
    (ideal_rebuild_eq_zero (ideal_table_zero _) (ideal_star (ideal_table_zero _)))⟩

/-- **The 4–1 move.**  Undoing a starring at the first four tetrahedra is the official 1–4 move read
backwards. -/
theorem apply_unstar_table_iff {K : TetrahedralGluing (τ ⊕ Unit)}
    {L : TetrahedralGluing (τ ⊕ Fin 4)} :
    Move.unstar.apply (table (L.reindex (split e 4)) 0) = some (table (K.reindex (splitUnit e)) 0) ↔
      IsStarring K L := by
  rw [apply_unstar_iff, ← apply_star_iff, apply_star_table_iff]
  exact ⟨fun h => h.2, fun h => ⟨eq_table_zero (rebuild_unstarBlock e h 0)
    (ideal_rebuild_eq_zero (ideal_table_zero _) (ideal_unstar (ideal_table_zero _))), h⟩⟩

/-- Cutting the first two tetrahedra into three is the official 2–3 move. -/
theorem apply_twoThree_table_iff {K : TetrahedralGluing (τ ⊕ Fin 2)}
    {L : TetrahedralGluing (τ ⊕ Fin 3)} :
    Move.twoThree.apply (table (K.reindex (split e 2)) 0) = some (table (L.reindex (split e 3)) 0) ↔
      K.IsMove23 L := by
  rw [apply_twoThree_iff, isMove23_iff e K L 0, checkPair_iff]
  exact and_congr_right fun _ => ⟨fun h => ⟨0, h⟩, fun h => eq_table_zero h
    (ideal_rebuild_eq_zero (ideal_table_zero _) (ideal_twoThree (ideal_table_zero _)))⟩

/-- Undoing the cutting of two tetrahedra into three is the official 2–3 move read backwards. -/
theorem apply_threeTwo_table_iff {K : TetrahedralGluing (τ ⊕ Fin 2)}
    {L : TetrahedralGluing (τ ⊕ Fin 3)} :
    Move.threeTwo.apply (table (L.reindex (split e 3)) 0) = some (table (K.reindex (split e 2)) 0) ↔
      K.IsMove23 L := by
  rw [apply_threeTwo_iff, ← apply_twoThree_iff, apply_twoThree_table_iff]
  exact ⟨fun h => h.2, fun h => ⟨eq_table_zero (rebuild_threeTwoBlock e h 0)
    (ideal_rebuild_eq_zero (ideal_table_zero _) (ideal_threeTwo (ideal_table_zero _))), h⟩⟩

/-- A move of the proofs leads from the table of a gluing to that of an isomorphic gluing, or of one
that differs from it by an official bistellar move. -/
theorem exists_eq_table_of_apply {m : Move} {g : TetrahedralGluing (Fin N)} {B : Table}
    (h : m.apply (table g 0) = some B) :
    ∃ (N' : ℕ) (g' : TetrahedralGluing (Fin N')), B = table g' 0 ∧
      (g.IsIso g' ∨ IsBistellarMove g g') := by
  cases m with
  | exchange i j =>
    simp only [Move.apply, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, decide_eq_true_iff, length_table, exchangeFast_eq] at h
    obtain ⟨⟨hi, hj⟩, rfl⟩ := h
    exact ⟨N, _, exchange_table g ⟨i, hi⟩ ⟨j, hj⟩, .inl (g.isIso_relabel _ _)⟩
  | twist i c =>
    simp only [Move.apply, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, decide_eq_true_iff, length_table, twistFast_eq] at h
    obtain ⟨⟨hi, hc⟩, rfl⟩ := h
    exact ⟨N, _, twist_table g ⟨i, hi⟩
      ⟨permOf c, invOf (permOf c), fun b => (hc b).1, fun b => (hc b).2⟩,
      .inl (g.isIso_relabel _ _)⟩
  | star =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((apply_star_iff.1 h).1.trans_eq (length_table g 0))
    rw [eq_reindex_symm g (splitUnit (.refl (Fin n)))] at h ⊢
    obtain ⟨L, hL⟩ := exists_isStarring (g.reindex (splitUnit (.refl (Fin n))).symm)
    exact ⟨_, _, Option.some_injective _ (h.symm.trans ((apply_star_table_iff _).2 hL)),
      .inr (.inl ⟨_, _, _, hL, (isIso_reindex _ _).symm, (isIso_reindex _ _).symm⟩)⟩
  | unstar =>
    have hs := (apply_unstar_iff.1 h).2.2
    have hl := (congrArg List.length hs).trans (length_table g 0)
    obtain ⟨n, rfl⟩ : ∃ n, N = 4 + n := ⟨B.length - 1, by
      rw [← hl, Block.length_rebuild]
      exact Nat.add_comm _ _⟩
    rw [eq_reindex_symm g (split (.refl (Fin n)) 4)] at h hs ⊢
    obtain ⟨K, hK⟩ := exists_isStarring_of_cones (g.reindex (split (.refl (Fin n)) 4).symm)
      fun k l hkl =>
        (face_rebuild_iff hl _ (split _ 4) (swap_apply_right k l) (newEntry_star_inner _ B hkl)).1
          (((exists_eq_table_reindex_iff _ _).1 ⟨0, hs⟩).2 (.inr k, l))
    exact ⟨_, _, Option.some_injective _ (h.symm.trans ((apply_unstar_table_iff _).2 hK)),
      .inr (.inr (.inl ⟨_, _, _, hK, (isIso_reindex _ _).symm, (isIso_reindex _ _).symm⟩))⟩
  | twoThree =>
    have hp := (apply_twoThree_iff.1 h).1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le
      ((isPyramidPair_of_checkPair hp).2.1.trans_eq (length_table g 0))
    rw [eq_reindex_symm g (split (.refl (Fin n)) 2)] at h hp ⊢
    have hK := (checkPair_iff _).1 hp
    obtain ⟨C, hC⟩ := exists_eq_twoBipyramid hK.1 hK.2
    have hL := Patch.isMove23_bipyramid C
    rw [← hC] at hL
    exact ⟨_, _, Option.some_injective _ (h.symm.trans ((apply_twoThree_table_iff _).2 hL)),
      .inr (.inr (.inr (.inl ⟨_, _, _, hL, (isIso_reindex _ _).symm, (isIso_reindex _ _).symm⟩)))⟩
  | threeTwo =>
    have hs := (apply_threeTwo_iff.1 h).2.2
    have hl := (congrArg List.length hs).trans (length_table g 0)
    obtain ⟨n, rfl⟩ : ∃ n, N = 3 + n := ⟨B.length - 2, by
      rw [← hl, Block.length_rebuild]
      exact Nat.add_comm _ _⟩
    rw [eq_reindex_symm g (split (.refl (Fin n)) 3)] at h hs ⊢
    obtain ⟨K, hK⟩ := exists_isMove23_of_axis (g.reindex (split (.refl (Fin n)) 3).symm)
      fun k l hkl =>
        (face_rebuild_iff hl _ (split _ 3) (swap_apply_right _ _)
          (newEntry_twoThree_inner _ B hkl)).1
          (((exists_eq_table_reindex_iff _ _).1 ⟨0, hs⟩).2 (.inr k, l.castSucc))
    exact ⟨_, _, Option.some_injective _ (h.symm.trans ((apply_threeTwo_table_iff _).2 hK)),
      .inr (.inr (.inr (.inr ⟨_, _, _, hK, (isIso_reindex _ _).symm, (isIso_reindex _ _).symm⟩)))⟩

/-! ### Lists of moves -/

/-- The empty list leads from a table to itself. -/
theorem checkMoves_nil_iff {A B : Table} : checkMoves [] A B = true ↔ A = B := eqTable_iff

/-- A list of moves does its first move and then the others. -/
theorem checkMoves_cons_iff {m : Move} {ms : List Move} {A B : Table} :
    checkMoves (m :: ms) A B = true ↔ ∃ A', m.apply A = some A' ∧ checkMoves ms A' B = true := by
  rw [checkMoves]
  cases m.apply A with
  | none => simp
  | some A' => simp [forceTable_eq]

/-- A checked list of moves leads from the one table to the other. -/
def Reaches (A B : Table) : Prop := ∃ ms, checkMoves ms A B = true

/-- Every table is reached from itself. -/
theorem Reaches.refl (A : Table) : Reaches A A := ⟨[], checkMoves_nil_iff.2 rfl⟩

/-- Lists of moves can be done one after the other. -/
theorem Reaches.trans {A B C : Table} : Reaches A B → Reaches B C → Reaches A C := by
  rintro ⟨ms, h⟩ hC
  induction ms generalizing A with
  | nil => exact checkMoves_nil_iff.1 h ▸ hC
  | cons m ms ih =>
    obtain ⟨A', hA', h⟩ := checkMoves_cons_iff.1 h
    obtain ⟨ms', h'⟩ := ih h
    exact ⟨m :: ms', checkMoves_cons_iff.2 ⟨A', hA', h'⟩⟩

/-- A single move is a list of moves. -/
theorem Reaches.of_apply {m : Move} {A B : Table} (h : m.apply A = some B) : Reaches A B :=
  ⟨[m], checkMoves_cons_iff.2 ⟨B, h, checkMoves_nil_iff.2 rfl⟩⟩

/-- Exchanging two tetrahedra is a move. -/
theorem reaches_swap (g : TetrahedralGluing (Fin N)) (i j : Fin N) :
    Reaches (table g 0) (table (g.relabel (swap i j) 1) 0) :=
  .of_apply (m := .exchange i j) (by simp [Move.apply, exchangeFast_eq, exchange_table])

/-- Relabelling the vertices of one tetrahedron is a move. -/
theorem reaches_twist (g : TetrahedralGluing (Fin N)) (i : Fin N) (ρ : Perm (Fin 4)) :
    Reaches (table g 0) (table (g.relabel (.refl _) fun x => if x = i then ρ else 1) 0) :=
  .of_apply (m := .twist i (encode ρ)) (by
    simp [Move.apply, twistFast_eq, invOf_perm, twist_table])

/-- Exchanges of tetrahedra and relabellings of their vertices lead from a gluing to every
isomorphic one. -/
theorem reaches_of_isIso {N' : ℕ} {g : TetrahedralGluing (Fin N)} {g' : TetrahedralGluing (Fin N')}
    (h : g.IsIso g') : Reaches (table g 0) (table g' 0) := by
  obtain ⟨e, π, rfl⟩ := h.exists_relabel_eq
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  have hone : ∀ g : TetrahedralGluing (Fin N), g.relabel (.refl _) 1 = g := fun g =>
    Patch.gluing_ext (fun f => by simp [TetrahedralGluing.relabel]) fun f => by
      simp [TetrahedralGluing.relabel]
  have exch : ∀ (g : TetrahedralGluing (Fin N)) (e : Perm (Fin N)),
      Reaches (table g 0) (table (g.relabel e 1) 0) := by
    intro g e
    induction e using Perm.swap_induction_on with
    | one => exact (congrArg (table · 0) (hone g)) ▸ .refl _
    | swap_mul f i j hij ih =>
      refine ih.trans ?_
      have := reaches_swap (g.relabel f 1) i j
      rwa [TetrahedralGluing.relabel_relabel] at this
  have tw : ∀ (g : TetrahedralGluing (Fin N)) (s : Finset (Fin N)),
      Reaches (table g 0) (table (g.relabel (.refl _) fun x => if x ∈ s then π x else 1) 0) := by
    intro g s
    induction s using Finset.induction_on with
    | empty => exact (congrArg (table · 0) (hone g)) ▸ .refl _
    | insert i s hi ih =>
      refine ih.trans ?_
      have := reaches_twist (g.relabel (.refl _) fun x => if x ∈ s then π x else 1) i (π i)
      have hπ : (fun x => if x ∈ insert i s then π x else 1) =
          fun x => (if x = i then π i else 1) * if x ∈ s then π x else 1 := funext fun x => by
        by_cases hx : x = i
        · simp [hx, hi]
        · simp [hx]
      rw [TetrahedralGluing.relabel_relabel] at this
      rw [hπ]
      exact this
  have hπ : π = fun x => 1 * if x ∈ Finset.univ then π x else 1 := funext fun x => by simp
  have := (tw g Finset.univ).trans (exch _ e)
  rw [TetrahedralGluing.relabel_relabel] at this
  rw [hπ]
  exact this

/-- A finite gluing that differs from another by an official bistellar move is numbered so that
moves of the proofs lead to the other. -/
theorem exists_reaches_of_isBistellarMove {σ σ' : Type} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (h : IsBistellarMove K L) {g' : TetrahedralGluing (Fin N)}
    (hg' : L.IsIso g') : ∃ (M : ℕ) (g : TetrahedralGluing (Fin M)), K.IsIso g ∧
      Reaches (table g 0) (table g' 0) := by
  have fin : ∀ {τ α : Type} {L₀ : TetrahedralGluing (τ ⊕ α)}, L.IsIso L₀ →
      ∃ n, Nonempty (τ ≃ Fin n) := fun {τ α _} h => by
    obtain ⟨e, -⟩ := h.symm.trans hg'
    have : Finite (τ ⊕ α) := Finite.of_equiv _ e.symm
    have : Finite τ := Finite.sum_left α
    exact Finite.exists_equiv_fin τ
  have iso : ∀ {σ₀ : Type} {L₀ : TetrahedralGluing σ₀} {M : ℕ} (e : σ₀ ≃ Fin M), L.IsIso L₀ →
      Reaches (table (L₀.reindex e) 0) (table g' 0) := fun e hL =>
    reaches_of_isIso ((isIso_reindex _ e).symm.trans (hL.symm.trans hg'))
  rcases h with ⟨τ, K₀, L₀, h, hK, hL⟩ | ⟨τ, L₀, K₀, h, hL, hK⟩ | ⟨τ, K₀, L₀, h, hK, hL⟩ |
    ⟨τ, L₀, K₀, h, hL, hK⟩
  all_goals obtain ⟨n, ⟨e⟩⟩ := fin hL
  · exact ⟨_, _, hK.trans (K₀.isIso_reindex _),
      (Reaches.of_apply ((apply_star_table_iff e).2 h)).trans (iso _ hL)⟩
  · exact ⟨_, _, hK.trans (K₀.isIso_reindex _),
      (Reaches.of_apply ((apply_unstar_table_iff e).2 h)).trans (iso _ hL)⟩
  · exact ⟨_, _, hK.trans (K₀.isIso_reindex _),
      (Reaches.of_apply ((apply_twoThree_table_iff e).2 h)).trans (iso _ hL)⟩
  · exact ⟨_, _, hK.trans (K₀.isIso_reindex _),
      (Reaches.of_apply ((apply_threeTwo_table_iff e).2 h)).trans (iso _ hL)⟩

/-- A gluing is determined by its table. -/
theorem isIso_of_table_eq {N' : ℕ} {g : TetrahedralGluing (Fin N)} {g' : TetrahedralGluing (Fin N')}
    (h : table g 0 = table g' 0) : g.IsIso g' := by
  obtain rfl : N = N' := by simpa using congrArg List.length h
  have key : ∀ x : Fin N × Fin 4, (g.partner x).1 = (g'.partner x).1 ∧
      g.vertexMap x = g'.vertexMap x := fun x => by
    have h₁ := ((exists_eq_table_iff_face g).1 ⟨0, rfl⟩).2 x.1 x.2
    have h₂ := ((exists_eq_table_iff_face g').1 ⟨0, h⟩).2 x.1 x.2
    obtain ⟨h, h'⟩ := entry_inj.1 (h₁.symm.trans h₂)
    exact ⟨Fin.ext h, DFunLike.coe_injective h'⟩
  obtain rfl : g = g' := Patch.gluing_ext (fun x => Prod.ext (key x).1 (by
    rw [← g.vertexMap_self, ← g'.vertexMap_self, (key x).2])) fun x => (key x).2
  exact .refl g

/-- **Moves on gluings.**  Two gluings of finitely many tetrahedra are connected under the official
1–4, 2–3, 3–2 and 4–1 moves exactly when a checked list of moves of the proofs leads from the table
of the one to that of the other. -/
theorem isBistellarEquivalent_iff {N' : ℕ} (g : TetrahedralGluing (Fin N))
    (g' : TetrahedralGluing (Fin N')) :
    IsBistellarEquivalent g g' ↔ ∃ ms, checkMoves ms (table g 0) (table g' 0) = true := by
  constructor
  · have key : ∀ X : Σ σ : Type, TetrahedralGluing σ, Relation.ReflTransGen
        (fun P Q : Σ σ : Type, TetrahedralGluing σ => P.2.IsIso Q.2 ∨ IsBistellarMove P.2 Q.2)
          ⟨Fin N, g⟩ X → ∀ (M : ℕ) (g₁ : TetrahedralGluing (Fin M)), X.2.IsIso g₁ →
            Reaches (table g 0) (table g₁ 0) := by
      intro X hX
      induction hX with
      | refl => exact fun M g₁ h => reaches_of_isIso h
      | tail _ hbc ih =>
        intro M g₁ hg₁
        rcases hbc with hbc | hbc
        · exact ih M g₁ (hbc.trans hg₁)
        · obtain ⟨M', g₂, h₂, hr⟩ := exists_reaches_of_isBistellarMove hbc hg₁
          exact (ih M' g₂ h₂).trans hr
    exact fun h => key _ h N' g' (.refl g')
  · rintro ⟨ms, h⟩
    induction ms generalizing N g with
    | nil => exact .single (.inl (isIso_of_table_eq (checkMoves_nil_iff.1 h)))
    | cons m ms ih =>
      obtain ⟨A, hA, h⟩ := checkMoves_cons_iff.1 h
      obtain ⟨M, g₁, rfl, hg⟩ := exists_eq_table_of_apply hA
      exact .head hg (ih g₁ h)

end Published2.Links.GluedTetrahedra

end
