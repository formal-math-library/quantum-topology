/-
A turnback on its way round a component, seen at the level of the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutStates
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# A turnback round a component, with a middle stage at the mark

The configurations are cut at the level of the mark.  A turnback starts there above the middle
stage along the component, runs through the points of the component in order and ends below the
middle stage; at a point of that level it is first before and then after the cut.  Two parallels
more come out of the middle stage at the mark.

## Main definitions

* `FoamCat.TangleMarking.turnBelow`, `FoamCat.TangleMarking.turnAbove`: the words at the cut.
* `FoamCat.TangleMarking.midBelow`, `FoamCat.TangleMarking.midAbove`: the multiplicities there.
* `FoamCat.IsPassState`: the states of the way.

## Main results

* `FoamCat.exists_pointSegments`: the segments at a point between two layers.
* `FoamCat.TangleMarking.pathPoint_multiplicities`: the multiplicities at a point of a component.
* `FoamCat.TangleMarking.isCutConfig_pass`: the states are cut configurations.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- **The segments at a point between two layers**, one in each, with the multiplicities they
give to the point. -/
theorem exists_pointSegments {ls : List (TangleLayer r)}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) {j : ℕ} (hj : j + 1 < ls.length) {P : ℕ} {x : TangleStrand r}
    (hx : (levelWord u ls (j + 1))[P]? = some x) :
    ∃ (t t' : ℕ) (σ σ' : Segment r), segmentAt ls (j, t) = some σ ∧
      segmentAt ls (j + 1, t') = some σ' ∧ σ.strand.1 = x.1 ∧ σ'.strand.1 = x.1 ∧
      (σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) ∧
      (σ'.tail = (j + 1, P) ∨ σ'.head = (j + 1, P)) ∧
      (σ.head = (j + 1, P) ↔ x.2 = true) ∧ (σ'.tail = (j + 1, P) ↔ x.2 = true) ∧
      ∀ (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ),
        (belowMultiplicities u ls base ν (j + 1))[P]? = some (ν (j, t)) ∧
          (aboveMultiplicities u ls base ν (j + 1))[P]? = some (ν (j + 1, t')) := by
  have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
  have hl' := List.getElem?_eq_getElem hj
  have hP : P < (levelWord u ls (j + 1)).length := (List.getElem?_eq_some_iff.1 hx).1
  have e : (topSlots ls[j]).length = (levelWord u ls (j + 1)).length := by
    simpa [levelWord, hl] using congrArg List.length (map_topSlots ls[j] j)
  have e' : (bottomSlots ls[j + 1]).length = (levelWord u ls (j + 1)).length := by
    rw [(levelWord_eq hp).1 (j + 1) _ hl']
    simpa using congrArg List.length (map_bottomSlots ls[j + 1] (j + 1))
  have ht := List.getElem?_eq_getElem (show P < (topSlots ls[j]).length by omega)
  have ht' := List.getElem?_eq_getElem (show P < (bottomSlots ls[j + 1]).length by omega)
  obtain ⟨σ, hσ⟩ := exists_segment_of_slot (map_topSlots ls[j] j) (List.mem_of_getElem? ht)
  obtain ⟨σ', hσ'⟩ := exists_segment_of_slot (map_bottomSlots ls[j + 1] (j + 1))
    (List.mem_of_getElem? ht')
  have hend := ((isEnd_layerSegments hσ).1 (j + 1, P)).2 (Or.inr ⟨rfl, ht⟩)
  have hend' := ((isEnd_layerSegments hσ').1 (j + 1, P)).2 (Or.inl ⟨rfl, ht'⟩)
  have g := segmentAt_eq_some (s := (j, (topSlots ls[j])[P])).2 ⟨_, hl, hσ⟩
  have g' := segmentAt_eq_some (s := (j + 1, (bottomSlots ls[j + 1])[P])).2 ⟨_, hl', hσ'⟩
  have s₁ := Option.some.inj (hx.symm.trans (strand_of_end hp g hend))
  have s₂ := Option.some.inj (hx.symm.trans (strand_of_end hp g' hend'))
  rw [if_neg (show j + 1 ≠ j by omega)] at s₁
  rw [if_pos rfl] at s₂
  refine ⟨_, _, σ, σ', g, g', (congrArg Prod.fst s₁).symm, (congrArg Prod.fst s₂).symm, hend,
    hend', ?_, ?_, fun base ν => ⟨?_, ?_⟩⟩
  · rw [congrArg Prod.snd s₁]
    simp
  · rw [congrArg Prod.snd s₂]
    simp
  · simp [belowMultiplicities, hl, ht]
  · simp [aboveMultiplicities, hl', ht']

/-- The states of the way round `L` segments: after `x` of them the turnback is before the point
`x` along the component, or after it if `e`. -/
def IsPassState (L x : ℕ) (e : Bool) : Prop :=
  if e then x < L else 1 ≤ x ∧ x ≤ L

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) (a x : ℕ)
  (e : Bool)

/-- Whether the strand at a point runs upwards. -/
def runsUp (_ : TangleMarking T) (Q : ℕ × ℕ) : Bool :=
  ((levelWord u T.layers Q.1)[Q.2]?).elim true Prod.snd

/-- The words below the cut: the turnback at its point, where it is before the cut. -/
def turnBelow (Q : ℕ × ℕ) : List PlanarPiece :=
  if Q = M.pathPoint i x ∧ (Q.1 = (M.point i).1 → M.runsUp Q ≠ e) then [.cap a] else []

/-- The words above the cut. -/
def turnAbove (Q : ℕ × ℕ) : List PlanarPiece :=
  if Q = M.pathPoint i x ∧ (Q.1 = (M.point i).1 → M.runsUp Q = e) then [.cap a] else []

/-- The parallels at the cut away from the mark: two more at the points already passed. -/
def midMultiplicity (Q : ℕ × ℕ) (c : Option (Fin r)) : ℕ :=
  cableBase m c +
    if Q ∈ (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint i) then 2 else 0

/-- The multiplicities below the middle stage. -/
def midBelow : List ℕ :=
  (levelWord u T.layers (M.point i).1).mapIdx fun P y =>
    M.midMultiplicity m i x e ((M.point i).1, P) y.1 +
      if P = (M.point i).2 ∧ y.2 = false then 2 else 0

/-- The multiplicities above the middle stage. -/
def midAbove : List ℕ :=
  (levelWord u T.layers (M.point i).1).mapIdx fun P y =>
    M.midMultiplicity m i x e ((M.point i).1, P) y.1 +
      if P = (M.point i).2 ∧ y.2 = true then 2 else 0

/-- **The multiplicities at a point of a component between two layers.** -/
theorem pathPoint_multiplicities {j P y w : ℕ} (hj : j + 1 < T.layers.length)
    (hy : y < (M.path i).length) (hw : w < (M.path i).length)
    (hwy : y = w + 1 ∨ w + 1 = (M.path i).length ∧ y = 0) (hQ : M.pathPoint i y = (j + 1, P))
    (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ) :
    ∃ up : Bool, (levelWord u T.layers (j + 1))[P]? = some (some i, up) ∧
      (belowMultiplicities u T.layers base ν (j + 1))[P]? =
        some (ν (if up then (M.path i)[w] else (M.path i)[y])) ∧
      (aboveMultiplicities u T.layers base ν (j + 1))[P]? =
        some (ν (if up then (M.path i)[y] else (M.path i)[w])) := by
  obtain ⟨ρ, hρ, cρ, tρ, -⟩ := M.exists_pathSegment i hy
  obtain ⟨up, hs⟩ : ∃ up, (levelWord u T.layers (j + 1))[P]? = some (some i, up) :=
    ⟨_, (strand_of_end T.isPath hρ (Q := (j + 1, P)) (Or.inl (tρ.trans hQ))).trans (by rw [cρ])⟩
  obtain ⟨t, t', σ, σ', g, g', c₁, c₂, hend, hend', hu, hu', hν⟩ :=
    exists_pointSegments T.isPath hj hs
  simp only at c₁ c₂
  obtain ⟨p, hp, ep⟩ := List.getElem_of_mem ((M.isCircuit i).2 _ σ g c₁)
  obtain ⟨p', hp', ep'⟩ := List.getElem_of_mem ((M.isCircuit i).2 _ σ' g' c₂)
  obtain ⟨τ, hτ, -, tτ, dτ⟩ := M.exists_pathSegment i hp
  obtain ⟨τ', hτ', -, tτ', dτ'⟩ := M.exists_pathSegment i hp'
  rw [ep, g] at hτ
  rw [ep', g'] at hτ'
  obtain rfl := Option.some.inj hτ
  obtain rfl := Option.some.inj hτ'
  have atY : ∀ {q : ℕ}, q < (M.path i).length → M.pathPoint i q = (j + 1, P) → q = y :=
    fun hq h => (M.pathPoint_inj i hq hy (h.trans hQ.symm)).2
  have atW : ∀ {q : ℕ}, q < (M.path i).length → M.pathPoint i (q + 1) = (j + 1, P) → q = w := by
    intro q hq h
    rcases Nat.lt_or_ge (q + 1) (M.path i).length with hlt | hge
    · have := atY hlt h
      omega
    · rw [show q + 1 = (M.path i).length by omega, pathPoint_length] at h
      have := atY (by omega) h
      omega
  refine ⟨_, hs, ?_⟩
  obtain ⟨h₁, h₂⟩ := hν base ν
  cases up
  swap
  · have r₁ := atW hp (dτ.symm.trans (hu.2 rfl))
    have r₂ := atY hp' (tτ'.symm.trans (hu'.2 rfl))
    subst r₁ r₂
    rw [h₁, h₂]
    simp only [if_true, ep, ep', and_self]
  · have r₁ := atY hp (tτ.symm.trans (hend.resolve_right fun h => by simpa using hu.1 h))
    have r₂ := atW hp' (dτ'.symm.trans (hend'.resolve_left fun h => by simpa using hu'.1 h))
    subst r₁ r₂
    rw [h₁, h₂]
    simp only [Bool.false_eq_true, if_false, ep, ep', and_self]

variable {m i a x e}

/-- **The states of the way are cut configurations.** -/
theorem isCutConfig_pass (ha : a ≤ m i) (hpos : 0 < (M.point i).1)
    (hlt : (M.point i).1 < T.layers.length) (hst : IsPassState (M.path i).length x e) :
    IsCutConfig u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.turnBelow i a x e)
      (M.turnAbove i a x e) (M.midBelow m i x e) (M.midAbove m i x e) (M.point i).1 := by
  have hL := M.one_lt_length_path i
  have hx : x ≤ (M.path i).length := by
    unfold IsPassState at hst
    split at hst <;> omega
  let α : Turn r := ⟨i, a, a, x⟩
  let β : Turn r := ⟨i, a, a, 0⟩
  have hν : M.turnMultiplicity m α β = M.reachedMultiplicity m i x := by
    funext s
    simp [turnMultiplicity, turnExtra, reachedMultiplicity, α, β]
  have hcfg := M.isConfig_turns (m := m) (α := α) (β := β) ⟨ha, ha, hx⟩ ⟨ha, ha, Nat.zero_le _⟩
  rw [hν] at hcfg
  set j := (M.point i).1 with hjdef
  have hoff : ∀ Q : ℕ × ℕ, Q.1 ≠ j →
      M.turnBelow i a x e Q = M.turnWords α β Q ∧ M.turnAbove i a x e Q = M.turnWords α β Q := by
    intro Q hQ
    have h0 : Q ≠ M.pathPoint i 0 := fun h => hQ (by rw [h, M.pathPoint_zero i])
    have h1 : Q = M.pathPoint i x → 1 ≤ x := fun h => by
      rcases Nat.eq_zero_or_pos x with rfl | h'
      exacts [absurd h h0, h']
    constructor <;>
      simp only [turnBelow, turnAbove, turnWords, turnCap, turnCup, α, β, ← hjdef, hQ,
        IsEmpty.forall_iff, and_true, h0, and_false, if_false, List.append_nil,
        List.nil_append, Nat.add_zero] <;>
      by_cases h : Q = M.pathPoint i x <;> simp [h, h1 ·]
  -- a point of the level of the mark
  have key : ∀ (P : ℕ) (y : TangleStrand r), (levelWord u T.layers j)[P]? = some y →
      ∃ A B, (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j)[P]? =
          some A ∧
        (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) j)[P]? =
          some B ∧
        IsPointWord y.2 A (M.midMultiplicity m i x e (j, P) y.1 +
          if P = (M.point i).2 ∧ y.2 = false then 2 else 0) (M.turnBelow i a x e (j, P)) ∧
        IsPointWord y.2 (M.midMultiplicity m i x e (j, P) y.1 +
          if P = (M.point i).2 ∧ y.2 = true then 2 else 0) B (M.turnAbove i a x e (j, P)) := by
    intro P y hy
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, up⟩ := y
    have hrun : M.runsUp (j, P) = up := by simp [runsUp, hy]
    by_cases hc : c = some i
    · subst hc
      rw [hj'] at hy
      obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, hend', -, -, -⟩ :=
        exists_pointSegments T.isPath (by omega) hy
      obtain ⟨p, hp, ep⟩ := List.getElem_of_mem ((M.isCircuit i).2 _ σ' g' c₂)
      obtain ⟨τ, hτ, -, tτ, dτ⟩ := M.exists_pathSegment i hp
      rw [ep, g'] at hτ
      obtain rfl := Option.some.inj hτ
      obtain ⟨z, hz, ez⟩ : ∃ z, z < (M.path i).length ∧ M.pathPoint i z = (j, P) := by
        rcases hend' with h | h
        · exact ⟨p, hp, by rw [← tτ, h, hj']⟩
        · refine ⟨(p + 1) % (M.path i).length, Nat.mod_lt _ (by omega), ?_⟩
          rw [pathPoint_mod, ← dτ, h, hj']
      obtain ⟨w, hw, hwz⟩ : ∃ w, w < (M.path i).length ∧
          (z = w + 1 ∨ w + 1 = (M.path i).length ∧ z = 0) :=
        ⟨if z = 0 then (M.path i).length - 1 else z - 1, by split_ifs <;> omega,
          by split_ifs <;> omega⟩
      obtain ⟨up', hu, hb, hab⟩ := M.pathPoint_multiplicities i (j := j') (P := P) (by omega) hz hw
        hwz (ez.trans (by rw [hj'])) (cableBase m) (M.reachedMultiplicity m i x)
      obtain rfl : up = up' := congrArg Prod.snd (Option.some.inj (hy.symm.trans hu))
      rw [← hj'] at hb hab
      refine ⟨_, _, hb, hab, ?_⟩
      have hpt : (j, P) = M.pathPoint i x ↔ z = x ∨ x = (M.path i).length ∧ z = 0 := by
        rw [← ez]
        refine ⟨fun h => ?_, ?_⟩
        · rcases Nat.lt_or_ge x (M.path i).length with h' | h'
          · exact Or.inl (M.pathPoint_inj i hz h' h).2
          · rw [le_antisymm hx h', pathPoint_length] at h
            exact Or.inr ⟨le_antisymm hx h', (M.pathPoint_inj i hz (by omega) h).2⟩
        · rintro (rfl | ⟨rfl, rfl⟩)
          exacts [rfl, (M.pathPoint_length i).symm]
      have hz0 : P = (M.point i).2 ↔ z = 0 := by
        refine ⟨fun h => (M.pathPoint_inj i (i' := i) hz (y := 0) (by omega) ?_).2, ?_⟩
        · rw [ez, h, M.pathPoint_zero i]
        · rintro rfl
          rw [M.pathPoint_zero i] at ez
          exact (congrArg Prod.snd ez).symm
      have hmem : (j, P) ∈ (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint i) ↔
          1 ≤ z ∧ z < (if e then x + 1 else x) := by
        rw [← ez]
        simp only [List.mem_map, List.mem_range'_1]
        refine ⟨fun ⟨q, hq, eq⟩ => ?_, fun h => ⟨z, by omega, rfl⟩⟩
        have hqL : q < (M.path i).length := by
          unfold IsPassState at hst
          cases e <;> simp at hst hq <;> omega
        obtain rfl := (M.pathPoint_inj i hqL hz eq).2
        omega
      simp only [turnBelow, turnAbove, midMultiplicity, hmem, hpt, hz0, hrun, cableBase,
        forall_const, ← hjdef]
      unfold IsPassState at hst
      cases up <;> cases e <;>
        simp only [Bool.false_eq_true, if_false, if_true, M.reached_path m i hz,
          M.reached_path m i hw, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false,
          Bool.true_eq_false] at hst ⊢ <;>
        (split_ifs <;> first
          | (exfalso; omega)
          | (simp [IsPointWord, PlanarPiece.after, PlanarPiece.crossings, PlanarPiece.place,
              PlanarPiece.ins, wordAfter, Fits] <;> omega))
    · rw [hj'] at hy
      obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν'⟩ :=
        exists_pointSegments T.isPath (by omega) hy
      have hb : ∀ {s : ℕ × ℕ} {τ : Segment r}, segmentAt T.layers s = some τ → τ.strand.1 = c →
          M.reachedMultiplicity m i x s = cableBase m c := fun hs hτ => by
        rw [reachedMultiplicity, if_neg, segmentBase, hs, Option.elim_some, hτ, Nat.add_zero]
        intro hm
        obtain ⟨τ', hτ', hc'⟩ := (M.isCircuit i).1.2.2.1 _ (List.mem_of_mem_take hm)
        obtain rfl := Option.some.inj (hs.symm.trans hτ')
        exact hc (hτ.symm.trans hc')
      obtain ⟨h₁, h₂⟩ := hν' (cableBase m) (M.reachedMultiplicity m i x)
      rw [← hj'] at h₁ h₂ hy g'
      refine ⟨_, _, h₁, h₂, ?_⟩
      have off : ∀ q : ℕ, (j, P) ≠ M.pathPoint i q := fun q h => by
        obtain ⟨τ, hτ, hcτ, htτ, -⟩ := M.exists_pathSegment i
          (Nat.mod_lt q (show 0 < (M.path i).length by omega))
        rw [pathPoint_mod, ← h] at htτ
        have := Option.some.inj (hy.symm.trans (strand_of_end T.isPath hτ (Or.inl htτ)))
        exact hc ((congrArg Prod.fst this).trans hcτ)
      have hP : P ≠ (M.point i).2 := fun h => off 0 (by rw [M.pathPoint_zero i, h])
      simp only [hb g c₁, hb g' c₂, turnBelow, turnAbove, midMultiplicity, List.mem_map, hP,
        false_and, if_false, Nat.add_zero, (off x), if_neg (show ¬∃ q, q ∈ List.range' 1
          ((if e then x + 1 else x) - 1) ∧ M.pathPoint i q = (j, P) from
            fun ⟨q, _, h⟩ => off q h.symm)]
      cases up <;> simp [IsPointWord, wordAfter, Fits]
  obtain ⟨l₁, l₂, -⟩ := hcfg j hlt.le
  refine hcfg.isCutConfig hpos hlt (fun Q hQ => (hoff Q hQ).1) (fun Q hQ => (hoff Q hQ).2)
    ⟨l₁, by simp [midBelow, ← hjdef], fun P y A B hy hA hB => ?_⟩
    ⟨by simp [midAbove, ← hjdef], l₂, fun P y A B hy hA hB => ?_⟩
  · obtain ⟨A', B', hA', -, h, -⟩ := key P y hy
    obtain rfl := Option.some.inj (hA.symm.trans hA')
    simp only [midBelow, ← hjdef, List.getElem?_mapIdx, hy, Option.map_some,
      Option.some.injEq] at hB
    exact hB ▸ h
  · obtain ⟨A', B', -, hB', -, h⟩ := key P y hy
    obtain rfl := Option.some.inj (hB.symm.trans hB')
    simp only [midAbove, ← hjdef, List.getElem?_mapIdx, hy, Option.map_some,
      Option.some.injEq] at hA
    exact hA ▸ h

end TangleMarking

end FoamCat
