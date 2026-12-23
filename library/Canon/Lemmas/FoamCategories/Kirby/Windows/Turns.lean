/-
Configurations with two turns on their way along the components.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerSteps
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide

/-!
# Turns

A turn is an annulus on its way along a component: the first segments carry two parallels more,
with a cap where the annulus ends and a cup at the mark.  With two turns the right one is
numbered without the left one, so its places move past the parallels of the left one.

## Main definitions

* `FoamCat.Turn`: a turn.
* `FoamCat.TangleMarking.pathPoint`: the points of a component in order.
* `FoamCat.TangleMarking.turnWords`, `FoamCat.TangleMarking.turnMultiplicity`: the words and the
  multiplicities of two turns.

## Main results

* `FoamCat.strand_of_end`: the strand at an end of a segment.
* `FoamCat.TangleMarking.isConfig_of_path`: configurations from words along the components.
* `FoamCat.TangleMarking.isConfig_turns`: two turns give a configuration.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- An annulus on its way along a component: `reach` segments carry it, its cap is at the place
`capAt` of the parallels, its cup at the mark at the place `cupAt`; no segment if `reach = 0`. -/
structure Turn (r : ℕ) where
  /-- The component. -/
  comp : Fin r
  /-- The place of the cap. -/
  capAt : ℕ
  /-- The place of the cup. -/
  cupAt : ℕ
  /-- The number of segments that carry the annulus. -/
  reach : ℕ

variable {u v : List Bool} {ls : List (TangleLayer r)}

/-- **The strand at an end of a segment**, upwards if the segment runs upwards through it. -/
theorem strand_of_end
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt ls s = some σ) {Q : ℕ × ℕ}
    (hQ : σ.tail = Q ∨ σ.head = Q) :
    (levelWord u ls Q.1)[Q.2]? = some (σ.strand.1,
      if Q.1 = s.1 then decide (σ.tail = Q) else decide (σ.head = Q)) := by
  obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨j, P⟩ := Q
  rcases ((isEnd_layerSegments hσ').1 (j, P)).1 hQ with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only at e <;>
    subst e
  · rw [(levelWord_eq hp).1 s.1 l hl, getElem?_bottomStrand hσ' h]
    simp
  · simp only [levelWord, hl, Option.elim_some, getElem?_topStrand hσ' h]
    simp

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (i : Fin r)

/-- The point where the segment number `x` of a component begins, counted around it. -/
def pathPoint (x : ℕ) : ℕ × ℕ :=
  (segmentAt T.layers ((M.path i).getD (x % (M.path i).length) (0, 0))).elim (0, 0) Segment.tail

theorem pathPoint_mod (x : ℕ) : M.pathPoint i (x % (M.path i).length) = M.pathPoint i x := by
  simp [pathPoint]

theorem pathPoint_length : M.pathPoint i (M.path i).length = M.pathPoint i 0 := by
  simp [pathPoint]

/-- The mark is the first point. -/
theorem pathPoint_zero : M.pathPoint i 0 = M.point i := by
  have h := (M.one_lt_length_path i)
  simp [pathPoint, point, List.getD, List.head?_eq_getElem?, show 0 < (M.path i).length by omega]

/-- A segment of a component runs from its point to the next one. -/
theorem exists_pathSegment {x : ℕ} (hx : x < (M.path i).length) :
    ∃ σ, segmentAt T.layers (M.path i)[x] = some σ ∧ σ.strand.1 = some i ∧
      σ.tail = M.pathPoint i x ∧ σ.head = M.pathPoint i (x + 1) := by
  have tail_eq : ∀ {y : ℕ} (hy : y < (M.path i).length) {τ : Segment r},
      segmentAt T.layers (M.path i)[y] = some τ → τ.tail = M.pathPoint i y := fun hy τ hτ => by
    simp [pathPoint, Nat.mod_eq_of_lt hy, List.getD, List.getElem?_eq_getElem hy, hτ]
  obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hx)
  refine ⟨σ, hσ, hc, tail_eq hx hσ, ?_⟩
  by_cases hlast : x + 1 = (M.path i).length
  · have h0 : 0 < (M.path i).length := by omega
    obtain ⟨σ', τ, hσ', hτ, e⟩ := M.follows_path i hx h0 (Or.inr ⟨hlast, rfl⟩)
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    rw [hlast, pathPoint_length, e, tail_eq h0 hτ]
  · have h1 : x + 1 < (M.path i).length := by omega
    obtain ⟨σ', τ, hσ', hτ, e⟩ := M.follows_path i hx h1 (Or.inl rfl)
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    rw [e, tail_eq h1 hτ]

/-- **The points of the components** are distinct. -/
theorem pathPoint_inj {i' : Fin r} {x y : ℕ} (hx : x < (M.path i).length)
    (hy : y < (M.path i').length) (h : M.pathPoint i x = M.pathPoint i' y) :
    i = i' ∧ x = y := by
  obtain ⟨σ, hσ, cσ, tσ, -⟩ := M.exists_pathSegment i hx
  obtain ⟨τ, hτ, cτ, tτ, -⟩ := M.exists_pathSegment i' hy
  have e := (strand_of_end T.isPath hσ (Or.inl rfl)).symm.trans
    (strand_of_end T.isPath hτ (Q := σ.tail) (Or.inl (by rw [tτ, tσ, h])))
  simp only [Option.some.injEq, Prod.mk.injEq, cσ, cτ] at e
  obtain rfl := e.1
  refine ⟨rfl, ?_⟩
  by_contra hne
  -- the segment before the one at `x` is a third one at that point
  obtain ⟨w, hw, hwx⟩ : ∃ w, w < (M.path i).length ∧
      (x = w + 1 ∨ w + 1 = (M.path i).length ∧ x = 0) :=
    ⟨if x = 0 then (M.path i).length - 1 else x - 1, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
  obtain ⟨ρ, hρ, -, tρ, hdρ⟩ := M.exists_pathSegment i hw
  have hd : ρ.head = σ.tail := by
    rw [hdρ, tσ]
    rcases hwx with h' | ⟨h', h''⟩
    exacts [by rw [h'], by rw [h', h'', pathPoint_length]]
  have ne : ∀ {a b : ℕ} (ha : a < (M.path i).length) (hb : b < (M.path i).length), a ≠ b →
      (M.path i)[a] ≠ (M.path i)[b] := fun ha hb hab e =>
    hab (((M.isCircuit i).1.2.1.getElem_inj_iff).1 e)
  have hwy : w ≠ y := by
    rintro rfl
    obtain rfl : ρ = τ := Option.some_injective _ (hρ.symm.trans hτ)
    obtain ⟨l, -, hl⟩ := segmentAt_eq_some.1 hρ
    exact (isEnd_layerSegments hl).2 (by rw [hd, tσ, tρ, h])
  have key : ∀ {s t : ℕ × ℕ} {σ' τ' : Segment r}, s ≠ t → segmentAt T.layers s = some σ' →
      segmentAt T.layers t = some τ' → (σ'.tail = σ.tail ∨ σ'.head = σ.tail) →
      (τ'.tail = σ.tail ∨ τ'.head = σ.tail) → s.1 = t.1 + 1 ∨ t.1 = s.1 + 1 :=
    fun hst hs ht hP hP' => by
      obtain ⟨-, -, -, -, ⟨-, h₁, -⟩ | ⟨-, h₁, -⟩⟩ := exists_slots_of_sharedEnd hst hs ht hP hP'
      exacts [Or.inl h₁, Or.inr h₁]
  have hτ' : τ.tail = σ.tail ∨ τ.head = σ.tail := Or.inl (by rw [tτ, tσ, h])
  have c₁ := key (ne hx hy hne) hσ hτ (Or.inl rfl) hτ'
  have c₂ := key (ne hx hw (by rcases hwx with e | e <;> have := M.one_lt_length_path i <;> omega))
    hσ hρ (Or.inl rfl) (Or.inr hd)
  have c₃ := key (ne hw hy hwy) hρ hτ (Or.inr hd) hτ'
  omega

/-- **Configurations from words along the components**: straight at the arcs, and from the
multiplicity of each segment to that of the next one at the point between. -/
theorem isConfig_of_path {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ}
    {W : ℕ × ℕ → List PlanarPiece} (hbase : base none = 1)
    (hnone : ∀ s σ, segmentAt T.layers s = some σ → σ.strand.1 = none → ν s = 1)
    (harc : ∀ Q : ℕ × ℕ, ∀ x, (levelWord u T.layers Q.1)[Q.2]? = some x → x.1 = none → W Q = [])
    (hpath : ∀ (i : Fin r) (x y : ℕ) (hx : x < (M.path i).length) (hy : y < (M.path i).length),
      (y = x + 1 ∨ x + 1 = (M.path i).length ∧ y = 0) →
      Fits (ν (M.path i)[x]) (W (M.pathPoint i y)) ∧
        wordAfter (ν (M.path i)[x]) (W (M.pathPoint i y)) = ν (M.path i)[y] ∧
          wordCrossings (W (M.pathPoint i y)) = 0) :
    IsConfig u T.layers base ν W := by
  obtain ⟨hdom, htop⟩ := levelWord_eq T.isPath
  intro j hj
  have hlen : ∀ {S : List ℕ} {w : List (TangleStrand r)} {l : TangleLayer r} {i : ℕ},
      S.map (fun s => ((layerSegments l i)[s]?).map fun σ : Segment r => σ.strand.1) =
        w.map (fun x => some x.1) → S.length = w.length :=
    fun h => by simpa using congrArg List.length h
  refine ⟨?_, ?_, fun P x a b hx ha hb => ?_⟩
  · rcases j with _ | j
    · simp [belowMultiplicities]
    · have hl := List.getElem?_eq_getElem (show j < T.layers.length by omega)
      simp [belowMultiplicities, levelWord, hl, hlen (map_topSlots T.layers[j] j)]
  · cases hl : T.layers[j]? with
    | none => simp [aboveMultiplicities, hl]
    | some l => simp [aboveMultiplicities, hl, hdom j l hl, hlen (map_bottomSlots l j)]
  -- the segment above gives the multiplicity above, the one below that below
  have above : (x.1 = none ∧ b = 1) ∨ ∃ (s : ℕ × ℕ) (σ : Segment r), s.1 = j ∧
      segmentAt T.layers s = some σ ∧ (σ.tail = (j, P) ∨ σ.head = (j, P)) ∧ b = ν s := by
    cases hl : T.layers[j]? with
    | none =>
      obtain rfl : j = T.layers.length := le_antisymm hj (List.getElem?_eq_none_iff.1 hl)
      simp only [aboveMultiplicities, hl, Option.elim_none, htop] at hx hb
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hb
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨_, ⟨c', -, rfl⟩, rfl⟩ := hb
      exact Or.inl ⟨rfl, hbase⟩
    | some l =>
      simp only [aboveMultiplicities, hl, Option.elim_some, List.getElem?_map,
        Option.map_eq_some_iff] at hb
      obtain ⟨t, ht, rfl⟩ := hb
      obtain ⟨σ, hσ⟩ := exists_segment_of_slot (map_bottomSlots l j) (List.mem_of_getElem? ht)
      exact Or.inr ⟨(j, t), σ, rfl, segmentAt_eq_some.2 ⟨l, hl, hσ⟩,
        ((isEnd_layerSegments hσ).1 (j, P)).2 (Or.inl ⟨rfl, ht⟩), rfl⟩
  have below : (x.1 = none ∧ a = 1) ∨ ∃ (s : ℕ × ℕ) (σ : Segment r), j = s.1 + 1 ∧
      segmentAt T.layers s = some σ ∧ (σ.tail = (j, P) ∨ σ.head = (j, P)) ∧ a = ν s := by
    rcases j with _ | j
    · simp only [belowMultiplicities, levelWord, List.getElem?_map, Option.map_eq_some_iff]
        at hx ha
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨_, ⟨c', -, rfl⟩, rfl⟩ := ha
      exact Or.inl ⟨rfl, hbase⟩
    · have hl := List.getElem?_eq_getElem (show j < T.layers.length by omega)
      simp only [belowMultiplicities, hl, Option.elim_some, List.getElem?_map,
        Option.map_eq_some_iff] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      obtain ⟨σ, hσ⟩ := exists_segment_of_slot (map_topSlots _ j) (List.mem_of_getElem? ht)
      exact Or.inr ⟨(j, t), σ, rfl, segmentAt_eq_some.2 ⟨_, hl, hσ⟩,
        ((isEnd_layerSegments hσ).1 (j + 1, P)).2 (Or.inr ⟨rfl, ht⟩), rfl⟩
  obtain ⟨c, up⟩ := x
  have comp : ∀ (s : ℕ × ℕ) (σ : Segment r), segmentAt T.layers s = some σ →
      (σ.tail = (j, P) ∨ σ.head = (j, P)) →
      σ.strand.1 = c ∧ up = if j = s.1 then decide (σ.tail = (j, P))
        else decide (σ.head = (j, P)) := fun s σ hσ hQ => by
    simpa [eq_comm] using Option.some.inj (hx.symm.trans (strand_of_end T.isPath hσ hQ))
  rcases c with _ | i
  · have ea : a = 1 := by
      rcases below with ⟨-, e⟩ | ⟨s, σ, -, hσ, hQ, rfl⟩
      exacts [e, hnone s σ hσ (comp s σ hσ hQ).1]
    have eb : b = 1 := by
      rcases above with ⟨-, e⟩ | ⟨s, σ, -, hσ, hQ, rfl⟩
      exacts [e, hnone s σ hσ (comp s σ hσ hQ).1]
    subst ea eb
    rw [harc (j, P) _ hx rfl]
    cases up <;> exact ⟨trivial, rfl, rfl⟩
  · obtain ⟨s, σ, es, hσ, hQ, rfl⟩ := above.resolve_left (by simp)
    obtain ⟨s', τ, es', hτ, hQ', rfl⟩ := below.resolve_left (by simp)
    obtain ⟨cσ, uσ⟩ := comp s σ hσ hQ
    obtain ⟨cτ, uτ⟩ := comp s' τ hτ hQ'
    rw [if_pos es.symm] at uσ
    rw [if_neg (by omega)] at uτ
    obtain ⟨z, hz, ez⟩ := List.getElem_of_mem ((M.isCircuit i).2 s σ hσ cσ)
    obtain ⟨w, hw, ew⟩ := List.getElem_of_mem ((M.isCircuit i).2 s' τ hτ cτ)
    subst ez ew
    obtain ⟨σ', hσ', -, tσ, hdσ⟩ := M.exists_pathSegment i hz
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    obtain ⟨τ', hτ', -, tτ, hdτ⟩ := M.exists_pathSegment i hw
    obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
    have hL := M.one_lt_length_path i
    have step : ∀ {p q : ℕ}, p < (M.path i).length → q < (M.path i).length →
        M.pathPoint i q = M.pathPoint i (p + 1) →
        q = p + 1 ∨ p + 1 = (M.path i).length ∧ q = 0 := fun {p q} hp hq e => by
      rcases Nat.lt_or_ge (p + 1) (M.path i).length with h | h
      · exact Or.inl (M.pathPoint_inj i hq h e).2
      · have e' : p + 1 = (M.path i).length := by omega
        rw [e', pathPoint_length] at e
        exact Or.inr ⟨e', (M.pathPoint_inj i hq (by omega) e).2⟩
    cases up
    · have tT : τ.tail = (j, P) := hQ'.resolve_right fun e => by simp [e] at uτ
      have hH : σ.head = (j, P) := hQ.resolve_left fun e => by simp [e] at uσ
      obtain ⟨f, f', fc⟩ := hpath i z w hz hw (step hz hw (by rw [← tτ, tT, ← hdσ, hH]))
      rw [← tτ, tT] at f f' fc
      exact ⟨f, f', fc⟩
    · have tS : σ.tail = (j, P) := of_decide_eq_true uσ.symm
      have hH : τ.head = (j, P) := of_decide_eq_true uτ.symm
      obtain ⟨f, f', fc⟩ := hpath i w z hw hz (step hw hz (by rw [← tσ, tS, ← hdτ, hH]))
      rw [← tσ, tS] at f f' fc
      exact ⟨f, f', fc⟩

/-- The cap of a turn, its place moved by `d`. -/
def turnCap (t : Turn r) (d : ℕ) (Q : ℕ × ℕ) : List PlanarPiece :=
  if 1 ≤ t.reach ∧ Q = M.pathPoint t.comp t.reach then [.cap (t.capAt + d)] else []

/-- The cup of a turn, its place moved by `d`. -/
def turnCup (t : Turn r) (d : ℕ) (Q : ℕ × ℕ) : List PlanarPiece :=
  if 1 ≤ t.reach ∧ Q = M.pathPoint t.comp 0 then [.cup (t.cupAt + d)] else []

/-- **The words of two turns**, `α` on the left of `β`: the places of `β` move past `α` where
`α` is present. -/
def turnWords (α β : Turn r) (Q : ℕ × ℕ) : List PlanarPiece :=
  M.turnCap β (if α.comp = β.comp ∧ 1 ≤ β.reach ∧ β.reach ≤ α.reach then 2 else 0) Q ++
    M.turnCap α 0 Q ++ M.turnCup α 0 Q ++
    M.turnCup β (if α.comp = β.comp ∧ 1 ≤ α.reach then 2 else 0) Q

/-- The parallels that a turn adds to a segment. -/
def turnExtra (t : Turn r) (s : ℕ × ℕ) : ℕ :=
  if s ∈ (M.path t.comp).take t.reach then 2 else 0

/-- **The multiplicities of two turns**: two parallels more for each turn that has reached a
segment. -/
def turnMultiplicity (m : Fin r → ℕ) (α β : Turn r) (s : ℕ × ℕ) : ℕ :=
  segmentBase T.layers m s + M.turnExtra α s + M.turnExtra β s

/-- A turn stays among the parallels and the segments of its component. -/
structure IsTurnOn (m : Fin r → ℕ) (t : Turn r) : Prop where
  capAt_le : t.capAt ≤ m t.comp
  cupAt_le : t.cupAt ≤ m t.comp
  reach_le : t.reach ≤ (M.path t.comp).length

theorem turnExtra_path (t : Turn r) {x : ℕ} (hx : x < (M.path i).length) :
    M.turnExtra t (M.path i)[x] = if t.comp = i ∧ x < t.reach then 2 else 0 := by
  unfold turnExtra
  by_cases hi : t.comp = i
  · subst hi
    simp only [M.mem_take_path_iff t.comp hx, true_and]
  · rw [if_neg fun hm => hi ?_, if_neg (fun h => hi h.1)]
    obtain ⟨σ, hσ, hc⟩ := (M.isCircuit t.comp).1.2.2.1 _ (List.mem_of_mem_take hm)
    obtain ⟨σ', hσ', hc'⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hx)
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    exact Option.some_injective _ (hc.symm.trans hc')

/-- The multiplicities along a component. -/
theorem turnMultiplicity_path {m : Fin r → ℕ} (α β : Turn r) {x : ℕ}
    (hx : x < (M.path i).length) :
    M.turnMultiplicity m α β (M.path i)[x] = m i + (if α.comp = i ∧ x < α.reach then 2 else 0) +
      if β.comp = i ∧ x < β.reach then 2 else 0 := by
  obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hx)
  simp [turnMultiplicity, segmentBase, hσ, hc, cableBase, M.turnExtra_path i _ hx]

theorem pathPoint_reach_iff (t : Turn r) (ht : t.reach ≤ (M.path t.comp).length) {y : ℕ}
    (hy : y < (M.path i).length) :
    M.pathPoint i y = M.pathPoint t.comp t.reach ↔
      t.comp = i ∧ (y = t.reach ∨ t.reach = (M.path t.comp).length ∧ y = 0) := by
  have h0 := M.one_lt_length_path t.comp
  refine ⟨fun e => ?_, ?_⟩
  · rcases Nat.lt_or_ge t.reach (M.path t.comp).length with h | h
    · obtain ⟨rfl, rfl⟩ := M.pathPoint_inj i hy h e
      exact ⟨rfl, Or.inl rfl⟩
    · rw [le_antisymm ht h, pathPoint_length] at e
      obtain ⟨rfl, rfl⟩ := M.pathPoint_inj i hy (by omega) e
      exact ⟨rfl, Or.inr ⟨le_antisymm ht h, rfl⟩⟩
  · rintro ⟨rfl, rfl | ⟨e, rfl⟩⟩
    exacts [rfl, by rw [e, pathPoint_length]]

theorem pathPoint_zero_iff (t : Turn r) {y : ℕ} (hy : y < (M.path i).length) :
    M.pathPoint i y = M.pathPoint t.comp 0 ↔ t.comp = i ∧ y = 0 := by
  have h0 := M.one_lt_length_path t.comp
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := M.pathPoint_inj i hy (by omega) e
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A point of an arc has no piece of a turn. -/
theorem turnWords_arc (α β : Turn r) {Q : ℕ × ℕ} {x : TangleStrand r}
    (hx : (levelWord u T.layers Q.1)[Q.2]? = some x) (hn : x.1 = none) :
    M.turnWords α β Q = [] := by
  have off : ∀ (i : Fin r) (p : ℕ), Q ≠ M.pathPoint i p := fun i p e => by
    have h0 := M.one_lt_length_path i
    obtain ⟨σ, hσ, hc, ht, -⟩ := M.exists_pathSegment i
      (Nat.mod_lt p (show 0 < (M.path i).length by omega))
    rw [pathPoint_mod, ← e] at ht
    have := Option.some.inj (hx.symm.trans (strand_of_end T.isPath hσ (Or.inl ht)))
    simp [this, hc] at hn
  simp [turnWords, turnCap, turnCup, off]

/-- **Two turns give a configuration.** -/
theorem isConfig_turns {m : Fin r → ℕ} {α β : Turn r} (hα : M.IsTurnOn m α)
    (hβ : M.IsTurnOn m β) :
    IsConfig u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β) := by
  refine M.isConfig_of_path rfl (fun s σ hσ hn => ?_) (fun Q x => M.turnWords_arc α β)
    fun i x y hx hy hxy => ?_
  · have off : ∀ t : Turn r, M.turnExtra t s = 0 := fun t => if_neg fun hm => by
      obtain ⟨σ', hσ', hc⟩ := (M.isCircuit t.comp).1.2.2.1 s (List.mem_of_mem_take hm)
      obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
      simp [hc] at hn
    simp [turnMultiplicity, segmentBase, hσ, hn, cableBase, off]
  rw [M.turnMultiplicity_path i _ _ hx, M.turnMultiplicity_path i _ _ hy]
  obtain ⟨a₁, a₂, a₃⟩ := hα
  obtain ⟨b₁, b₂, b₃⟩ := hβ
  simp only [turnWords, turnCap, turnCup, M.pathPoint_reach_iff i _ a₃ hy,
    M.pathPoint_reach_iff i _ b₃ hy, M.pathPoint_zero_iff i _ hy]
  obtain ⟨ic, ac, aw, p⟩ := α
  obtain ⟨jc, bc, bw, q⟩ := β
  simp only at a₁ a₂ a₃ b₁ b₂ b₃ ⊢
  by_cases hi : ic = i <;> by_cases hj : jc = i <;>
    [subst hi hj; subst hi; subst hj; skip]
  all_goals
    simp only [*, true_and, false_and, and_false, if_false, List.append_nil, List.nil_append,
      Nat.add_zero]
  all_goals rcases hxy with rfl | ⟨hL, rfl⟩
  all_goals try simp only [Nat.add_one_ne_zero, and_false, or_false, if_false, List.append_nil,
    and_true]
  all_goals (try split_ifs) <;> first
    | (exfalso; omega)
    | (simp [PlanarPiece.after, PlanarPiece.crossings, place, ins, wordAfter, Fits] <;> omega)

end TangleMarking

end FoamCat
