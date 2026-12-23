/-
Packed webs and chains of steps between them.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelNumerals

/-!
# Webs and steps of the local model in packed numbers

A step moves its thickness along its walk in the packed number of a web.  So the kernel checks a
chain of steps fast, and each web is computed once and handed on.

* `GlFoam.BraidModel.unpack_packedState`: the packed resolutions.
* `GlFoam.BraidModel.of_stepThen`, `GlFoam.BraidModel.of_leadsTo`: the packed checks of a step and
  of a chain.
-/

namespace GlFoam.BraidModel

open Numerals QuickDecide

/-! ### Webs -/

/-- The resolution with thick edges at the crossings whose bits are in `s`, packed. -/
def packedState (s : ℕ) : ℕ :=
  foldOf [0, 1, 2, 3] 0x111111111110000000000000000 fun c n =>
    Nat.lor n (Nat.shiftLeft (Bool.casesOn (Nat.testBit s c) 0x0011 0x1102) (Nat.mul 16 c))

/-- The packed resolutions. -/
theorem unpack_packedState : ∀ s < 16, unpack (packedState s) = stateWeb s := by
  decide +kernel

theorem getD_nodeTriples_mem {v : ℕ} (hv : v < 16) :
    nodeTriples.getD v (0, 0, 0) ∈ nodeTriples := by
  rw [List.getD_eq_getElem _ _ hv]
  exact List.getElem_mem hv

/-- A packed web inside a resolution: conserved, with thin legs. -/
def isPackedWeb (w : ℕ) : Bool :=
  (allOf nodeTriples fun t => Nat.beq (cell w t.1) (Nat.add (cell w t.2.1) (cell w t.2.2))) &&
  (allBelow 6 fun i => Nat.beq (cell w (Nat.add 21 i)) 1) &&
  allBelow 4 fun c => Nat.beq (cell w (Nat.add (Nat.mul 4 c) 1)) 0 ||
    Nat.beq (cell w (Nat.add (Nat.mul 4 c) 2)) 0 && Nat.beq (cell w (Nat.add (Nat.mul 4 c) 3)) 0

/-- A resolution in which the edges `Z` suffice to be empty. -/
theorem exists_stateWeb {Z : ℕ → Prop}
    (h : ∀ c < 4, Z (4 * c + 1) ∨ Z (4 * c + 2) ∧ Z (4 * c + 3)) :
    ∃ s < 16, ∀ k < 27, Z k ∨ (stateWeb s).getD k 0 ≠ 0 := by
  have key : ∀ s < 16, ∀ k < 27, cell (packedState s) k = 0 → ∃ c < 4,
      if s.testBit c then k = 4 * c + 1 else k = 4 * c + 2 ∨ k = 4 * c + 3 := by
    decide +kernel
  have bits : ∀ b₀ b₁ b₂ b₃ : Bool, ∃ s < 16, s.testBit 0 = b₀ ∧ s.testBit 1 = b₁ ∧
      s.testBit 2 = b₂ ∧ s.testBit 3 = b₃ := by
    decide +kernel
  classical
  obtain ⟨s, hs, h₀, h₁, h₂, h₃⟩ := bits (decide (Z 1)) (decide (Z 5)) (decide (Z 9))
    (decide (Z 13))
  have hb : ∀ c < 4, s.testBit c = decide (Z (4 * c + 1)) := fun c hc => by
    interval_cases c <;> assumption
  refine ⟨s, hs, fun k hk => or_iff_not_imp_right.2 fun e => ?_⟩
  rw [not_not, ← unpack_packedState s hs, getD_unpack hk] at e
  obtain ⟨c, hc, hk⟩ := key s hs k hk e
  rw [hb c hc] at hk
  by_cases hZ : Z (4 * c + 1)
  · rw [if_pos (by simpa using hZ)] at hk
    exact hk ▸ hZ
  · rw [if_neg (by simpa using hZ)] at hk
    obtain ⟨h₂, h₃⟩ := (h c hc).resolve_left hZ
    rcases hk with rfl | rfl
    exacts [h₂, h₃]

/-- **Packed webs are webs.** -/
theorem isWeb_unpack {w : ℕ} (h : isPackedWeb w = true) : isWeb (unpack w) = true := by
  simp only [isPackedWeb, Bool.and_eq_true, allOf_iff, allBelow_iff, Bool.or_eq_true,
    Nat.beq_eq] at h
  obtain ⟨⟨hv, hi⟩, hc⟩ := h
  simp only [isWeb, balanced, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨⟨by simp [unpack], fun v hv' => ?_⟩, fun i hi' => ?_⟩, exists_stateWeb fun c hc' => ?_⟩
  · obtain ⟨hs, hk⟩ := edgesAt_split v hv'
    have := hv _ (getD_nodeTriples_mem hv')
    have sum : ∀ f : ℕ → ℕ, (((edgesAt v).filter (f · == v)).map ((unpack w).getD · 0)).sum =
        (((edgesAt v).filter (f · == v)).map (cell w)).sum := fun f =>
      congrArg List.sum <| List.map_congr_left fun k hk' =>
        getD_unpack (hk k (List.mem_filter.1 hk').1) w
    rw [sum, sum]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    exacts [by simpa using this, by simpa using this.symm]
  · rw [getD_unpack (by omega)]
    exact hi i hi'
  · rw [getD_unpack (by omega), getD_unpack (by omega), getD_unpack (by omega)]
    exact hc c hc'

/-- The resolutions are webs. -/
theorem isWeb_stateWeb {s : ℕ} (hs : s < 16) : isWeb (stateWeb s) = true :=
  unpack_packedState s hs ▸ isWeb_unpack
    ((by decide +kernel : ∀ s < 16, isPackedWeb (packedState s) = true) s hs)

/-! ### Steps -/

/-- The place of an edge. -/
def edgeMark (k : ℕ) : ℕ := Nat.shiftLeft 1 (Nat.mul 4 k)

theorem meets_edge {B k : ℕ} : B &&& edgeMark k = 0 ↔ B.testBit (4 * k) = false := by
  change B &&& 1 <<< (4 * k) = 0 ↔ _
  constructor
  · intro h
    simpa [Nat.testBit_and, Nat.testBit_shiftLeft] using congrArg (Nat.testBit · (4 * k)) h
  · refine fun h => Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 4 * k = i
    · subst hi
      simp [h]
    · simp [hi]

/-- A walk has different edges, all inside the model and none of them marked in `M`. -/
def isSimple : List (ℕ × Bool) → ℕ → Bool
  | [], _ => true
  | x :: L, M => Nat.blt x.1 21 &&
      meet M (edgeMark x.1) false (isSimple L (Nat.lor M (edgeMark x.1)))

theorem of_isSimple : ∀ {L : List (ℕ × Bool)} {M : ℕ}, isSimple L M = true →
    (L.map Prod.fst).Nodup ∧ ∀ x ∈ L, x.1 < 21 ∧ M.testBit (4 * x.1) = false
  | [], _, _ => by simp
  | x :: L, M, h => by
    rw [isSimple, Bool.and_eq_true, Nat.blt_eq, meet_eq] at h
    obtain ⟨hx, h⟩ := h
    split at h
    · next hM =>
      obtain ⟨hn, hL⟩ := of_isSimple h
      have mark : ∀ {k}, (edgeMark k).testBit (4 * k) = true := fun {k} => by
        rw [edgeMark, show Nat.shiftLeft 1 (Nat.mul 4 k) = 1 <<< (4 * k) from rfl,
          Nat.testBit_shiftLeft]
        simp
      have split : ∀ {i}, (Nat.lor M (edgeMark x.1)).testBit i = false →
          M.testBit i = false ∧ (edgeMark x.1).testBit i = false := fun {i} h => by
        rwa [show Nat.lor M (edgeMark x.1) = M ||| edgeMark x.1 from rfl, Nat.testBit_or,
          Bool.or_eq_false_iff] at h
      refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hn⟩, List.forall_mem_cons.2
        ⟨⟨hx, meets_edge.1 hM⟩, fun y hy => ⟨(hL y hy).1, (split (hL y hy).2).1⟩⟩⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      have := (split (hL y hy).2).2
      rw [e, mark] at this
      exact absurd this.symm Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

/-- The packed web after the thickness `m` has moved along a walk, if it can, handed on. -/
def moveThen (m : ℕ) : List (ℕ × Bool) → ℕ → (ℕ → Bool) → Bool
  | [], w, k => k w
  | x :: L, w, k => Bool.casesOn x.2
      (Nat.ble m (cell w x.1) &&
        numeralThen (put w x.1 (Nat.sub (cell w x.1) m)) fun w => moveThen m L w k)
      (Nat.blt (Nat.add (cell w x.1) m) 16 &&
        numeralThen (put w x.1 (Nat.add (cell w x.1) m)) fun w => moveThen m L w k)

/-- The thicknesses handed on. -/
theorem of_moveThen {m : ℕ} {k : ℕ → Bool} : ∀ {L : List (ℕ × Bool)} {w : ℕ},
    (L.map Prod.fst).Nodup → moveThen m L w k = true →
      (∀ x ∈ L, x.2 = true ∨ m ≤ cell w x.1) ∧ ∃ w', k w' = true ∧ ∀ j, cell w' j =
        if (j, true) ∈ L then cell w j + m else if (j, false) ∈ L then cell w j - m else cell w j
  | [], w, _, h => ⟨by simp, w, h, fun j => by simp⟩
  | (i, b) :: L, w, hn, h => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
    have hi : ∀ c, (i, c) ∉ L := fun c hc => hm (List.mem_map.2 ⟨_, hc, rfl⟩)
    have key : ∀ t < 16, moveThen m L (put w i t) k = true →
        (∀ x ∈ L, x.2 = true ∨ m ≤ cell w x.1) ∧ ∃ w', k w' = true ∧ ∀ j, cell w' j =
          if j = i then t else if (j, true) ∈ L then cell w j + m else
            if (j, false) ∈ L then cell w j - m else cell w j := fun t ht h => by
      obtain ⟨h₁, w', hk, h₂⟩ := of_moveThen hn h
      refine ⟨fun x hx => ?_, w', hk, fun j => ?_⟩
      · have := h₁ x hx
        rwa [cell_put ht, if_neg fun e : x.1 = i => hi x.2 (e ▸ hx)] at this
      · rw [h₂, cell_put ht]
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
    cases b
    · have h : (Nat.ble m (cell w i) && numeralThen (put w i (cell w i - m)) fun w =>
          moveThen m L w k) = true := h
      rw [Bool.and_eq_true, Nat.ble_eq, numeralThen_eq] at h
      obtain ⟨h₁, w', hk, h₂⟩ := key _ ((Nat.sub_le _ _).trans_lt (cell_lt w i)) h.2
      refine ⟨List.forall_mem_cons.2 ⟨.inr h.1, h₁⟩, w', hk, fun j => ?_⟩
      rw [h₂]
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
    · have h : (Nat.blt (cell w i + m) 16 && numeralThen (put w i (cell w i + m)) fun w =>
          moveThen m L w k) = true := h
      rw [Bool.and_eq_true, Nat.blt_eq, numeralThen_eq] at h
      obtain ⟨h₁, w', hk, h₂⟩ := key _ h.1 h.2
      refine ⟨List.forall_mem_cons.2 ⟨.inl rfl, h₁⟩, w', hk, fun j => ?_⟩
      rw [h₂]
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]

/-- The two other edges at a node after an edge, turning left. -/
def othersAt (v a : ℕ) : ℕ × ℕ :=
  match edgesAt v with
  | [x, y, z] => Bool.casesOn (Nat.beq a x) (Bool.casesOn (Nat.beq a y) (x, y) (z, x)) (y, z)
  | _ => (a, a)

/-- A third edge at the corner between two steps of a walk lies outside or is empty in `w`. -/
def isCorner (left : Bool) (w : ℕ) (x y : ℕ × Bool) : Bool :=
  Nat.beq (stepTo x) (stepFrom y) &&
    let o := othersAt (stepTo x) x.1
    Bool.casesOn left
      (Nat.beq y.1 o.1 || Nat.beq y.1 o.2 && Nat.beq (cell w o.1) 0)
      (Nat.beq y.1 o.2 || Nat.beq y.1 o.1 && Nat.beq (cell w o.2) 0)

/-- The order of the edges at a node. -/
theorem othersAt_spec : ∀ v < 16, ∀ a ∈ edgesAt v, let o := othersAt v a
    follows v a o.1 = true ∧ follows v o.2 a = true ∧ a ≠ o.1 ∧ a ≠ o.2 ∧
      ∀ k ∈ edgesAt v, k = a ∨ k = o.1 ∨ k = o.2 := by
  decide +kernel

/-- The ends of the edges inside the model. -/
theorem mem_edgesAt_ends : ∀ k < 21, (source k < 16 ∧ k ∈ edgesAt (source k)) ∧
    target k < 16 ∧ k ∈ edgesAt (target k) := by
  decide +kernel

/-- The packed corners. -/
theorem cornerFits_of_isCorner {left : Bool} {w w' : ℕ} {x y : ℕ × Bool} (hx : x.1 < 21)
    (h : isCorner left (w ||| w') x y = true) :
    cornerFits (unpack w) (unpack w') left x y = true := by
  have hv : stepTo x < 16 ∧ x.1 ∈ edgesAt (stepTo x) := by
    rw [stepTo]
    split
    exacts [(mem_edgesAt_ends x.1 hx).2, (mem_edgesAt_ends x.1 hx).1]
  obtain ⟨h₁, h₂, n₁, n₂, hk⟩ := othersAt_spec _ hv.1 _ hv.2
  have lt := (edgesAt_split _ hv.1).2
  have zero : ∀ {k}, k ∈ edgesAt (stepTo x) → cell (w ||| w') k = 0 →
      (unpack w).getD k 0 = 0 ∧ (unpack w').getD k 0 = 0 := fun {k} hk' h => by
    rw [getD_unpack (lt k hk'), getD_unpack (lt k hk')]
    rwa [cell_or, Nat.or_eq_zero_iff] at h
  rw [isCorner, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hxy, h⟩ := h
  have third : ∀ {a b}, (∀ k ∈ edgesAt (stepTo x), k = x.1 ∨ k = a ∨ k = b) → y.1 = a →
      cell (w ||| w') b = 0 → ∀ k ∈ edgesAt (stepTo x), (k = x.1 ∨ k = y.1) ∨
        (unpack w).getD k 0 = 0 ∧ (unpack w').getD k 0 = 0 := fun {a b} hk ha hb k hk' => by
    rcases hk k hk' with h | h | h
    exacts [.inl (.inl h), .inl (.inr (h.trans ha.symm)), .inr (zero hk' (h ▸ hb))]
  simp only [cornerFits, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq]
  cases left <;> simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h <;>
    rcases h with h | ⟨h, hz⟩
  · exact ⟨⟨⟨hxy, hv.1⟩, h ▸ n₁⟩, .inr (h ▸ h₁)⟩
  · exact ⟨⟨⟨hxy, hv.1⟩, h ▸ n₂⟩, .inl (third (fun k h => (hk k h).imp_right Or.symm) h hz)⟩
  · exact ⟨⟨⟨hxy, hv.1⟩, h ▸ n₂⟩, .inr (h ▸ h₂)⟩
  · exact ⟨⟨⟨hxy, hv.1⟩, h ▸ n₁⟩, .inl (third hk h hz)⟩

/-- The corners of a walk that goes on from `x` along `L` and closes with `y`. -/
def isRound (left : Bool) (w : ℕ) (y : ℕ × Bool) : ℕ × Bool → List (ℕ × Bool) → Bool
  | x, [] => isCorner left w x y
  | x, z :: L => isCorner left w x z && isRound left w y z L

theorem of_isRound {left : Bool} {w : ℕ} {y : ℕ × Bool} : ∀ {x : ℕ × Bool} {L : List (ℕ × Bool)},
    isRound left w y x L = true →
      ∀ p ∈ (x :: L ++ [y]).zip (L ++ [y]), p.1 ∈ x :: L ∧ isCorner left w p.1 p.2 = true
  | x, [], h => by simpa using show isCorner left w x y = true from h
  | x, z :: L, h => by
    rw [isRound, Bool.and_eq_true] at h
    refine List.forall_mem_cons.2 ⟨⟨List.mem_cons_self, h.1⟩, fun p hp => ?_⟩
    exact (of_isRound h.2 p hp).imp_left (List.mem_cons_of_mem x)

/-- The packed web after a step handed on, but for whether it is a web. -/
def stepThen (s : Step) (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.blt 0 s.m && isSimple s.walk 0 && moveThen s.m s.walk w fun w' =>
    (match s.walk with
    | [] => false
    | x :: L => isRound s.left (Nat.lor w w') x x L) && k w'

/-- **The packed check of a step.** -/
theorem of_stepThen {s : Step} {w : ℕ} {k : ℕ → Bool} (h : stepThen s w k = true) :
    ∃ w', s.web (unpack w) = unpack w' ∧ k w' = true ∧
      s.fits (unpack w) = isWeb (unpack w') := by
  simp only [stepThen, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hm, hs⟩, h⟩ := h
  obtain ⟨hn, hlt⟩ := of_isSimple hs
  obtain ⟨hthin, w', h, hw⟩ := of_moveThen hn h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hk⟩ := h
  have web : s.web (unpack w) = unpack w' := List.map_congr_left fun j hj => by
    rw [hw, getD_unpack (List.mem_range.1 hj)]
    simp
  refine ⟨w', web, hk, ?_⟩
  rw [Step.fits, web]
  suffices h : (!s.walk.isEmpty && decide (0 < s.m) && decide ((s.walk.map Prod.fst).Nodup) &&
      (s.walk.all fun x => decide (x.1 < 21) && (x.2 || decide (s.m ≤ (unpack w).getD x.1 0))) &&
      ((s.walk ++ s.walk.take 1).zip (s.walk ++ s.walk.take 1).tail).all fun p =>
        cornerFits (unpack w) (unpack w') s.left p.1 p.2) = true by rw [h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  split at hc
  · exact absurd hc Bool.false_ne_true
  · next x L e =>
    rw [e] at hn hlt hthin ⊢
    refine ⟨⟨⟨⟨rfl, hm⟩, hn⟩, fun y hy => ⟨(hlt y hy).1, ?_⟩⟩, fun p hp => ?_⟩
    · rw [getD_unpack ((hlt y hy).1.trans (by decide))]
      exact hthin y hy
    · obtain ⟨hp, hc⟩ := of_isRound hc p hp
      exact cornerFits_of_isCorner (hlt _ hp).1 hc

/-- A chain of steps fits a packed web and leads to the packed web `v`. -/
def leadsTo : List Step → ℕ → ℕ → Bool
  | [], w, v => isPackedWeb w && Nat.beq w v
  | s :: P, w, v => isPackedWeb w && stepThen s w fun w => leadsTo P w v

/-- **The packed check of a chain.** -/
theorem of_leadsTo : ∀ {P : List Step} {w v : ℕ}, leadsTo P w v = true →
    chainFits P (unpack w) = true ∧ lastWeb P (unpack w) = unpack v
  | [], w, v, h => by
    rw [leadsTo, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨isWeb_unpack h.1, congrArg unpack h.2⟩
  | s :: P, w, v, h => by
    rw [leadsTo, Bool.and_eq_true] at h
    obtain ⟨w', e, h', hf⟩ := of_stepThen h.2
    obtain ⟨hP, hv⟩ := of_leadsTo h'
    have hw : isWeb (unpack w') = true := by
      cases P <;> simp only [chainFits, Bool.and_eq_true] at hP
      exacts [hP, hP.1.1]
    rw [chainFits, lastWeb, hf, e, isWeb_unpack h.1, hw]
    exact ⟨hP, hv⟩

/-- **A chain that leads from one web to another**, checked in packed numbers. -/
theorem leads_of_unpack {P : List Step} {w v : ℕ} {g g' : List ℕ} (hg : unpack w = g)
    (hg' : unpack v = g') (h : leadsTo P w v = true) :
    chainFits P g = true ∧ lastWeb P g = g' :=
  hg ▸ hg' ▸ of_leadsTo h

end GlFoam.BraidModel
