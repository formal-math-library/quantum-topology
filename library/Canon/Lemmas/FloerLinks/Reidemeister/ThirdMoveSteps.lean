/-
Steps of the model that are pieces of foam, told from the thicknesses.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveChains

/-!
# The steps of the model, compared with numerals

Whether a step of the model that fits a web is an atom depends on the web only through some edges
that must be empty.  So the polygon of each step is compared once with the segments in the disc, and
at each web only thicknesses are compared, in packed numbers.

* `FloerLinks.ThirdMove.IsAtomOff`: a step that is an atom wherever some edges are empty.
* `FloerLinks.ThirdMove.isAtomOff_crossing`, `FloerLinks.ThirdMove.isAtomOff_triple`: the
  steps.
* `FloerLinks.ThirdMove.atoms_of_suitsThen`, `FloerLinks.ThirdMove.leads_of_suitsThen`: the
  chains.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat Numerals

namespace FloerLinks.ThirdMove

/-- The step is an atom at the webs that it fits with the edges `Z` empty before and after it. -/
def IsAtomOff (Z : List ℕ) (s : Step) : Prop :=
  ∀ g, isWeb g = true → s.fits g = true →
    (∀ k ∈ Z, g.getD k 0 = 0 ∧ (s.web g).getD k 0 = 0) → IsAtom s g

/-! ### Polygons compared with the segments in the disc -/

/-- A point handed on with numerals. -/
def pointThen {α : Type} (z : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  match z with
  | (a, b) => numeralThen a fun a => numeralThen b fun b => k (a, b)

/-- Segments handed on with numerals. -/
def sidesThen {α : Type} : List ((ℕ × ℕ) × ℕ × ℕ) → (List ((ℕ × ℕ) × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: L, k => pointThen a fun a => pointThen b fun b => sidesThen L fun L => k ((a, b) :: L)

/-- The segments in the disc handed on with their ends in quarters. -/
def endsThen {α : Type} : List InnerPiece → (List (InnerPiece × (ℕ × ℕ) × ℕ × ℕ) → α) → α
  | [], k => k []
  | y :: L, k => pointThen (quarters (innerTail y)) fun a => pointThen (quarters (innerHead y))
      fun b => endsThen L fun L => k ((y, a, b) :: L)

theorem pointThen_eq {α : Type} (z : ℕ × ℕ) (k : ℕ × ℕ → α) : pointThen z k = k z := by
  simp only [pointThen, numeralThen_eq]

theorem sidesThen_eq {α : Type} : ∀ (L : List ((ℕ × ℕ) × ℕ × ℕ))
    (k : List ((ℕ × ℕ) × ℕ × ℕ) → α), sidesThen L k = k L
  | [], _ => rfl
  | (a, b) :: L, k => by simp only [sidesThen, pointThen_eq, sidesThen_eq L]

theorem endsThen_eq {α : Type} : ∀ (L : List InnerPiece)
    (k : List (InnerPiece × (ℕ × ℕ) × ℕ × ℕ) → α),
    endsThen L k = k (L.map fun y => (y, innerEnds y))
  | [], _ => rfl
  | y :: L, k => by simp only [endsThen, pointThen_eq, endsThen_eq L, List.map_cons, innerEnds]

/-- The segments in the disc, listed. -/
def innerPieces : List InnerPiece :=
  (List.finRange 5 ×ˢ List.finRange 8).map .inl ++ (List.finRange 13).map .inr

/-- A web that is empty on the edges `Z` alone. -/
def fullOff (Z : List ℕ) : List ℕ := (List.range 27).map fun k => bif Z.contains k then 0 else 1

/-- The polygon of a step is seen whole from `C`, clear of the segments off the edges `Z`. -/
def isSeen (E : List (InnerPiece × (ℕ × ℕ) × ℕ × ℕ)) (s : Step) (C : ℕ × ℕ) (Z : List ℕ) : Bool :=
  decide s.GoesBothWays && sidesThen (walkSides s) fun T => isFan C T &&
    ((decide (InsideQuarter C) &&
      T.all fun t => decide (InsideQuarter t.1) && decide (InsideQuarter t.2)) &&
    E.all fun y => T.all (isClear C y.2) && (!isSame C y.2.1 && !isSame C y.2.2) ||
      Nat.beq (innerThickness (fullOff Z) y.1) 0)

/-- **A polygon compared once** gives an atom at all those webs. -/
theorem isAtomOff_of_isSeen {s : Step} {C : ℕ × ℕ} {Z : List ℕ}
    (h : isSeen (innerPieces.map fun y => (y, innerEnds y)) s C Z = true) : IsAtomOff Z s := by
  intro g hg hf hZ
  simp only [isSeen, sidesThen_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_map,
    List.all_eq_true, Function.comp_apply, Bool.or_eq_true, Nat.beq_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, isSame_iff] at h
  obtain ⟨hb, hfan, ⟨hCi, hPi⟩, hseg⟩ := h
  have hg' : isWeb (s.web g) = true := by
    rw [Step.fits, Bool.and_eq_true] at hf
    exact hf.2
  have zero : ∀ k, (fullOff Z).getD k 0 = 0 → g.getD k 0 = 0 ∧ (s.web g).getD k 0 = 0 := by
    intro k hk
    rcases Nat.lt_or_ge k 27 with h27 | h27
    · refine hZ k ?_
      by_contra hkZ
      simp [fullOff, List.getD_eq_getElem?_getD, h27, hkZ] at hk
    · constructor <;> refine List.getD_eq_default _ _ ?_
      · rwa [(IsBraidWord.isWeb_spec hg).1]
      · simpa [Step.web] using h27
  refine ⟨hg, hf, hg', hb, C, hfan, ⟨hCi, fun k => ?_⟩, fun y => ?_⟩
  · have hk := walkSide_mem s k
    have := hPi _ hk
    rw [walkSide] at this
    cases hl : s.left <;> rw [hl] at this
    exacts [this.2, this.1]
  · have hy : y ∈ innerPieces := by
      rcases y with ⟨c, k⟩ | n <;> simp [innerPieces]
    rcases hseg y hy with h | h
    · exact .inl ⟨List.all_eq_true.2 h.1, h.2⟩
    · have thin : ∀ {μ : List ℕ}, (∀ k, (fullOff Z).getD k 0 = 0 → μ.getD k 0 = 0) →
          innerThickness μ y = 0 := fun hμ => by
        rcases y with x | n <;> simp only [innerThickness, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;>
          split_ifs at h ⊢ <;> first | exact hμ _ h | exact h
      exact .inr fun hu => hu.elim (fun hu => hu (thin fun k hk => (zero k hk).1))
        fun hu => hu (thin fun k hk => (zero k hk).2)

/-- A point from which the polygon at a crossing is seen, in quarters. -/
def crossingCentre : Fin 4 → ℕ × ℕ := ![(69, 69), (85, 89), (73, 112), (85, 129)]

/-- A point from which the polygons of a triangle are seen, in quarters. -/
def digonCentre (l : Bool) : ℕ × ℕ := bif l then (69, 77) else (85, 109)

/-- **The steps at a crossing and round a digon** are atoms everywhere. -/
theorem isAtomOff_crossing :
    (∀ j, IsAtomOff [] (dropStep j) ∧ IsAtomOff [] ⟨riseWalk j, 1, false⟩) ∧
      ∀ l, IsAtomOff [] (digonStep l) ∧ IsAtomOff [] (digonStep l).back := by
  have key : (endsThen innerPieces fun E => decide
      ((∀ j, isSeen E (dropStep j) (crossingCentre j) [] ∧
        isSeen E ⟨riseWalk j, 1, false⟩ (crossingCentre j) []) ∧
      ∀ l, isSeen E (digonStep l) (digonCentre l) [] ∧
        isSeen E (digonStep l).back (digonCentre l) [])) = true := by
    decide +kernel
  rw [endsThen_eq, decide_eq_true_iff] at key
  exact ⟨fun j => (key.1 j).imp isAtomOff_of_isSeen isAtomOff_of_isSeen,
    fun l => (key.2 l).imp isAtomOff_of_isSeen isAtomOff_of_isSeen⟩

/-- The edges that must be empty for the step to a triple edge. -/
def tripleOff (l : Bool) : List ℕ := bif l then [] else [9]

/-- The edges that must be empty for the steps between the triple edges. -/
def edgeOff : Fin 3 → List ℕ := ![[9, 14], [], [3]]

/-- **The steps at the triple edges** are atoms where these are empty. -/
theorem isAtomOff_triple :
    (∀ l, IsAtomOff (tripleOff l) (tripleStep l) ∧ IsAtomOff (tripleOff l) (tripleStep l).back) ∧
      ∀ i, IsAtomOff (edgeOff i) (edgeStep i) ∧ IsAtomOff (edgeOff i) (edgeStep i).back := by
  have key : (endsThen innerPieces fun E => decide
      ((∀ l, isSeen E (tripleStep l) (digonCentre l) (tripleOff l) ∧
        isSeen E (tripleStep l).back (digonCentre l) (tripleOff l)) ∧
      ∀ i, isSeen E (edgeStep i) (digonCentre (i != 0)) (edgeOff i) ∧
        isSeen E (edgeStep i).back (digonCentre (i != 0)) (edgeOff i))) = true := by
    decide +kernel
  rw [endsThen_eq, decide_eq_true_iff] at key
  exact ⟨fun l => (key.1 l).imp isAtomOff_of_isSeen isAtomOff_of_isSeen,
    fun i => (key.2 i).imp isAtomOff_of_isSeen isAtomOff_of_isSeen⟩

/-! ### Chains -/

/-- The steps of a chain fit a packed web, each with the edges empty that must be; the last web is
handed on. -/
def suitsThen : List (List ℕ × Step) → ℕ → (ℕ → Bool) → Bool
  | [], w, k => k w
  | (Z, s) :: L, w, k => stepThen s w fun w' => isPackedWeb w' &&
      ((QuickDecide.allOf Z fun k => Nat.blt k 27 && Nat.beq (cell (Nat.lor w w') k) 0) &&
        suitsThen L w' k)

/-- **A chain of atoms**, told from the thicknesses. -/
theorem atoms_of_suitsThen (L : List (List ℕ × Step)) {w : ℕ} {k : ℕ → Bool}
    (hL : ∀ x ∈ L, IsAtomOff x.1 x.2) (hw : isWeb (unpack w) = true)
    (h : suitsThen L w k = true) : Atoms (L.map Prod.snd) (unpack w) ∧
      ∃ w', lastWeb (L.map Prod.snd) (unpack w) = unpack w' ∧ k w' = true := by
  induction L generalizing w with
  | nil => exact ⟨trivial, w, rfl, h⟩
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.forall_mem_cons.1 hL
    rw [suitsThen] at h
    obtain ⟨w', e, h, hf⟩ := of_stepThen h
    rw [Bool.and_eq_true, Bool.and_eq_true, QuickDecide.allOf_iff] at h
    obtain ⟨hw', hZ, h⟩ := h
    replace hw' := isWeb_unpack hw'
    obtain ⟨h₁, w₂, h₂⟩ := ih hL hw' h
    rw [← e] at h₁ h₂
    refine ⟨⟨hx _ hw (hf.trans hw') fun k hk => ?_, h₁⟩, w₂, h₂⟩
    have hk := hZ k hk
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hk
    rw [e, getD_unpack hk.1, getD_unpack hk.1]
    exact Nat.or_eq_zero_iff.1 ((cell_or w w' k).symm.trans hk.2)

/-- **A chain of atoms between two states.** -/
theorem leads_of_suitsThen (L : List (List ℕ × Step)) {s s' : ℕ} (hL : ∀ x ∈ L, IsAtomOff x.1 x.2)
    (h : (Nat.blt s 16 && (Nat.blt s' 16 &&
      suitsThen L (packedState s) (Nat.beq (packedState s')))) = true) :
    Leads (L.map Prod.snd) s s' := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨hs, hs', h⟩ := h
  have e := unpack_packedState s hs
  obtain ⟨h₁, w, h₂, h₃⟩ := atoms_of_suitsThen L hL (e ▸ isWeb_stateWeb hs) h
  rw [← Nat.beq_eq.mp h₃, unpack_packedState s' hs'] at h₂
  exact ⟨e ▸ h₁, e ▸ h₂⟩

end FloerLinks.ThirdMove
