/-
The towers of a turnback on its way round a component, with a word on two bundles at the cut.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MiddlePath
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassRows
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkMove

/-!
# Towers of a turnback passing two bundles

At the level of the mark two neighbouring bundles, the mark and a point off its component, carry a
word between them in the middle stage, and the turnback passes only points of the other bundles.
So between the first and the last state the two bundles are straight below and above, and the
words on the others do not depend on the side of the cut that the turnback is on.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite`: the two bundles.
* `FoamCat.TangleMarking.passRows`, `FoamCat.TangleMarking.passTower`: the rows and the towers.

## Main results

* `FoamCat.TangleMarking.IsBandSite.valid_passRows`: the rows between the first and last states.
* `FoamCat.TangleMarking.IsBandSite.stack_passRows`: their stack.
* `FoamCat.TangleMarking.IsBandSite.towerAfter_passTower`: the towers fit.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A list around two of its places. -/
theorem eq_take_pair_drop {α : Type*} {L : List α} {p : ℕ} {x y : α} (hx : L[p]? = some x)
    (hy : L[p + 1]? = some y) : L = L.take p ++ x :: y :: L.drop (p + 2) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 hy
  rw [← List.drop_eq_getElem_cons h', ← List.drop_eq_getElem_cons h, List.take_append_drop]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (a P₀ x : ℕ) (e : Bool)

/-- **Two bundles at the level of the mark of `i`**: the mark and a point off the component. -/
structure IsBandSite : Prop where
  place_le : a ≤ m i
  pos : 0 < (M.point i).1
  lt : (M.point i).1 < T.layers.length
  inRange : P₀ + 1 < (levelWord u T.layers (M.point i).1).length
  mark : (M.point i).2 = P₀ ∨ (M.point i).2 = P₀ + 1
  off : ∀ P y, P = P₀ ∨ P = P₀ + 1 → P ≠ (M.point i).2 →
    (levelWord u T.layers (M.point i).1)[P]? = some y → y.1 ≠ some i

/-- The parallels of a bundle of the site below the middle stage. -/
def siteBelow (P : ℕ) : ℕ := (M.midBelow m i 0 true).getD P 0

/-- The parallels of a bundle of the site above the middle stage. -/
def siteAbove (P : ℕ) : ℕ := (M.midAbove m i 0 true).getD P 0

/-- The junctions below the cut in a state of the way. -/
def passLower : ℕ → List (ℕ × List PlanarPiece) :=
  lowerPieces u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.turnBelow i a x e)
    (M.midBelow m i x e) (M.point i).1

/-- The junctions above the cut in a state of the way. -/
def passUpper : ℕ → List (ℕ × List PlanarPiece) :=
  upperPieces u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.turnAbove i a x e)
    (M.midAbove m i x e) (M.point i).1

/-- The words on the other bundles at the cut. -/
def passRows : PassRows where
  lowLeft := (M.passLower m i a x e (M.point i).1).take P₀
  lowRight := (M.passLower m i a x e (M.point i).1).drop (P₀ + 2)
  highLeft := (M.passUpper m i a x e (M.point i).1).take P₀
  highRight := (M.passUpper m i a x e (M.point i).1).drop (P₀ + 2)

/-- **The tower of a state** with the word `β` on the two bundles. -/
def passTower (q q' : ℕ → ℤ) (g : ℤ) (β : List PlanarPiece) : List TowerStage :=
  middleTower T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.passLower m i a x e) q
    (0, g, (M.passRows m i a P₀ x e).middle β) (M.passUpper m i a x e) q' (M.point i).1

variable {M m i a P₀ x e}

/-- Away from the passed points the parallels at the cut do not depend on the state. -/
theorem IsBandSite.midMultiplicity_site (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {P : ℕ} (hP : P = P₀ ∨ P = P₀ + 1)
    (c : Option (Fin r)) :
    M.midMultiplicity m i x e ((M.point i).1, P) c = cableBase m c := by
  have h2 := M.one_lt_length_path i
  rw [midMultiplicity, if_neg, Nat.add_zero]
  intro hm
  simp only [List.mem_map, List.mem_range'_1] at hm
  obtain ⟨y, hy, e'⟩ := hm
  have hyL : y < (M.path i).length := by
    unfold IsPassState at hst
    cases e <;> simp at hst hy <;> omega
  rcases eq_or_ne P (M.point i).2 with rfl | hne
  · have := (M.pathPoint_inj i (i' := i) hyL (y := 0) (by omega)
      (e'.trans (M.pathPoint_zero i).symm)).2
    omega
  · obtain ⟨σ, hσ, hc, ht, -⟩ := M.exists_pathSegment i hyL
    exact h.off P _ hP hne (strand_of_end T.isPath hσ (Q := ((M.point i).1, P))
      (Or.inl (ht.trans e'))) hc

/-- The parallels of the site below the middle stage. -/
theorem IsBandSite.getElem?_midBelow (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {P : ℕ} (hP : P = P₀ ∨ P = P₀ + 1) :
    (M.midBelow m i x e)[P]? = some (M.siteBelow m i P) := by
  have hlt : P < (levelWord u T.layers (M.point i).1).length := by
    have := h.inRange
    omega
  have h0 : IsPassState (M.path i).length 0 true := by
    have := M.one_lt_length_path i
    simp [IsPassState]
    omega
  simp [siteBelow, List.getD, midBelow, hlt, h.midMultiplicity_site hst hP,
    h.midMultiplicity_site h0 hP]

/-- The parallels of the site above the middle stage. -/
theorem IsBandSite.getElem?_midAbove (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {P : ℕ} (hP : P = P₀ ∨ P = P₀ + 1) :
    (M.midAbove m i x e)[P]? = some (M.siteAbove m i P) := by
  have hlt : P < (levelWord u T.layers (M.point i).1).length := by
    have := h.inRange
    omega
  have h0 : IsPassState (M.path i).length 0 true := by
    have := M.one_lt_length_path i
    simp [IsPassState]
    omega
  simp [siteAbove, List.getD, midAbove, hlt, h.midMultiplicity_site hst hP,
    h.midMultiplicity_site h0 hP]

/-- Off the site the parallels below and above the middle stage agree. -/
theorem IsBandSite.midBelow_eq_midAbove (h : M.IsBandSite m i a P₀) :
    (M.midBelow m i x e).take P₀ = (M.midAbove m i x e).take P₀ ∧
      (M.midBelow m i x e).drop (P₀ + 2) = (M.midAbove m i x e).drop (P₀ + 2) := by
  have key : ∀ P, ¬(P = P₀ ∨ P = P₀ + 1) →
      (M.midBelow m i x e)[P]? = (M.midAbove m i x e)[P]? := fun P hP => by
    have hne : P ≠ (M.point i).2 := by
      rcases h.mark with h' | h' <;> omega
    simp [midBelow, midAbove, hne]
  constructor <;> refine List.ext_getElem? fun P => ?_
  · rw [List.getElem?_take, List.getElem?_take]
    split
    exacts [key P (by omega), rfl]
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact key _ (by omega)

/-- The state is a cut configuration. -/
theorem IsBandSite.isCutConfig (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) :
    IsCutConfig u T.layers (cableBase m) (M.reachedMultiplicity m i x) (M.turnBelow i a x e)
      (M.turnAbove i a x e) (M.midBelow m i x e) (M.midAbove m i x e) (M.point i).1 :=
  M.isCutConfig_pass h.place_le h.pos h.lt hst

/-- The parallels at the cut below the middle stage. -/
theorem IsBandSite.tops_passLower (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) :
    sideTops (M.passLower m i a x e (M.point i).1) = M.midBelow m i x e :=
  (h.isCutConfig hst).tops_eq

/-- The parallels at the cut above the middle stage. -/
theorem IsBandSite.bottoms_passUpper (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) :
    sideBottoms (M.passUpper m i a x e (M.point i).1) = M.midAbove m i x e :=
  (h.isCutConfig hst).bottoms_eq

/-- **The middle stage leads from the parallels below to those above.** -/
theorem IsBandSite.planar_passMiddle (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteBelow m i P₀ + M.siteBelow m i (P₀ + 1))
      (M.siteAbove m i P₀ + M.siteAbove m i (P₀ + 1)) β) :
    IsPlanarWord (M.midBelow m i x e).sum (M.midAbove m i x e).sum
      ((M.passRows m i a P₀ x e).middle β) := by
  have eb : (sideTops (M.passRows m i a P₀ x e).lowLeft).sum =
      ((M.midBelow m i x e).take P₀).sum := by
    rw [← h.tops_passLower hst]
    simp [passRows, List.map_take]
  obtain ⟨el, er⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have s₁ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midBelow hst (Or.inl rfl))
    (h.getElem?_midBelow hst (Or.inr rfl)))
  have s₂ := congrArg List.sum (eq_take_pair_drop (h.getElem?_midAbove hst (Or.inl rfl))
    (h.getElem?_midAbove hst (Or.inr rfl)))
  rw [el, er] at s₁
  simp only [List.sum_append, List.sum_cons] at s₁ s₂
  have f := hβ.fits.pad ((M.midAbove m i x e).drop (P₀ + 2)).sum
  have f' := f.move ((M.midAbove m i x e).take P₀).sum
  rw [PassRows.middle, eb, el]
  refine ⟨?_, by rw [wordCrossings_move, hβ.crossings], ?_⟩
  · rw [s₁, ← Nat.add_assoc (M.siteBelow m i P₀)]
    exact f'
  · rw [s₁, s₂, ← Nat.add_assoc (M.siteBelow m i P₀), ← Nat.add_assoc (M.siteAbove m i P₀),
      f.wordAfter_move, hβ.fits.wordAfter_pad, hβ.after]

/-- **The towers of the states fit.** -/
theorem IsBandSite.towerAfter_passTower (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {β : List PlanarPiece}
    (hβ : IsPlanarWord (M.siteBelow m i P₀ + M.siteBelow m i (P₀ + 1))
      (M.siteAbove m i P₀ + M.siteAbove m i (P₀ + 1)) β) (q q' : ℕ → ℤ) (g : ℤ) :
    towerAfter u.length (M.passTower m i a P₀ x e q q' g β) = v.length :=
  ((h.isCutConfig hst).isMiddle rfl T.isPath (γ := (0, g, (M.passRows m i a P₀ x e).middle β))
    (h.planar_passMiddle hst hβ).after).towerAfter_eq

/-- At a point of the cut: its pieces and, stacked, the one turnback or none. -/
theorem IsBandSite.getElem?_pass (h : M.IsBandSite m i a P₀)
    (hst : IsPassState (M.path i).length x e) {P : ℕ}
    (hP : P < (levelWord u T.layers (M.point i).1).length) :
    ∃ (y : TangleStrand r) (A B C C' : ℕ),
      (levelWord u T.layers (M.point i).1)[P]? = some y ∧
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x)
        (M.point i).1)[P]? = some A ∧
      (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x)
        (M.point i).1)[P]? = some B ∧
      (M.midBelow m i x e)[P]? = some C ∧ (M.midAbove m i x e)[P]? = some C' ∧
      (M.passLower m i a x e (M.point i).1)[P]? =
        some (pointPiece y.2 A C (M.turnBelow i a x e ((M.point i).1, P))) ∧
      IsPointWord y.2 A C (M.turnBelow i a x e ((M.point i).1, P)) ∧
      (M.passUpper m i a x e (M.point i).1)[P]? =
        some (pointPiece y.2 C' B (M.turnAbove i a x e ((M.point i).1, P))) ∧
      IsPointWord y.2 C' B (M.turnAbove i a x e ((M.point i).1, P)) ∧
      M.runsUp ((M.point i).1, P) = y.2 := by
  obtain ⟨y, A, C, hy, hA, hC, e₁, h₁⟩ := ((h.isCutConfig hst).lower _ le_rfl).getElem hP
  obtain ⟨y', C', B, hy', hC', hB, e₂, h₂⟩ :=
    ((h.isCutConfig hst).upper _ le_rfl h.lt.le).getElem hP
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  simp only [if_true] at hC hC'
  refine ⟨y, A, B, C, C', hy, hA, hB, hC, hC', ?_, h₁, ?_, h₂, by simp [runsUp, hy]⟩
  · simpa [passLower, lowerPieces] using e₁
  · simpa [passUpper, upperPieces] using e₂

/-- Between the first and the last state the two bundles are straight. -/
theorem IsBandSite.getElem?_site (h : M.IsBandSite m i a P₀) (hx : 1 ≤ x)
    (hxL : x < (M.path i).length) {P : ℕ} (hP : P = P₀ ∨ P = P₀ + 1) :
    (M.passLower m i a x e (M.point i).1)[P]? = some (M.siteBelow m i P, []) ∧
      (M.passUpper m i a x e (M.point i).1)[P]? = some (M.siteAbove m i P, []) := by
  have hst : IsPassState (M.path i).length x e := by
    unfold IsPassState
    split <;> omega
  have hlt : P < (levelWord u T.layers (M.point i).1).length := by
    have := h.inRange
    omega
  obtain ⟨y, A, B, C, C', hy, -, -, hC, hC', e₁, h₁, e₂, h₂, -⟩ := h.getElem?_pass hst hlt
  have off : ((M.point i).1, P) ≠ M.pathPoint i x := fun e' => by
    rcases eq_or_ne P (M.point i).2 with rfl | hne
    · have := (M.pathPoint_inj i (i' := i) hxL (y := 0) (by omega)
        (e'.symm.trans (M.pathPoint_zero i).symm)).2
      omega
    · obtain ⟨σ, hσ, hc, ht, -⟩ := M.exists_pathSegment i hxL
      exact h.off P _ hP hne (strand_of_end T.isPath hσ (Q := ((M.point i).1, P))
        (Or.inl (ht.trans e'.symm))) hc
  simp only [turnBelow, turnAbove, off, false_and, if_false] at e₁ e₂ h₁ h₂
  rw [h.getElem?_midBelow hst hP] at hC
  rw [h.getElem?_midAbove hst hP] at hC'
  obtain rfl := Option.some.inj hC
  obtain rfl := Option.some.inj hC'
  obtain ⟨-, g₁, -⟩ := h₁.piece
  obtain ⟨y₁, y₂⟩ := y
  constructor
  · rw [e₁]
    cases y₂ <;> simp [pointPiece, turnWord, wordAfter] at g₁ ⊢ <;> exact g₁
  · rw [e₂]
    cases y₂ <;> simp [pointPiece, turnWord]

/-- **The rows of a state between the first and the last.** -/
theorem IsBandSite.valid_passRows (h : M.IsBandSite m i a P₀) (hx : 1 ≤ x)
    (hxL : x < (M.path i).length) :
    (M.passRows m i a P₀ x e).Valid ∧
      M.passLower m i a x e (M.point i).1 =
        (M.passRows m i a P₀ x e).low (M.siteBelow m i P₀) (M.siteBelow m i (P₀ + 1)) ∧
      M.passUpper m i a x e (M.point i).1 =
        (M.passRows m i a P₀ x e).high (M.siteAbove m i P₀) (M.siteAbove m i (P₀ + 1)) := by
  have hst : IsPassState (M.path i).length x e := by
    unfold IsPassState
    split <;> omega
  obtain ⟨s₁, -, -, c₁⟩ := ((h.isCutConfig hst).lower _ le_rfl).spec
  obtain ⟨s₂, -, -, c₂⟩ := ((h.isCutConfig hst).upper _ le_rfl h.lt.le).spec
  obtain ⟨el, er⟩ := h.midBelow_eq_midAbove (x := x) (e := e)
  have word : ∀ (W : ℕ × ℕ → List PlanarPiece), W = M.turnBelow i a x e ∨ W = M.turnAbove i a x e →
      ∀ Q, ∀ p ∈ W Q, ∃ c, p = PlanarPiece.cap c := by
    rintro W (rfl | rfl) Q <;> simp only [turnBelow, turnAbove] <;> split_ifs <;> simp
  refine ⟨⟨fun p hp => s₁ p (List.mem_of_mem_take hp), fun p hp => s₁ p (List.mem_of_mem_drop hp),
    fun p hp => s₂ p (List.mem_of_mem_take hp), fun p hp => s₂ p (List.mem_of_mem_drop hp), ?_, ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    eq_take_pair_drop (h.getElem?_site hx hxL (Or.inl rfl)).1
      (h.getElem?_site hx hxL (Or.inr rfl)).1,
    eq_take_pair_drop (h.getElem?_site hx hxL (Or.inl rfl)).2
      (h.getElem?_site hx hxL (Or.inr rfl)).2⟩
  · simp only [passRows, sideBottoms, sideTops, List.map_take]
    rw [show (M.passUpper m i a x e _).map Prod.fst = _ from h.bottoms_passUpper hst,
      show (M.passLower m i a x e _).map (fun p => wordAfter p.1 p.2) = _ from
        h.tops_passLower hst, el]
  · simp only [passRows, sideBottoms, sideTops, List.map_drop]
    rw [show (M.passUpper m i a x e _).map Prod.fst = _ from h.bottoms_passUpper hst,
      show (M.passLower m i a x e _).map (fun p => wordAfter p.1 p.2) = _ from
        h.tops_passLower hst, er]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [c₁ p (List.mem_of_mem_take hp), c₁ p (List.mem_of_mem_drop hp)]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [c₂ p (List.mem_of_mem_take hp), c₂ p (List.mem_of_mem_drop hp)]
  · obtain ⟨P, hP⟩ : ∃ P, (M.passUpper m i a x e (M.point i).1)[P]? = some p := by
      rcases List.mem_append.1 hp with hp | hp
      exacts [List.mem_iff_getElem?.1 (List.mem_of_mem_take hp),
        List.mem_iff_getElem?.1 (List.mem_of_mem_drop hp)]
    have hlt : P < (levelWord u T.layers (M.point i).1).length := by
      have := (List.getElem?_eq_some_iff.1 hP).1
      rwa [passUpper, upperPieces, ((h.isCutConfig hst).upper _ le_rfl h.lt.le).length_levelPieces]
        at this
    obtain ⟨y, A, B, C, C', -, -, -, -, -, -, -, e₂, h₂, -⟩ := h.getElem?_pass hst hlt
    obtain rfl := Option.some.inj (hP.symm.trans e₂)
    exact isCapsCups_pointPiece h₂ (List.append_nil _).symm (word _ (Or.inr rfl) _) (by simp)
  · obtain ⟨P, hP, hne⟩ : ∃ P, (stackPieces (M.passLower m i a x e (M.point i).1)
        (M.passUpper m i a x e (M.point i).1))[P]? = some p ∧ ¬(P = P₀ ∨ P = P₀ + 1) := by
      simp only [passRows, stackPieces, ← List.take_zipWith, ← List.drop_zipWith,
        List.mem_append] at hp
      rcases hp with hp | hp <;> obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
      · rw [List.getElem?_take] at hP
        split at hP
        exacts [⟨P, hP, by omega⟩, by simp at hP]
      · rw [List.getElem?_drop] at hP
        exact ⟨_, hP, by omega⟩
    have hlt : P < (levelWord u T.layers (M.point i).1).length := by
      have := (List.getElem?_eq_some_iff.1 hP).1
      have hl := ((h.isCutConfig hst).lower _ le_rfl).length_levelPieces
      simp only [stackPieces, List.length_zipWith, passLower, lowerPieces, lt_min_iff] at this
      exact this.1.trans_eq (by simpa using hl)
    obtain ⟨y, A, B, C, C', -, -, -, hC, hC', e₁, h₁, e₂, h₂, hu⟩ := h.getElem?_pass hst hlt
    have hn : P ≠ (M.point i).2 := by
      rcases h.mark with h' | h' <;> omega
    obtain rfl : C' = C := by
      simp only [midBelow, midAbove, List.getElem?_mapIdx, hn, false_and, if_false,
        Nat.add_zero] at hC hC'
      exact Option.some.inj (hC'.symm.trans hC)
    obtain ⟨hs, es⟩ := h₁.split h₂
    obtain rfl : p = pointPiece y.2 A B (splitPointWord y.2
        (M.turnBelow i a x e ((M.point i).1, P)) (M.turnAbove i a x e ((M.point i).1, P))) := by
      rw [stackPieces, List.getElem?_zipWith, e₁, e₂] at hP
      exact (Option.some.inj hP).symm.trans es.symm
    refine isCapsCups_pointPiece hs (List.append_nil _).symm (fun p hp => ?_) (by simp)
    rw [splitPointWord] at hp
    split at hp <;> rcases List.mem_append.1 hp with hp | hp
    exacts [word _ (Or.inl rfl) _ p hp, word _ (Or.inr rfl) _ p hp, word _ (Or.inr rfl) _ p hp,
      word _ (Or.inl rfl) _ p hp]

/-- **The stack of the rows** does not depend on the side of the cut that the turnback is on. -/
theorem IsBandSite.stack_passRows (h : M.IsBandSite m i a P₀) (hx : 1 ≤ x)
    (hxL : x < (M.path i).length) :
    stackPieces (M.passRows m i a P₀ x false).lowLeft (M.passRows m i a P₀ x false).highLeft =
        stackPieces (M.passRows m i a P₀ x true).lowLeft (M.passRows m i a P₀ x true).highLeft ∧
      stackPieces (M.passRows m i a P₀ x false).lowRight (M.passRows m i a P₀ x false).highRight =
        stackPieces (M.passRows m i a P₀ x true).lowRight
          (M.passRows m i a P₀ x true).highRight := by
  have hst : ∀ e, IsPassState (M.path i).length x e := fun e => by
    unfold IsPassState
    split <;> omega
  have key : ∀ P, ¬(P = P₀ ∨ P = P₀ + 1) →
      (stackPieces (M.passLower m i a x false (M.point i).1)
        (M.passUpper m i a x false (M.point i).1))[P]? =
      (stackPieces (M.passLower m i a x true (M.point i).1)
        (M.passUpper m i a x true (M.point i).1))[P]? := by
    intro P hne
    by_cases hP : P < (levelWord u T.layers (M.point i).1).length
    · obtain ⟨y, A, B, C, C', hy, hA, hB, hC, hC', e₁, h₁, e₂, h₂, hu⟩ :=
        h.getElem?_pass (hst false) hP
      obtain ⟨y', A', B', D, D', hy', hA', hB', hD, hD', f₁, g₁, f₂, g₂, -⟩ :=
        h.getElem?_pass (hst true) hP
      obtain rfl := Option.some.inj (hy.symm.trans hy')
      obtain rfl := Option.some.inj (hA.symm.trans hA')
      obtain rfl := Option.some.inj (hB.symm.trans hB')
      have hn : P ≠ (M.point i).2 := by
        rcases h.mark with h' | h' <;> omega
      simp only [midBelow, midAbove, List.getElem?_mapIdx, hy, Option.map_some, hn, false_and,
        if_false, Nat.add_zero, Option.some.injEq] at hC hC' hD hD'
      subst hC hC' hD hD'
      simp only [stackPieces, List.getElem?_zipWith, e₁, e₂, f₁, f₂]
      refine congrArg some (((h₁.split h₂).2.symm.trans ?_).trans (g₁.split g₂).2)
      congr 1
      simp only [splitPointWord, turnBelow, turnAbove, hu]
      cases y.2 <;> simp
    · simp [stackPieces, List.getElem?_zipWith, passLower, lowerPieces, getElem?_levelPieces,
        List.getElem?_eq_none (Nat.le_of_not_lt hP)]
  constructor
  all_goals
    simp only [passRows, stackPieces, ← List.take_zipWith, ← List.drop_zipWith]
    refine List.ext_getElem? fun P => ?_
  · rw [List.getElem?_take, List.getElem?_take]
    split
    exacts [key P (by omega), rfl]
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact key _ (by omega)

end TangleMarking

end FoamCat

end
