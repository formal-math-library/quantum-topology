/-
The pigments of coloured resolutions on the strands through the crossings of a placed third move.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ThirdMoveUnique.StrandColours
import Canon.Lemmas.FloerLinks.Sweep.LocalStep
import Canon.Lemmas.FoamCategories.Reidemeister.BigonColours
import Canon.Lemmas.FoamCategories.Reidemeister.BigonEntries
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMaps

/-!
# Colours run along the strands of a placed third move

Thirteen strands run between and beyond the five crossings of a placed third move.  A coloured
resolution has one pigment on each: through a smoothed crossing they go straight on, through a thick
edge two different ones go straight on or change places.  A map made of pieces in the disc joins
only colourings with the same pigments on the six strands at the rim, and a step at a crossing loses
nothing of it where the pigments stay on their sides.

* `FoamCat.strands`: the pigments on the strands.
* `FoamCat.eq_of_strands`: **a colouring is told by the outside and the strands.**
* `FoamCat.Runs`: pigments that go through the crossings of a corner.
* `FoamCat.KeepsRim`: maps that keep the pigments at the rim.
* `FoamCat.mapEntries_eq_zero_of_down_comp`: **a step down loses nothing** of a map.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness FloerLinks.ThirdMove
open GlFoam.BraidCorner KhovanovStudies.LasagnaBraid
open FloerLinks FloerLinks.Sweep FloerLinks.Locality FurtherTheory.ThirdMoveUnique

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {P : Placed}

/-- The number of the strand at an end of one of the five crossings: `0`, `1` and `2` come in,
`7`, `8` and `9` leave. -/
def placedStrand : Fin 5 → Fin 8 → Fin 13 :=
  ![![0, 1, 0, 0, 0, 0, 10, 3], ![10, 2, 0, 0, 0, 0, 4, 11], ![3, 11, 0, 0, 0, 0, 12, 7],
    ![12, 4, 0, 0, 0, 0, 6, 5], ![5, 6, 0, 0, 0, 0, 9, 8]]

/-- The thirteen strands between and beyond the five crossings have one pigment each. -/
theorem exists_strandPigments (x : Coloured N P.E) : ∃ w : Fin 13 → Fin N,
    (∀ (n : Fin 13) e, P.E.tail e = intPoint (links.getD n (0, 0)).1 →
      pigments x (.inl e) = {w n}) ∧
      ∀ a k, IsEnd k → pigments x (.inr (P.split (.inr a), k)) = {w (placedStrand a k)} := by
  choose e he _ ht hh using exists_link P.inside P.fits
  have hz : ∀ n, P.E.pieceThickness x.1 (.inl (e n)) = 1 := fun n => by
    simp [pieceThickness, he n, P.uncoloured (e n)]
  choose w hw using fun n =>
    Finset.card_eq_one.1 (((isPieceColouring_pigments x).card _).trans (hz n))
  refine ⟨w, fun n f hf => ?_, fun a k hk => ?_⟩
  · rw [P.E.tail_injective (hf.trans (ht n).symm), hw]
  have ends : ∀ a k, IsEnd k → ∃ j : Fin 8, (ladderSource k = j ∨ ladderTarget k = j) ∧
      ((links.getD (placedStrand a k : Fin 13) (0, 0)).1 = Lattice.innerNode (origin a) j ∨
        (links.getD (placedStrand a k : Fin 13) (0, 0)).2 = Lattice.innerNode (origin a) j) := by
    decide +kernel
  obtain ⟨j, hj, h⟩ := ends a k hk
  have hp : P.E.tail (e (placedStrand a k)) = P.E.node (P.split (.inr a)) j ∨
      P.E.head (e (placedStrand a k)) = P.E.node (P.split (.inr a)) j := by
    rw [ht, hh, (node_inside P.inside a).1]
    exact h.imp (congrArg intPoint) (congrArg intPoint)
  rw [← hw]
  refine pigmentsAt_of_piece (z := .inl (e _)) hp (by rw [hz]; exact one_ne_zero) hp _ ?_
    (hj.imp (congrArg (P.E.node _)) (congrArg (P.E.node _)))
  rw [thickness_end P.uncoloured x.1 _ hk]
  exact one_ne_zero

/-- The pigments on the thirteen strands. -/
def strands (x : Coloured N P.E) : Fin 13 → Fin N :=
  (exists_strandPigments x).choose

/-- The segments between the crossings have the pigments of their strands. -/
theorem pigments_link (x : Coloured N P.E) {n : Fin 13} {e : Fin P.E.numEdges}
    (he : P.E.tail e = intPoint (links.getD n (0, 0)).1) : pigments x (.inl e) = {strands x n} :=
  (exists_strandPigments x).choose_spec.1 n e he

/-- The ends of the crossings have the pigments of their strands. -/
theorem pigments_end (x : Coloured N P.E) (a : Fin 5) {k : Fin 8} (hk : IsEnd k) :
    pigments x (.inr (P.split (.inr a), k)) = {strands x (placedStrand a k)} :=
  (exists_strandPigments x).choose_spec.2 a k hk

/-- **The strands that reach the rim have the pigments of the outside.** -/
theorem strands_eq_of_outside {x y : Coloured N P.E} (ho : SameOuterColours disc x.2.1 y.2.1) :
    ∀ n ∈ ([0, 1, 2, 7, 8, 9] : List (Fin 13)), strands x n = strands y n := by
  intro n hn
  obtain ⟨e, he, hin, ht, hh⟩ := exists_link P.inside P.fits n
  have hz : ∀ r : P.E.State, P.E.pieceThickness r (.inl e) ≠ 0 := fun r => by
    simp [pieceThickness, he, P.uncoloured e]
  have rim : ∀ n ∈ ([0, 1, 2, 7, 8, 9] : List (Fin 13)),
      (∀ f, Inside (Lattice.seg allPlaces links f) →
        (Lattice.seg allPlaces links f).2 ≠ (links.getD n (0, 0)).1) ∨
      ∀ f, Inside (Lattice.seg allPlaces links f) →
        (Lattice.seg allPlaces links f).1 ≠ (links.getD n (0, 0)).2 := by
    decide +kernel
  obtain ⟨p, hp, f, hfd, hfp⟩ : ∃ p, (P.E.tail e = p ∨ P.E.head e = p) ∧
      ∃ f, ¬InDisc P.E disc f ∧ (P.E.tail f = p ∨ P.E.head f = p) := by
    rcases rim n hn with h | h
    · obtain ⟨f, hf, -⟩ := P.E.existsUnique_prev e
      refine ⟨_, .inl rfl, f, fun hd => ?_, .inr hf⟩
      obtain ⟨f₀, hf₀, -, q⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside) hd
      exact h f₀ ((inDisc_iff _).1 hf₀) (intPoint_injective (q.symm.trans (hf.trans ht)))
    · obtain ⟨f, hf, -⟩ := P.E.existsUnique_next e
      refine ⟨_, .inr rfl, f, fun hd => ?_, .inl hf⟩
      obtain ⟨f₀, hf₀, q, -⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside) hd
      exact h f₀ ((inDisc_iff _).1 hf₀) (intPoint_injective (q.symm.trans (hf.trans hh)))
  obtain ⟨z, hz', hleave, hzp⟩ :=
    exists_piece_of_leaves convex_disc nonempty_interior_disc P.fits P.uncoloured hfd hfp
  refine Finset.singleton_injective ?_
  rw [← pigments_link x ht, ← pigments_link y ht,
    ← pigmentsAt_of_piece (z := .inl e) hp (hz _) hp z (hz' _) hzp,
    ← pigmentsAt_of_piece (z := .inl e) hp (hz _) hp z (hz' _) hzp]
  exact pigments_eq_of_leaves ho (hz' _) (hz' _) hleave

/-- Through a smoothed crossing the pigments go straight on. -/
theorem strands_smoothed {x : Coloured N P.E} {a : Fin 5}
    (h : (x.1 (P.split (.inr a)) : ℕ) = 0) :
    strands x (placedStrand a 7) = strands x (placedStrand a 0) ∧
      strands x (placedStrand a 6) = strands x (placedStrand a 1) := by
  have hp := pieceThickness_smooth P.uncoloured h
  obtain ⟨h₁, h₀, -, -⟩ := (isPieceColouring_pigments x).straight (c := P.split (.inr a))
    (by simp [hp]) (by simp [hp])
  unfold IsStraightAt at h₁
  rw [pigments_end x a (by decide), pigments_end x a (by decide)] at h₀ h₁
  exact ⟨(Finset.singleton_injective h₀).symm, (Finset.singleton_injective h₁).symm⟩

/-- Through a thick edge two different pigments go, straight on or not. -/
theorem strands_thick {x : Coloured N P.E} {a : Fin 5} (h : (x.1 (P.split (.inr a)) : ℕ) = 1) :
    strands x (placedStrand a 0) ≠ strands x (placedStrand a 1) ∧
      (strands x (placedStrand a 7) = strands x (placedStrand a 0) ∧
          strands x (placedStrand a 6) = strands x (placedStrand a 1) ∨
        strands x (placedStrand a 7) = strands x (placedStrand a 1) ∧
          strands x (placedStrand a 6) = strands x (placedStrand a 0)) := by
  have h₁ := ((isPieceColouring_pigments x).disjoint (c := P.split (.inr a))
    (by simp [pieceThickness_crossing P.uncoloured h])).1
  have h₂ := pigments_union P.uncoloured x (P.split (.inr a))
  rw [pigments_end x a (by decide), pigments_end x a (by decide)] at h₁ h₂
  rw [pigments_end x a (by decide), pigments_end x a (by decide)] at h₂
  rw [Finset.disjoint_singleton] at h₁
  simp only [Finset.singleton_inj] at h₂
  exact ⟨h₁, h₂.imp (fun h => ⟨h.2.symm, h.1.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The left strand changes its pigment. -/
theorem slideWeight_ne_zero_iff {x : Coloured N P.E} {a : Fin 5} :
    slideWeight (P.split (.inr a)) x ≠ 0 ↔
      strands x (placedStrand a 0) ≠ strands x (placedStrand a 6) := by
  rw [ne_eq, slideWeight_eq_zero_iff P.uncoloured, pigments_end x a (by decide),
    pigments_end x a (by decide), Finset.singleton_inj]

/-- **A colouring is told by the outside and the strands.** -/
theorem eq_of_strands {x y : Coloured N P.E} (h : x.1 = y.1)
    (ho : SameOuterColours disc x.2.1 y.2.1) (hw : strands x = strands y) : x = y := by
  refine coloured_ext h (funext fun z => ?_)
  have hκ := isPieceColouring_pigments x
  have hκ' := isPieceColouring_pigments y
  by_cases hz : P.E.pieceThickness x.1 z = 0
  · rw [Finset.card_eq_zero.1 ((hκ.card _).trans hz),
      Finset.card_eq_zero.1 ((hκ'.card _).trans (h ▸ hz))]
  by_cases hd : P.E.pieceTail z ∈ disc ∧ P.E.pieceHead z ∈ disc
  swap
  · exact pigments_eq_of_leaves ho hz (h ▸ hz) (not_and_or.1 hd)
  obtain ⟨w, ht, -, ⟨a, k, rfl, rfl⟩ | ⟨n, e, rfl, rfl⟩⟩ :=
    P.inner_cases (P.E.isValidPiece_of_present hz) hd.1 hd.2
  · have h₀ := pigments_end x a (k := 0) (by decide)
    have h₁ := pigments_end x a (k := 1) (by decide)
    have h₆ := pigments_end x a (k := 6) (by decide)
    have h₇ := pigments_end x a (k := 7) (by decide)
    rw [hw, ← pigments_end y a (by decide)] at h₀ h₁ h₆ h₇
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one P.uncoloured x.1 (P.split (.inr a)))
      with q | q
    · have q' := h ▸ q
      obtain ⟨-, -, a₂, a₃⟩ := hκ.straight (c := P.split (.inr a))
        (by simp [pieceThickness_smooth P.uncoloured q])
        (by simp [pieceThickness_smooth P.uncoloured q])
      obtain ⟨-, -, b₂, b₃⟩ := hκ'.straight (c := P.split (.inr a))
        (by simp [pieceThickness_smooth P.uncoloured q'])
        (by simp [pieceThickness_smooth P.uncoloured q'])
      rw [pieceThickness_smooth P.uncoloured q] at hz
      fin_cases k
      exacts [h₀, h₁, a₂.trans (h₀.trans b₂.symm), a₃.trans (h₁.trans b₃.symm), absurd rfl hz,
        absurd rfl hz, h₆, h₇]
    · have q' := h ▸ q
      obtain ⟨-, -, a₄, a₅, a₂, -⟩ := hκ.disjoint (c := P.split (.inr a))
        (by simp [pieceThickness_crossing P.uncoloured q])
      obtain ⟨-, -, b₄, b₅, b₂, -⟩ := hκ'.disjoint (c := P.split (.inr a))
        (by simp [pieceThickness_crossing P.uncoloured q'])
      rw [pieceThickness_crossing P.uncoloured q] at hz
      fin_cases k
      exacts [h₀, h₁, a₂.trans ((congrArg₂ _ h₀ h₁).trans b₂.symm), absurd rfl hz,
        a₄.trans (h₁.trans b₄.symm), a₅.trans (h₆.trans b₅.symm), h₆, h₇]
  · rw [pigments_link x ht, pigments_link y ht, hw]

/-- **Maps made of pieces in the disc join colourings that agree outside.** -/
theorem sameOuterColours_of_isPieceSum {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}
    {L : List (LocalTerm N)} {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r')} (h : IsPieceSum disc L φ) {γ δ}
    (hne : mapEntries φ γ δ ≠ 0) : SameOuterColours disc γ.1 δ.1 := by
  classical
  obtain ⟨-, W, hW, rfl⟩ := h
  rw [mapEntries_sum, Matrix.sum_apply] at hne
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mapEntries_smul, Matrix.smul_apply, mapEntries_foamMap] at hk
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hk)
  obtain ⟨-, hb, ht⟩ := Finset.mem_filter.1 hy
  rw [← hb, ← ht]
  exact fun i i' hi h₁ h₂ => RootValue.bottomPigments_eq_topPigments (strictConvex_roundDisc _ _)
    (isCompact_roundDisc _ _).isClosed (hW k) y h₁ h₂ hi

/-- Pigments `a` and `b` go through a crossing and come out as `c` and `d`, from the left. -/
def Crosses {C : Type*} (thick : Fin 2) (a b c d : C) : Prop :=
  (thick = 0 → c = a ∧ d = b) ∧ (thick = 1 → a ≠ b ∧ (c = a ∧ d = b ∨ c = b ∧ d = a))

/-- Pigments on the strands go through the crossings of a corner. -/
def Runs {C : Type*} (l : Bool) (x : BraidCorner) (w : Fin 13 → C) : Prop :=
  ∀ a, Crosses (x.choice (braidThree l) a) (w (placedStrand a 0)) (w (placedStrand a 1))
    (w (placedStrand a 7)) (w (placedStrand a 6))

/-- The pigments through the crossings of a corner, written out. -/
theorem runs_iff {C : Type*} {x : BraidCorner} {w : Fin 13 → C} :
    (Runs true x w ↔ Crosses (x.mask 0) (w 0) (w 1) (w 3) (w 10) ∧
      Crosses (x.mask 1) (w 10) (w 2) (w 11) (w 4) ∧ Crosses (x.mask 2) (w 3) (w 11) (w 7) (w 12) ∧
        (w 5 = w 12 ∧ w 6 = w 4) ∧ w 8 = w 5 ∧ w 9 = w 6) ∧
    (Runs false x w ↔ (w 3 = w 0 ∧ w 10 = w 1) ∧ Crosses (x.mask 0) (w 10) (w 2) (w 11) (w 4) ∧
      Crosses (x.mask 1) (w 3) (w 11) (w 7) (w 12) ∧ Crosses (x.mask 2) (w 12) (w 4) (w 5) (w 6) ∧
        w 8 = w 5 ∧ w 9 = w 6) := by
  have h₁ : x.choice (braidThree true) = _ := x.choice_lowerThree
  have h₂ : x.choice (braidThree false) = _ := x.choice_upperThree
  simp [Runs, Fin.forall_fin_succ, h₁, h₂, placedStrand, Crosses]

section Steps

variable {D D' : DrawnDiagram} {c : Fin D.numCrossings} {s s' : D.State} {r : D'.State}

/-- The map joins the colourings that differ by one pigment round a crossing, and no others. -/
def IsStepMap (σ : StateSpace N ℤ (D.resolution s) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution s')) : Prop :=
  ∀ γ δ, mapEntries σ γ δ ≠ 0 ↔ ∃ a, D.IsPigmentChange a (D.pieceThickness s) (D.pieceThickness s')
    (pigments (⟨s, γ⟩ : Coloured N D)) (pigments (⟨s', δ⟩ : Coloured N D))

/-- The steps at a crossing do. -/
theorem isStepMap_step (hD : D.IsUncoloured) (hne : ∀ d, d ≠ c → s' d = s d)
    (hc : (s' c : ℕ) = s c + 1) :
    IsStepMap (riseMap N hne hc) ∧ IsStepMap (fallMap N hne hc) := by
  classical
  obtain ⟨up, down⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have col : ∀ {r : D.State} (γ : {γ // γ ∈ (D.resolution r).colourings N}),
      (D.resolution r).IsColouring γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  rw [riseMap, fallMap,
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N s) (D.isDualWeb_resolution N s'),
    ← SlabFoam.map_toSlab (D.isDualWeb_resolution N s') (D.isDualWeb_resolution N s)]
  constructor <;> intro γ δ <;> rw [mapEntries_slabFoam]
  · refine (up.colourMatrix_ne_zero_iff (D.isFillable_resolution _ _ (col γ))
      (D.isFillable_resolution _ _ (col δ))).trans ?_
    rw [webColour_pieceThickness, webColour_pieceThickness]
    exact ⟨fun h => h.2.2, fun h => ⟨col γ, col δ, h⟩⟩
  · refine (down.colourMatrix_ne_zero_iff (D.isFillable_resolution _ _ (col γ))
      (D.isFillable_resolution _ _ (col δ))).trans ?_
    rw [webColour_pieceThickness, webColour_pieceThickness]
    exact ⟨fun h => h.2.2, fun h => ⟨col γ, col δ, h⟩⟩

variable {σ : StateSpace N ℤ (D.resolution s) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution s')}
  (hσ : IsStepMap σ) (hD : D.IsUncoloured) (hne : ∀ d, d ≠ c → s' d = s d)
  (hc : (s' c : ℕ) + s c = 1)

include hσ hD hne hc

/-- **A step loses nothing** where the left strand changes its pigment. -/
theorem mapEntries_eq_zero_of_step_comp {φ : StateSpace N ℤ (D'.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution s)} (h : σ ∘ₗ φ = 0)
    (γ : {γ // γ ∈ (D'.resolution r).colourings N}) {δ : {γ // γ ∈ (D.resolution s).colourings N}}
    (hδ : slideWeight c (⟨s, δ⟩ : Coloured N D) ≠ 0) : mapEntries φ γ δ = 0 := by
  classical
  have hs : (s' c : ℕ) = 0 ∧ (s c : ℕ) = 1 ∨ (s' c : ℕ) = 1 ∧ (s c : ℕ) = 0 := by omega
  obtain ⟨ε, a, ha⟩ := exists_change hD hδ hne hc
  have key := congrFun (congrFun (congrArg mapEntries h) γ) ε
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single δ
    (fun δ' _ hδ' => ?_) fun hn => absurd (Finset.mem_univ _) hn] at key
  · exact (mul_eq_zero.1 key).resolve_right ((hσ δ ε).2 ⟨a, ha⟩)
  · refine mul_eq_zero_of_right _ (by_contra fun h0 => hδ' ?_)
    obtain ⟨b, hb⟩ := (hσ δ' ε).1 h0
    have e := coloured_ext (x := (⟨s, δ'⟩ : Coloured N D)) (y := ⟨s, δ⟩) rfl
      (eq_of_changes hD hs (isPieceColouring_pigments (⟨s', ε⟩ : Coloured N D)) hb.symm ha.symm)
    exact eq_of_heq (Sigma.mk.inj e).2

/-- **What comes by a step tells the map** where the left strand changes its pigment. -/
theorem mapEntries_eq_zero_of_comp_step {φ : StateSpace N ℤ (D.resolution s') →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution r)} (h : φ ∘ₗ σ = 0)
    {δ : {γ // γ ∈ (D.resolution s').colourings N}}
    (hδ : slideWeight c (⟨s', δ⟩ : Coloured N D) ≠ 0)
    (γ : {γ // γ ∈ (D'.resolution r).colourings N}) : mapEntries φ δ γ = 0 := by
  classical
  have hs : (s c : ℕ) = 0 ∧ (s' c : ℕ) = 1 ∨ (s c : ℕ) = 1 ∧ (s' c : ℕ) = 0 := by omega
  obtain ⟨ε, a, ha⟩ := exists_change hD hδ (fun d hd => (hne d hd).symm) ((add_comm _ _).trans hc)
  have key := congrFun (congrFun (congrArg mapEntries h) ε) γ
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single δ
    (fun δ' _ hδ' => ?_) fun hn => absurd (Finset.mem_univ _) hn] at key
  · exact (mul_eq_zero.1 key).resolve_left ((hσ ε δ).2 ⟨a, ha.symm⟩)
  · refine mul_eq_zero_of_left (by_contra fun h0 => hδ' ?_) _
    obtain ⟨b, hb⟩ := (hσ ε δ').1 h0
    have e := coloured_ext (x := (⟨s', δ'⟩ : Coloured N D)) (y := ⟨s', δ⟩) rfl
      (eq_of_changes hD hs (isPieceColouring_pigments (⟨s, ε⟩ : Coloured N D)) hb ha.symm)
    exact eq_of_heq (Sigma.mk.inj e).2

end Steps

section Corners

variable {l : Bool} {o : Fin P.m → Fin 2} {x : BraidCorner}

/-- The pigments on the strands of a coloured corner. -/
def cornerStrands (γ : {γ // γ ∈ (P.E.resolution (splitState P.uncoloured P.split
    (o, x.choice (braidThree l)))).colourings N}) : Fin 13 → Fin N :=
  strands (⟨_, γ⟩ : Coloured N P.E)

/-- They go through its crossings. -/
theorem runs_cornerStrands (γ : {γ // γ ∈ (P.E.resolution (splitState P.uncoloured P.split
    (o, x.choice (braidThree l)))).colourings N}) : Runs l x (cornerStrands γ) := fun a => by
  have h := val_splitState P.uncoloured P.split (o, x.choice (braidThree l)) (.inr a)
  exact ⟨fun h' => strands_smoothed (x := ⟨_, γ⟩) (h.trans (congrArg Fin.val h')),
    fun h' => strands_thick (x := ⟨_, γ⟩) (h.trans (congrArg Fin.val h'))⟩

/-- The strands that reach the rim have the same pigments. -/
def SameRim {C : Type*} (w w' : Fin 13 → C) : Prop :=
  w 0 = w' 0 ∧ w 1 = w' 1 ∧ w 2 = w' 2 ∧ w 7 = w' 7 ∧ w 8 = w' 8 ∧ w 9 = w' 9

/-- The strand that enters a crossing of a cube on the left changes its pigment. -/
def Slides {C : Type*} (l : Bool) (i : Fin 3) (w : Fin 13 → C) : Prop :=
  w (placedStrand (braidThree l i) 0) ≠ w (placedStrand (braidThree l i) 6)

variable {l' : Bool} {y z : BraidCorner} {i : Fin 3}

/-- The map joins colourings of two corners only where they agree on the rim. -/
def KeepsRim (φ : PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y) : Prop :=
  ∀ γ δ, mapEntries φ γ δ ≠ 0 → SameRim (cornerStrands γ) (cornerStrands δ)

/-- Maps made of pieces in the disc do. -/
theorem keepsRim_of_isPieceSum {φ : PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    {L : List (LocalTerm N)} (h : IsPieceSum disc L φ) : KeepsRim φ := fun γ δ hne => by
  have := strands_eq_of_outside (x := ⟨_, γ⟩) (y := ⟨_, δ⟩) (sameOuterColours_of_isPieceSum h hne)
  simpa [SameRim, cornerStrands] using this

/-- The crossing of an edge of a cube. -/
theorem drop_values (hd : IsDrop i y z) :
    (∀ d, d ≠ P.split (.inr (braidThree l i)) →
      splitState P.uncoloured P.split (o, z.choice (braidThree l)) d =
        splitState P.uncoloured P.split (o, y.choice (braidThree l)) d) ∧
    (splitState P.uncoloured P.split (o, z.choice (braidThree l))
        (P.split (.inr (braidThree l i))) : ℕ) = 0 ∧
      (splitState P.uncoloured P.split (o, y.choice (braidThree l))
        (P.split (.inr (braidThree l i))) : ℕ) = 1 := by
  have v := fun x => val_splitState P.uncoloured P.split (o, choice (braidThree l) x)
    (.inr (braidThree l i))
  exact ⟨fun d hd' => ((fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
    hd).1 d hd').symm, (v z).trans (by simp [hd.2.1]), (v y).trans (by simp [hd.1])⟩

/-- The steps of a cube are steps at a crossing. -/
theorem isStepMap_cube (hd : IsDrop i y z) :
    IsStepMap ((placedCube P N l o).down hd) ∧ IsStepMap ((placedCube P N l o).up hd) := by
  obtain ⟨h₁, h₂⟩ := fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o hd
  rw [placedCube_down, cubeMap_eq_fallMap]
  exact (isStepMap_step P.uncoloured h₁ h₂).symm

variable {φ : PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}

/-- Such a map is zero if it vanishes where the rim allows entries. -/
theorem KeepsRim.eq_zero (hφ : KeepsRim φ) (h : ∀ γ δ, Runs l x (cornerStrands γ) →
    Runs l' y (cornerStrands δ) → SameRim (cornerStrands γ) (cornerStrands δ) →
      mapEntries φ γ δ = 0) : φ = 0 := by
  refine mapEntries_injective fun γ δ => by_contra fun hne => ?_
  rw [mapEntries_zero, Matrix.zero_apply] at hne
  exact hne (h γ δ (runs_cornerStrands γ) (runs_cornerStrands δ) (hφ γ δ hne))

/-- **A step down loses nothing** of a map where the strands change pigments. -/
theorem mapEntries_eq_zero_of_down_comp (hd : IsDrop i y z)
    (h : (placedCube P N l' o).down hd ∘ₗ φ = 0) (γ) {δ} (hs : Slides l' i (cornerStrands δ)) :
    mapEntries φ γ δ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := drop_values (P := P) (l := l') (o := o) hd
  exact mapEntries_eq_zero_of_step_comp (isStepMap_cube hd).1 P.uncoloured h₁ (by rw [h₂, h₃]) h γ
    (slideWeight_ne_zero_iff.2 hs)

/-- Neither does a step up. -/
theorem mapEntries_eq_zero_of_up_comp (hd : IsDrop i z y)
    (h : (placedCube P N l' o).up hd ∘ₗ φ = 0) (γ) {δ} (hs : Slides l' i (cornerStrands δ)) :
    mapEntries φ γ δ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := drop_values (P := P) (l := l') (o := o) hd
  exact mapEntries_eq_zero_of_step_comp (isStepMap_cube hd).2 P.uncoloured
    (fun d hd => (h₁ d hd).symm) (by rw [h₂, h₃]) h γ (slideWeight_ne_zero_iff.2 hs)

/-- **What comes by a step up tells a map** where the strands change pigments. -/
theorem mapEntries_eq_zero_of_comp_up (hd : IsDrop i x z)
    (h : φ ∘ₗ (placedCube P N l o).up hd = 0) {γ} (hs : Slides l i (cornerStrands γ)) (δ) :
    mapEntries φ γ δ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := drop_values (P := P) (l := l) (o := o) hd
  exact mapEntries_eq_zero_of_comp_step (isStepMap_cube hd).2 P.uncoloured
    (fun d hd => (h₁ d hd).symm) (by rw [h₂, h₃]) h (slideWeight_ne_zero_iff.2 hs) δ

end Corners

end FoamCat
