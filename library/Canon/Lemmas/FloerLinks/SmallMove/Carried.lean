/-
Diagrams whose segments and ladders are carried by a bijection of the plane.
-/
import Canon.Lemmas.FloerLinks.SmallMove.TriangleOrder
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneRenamed
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# Carried diagrams

A bijection of the plane that takes the segments, ladder points and ladder centres of one diagram
to those of another, and middles of pieces to middles, gives a match of the diagrams and
isomorphisms of the state spaces of their resolutions that commute with the steps.

* `FloerLinks.SmallMove.IsCarrying`: the condition.
* `FloerLinks.SmallMove.IsCarrying.codeMatch`: the match.
* `FloerLinks.SmallMove.IsCarrying.resolutionEquiv`: the isomorphisms, with
  `FloerLinks.SmallMove.IsCarrying.foamMap_stepFoam_resolutionEquiv`.
* `FloerLinks.SmallMove.IsCarrying.between`: two carried diagrams.
-/

noncomputable section

open GlFoam

namespace FloerLinks.SmallMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram}

/-- The bijection `π` of the plane takes the segment `e` to `ε e` and the ladder of the crossing
`c` to that of `σ c`, signs and middles of pieces included. -/
structure IsCarrying (π : ℝ × ℝ ≃ ℝ × ℝ) (ε : Fin D.numEdges ≃ Fin D'.numEdges)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop where
  /-- The over segments correspond. -/
  over : ∀ c, D'.overEdge (σ c) = ε (D.overEdge c)
  /-- The under segments correspond. -/
  under : ∀ c, D'.underEdge (σ c) = ε (D.underEdge c)
  /-- The signs correspond. -/
  positive : ∀ c, D'.IsPositive (σ c) ↔ D.IsPositive c
  /-- The tails correspond. -/
  tail : ∀ e, π (D.tail e) = D'.tail (ε e)
  /-- The heads correspond. -/
  head : ∀ e, π (D.head e) = D'.head (ε e)
  /-- The points of the ladders correspond. -/
  node : ∀ c k, π (D.node c k) = D'.node (σ c) k
  /-- The centres of the ladders correspond. -/
  mid : ∀ c, π (D.ladderMid c) = D'.ladderMid (σ c)
  /-- Middles of pieces go to middles. -/
  middle : ∀ r x, D.pieceThickness r x ≠ 0 →
    π ((1 / 2 : ℝ) • (D.pieceTail x + D.pieceHead x)) =
      (1 / 2 : ℝ) • (π (D.pieceTail x) + π (D.pieceHead x))

namespace IsCarrying

variable {π : ℝ × ℝ ≃ ℝ × ℝ} {ε : Fin D.numEdges ≃ Fin D'.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (h : IsCarrying π ε σ)
include h

/-- Plain segments correspond. -/
theorem isPlain_iff (e : Fin D.numEdges) : D'.IsPlain (ε e) ↔ D.IsPlain e :=
  ⟨fun hp c => ⟨fun he => (hp (σ c)).1 (by rw [h.over, he]),
    fun he => (hp (σ c)).2 (by rw [h.under, he])⟩,
  fun hp c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    rw [h.over, h.under, ε.injective.ne_iff, ε.injective.ne_iff]
    exact hp c⟩

/-- Following segments correspond. -/
theorem follows_iff (a b : Fin D.numEdges) : D'.Follows (ε a) (ε b) ↔ D.Follows a b := by
  unfold DrawnDiagram.Follows
  rw [← h.tail, ← h.head, π.injective.eq_iff]

/-- The successors correspond. -/
theorem succEdge_eq (e : Fin D.numEdges) : D'.succEdge (ε e) = ε (D.succEdge e) :=
  D'.follows_iff.1 ((h.follows_iff _ _).2 (D.follows_iff.2 rfl))

/-- The segments of crossings correspond. -/
theorem strand_eq (c : Fin D.numCrossings) (b : Bool) :
    D'.strand (σ c, b) = ε (D.strand (c, b)) := by
  classical
  cases b <;> simp only [DrawnDiagram.strand, cond_true, cond_false, DrawnDiagram.leftStrand,
    DrawnDiagram.rightStrand] <;> by_cases hp : D.IsPositive c <;>
    simp [h.positive, hp, h.over, h.under]

/-- The arcs correspond. -/
theorem arcEnd_eq (x : Fin D.numCrossings × Bool) :
    D'.arcEnd (Prod.map σ id x) = Prod.map σ id (D.arcEnd x) := by
  classical
  obtain ⟨c, b⟩ := x
  have hit : ∀ n e, D'.succEdge^[n] (ε e) = ε (D.succEdge^[n] e) := fun n => by
    induction n with
    | zero => exact fun e => rfl
    | succ n ih =>
      intro e
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.succEdge_eq]
  have hlen : D'.arcLength (σ c, b) = D.arcLength (c, b) := by
    refine Nat.find_congr' fun {n} => not_congr ?_
    rw [h.strand_eq, hit]
    exact h.isPlain_iff _
  refine D'.strand_injective ?_
  show D'.strand (D'.arcEnd (σ c, b)) = D'.strand (σ (D.arcEnd (c, b)).1, (D.arcEnd (c, b)).2)
  rw [D'.strand_arcEnd, hlen, h.strand_eq, h.strand_eq, Prod.mk.eta, D.strand_arcEnd, hit]

/-- The components without crossings correspond. -/
theorem plainComponents_iff (S : Set (Fin D.numEdges)) :
    S ∈ D.plainComponents ↔ Equiv.Set.congr ε S ∈ D'.plainComponents := by
  have hreach : ∀ e x, Relation.ReflTransGen D'.Follows (ε e) (ε x) ↔
      Relation.ReflTransGen D.Follows e x := by
    intro e x
    refine ⟨fun hx => ?_, fun hx => hx.lift ε fun a b hab => (h.follows_iff a b).2 hab⟩
    have := hx.lift ε.symm (p := D.Follows) fun a b hab =>
      (h.follows_iff _ _).1 (by rwa [ε.apply_symm_apply, ε.apply_symm_apply])
    simpa [Function.onFun] using this
  have himg : ∀ e, ε '' {x | Relation.ReflTransGen D.Follows e x} =
      {x | Relation.ReflTransGen D'.Follows (ε e) x} := fun e => by
    ext x
    obtain ⟨x, rfl⟩ := ε.surjective x
    simp [hreach]
  rw [Equiv.Set.congr_apply]
  constructor
  · rintro ⟨e, rfl, hp⟩
    exact ⟨ε e, himg e, Set.forall_mem_image.2 fun x hx => (h.isPlain_iff x).2 (hp x hx)⟩
  · rintro ⟨e', he, hp⟩
    obtain ⟨e, rfl⟩ := ε.surjective e'
    exact ⟨e, ε.injective.image_injective (he.trans (himg e).symm),
      fun x hx => (h.isPlain_iff x).1 (hp _ (Set.mem_image_of_mem _ hx))⟩

/-- The match of the two diagrams. -/
def codeMatch : DrawnDiagram.CodeMatch D D' where
  crossing := σ
  positive_iff := h.positive
  arcEnd_map := h.arcEnd_eq
  loop := (Equiv.Set.congr ε).subtypeEquiv h.plainComponents_iff

variable (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)

/-- Corresponding pieces have corresponding ends and one thickness. -/
theorem piece_eq (r : D.State) (x : D.Piece) :
    D'.pieceTail (Sum.map ε (Prod.map σ id) x) = π (D.pieceTail x) ∧
      D'.pieceHead (Sum.map ε (Prod.map σ id) x) = π (D.pieceHead x) ∧
      D'.pieceThickness (h.codeMatch.stateEquiv hD hD' r) (Sum.map ε (Prod.map σ id) x) =
        D.pieceThickness r x := by
  classical
  rcases x with e | ⟨c, i⟩
  · refine ⟨(h.tail e).symm, (h.head e).symm, ?_⟩
    unfold DrawnDiagram.pieceThickness
    rw [Sum.map_inl, Sum.elim_inl, Sum.elim_inl]
    exact if_congr (h.isPlain_iff e) (by rw [hD, hD']) rfl
  · refine ⟨(h.node c _).symm, (h.node c _).symm, ?_⟩
    rw [Sum.map_inr, Prod.map_apply, id, DrawnDiagram.pieceThickness_inr_of_one _ hD',
      DrawnDiagram.pieceThickness_inr_of_one _ hD]
    exact congrArg (fun v => ladderLabel 1 1 v i) (h.codeMatch.val_stateEquiv hD hD' r c)

/-- The resolutions are renamed into each other. -/
theorem isRenaming_resolution (r : D.State) :
    PlaneWeb.IsRenaming π (D.resolution r)
      (D'.resolution (h.codeMatch.stateEquiv hD hD' r)) := by
  classical
  have hsurj : ∀ (E : DrawnDiagram) (R : E.State) (x : E.Piece), E.pieceThickness R x ≠ 0 →
      ∃ i, E.pieceAt R i = x := by
    intro E R x hx
    have hmem : E.pieceNumber x ∈ E.present R := by
      simp [DrawnDiagram.present, hx]
    obtain ⟨i, hi⟩ : E.pieceNumber x ∈ Set.range ((E.present R).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact ⟨i, by rw [DrawnDiagram.pieceAt, hi, Equiv.symm_apply_apply]⟩
  refine ⟨fun i => ?_, fun i' => ?_,
    fun i => h.middle r _ (D.pieceThickness_pieceAt r i), fun p a b e hab hbe hea => ?_⟩
  · obtain ⟨ht, hh, hth⟩ := h.piece_eq hD hD' r (D.pieceAt r i)
    obtain ⟨j, hj⟩ := hsurj D' _ _ (hth.trans_ne (D.pieceThickness_pieceAt r i))
    exact ⟨j, (congrArg D'.pieceTail hj).trans ht, (congrArg D'.pieceHead hj).trans hh,
      (congrArg (D'.pieceThickness _) hj).trans hth⟩
  · obtain ⟨x, hx⟩ :=
      (Equiv.sumCongr ε (Equiv.prodCongr σ (Equiv.refl (Fin 8)))).surjective
        (D'.pieceAt (h.codeMatch.stateEquiv hD hD' r) i')
    replace hx : Sum.map ε (Prod.map σ id) x =
        D'.pieceAt (h.codeMatch.stateEquiv hD hD' r) i' := hx
    obtain ⟨ht, hh, hth⟩ := h.piece_eq hD hD' r x
    rw [hx] at ht hh hth
    obtain ⟨i, hi⟩ := hsurj D r x (hth.symm.trans_ne (D'.pieceThickness_pieceAt _ i'))
    exact ⟨i, ht.trans (congrArg (π ∘ D.pieceTail) hi.symm),
      hh.trans (congrArg (π ∘ D.pieceHead) hi.symm),
      hth.trans (congrArg (D.pieceThickness r) hi.symm)⟩
  · obtain ⟨c, k, hk, rfl⟩ := exists_inner_of_three D r p hab hbe hea
    obtain ⟨i, hi⟩ := exists_farEnd_eq_around D r c hk a
    obtain ⟨j, hj⟩ := exists_farEnd_eq_around D r c hk b
    obtain ⟨l, hl⟩ := exists_farEnd_eq_around D r c hk e
    have hne : ∀ {x y : (D.resolution r).SegmentsAt (D.node c k)} {u v : Fin 3}, x ≠ y →
        (D.resolution r).farEnd x = D.node c (ladderAround k u) →
        (D.resolution r).farEnd y = D.node c (ladderAround k v) → u ≠ v := by
      rintro x y u v hxy hu hv rfl
      exact hxy ((D.resolution r).farEnd_injective (hu.trans hv.symm))
    simp only [hi, hj, hl, h.node]
    exact turnsLeft_around_iff D D' c (σ c) hk (hne hab hi hj) (hne hbe hj hl) (hne hea hl hi)

variable (N : ℕ)

/-- The isomorphism of the state spaces of corresponding resolutions. -/
def resolutionEquiv (r : D.State) :
    StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution (h.codeMatch.stateEquiv hD hD' r)) :=
  renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
    (DrawnDiagram.isDualWeb_resolution D' N _) (h.isRenaming_resolution hD hD' r)

/-- Membranes round corresponding quadrilaterals that turn alike correspond under the
renamings. -/
theorem foamMap_membrane_comp_renameEquiv {r r' : D.State} {P Q : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hs' : IsSquareStep (D'.resolution (h.codeMatch.stateEquiv hD hD' r))
      (D'.resolution (h.codeMatch.stateEquiv hD hD' r')) Q)
    (hQ : ∀ j, π (P j) = Q j) (hC : π (quadCentre P) = quadCentre Q)
    (hturn : ∀ j, 0 < det2 (P (j + 1) - P j) (quadCentre P - P j) ↔
      0 < det2 (Q (j + 1) - Q j) (quadCentre Q - Q j)) :
    (StateSpace.foamMap N ℤ (FoamBetween.membrane hs')).comp
        (renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
          (DrawnDiagram.isDualWeb_resolution D' N _)
          (h.isRenaming_resolution hD hD' r)).toLinearMap =
      (renameEquiv (DrawnDiagram.isDualWeb_resolution D N r')
          (DrawnDiagram.isDualWeb_resolution D' N _)
          (h.isRenaming_resolution hD hD' r')).toLinearMap.comp
        (StateSpace.foamMap N ℤ (FoamBetween.membrane hs)) :=
  foamMap_comp_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
    (DrawnDiagram.isDualWeb_resolution D N r') (DrawnDiagram.isDualWeb_resolution D' N _)
    (DrawnDiagram.isDualWeb_resolution D' N _) (h.isRenaming_resolution hD hD' r)
    (h.isRenaming_resolution hD hD' r') _ _ (isRenamed_membrane hs hs' (h.isRenaming_resolution hD hD' r)
      (h.isRenaming_resolution hD hD' r') hQ hC hturn)

/-- **The steps commute** with the isomorphisms. -/
theorem foamMap_stepFoam_resolutionEquiv (c : Fin D.numCrossings) (r r' : D.State)
    (hstep : D.IsStepAt c r r') :
    (StateSpace.foamMap N ℤ (D'.stepFoam
        ((h.codeMatch.isStepAt_iff hD hD' c r r').2 hstep))).comp
        (h.resolutionEquiv hD hD' N r).toLinearMap =
      (h.resolutionEquiv hD hD' N r').toLinearMap.comp
        (StateSpace.foamMap N ℤ (D.stepFoam hstep)) := by
  classical
  have hq : ∀ a b e f : Fin 8,
      (∀ j : Fin 4, π (![D.node c a, D.node c b, D.node c e, D.node c f] j) =
        ![D'.node (σ c) a, D'.node (σ c) b, D'.node (σ c) e, D'.node (σ c) f] j) := by
    intro a b e f j
    fin_cases j <;> exact h.node c _
  have hren : (StateSpace.foamMap N ℤ (D'.stepFoam
        ((h.codeMatch.isStepAt_iff hD hD' c r r').2 hstep))).comp
        (renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
          (DrawnDiagram.isDualWeb_resolution D' N _)
          (h.isRenaming_resolution hD hD' r)).toLinearMap =
      (renameEquiv (DrawnDiagram.isDualWeb_resolution D N r')
          (DrawnDiagram.isDualWeb_resolution D' N _)
          (h.isRenaming_resolution hD hD' r')).toLinearMap.comp
        (StateSpace.foamMap N ℤ (D.stepFoam hstep)) := by
    by_cases hp : D.IsPositive c
    · rw [DrawnDiagram.stepFoam,
        dif_pos (show D'.IsPositive (h.codeMatch.crossing c) from (h.positive c).2 hp),
        DrawnDiagram.stepFoam, dif_pos hp]
      refine h.foamMap_membrane_comp_renameEquiv hD hD' N _ _ (hq _ _ _ _) ?_ fun j => ?_
      · exact (congrArg π (D.quadCentre_inner c).2).trans
          ((h.mid c).trans (D'.quadCentre_inner (σ c)).2.symm)
      · exact iff_of_true (D.det2_inner_centre c j).2 (D'.det2_inner_centre (σ c) j).2
    · rw [DrawnDiagram.stepFoam,
        dif_neg (show ¬ D'.IsPositive (h.codeMatch.crossing c) from mt (h.positive c).1 hp),
        DrawnDiagram.stepFoam, dif_neg hp]
      refine h.foamMap_membrane_comp_renameEquiv hD hD' N _ _ (hq _ _ _ _) ?_ fun j => ?_
      · exact (congrArg π (D.quadCentre_inner c).1).trans
          ((h.mid c).trans (D'.quadCentre_inner (σ c)).1.symm)
      · exact iff_of_false (D.det2_inner_centre c j).1.not_gt
          (D'.det2_inner_centre (σ c) j).1.not_gt
  exact hren

omit h in
/-- Two carried diagrams are carried one to the other. -/
theorem between {D₁ D₂ : DrawnDiagram} {π₁ π : ℝ × ℝ ≃ ℝ × ℝ}
    {ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges} {ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges}
    {σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings}
    (h₁ : IsCarrying π₁ ε₁ σ₁) (h₂ : IsCarrying (π₁.trans π) ε₂ σ₂) (hD : D.IsUncoloured)
    (hD₁ : D₁.IsUncoloured) :
    IsCarrying π (ε₁.symm.trans ε₂) (σ₁.symm.trans σ₂) where
  over c := by
    obtain ⟨c, rfl⟩ := σ₁.surjective c
    simp [h₁.over, h₂.over]
  under c := by
    obtain ⟨c, rfl⟩ := σ₁.surjective c
    simp [h₁.under, h₂.under]
  positive c := by
    obtain ⟨c, rfl⟩ := σ₁.surjective c
    simp [h₁.positive, h₂.positive]
  tail e := by
    obtain ⟨e, rfl⟩ := ε₁.surjective e
    simpa [← h₁.tail] using h₂.tail e
  head e := by
    obtain ⟨e, rfl⟩ := ε₁.surjective e
    simpa [← h₁.head] using h₂.head e
  node c k := by
    obtain ⟨c, rfl⟩ := σ₁.surjective c
    simpa [← h₁.node] using h₂.node c k
  mid c := by
    obtain ⟨c, rfl⟩ := σ₁.surjective c
    simpa [← h₁.mid] using h₂.mid c
  middle r x hx := by
    obtain ⟨r, rfl⟩ := (h₁.codeMatch.stateEquiv hD hD₁).surjective r
    obtain ⟨x, rfl⟩ :=
      (Equiv.sumCongr ε₁ (Equiv.prodCongr σ₁ (Equiv.refl (Fin 8)))).surjective x
    obtain ⟨ht, hh, hth⟩ := h₁.piece_eq hD hD₁ r x
    change D₁.pieceThickness _ (Sum.map ε₁ (Prod.map σ₁ id) x) ≠ 0 at hx
    rw [hth] at hx
    show π ((1 / 2 : ℝ) • (D₁.pieceTail (Sum.map ε₁ (Prod.map σ₁ id) x) +
      D₁.pieceHead (Sum.map ε₁ (Prod.map σ₁ id) x))) = (1 / 2 : ℝ) •
        (π (D₁.pieceTail (Sum.map ε₁ (Prod.map σ₁ id) x)) +
          π (D₁.pieceHead (Sum.map ε₁ (Prod.map σ₁ id) x)))
    rw [ht, hh, ← h₁.middle r x hx]
    exact h₂.middle r x hx

end IsCarrying

end FloerLinks.SmallMove
