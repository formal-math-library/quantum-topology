/-
The chain map of renumbering the crossings of a diagram.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.CarriedDiagram
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps

/-!
# Renumbering crossings

A diagram with its crossings numbered in another order has the same resolutions up to the order of
their segments, and the straight foams between them commute with the foams of the steps.  With
the signs of reordering the factors they form the map of the isotopy that does not move.

## Main definitions

* `FoamCat.renumber D σ`: the diagram whose crossing `σ c` is the crossing `c` of `D`.

## Main results

* `FoamCat.exists_isTracingMap_renumber`: it has the map of the constant isotopy and `σ`.
-/

open GlFoam

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The diagram with the crossing `c` numbered `σ c`. -/
abbrev renumber (D : DrawnDiagram) (σ : Equiv.Perm (Fin D.numCrossings)) : DrawnDiagram where
  numEdges := D.numEdges
  tail := D.tail
  head := D.head
  colour := D.colour
  colour_pos := D.colour_pos
  tail_ne_head := D.tail_ne_head
  existsUnique_next := D.existsUnique_next
  existsUnique_prev := D.existsUnique_prev
  colour_next := D.colour_next
  numCrossings := D.numCrossings
  overEdge c := D.overEdge (σ.symm c)
  underEdge c := D.underEdge (σ.symm c)
  crossing_injective := by
    have h := D.crossing_injective.comp (Equiv.sumCongr σ.symm σ.symm).injective
    convert h using 1
    funext x
    rcases x with a | a <;> rfl
  crosses c := D.crosses _
  meet e e' hne h := D.meet e e' hne fun c => by
    have := h (σ c)
    simpa using this
  quad_edge c := D.quad_edge _
  quad_quad c c' hne := D.quad_quad _ _ fun h => hne (σ.symm.injective h)

/-- The foams of a step at one quadrilateral of two diagrams commute with subdivisions between
their resolutions. -/
theorem foamMap_stepFoam_comm {D D' : DrawnDiagram} (hD : D.IsUncoloured) (N : ℕ)
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {r r' : D.State} {R R' : D'.State}
    {p : Fin (D'.resolution R).numEdges → Fin (D.resolution r).numEdges}
    {p' : Fin (D'.resolution R').numEdges → Fin (D.resolution r').numEdges}
    (h₀ : IsSubdivision (D.resolution r) (D'.resolution R) p)
    (h₁ : IsSubdivision (D.resolution r') (D'.resolution R') p')
    (hn : D'.node c' = D.node c) (hpos : D'.IsPositive c' ↔ D.IsPositive c)
    (h : D.IsStepAt c r r') (h' : D'.IsStepAt c' R R') :
    (StateSpace.foamMap N ℤ (D'.stepFoam h')).comp
        (h₀.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap =
      (h₁.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap.comp
        (StateSpace.foamMap N ℤ (D.stepFoam h)) := by
  classical
  have key : ∀ {P P' : Fin 4 → ℝ × ℝ} (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
      (hs' : IsSquareStep (D'.resolution R) (D'.resolution R') P'), P' = P →
      (∃ k x, unionTail (D.resolution r) (D.resolution r') x = P k ∧
        unionHead (D.resolution r) (D.resolution r') x = P (k + 1)) →
      (∃ k x, unionTail (D.resolution r) (D.resolution r') x = P (k + 1) ∧
        unionHead (D.resolution r) (D.resolution r') x = P k) →
      (StateSpace.foamMap N ℤ (FoamBetween.membrane hs')).comp
          (h₀.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap =
        (h₁.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap.comp
          (StateSpace.foamMap N ℤ (FoamBetween.membrane hs)) := by
    intro P P' hs hs' e ha hb
    subst e
    exact h₀.foamMap_membrane_comm h₁ hs hs' ha hb
  have hlt : ∀ s : D.State, (s c : ℕ) < 2 := fun s => by
    have := (s c).2
    have e1 : D.leftColour c = 1 := hD _
    have e2 : D.rightColour c = 1 := hD _
    omega
  have := hlt r
  have := hlt r'
  by_cases hp : D.IsPositive c
  · have hv : (r c : ℕ) = r' c + 1 := (if_pos hp).mp h.2
    obtain ⟨i, hit, hih⟩ := D.exists_segment_of_piece r' (x := .inr (c, 3))
      (by rw [D.pieceThickness_inr_of_one hD, show (r' c : ℕ) = 0 by omega]; decide)
    obtain ⟨j, hjt, hjh⟩ := D.exists_segment_of_piece r (x := .inr (c, 5))
      (by rw [D.pieceThickness_inr_of_one hD, show (r c : ℕ) = 1 by omega]; decide)
    rw [DrawnDiagram.stepFoam, dif_pos (hpos.2 hp), DrawnDiagram.stepFoam, dif_pos hp]
    refine key _ _ (by rw [hn]) ⟨3, .inr i, ?_⟩ ⟨0, .inl j, ?_⟩
    · exact ⟨hit, hih⟩
    · exact ⟨hjt, hjh⟩
  · have hv : (r' c : ℕ) = r c + 1 := (if_neg hp).mp h.2
    obtain ⟨i, hit, hih⟩ := D.exists_segment_of_piece r (x := .inr (c, 3))
      (by rw [D.pieceThickness_inr_of_one hD, show (r c : ℕ) = 0 by omega]; decide)
    obtain ⟨j, hjt, hjh⟩ := D.exists_segment_of_piece r' (x := .inr (c, 4))
      (by rw [D.pieceThickness_inr_of_one hD, show (r' c : ℕ) = 1 by omega]; decide)
    rw [DrawnDiagram.stepFoam, dif_neg (mt hpos.1 hp), DrawnDiagram.stepFoam, dif_neg hp]
    refine key _ _ (by rw [hn]) ⟨0, .inr j, ?_⟩ ⟨3, .inl i, ?_⟩
    · exact ⟨hjt, hjh⟩
    · exact ⟨hit, hih⟩

variable (D : DrawnDiagram) (σ : Equiv.Perm (Fin D.numCrossings))

theorem isPositive_renumber (c : Fin D.numCrossings) :
    (renumber D σ).IsPositive (σ c) ↔ D.IsPositive c := by
  simp [DrawnDiagram.IsPositive]

theorem isPlain_renumber (e : Fin D.numEdges) :
    (renumber D σ).IsPlain e ↔ D.IsPlain e :=
  ⟨fun h c => by simpa [renumber] using h (σ c), fun h c => h (σ.symm c)⟩

theorem leftStrand_renumber (c : Fin D.numCrossings) :
    (renumber D σ).leftStrand (σ c) = D.leftStrand c := by
  classical
  simp only [DrawnDiagram.leftStrand, isPositive_renumber]
  simp

theorem rightStrand_renumber (c : Fin D.numCrossings) :
    (renumber D σ).rightStrand (σ c) = D.rightStrand c := by
  classical
  simp only [DrawnDiagram.rightStrand, isPositive_renumber]
  simp

theorem node_renumber (c : Fin D.numCrossings) : (renumber D σ).node (σ c) = D.node c := by
  unfold DrawnDiagram.node
  rw [leftStrand_renumber D σ c, rightStrand_renumber D σ c]

theorem strand_renumber (c : Fin D.numCrossings) (b : Bool) :
    (renumber D σ).strand (σ c, b) = D.strand (c, b) := by
  cases b
  · exact rightStrand_renumber D σ c
  · exact leftStrand_renumber D σ c

theorem arcEnd_renumber (x : Fin D.numCrossings × Bool) :
    (renumber D σ).arcEnd (Prod.map σ id x) = Prod.map σ id (D.arcEnd x) := by
  classical
  obtain ⟨c, b⟩ := x
  have hlen : (renumber D σ).arcLength (σ c, b) = D.arcLength (c, b) := by
    refine Nat.find_congr' fun {n} => not_congr ?_
    rw [strand_renumber]
    exact isPlain_renumber D σ _
  refine (renumber D σ).strand_injective ?_
  show (renumber D σ).strand ((renumber D σ).arcEnd (σ c, b)) =
    (renumber D σ).strand (σ (D.arcEnd (c, b)).1, (D.arcEnd (c, b)).2)
  rw [(renumber D σ).strand_arcEnd, hlen, strand_renumber, strand_renumber, Prod.mk.eta,
    D.strand_arcEnd]
  rfl

theorem plainComponents_renumber : (renumber D σ).plainComponents = D.plainComponents := by
  have hf : (renumber D σ).Follows = D.Follows := rfl
  have hp : (renumber D σ).IsPlain = D.IsPlain :=
    funext fun e => propext (isPlain_renumber D σ e)
  simp only [DrawnDiagram.plainComponents, hf, hp]

/-- The match of a diagram with its renumbering. -/
def renumberMatch : DrawnDiagram.CodeMatch D (renumber D σ) where
  crossing := σ
  positive_iff := isPositive_renumber D σ
  arcEnd_map := arcEnd_renumber D σ
  loop := Equiv.subtypeEquivRight fun S => (Set.ext_iff.1 (plainComponents_renumber D σ) S).symm

/-- The sign of a renumbering is that of reordering the factors. -/
theorem stateSign_renumberMatch (r : D.State) :
    (renumberMatch D σ).stateSign r = renumberSign (D' := renumber D σ) σ r := by
  classical
  unfold DrawnDiagram.CodeMatch.stateSign renumberSign
  congr 3
  rw [DrawnDiagram.CodeMatch.inversionSum, ← Fintype.sum_prod_type', Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rfl

/-- Corresponding pieces. -/
def pieceMap : D.Piece ≃ (renumber D σ).Piece where
  toFun := Sum.elim (fun e => .inl e) fun p => .inr (σ p.1, p.2)
  invFun := Sum.elim (fun e => .inl e) fun p => .inr (σ.symm p.1, p.2)
  left_inv x := by
    rcases x with e | ⟨c, i⟩ <;> simp
  right_inv x := by
    rcases x with e | ⟨c, i⟩ <;> simp

theorem pieceMap_inl (e : Fin D.numEdges) : pieceMap D σ (.inl e) = .inl e := rfl

theorem pieceMap_inr (c : Fin D.numCrossings) (i : Fin 8) :
    pieceMap D σ (.inr (c, i)) = .inr (σ c, i) := rfl

theorem pieceEnds_pieceMap (x : D.Piece) :
    (renumber D σ).pieceTail (pieceMap D σ x) = D.pieceTail x ∧
      (renumber D σ).pieceHead (pieceMap D σ x) = D.pieceHead x := by
  rcases x with e | ⟨c, i⟩
  · rw [pieceMap_inl]
    unfold DrawnDiagram.pieceTail DrawnDiagram.pieceHead
    rw [Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl]
    exact ⟨rfl, rfl⟩
  · rw [pieceMap_inr]
    unfold DrawnDiagram.pieceTail DrawnDiagram.pieceHead
    rw [Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, node_renumber]
    exact ⟨rfl, rfl⟩

variable {D} (hD : D.IsUncoloured)

include hD in
theorem uncoloured_renumber : (renumber D σ).IsUncoloured := hD

/-- The corresponding choice. -/
abbrev renumberState (r : D.State) : (renumber D σ).State :=
  (renumberMatch D σ).stateEquiv hD (uncoloured_renumber σ hD) r

theorem pieceThickness_pieceMap (r : D.State) (x : D.Piece) :
    (renumber D σ).pieceThickness (renumberState σ hD r) (pieceMap D σ x) =
      D.pieceThickness r x := by
  classical
  rcases x with e | ⟨c, i⟩
  · rw [pieceMap_inl]
    unfold DrawnDiagram.pieceThickness
    rw [Sum.elim_inl, Sum.elim_inl]
    exact if_congr (isPlain_renumber D σ e) rfl rfl
  · rw [DrawnDiagram.pieceThickness_inr_of_one _ hD, show pieceMap D σ (.inr (c, i)) =
        .inr ((renumberMatch D σ).crossing c, i) from rfl,
      DrawnDiagram.pieceThickness_inr_of_one _ (uncoloured_renumber σ hD)]
    exact congrArg (fun v => ladderLabel 1 1 v i)
      ((renumberMatch D σ).val_stateEquiv hD (uncoloured_renumber σ hD) r c)

/-- Every segment of the renumbered resolution is one of the resolution. -/
theorem exists_parent (r : D.State)
    (i' : Fin ((renumber D σ).resolution (renumberState σ hD r)).numEdges) :
    ∃ i : Fin (D.resolution r).numEdges,
      pieceMap D σ (D.pieceAt r i) = (renumber D σ).pieceAt (renumberState σ hD r) i' := by
  obtain ⟨x, hx⟩ := (pieceMap D σ).surjective
    ((renumber D σ).pieceAt (renumberState σ hD r) i')
  have hne := (renumber D σ).pieceThickness_pieceAt (renumberState σ hD r) i'
  rw [← hx, pieceThickness_pieceMap σ hD] at hne
  have hmem : D.pieceNumber x ∈ D.present r :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Equiv.symm_apply_apply]⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (D.present r) rfl] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, by rw [DrawnDiagram.pieceAt, hi, Equiv.symm_apply_apply, hx]⟩

/-- The segment of the resolution under a segment of the renumbered one. -/
def parentEdge (r : D.State)
    (i' : Fin ((renumber D σ).resolution (renumberState σ hD r)).numEdges) :
    Fin (D.resolution r).numEdges :=
  (exists_parent σ hD r i').choose

theorem parentEdge_ends (r : D.State)
    (i' : Fin ((renumber D σ).resolution (renumberState σ hD r)).numEdges) :
    ((renumber D σ).resolution (renumberState σ hD r)).tail i' =
        (D.resolution r).tail (parentEdge σ hD r i') ∧
      ((renumber D σ).resolution (renumberState σ hD r)).head i' =
        (D.resolution r).head (parentEdge σ hD r i') ∧
      ((renumber D σ).resolution (renumberState σ hD r)).thickness i' =
        (D.resolution r).thickness (parentEdge σ hD r i') := by
  have h := (exists_parent σ hD r i').choose_spec
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg _ h.symm).trans (pieceEnds_pieceMap D σ _).1
  · exact (congrArg _ h.symm).trans (pieceEnds_pieceMap D σ _).2
  · exact (congrArg _ h.symm).trans (pieceThickness_pieceMap σ hD r _)

theorem parentEdge_surjective (r : D.State) : Function.Surjective (parentEdge σ hD r) := by
  intro i
  let x := pieceMap D σ (D.pieceAt r i)
  have hne : (renumber D σ).pieceThickness (renumberState σ hD r) x ≠ 0 := by
    rw [pieceThickness_pieceMap σ hD]
    exact D.pieceThickness_pieceAt r i
  have hmem : (renumber D σ).pieceNumber x ∈ (renumber D σ).present (renumberState σ hD r) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Equiv.symm_apply_apply]⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin
    ((renumber D σ).present (renumberState σ hD r)) rfl] at hmem
  obtain ⟨i', hi'⟩ := hmem
  refine ⟨i', D.pieceAt_injective r ((pieceMap D σ).injective ?_)⟩
  rw [show pieceMap D σ (D.pieceAt r (parentEdge σ hD r i')) = _ from
    (exists_parent σ hD r i').choose_spec, DrawnDiagram.pieceAt, hi', Equiv.symm_apply_apply]

/-- The renumbered resolution is a subdivision that cuts no segment. -/
theorem isSubdivision_renumber (r : D.State) :
    IsSubdivision (D.resolution r) ((renumber D σ).resolution (renumberState σ hD r))
      (parentEdge σ hD r) where
  tail_mem i := by rw [(parentEdge_ends σ hD r i).1]; exact left_mem_segment ℝ _ _
  head_mem i := by rw [(parentEdge_ends σ hD r i).2.1]; exact right_mem_segment ℝ _ _
  forward i := ⟨1, one_pos, by
    rw [(parentEdge_ends σ hD r i).1, (parentEdge_ends σ hD r i).2.1, one_smul]⟩
  thickness_eq i := (parentEdge_ends σ hD r i).2.2
  exists_first i := by
    obtain ⟨i', rfl⟩ := parentEdge_surjective σ hD r i
    exact ⟨i', rfl, (parentEdge_ends σ hD r i').1⟩
  exists_last i := by
    obtain ⟨i', rfl⟩ := parentEdge_surjective σ hD r i
    exact ⟨i', rfl, (parentEdge_ends σ hD r i').2.1⟩

/-- The straight foam to the renumbered resolution is a trace of the constant isotopy. -/
theorem isTraceFoam_renumber (r : D.State) :
    IsTraceFoam PlaneIsotopy.refl (isSubdivision_renumber σ hD r).downFoam := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [foamSupport_downFoam_renaming _ fun i =>
    ⟨(parentEdge_ends σ hD r i).1, (parentEdge_ends σ hD r i).2.1⟩]
  ext ⟨x, z⟩
  exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩

variable (N : ℕ)

/-- The straight foams commute with the foams of the steps. -/
theorem foamMap_stepFoam_renumber (c : Fin D.numCrossings) (r r' : D.State)
    (h : D.IsStepAt c r r') :
    (StateSpace.foamMap N ℤ ((renumber D σ).stepFoam
        (((renumberMatch D σ).isStepAt_iff hD (uncoloured_renumber σ hD) c r r').2 h))).comp
        ((isSubdivision_renumber σ hD r).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap =
      ((isSubdivision_renumber σ hD r').stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap.comp
        (StateSpace.foamMap N ℤ (D.stepFoam h)) :=
  foamMap_stepFoam_comm hD N (isSubdivision_renumber σ hD r) (isSubdivision_renumber σ hD r')
    (node_renumber D σ c) (isPositive_renumber D σ c) h _

include hD in
/-- **Renumbering.**  The constant isotopy and the renumbering have a chain map. -/
theorem exists_isTracingMap_renumber :
    ∃ F : GradedChainMap N D (renumber D σ) 0,
      IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ F := by
  classical
  let m := renumberMatch D σ
  let φ := fun r : D.State =>
    (isSubdivision_renumber σ hD r).stateSpaceEquiv (N := N) (k := ℤ)
  let hD' := uncoloured_renumber σ hD
  let e := fun i => m.chainEquiv hD hD' φ i
  let F : GradedChainMap N D (renumber D σ) 0 :=
    { toFun := fun i => (e i).toLinearMap
      comm := fun i i' => LinearMap.ext fun x =>
        m.differential_chainEquiv hD hD' (foamMap_stepFoam_renumber σ hD N) i i' x
      shifts := fun i j x hx => by
        rw [add_zero, ← m.map_chainPart hD hD' (φ := φ) (fun r j => ?_) i j]
        · exact Submodule.mem_map_of_mem hx
        · refine Submodule.ext fun y => ⟨?_, fun hy => ⟨(φ r).symm y, ?_, (φ r).apply_symm_apply y⟩⟩
          · rintro ⟨z, hz, rfl⟩
            exact ((isSubdivision_renumber σ hD r).stateSpaceEquiv_mem_part_iff z j).2 hz
          · exact ((isSubdivision_renumber σ hD r).stateSpaceEquiv_mem_part_iff _ j).1
              (by rwa [(φ r).apply_symm_apply]) }
  refine ⟨F, hD, hD', carriesDiagram_of_lineMap (D' := renumber D σ) (Equiv.refl _)
      (fun c => by simp) (fun c => by simp) (isPositive_renumber D σ) (fun _ _ => rfl),
    fun r r' => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩⟩
  · unfold GradedChainMap.component
    split_ifs with hdeg
    · refine LinearMap.ext fun x => ?_
      obtain ⟨s, hs⟩ := (m.degreeEquiv hD hD' (D.stateDegree r)).surjective ⟨r', hdeg⟩
      have h1 : r' = renumberState σ hD s.1 := (congrArg Subtype.val hs).symm
      subst h1
      simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
        LinearMap.zero_apply]
      refine (m.chainEquiv_apply hD hD' φ _ _ s).trans ?_
      rw [Pi.single_eq_of_ne, map_zero, smul_zero]
      intro hsr
      refine hc ?_
      rw [show s.1 = r from congrArg Subtype.val hsr]
      exact (m.val_stateEquiv hD hD' r c).symm
    · rfl
  · obtain rfl : r' = renumberState σ hD r := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      exact Fin.ext ((h c).symm.trans (m.val_stateEquiv hD hD' r c).symm)
    refine ⟨(isSubdivision_renumber σ hD r).downFoam, isTraceFoam_renumber σ hD r, ?_⟩
    rw [GradedChainMap.component, dif_pos (m.stateDegree_eq hD hD' r),
      ← stateSign_renumberMatch]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
      LinearMap.smul_apply]
    refine (m.chainEquiv_apply hD hD' φ _ _ ⟨r, rfl⟩).trans ?_
    rw [Pi.single_eq_same]
    rfl

end FoamCat

end
