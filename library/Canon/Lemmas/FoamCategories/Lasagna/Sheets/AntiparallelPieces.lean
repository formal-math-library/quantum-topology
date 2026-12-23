/-
The pieces of an antiparallel second move in a standard position, forth and back.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiPieceSupports
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSaddlePiece
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Stacks
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# The pieces of an antiparallel second move

Between the choices oriented in the disc the map from the straight strands to the bigon is a saddle
with a cup above it, and the map back is a cap with the saddle turned over above it.  Between the
strands and both crossings thick the two maps are membranes about the middle of the disc.

* `FloerLinks.StandardAntiBigon.saddleBack`: the map of the saddle turned over.
* `FloerLinks.StandardAntiBigon.isPieceSum_foldTerm`,
  `FloerLinks.StandardAntiBigon.isPieceSum_unfoldTerm`: the pieces between the choices oriented
  in the disc.
* `FloerLinks.StandardAntiBigon.isDiscs_foldTerm`,
  `FloerLinks.StandardAntiBigon.isDiscs_unfoldTerm`: both are two discs.
* `FloerLinks.StandardAntiBigon.isPieceSum_upTerm`,
  `FloerLinks.StandardAntiBigon.isPieceSum_downTerm`: the pieces to and from both crossings
  thick.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FloerLinks

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc convex_disc)

variable {N : ℕ} {l : Bool}

/-- The map of the saddle turned over, from the web without the circle to the straight strands. -/
noncomputable def saddleBack (N : ℕ) (i : Surrounding l) :
    StateSpace N ℤ i.circle →ₗ[SymPoly N ℤ] StateSpace N ℤ i.straight :=
  ((isCycleStep_saddle i.agree i.inside i.inside' i.choices).symm.slab 1).map
    (isDualWeb_pieceWeb _ N) (i.bottom.isDualWeb_resolution N _)

/-- The saddle turned over is seen whole from the middle. -/
theorem isStarred_saddleBack : ∀ l : Bool,
    IsStarred (!l) ((saddlePoints l).get ∘ Fin.rev) (saddleEnds l) := by
  decide +kernel

/-- A foam of the saddle turned over. -/
theorem exists_saddleBackFoam (i : Surrounding l) : ∃ W : FoamBetween i.circle i.straight,
    IsPolygonShaped W (fun j => intPoint (((saddlePoints l).get ∘ Fin.rev) j)) (intPoint centre)
      1 := by
  obtain ⟨W, hW, -⟩ := exists_starredFoam (isStarred_saddleBack l) rfl (fun _ => rfl)
    (isCycleStep_saddle i.agree i.inside i.inside' i.choices).symm (hasExits_saddle i).rev
    i.clear_circle i.clear_straight (hasEnds_saddle i).2 (hasEnds_saddle i).1 1 [] noDots_spec.1
    noDots_spec.2
  exact ⟨W, hW⟩

/-- **The saddle turned over is one piece.** -/
theorem isPieceSum_saddleBack (i : Surrounding l)
    {W : FoamBetween (standard l).circle (standard l).straight}
    (hW : IsPolygonShaped W (fun j => intPoint (((saddlePoints l).get ∘ Fin.rev) j))
      (intPoint centre) 1) :
    IsPieceSum disc [starTerm N W []] (saddleBack N i) :=
  isPieceSum_starTerm (isStarred_saddleBack l) rfl (fun _ => rfl)
    (isCycleStep_saddle i.agree i.inside i.inside' i.choices).symm (hasExits_saddle i).rev
    i.clear_circle i.clear_straight (hasEnds_saddle i).2 (hasEnds_saddle i).1 1 [] noDots_spec.1
    noDots_spec.2 hW (standard l).clear_circle (standard l).clear_straight
    (innerSegments_congr _ i).2.1 (innerSegments_congr _ i).2.2
    (outerSegments_circleWeb i.agree i.inside i.inside' i.choices) _ _

/-- The step that takes the circle out has exits. -/
theorem hasExits_circleCap (i : Surrounding l) : HasExits (i.web ![0, 0]) i.circle
    (i.top.bigonLoop l false (crossingAt i.inside' 0) (crossingAt i.inside' 1) ∘ Fin.rev) :=
  (i.straightened.bigon.hasExits_circle i.uncoloured
    (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 0)
    (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 1)
    (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices)).2

/-- A foam that takes the circle out. -/
theorem exists_circleCapFoam (i : Surrounding l) : ∃ W : FoamBetween (i.web ![0, 0]) i.circle,
    IsPolygonShaped W (fun j => intPoint (((loopPoints l false).get ∘ Fin.rev) j)) (intPoint centre)
      1 := by
  obtain ⟨e, -, he⟩ := exists_loop_eq i false
  obtain ⟨W, hW, -⟩ := exists_starredFoam (isStarred_loops l).2.1 e he
    (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices).symm
    (hasExits_circleCap i) (i.clear_web _) i.clear_circle (hasEnds i ![0, 0]).1
    (hasEnds i ![0, 0]).2.2 (dotPower 0) _ (centreDots_spec 0).1 (centreDots_spec 0).2
  exact ⟨W, hW⟩

/-- **Taking the circle out is one piece.** -/
theorem isPieceSum_circleCap (i : Surrounding l)
    {W : FoamBetween ((standard l).web ![0, 0]) (standard l).circle}
    (hW : IsPolygonShaped W (fun j => intPoint (((loopPoints l false).get ∘ Fin.rev) j))
      (intPoint centre) 1) :
    IsPieceSum disc [starTerm N W []]
      (AntiSquare.circleCap N i.straightened i.uncoloured 0 i.choices) := by
  obtain ⟨e, -, he⟩ := exists_loop_eq i false
  exact isPieceSum_starTerm (isStarred_loops l).2.1 e he
    (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices).symm
    (hasExits_circleCap i) (i.clear_web _) i.clear_circle (hasEnds i ![0, 0]).1
    (hasEnds i ![0, 0]).2.2 (dotPower 0) _ (centreDots_spec 0).1 (centreDots_spec 0).2 hW
    ((standard l).clear_web _) (standard l).clear_circle ((innerSegments_congr _ i).1 _)
    (innerSegments_congr _ i).2.1
    ((outerSegments_choice i.agree i.inside i.inside' i.choices _).trans
      (outerSegments_circleWeb i.agree i.inside i.inside' i.choices).symm) _ _

variable (N l)

/-- The saddle with the cup above it. -/
noncomputable def foldTerm : LocalTerm N :=
  stackTerm (starTerm N (exists_saddleFoam (standard l)).choose [])
    (starTerm N (exists_circleCupFoam (standard l) 0).choose [])

/-- The cap with the saddle turned over above it. -/
noncomputable def unfoldTerm : LocalTerm N :=
  stackTerm (starTerm N (exists_circleCapFoam (standard l)).choose [])
    (starTerm N (exists_saddleBackFoam (standard l)).choose [])

variable {N l}

/-- **The saddle and then the circle put in.** -/
theorem isPieceSum_foldTerm (i : Surrounding l) : IsPieceSum disc [foldTerm N l]
    ((AntiSquare.circleCup N i.straightened i.uncoloured 0 i.choices).comp (saddleMap N i)) :=
  isPieceSum_saddleCup i (exists_saddleFoam (standard l)).choose_spec
    (exists_circleCupFoam (standard l) 0).choose_spec.1

/-- **The circle taken out and then the saddle turned over.** -/
theorem isPieceSum_unfoldTerm (i : Surrounding l) : IsPieceSum disc [unfoldTerm N l]
    ((saddleBack N i).comp (AntiSquare.circleCap N i.straightened i.uncoloured 0 i.choices)) := by
  have same := webSupport_eq i.agree i.inside i.inside' i.choices
  exact (isPieceSum_circleCap i (exists_circleCapFoam (standard l)).choose_spec).comp
    (isPieceSum_saddleBack i (exists_saddleBackFoam (standard l)).choose_spec)
    (same.2.trans (same.1 ![0, 0]).symm)

/-- **The piece from the strands to the smoothed bigon is two discs.** -/
theorem isDiscs_foldTerm {through : Prop} (h : ¬through) : (foldTerm N l).IsDiscs through :=
  (isSheetBeside_saddleCup (exists_saddleFoam (standard l)).choose_spec
    (exists_circleCupFoam (standard l) 0).choose_spec.1).isDiscs h

/-- The points of the cap. -/
theorem support_capTerm {W : FoamBetween ((standard l).web ![0, 0]) (standard l).circle}
    (hW : IsPolygonShaped W (fun j => intPoint (((loopPoints l false).get ∘ Fin.rev) j))
      (intPoint centre) 1) :
    (starTerm N W []).support = (turnArcs ∪ octagonRim) ×ˢ Set.Icc 0 (1 / 2) ∪
      turnArcs ×ˢ Set.Icc (1 / 2) 1 ∪ octagonPlate ×ˢ {(1 / 2 : ℝ)} := by
  have key : ∀ l : Bool, RunsAlong ((loopPoints l false).get ∘ Fin.rev) octagonSides := by
    decide +kernel
  refine (iUnion_hull_localPieces hW convex_disc (corners_mem (key l) (by decide))
    (interior_subset centre_mem_interior) ((standard l).clear_web _)
    (standard l).clear_circle).trans ?_
  rw [innerSupport_circle, innerSupport_zero, iUnion_fan_eq (key l), iUnion_octagonSides]

/-- The points of the saddle turned over. -/
theorem support_saddleBackTerm {W : FoamBetween (standard l).circle (standard l).straight}
    (hW : IsPolygonShaped W (fun j => intPoint (((saddlePoints l).get ∘ Fin.rev) j))
      (intPoint centre) 1) :
    (starTerm N W []).support = turnArcs ×ˢ Set.Icc 0 (1 / 2) ∪ straightLines ×ˢ Set.Icc (1 / 2) 1 ∪
      saddleRegion ×ˢ {(1 / 2 : ℝ)} := by
  have key : ∀ l : Bool, RunsAlong ((saddlePoints l).get ∘ Fin.rev) saddleSides := by
    decide +kernel
  refine (iUnion_hull_localPieces hW convex_disc (corners_mem (key l) (by decide))
    (interior_subset centre_mem_interior) (standard l).clear_circle
    (standard l).clear_straight).trans ?_
  rw [innerSupport_straight, innerSupport_circle, iUnion_fan_eq (key l), iUnion_saddleSides]

/-- Walls over two sets and a fan between them, turned over. -/
theorem mem_walls_turned {A B C : Set (ℝ × ℝ)} {x : ℝ × ℝ} {z : ℝ} :
    (x, z) ∈ A ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪ B ×ˢ Set.Icc (1 / 2) 1 ∪ C ×ˢ {(1 / 2 : ℝ)} ↔
      (x, 1 - z) ∈ B ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪ A ×ˢ Set.Icc (1 / 2) 1 ∪ C ×ˢ {(1 / 2 : ℝ)} := by
  simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
  constructor <;> rintro ((⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩) | ⟨h, h₀⟩)
  · exact .inl (.inr ⟨h, by linarith, by linarith⟩)
  · exact .inl (.inl ⟨h, by linarith, by linarith⟩)
  · exact .inr ⟨h, by linarith⟩
  · exact .inl (.inr ⟨h, by linarith, by linarith⟩)
  · exact .inl (.inl ⟨h, by linarith, by linarith⟩)
  · exact .inr ⟨h, by linarith⟩

/-- The piece back is the piece forth turned over. -/
theorem mem_support_unfoldTerm {x : ℝ × ℝ} {z : ℝ} :
    (x, z) ∈ (unfoldTerm N l).support ↔ (x, 1 - z) ∈ (foldTerm N l).support := by
  rw [unfoldTerm, foldTerm, support_stackTerm, support_stackTerm, ← stackSet_eq, ← stackSet_eq,
    support_capTerm (exists_circleCapFoam (standard l)).choose_spec,
    support_saddleBackTerm (exists_saddleBackFoam (standard l)).choose_spec,
    support_saddleTerm (exists_saddleFoam (standard l)).choose_spec,
    support_plainCup (exists_circleCupFoam (standard l) 0).choose_spec.1]
  refine or_comm.trans (or_congr ?_ ?_)
  · rw [mem_walls_turned, show 1 - (2 * z - 1) = 2 * (1 - z) by ring]
  · rw [mem_walls_turned, show 1 - 2 * z = 2 * (1 - z) - 1 by ring]

/-- **The piece from the smoothed bigon to the strands is two discs.** -/
theorem isDiscs_unfoldTerm {through : Prop} (h : ¬through) : (unfoldTerm N l).IsDiscs through := by
  obtain ⟨-, -, discs⟩ := isDiscs_foldTerm (N := N) (l := l) h
  let turn : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.subLeft 1)
  have e : turn '' (unfoldTerm N l).support = (foldTerm N l).support := by
    refine subset_antisymm (Set.image_subset_iff.2 fun x hx => mem_support_unfoldTerm.1 hx)
      fun x hx => ⟨(x.1, 1 - x.2), mem_support_unfoldTerm.2 ?_, ?_⟩
    · rwa [sub_sub_cancel]
    · exact Prod.ext rfl (sub_sub_cancel _ _)
  refine ⟨mul_one _, rfl, fun x hx => ⟨?_, fun h' => absurd h' h⟩⟩
  have key := (discs (turn x) (e ▸ Set.mem_image_of_mem turn hx)).1
  rw [← e, ← turn.image_connectedComponentIn hx] at key
  exact key.map (turn.image _).trans

/-- The steps to and from both crossings thick are cycle steps with exits. -/
theorem thickStep (i : Surrounding l) :
    IsCycleStep i.straight (i.web ![1, 1]) 2
        (i.top.bigonLoop l true (crossingAt i.inside' 0) (crossingAt i.inside' 1)) l ∧
      HasExits i.straight (i.web ![1, 1])
        (i.top.bigonLoop l true (crossingAt i.inside' 0) (crossingAt i.inside' 1)) ∧
      HasExits (i.web ![1, 1]) i.straight
        (i.top.bigonLoop l true (crossingAt i.inside' 0) (crossingAt i.inside' 1) ∘ Fin.rev) :=
  ⟨AntiSquare.isCycleStep_straightChoice i.straightened i.uncoloured (stepThick i) i.choices,
    i.straightened.bigon.hasExits_straight i.uncoloured
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![1, 1] 0)
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![1, 1] 1)
      (AntiSquare.isCycleStep_straightChoice i.straightened i.uncoloured (stepThick i) i.choices)⟩

/-- No dots give the decoration one on a membrane of thickness two. -/
theorem noDots_spec_two :
    (∀ k : Fin ([] : List (((ℝ × ℝ) × ℝ) × ℕ)).length,
      ([] : List (((ℝ × ℝ) × ℝ) × ℕ))[k].1 = (intPoint centre, 1 / 2)) ∧
    (1 : MvPolynomial.symmetricSubalgebra (Fin 2) ℤ).1 =
      ∏ k : Fin ([] : List (((ℝ × ℝ) × ℝ) × ℕ)).length,
        MvPolynomial.esymm (Fin 2) ℤ ([] : List (((ℝ × ℝ) × ℝ) × ℕ))[k].2 :=
  ⟨fun k => k.elim0, by simp⟩

/-- Foams to and from both crossings thick. -/
theorem exists_thickFoam (i : Surrounding l) :
    (∃ W : FoamBetween i.straight (i.web ![1, 1]),
      IsPolygonShaped W (fun k => intPoint ((loopPoints l true).get k)) (intPoint centre) 2) ∧
    ∃ W : FoamBetween (i.web ![1, 1]) i.straight,
      IsPolygonShaped W (fun k => intPoint (((loopPoints l true).get ∘ Fin.rev) k))
        (intPoint centre) 2 := by
  obtain ⟨e, he, he'⟩ := exists_loop_eq i true
  obtain ⟨h, ex, ex'⟩ := thickStep i
  obtain ⟨W, hW, -⟩ := exists_starredFoam (isStarred_loops l).2.2.1 e he h ex i.clear_straight
    (i.clear_web _) (hasEnds i ![1, 1]).2.1 (hasEnds i ![1, 1]).1 1 [] noDots_spec_two.1
    noDots_spec_two.2
  obtain ⟨W', hW', -⟩ := exists_starredFoam (isStarred_loops l).2.2.2 e he' h.symm ex'
    (i.clear_web _) i.clear_straight (hasEnds i ![1, 1]).1 (hasEnds i ![1, 1]).2.1 1 []
    noDots_spec_two.1 noDots_spec_two.2
  exact ⟨⟨W, hW⟩, W', hW'⟩

variable (N l)

/-- The membrane from the straight strands to both crossings thick. -/
noncomputable def upTerm : LocalTerm N :=
  starTerm N (exists_thickFoam (standard l)).1.choose []

/-- The membrane from both crossings thick to the straight strands. -/
noncomputable def downTerm : LocalTerm N :=
  starTerm N (exists_thickFoam (standard l)).2.choose []

variable {N l}

/-- **The step to both crossings thick is one piece.** -/
theorem isPieceSum_upTerm (i : Surrounding l) : IsPieceSum disc [upTerm N l]
    (AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) i.choices) := by
  obtain ⟨e, he, -⟩ := exists_loop_eq i true
  obtain ⟨h, ex, -⟩ := thickStep i
  exact isPieceSum_starTerm (isStarred_loops l).2.2.1 e he h ex i.clear_straight (i.clear_web _)
    (hasEnds i ![1, 1]).2.1 (hasEnds i ![1, 1]).1 1 [] noDots_spec_two.1 noDots_spec_two.2
    (exists_thickFoam (standard l)).1.choose_spec (standard l).clear_straight
    ((standard l).clear_web _) (innerSegments_congr _ i).2.2 ((innerSegments_congr _ i).1 _)
    (outerSegments_choice i.agree i.inside i.inside' i.choices _).symm _ _

/-- **The step from both crossings thick is one piece.** -/
theorem isPieceSum_downTerm (i : Surrounding l) : IsPieceSum disc [downTerm N l]
    (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) i.choices) := by
  obtain ⟨e, -, he⟩ := exists_loop_eq i true
  obtain ⟨h, -, ex⟩ := thickStep i
  exact isPieceSum_starTerm (isStarred_loops l).2.2.2 e he h.symm ex (i.clear_web _)
    i.clear_straight (hasEnds i ![1, 1]).1 (hasEnds i ![1, 1]).2.1 1 [] noDots_spec_two.1
    noDots_spec_two.2 (exists_thickFoam (standard l)).2.choose_spec ((standard l).clear_web _)
    (standard l).clear_straight ((innerSegments_congr _ i).1 _) (innerSegments_congr _ i).2.2
    (outerSegments_choice i.agree i.inside i.inside' i.choices _) _ _

end StandardAntiBigon

end FloerLinks
