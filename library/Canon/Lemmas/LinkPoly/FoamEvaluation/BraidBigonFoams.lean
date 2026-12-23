/-
The slab foams that split a thick edge of a drawn braid closure in two and merge two into one.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonChanges
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Split and merge foams

The step round the bigon with its last row smoothed, followed by the step round the bigon with
two thick edges backwards, is a slab foam that splits the thick edge in two; the same in the
other order merges two.  Their colourings are the colourings of the resolution with one thick
edge with a choice to exchange between the rows.

* `GlFoam.DrawnDiagram.IsPieceStep.exists_changes_stack`,
  `GlFoam.DrawnDiagram.IsPieceStep.exists_colouring_stack`: colourings of two steps stacked.
* `GlFoam.BraidDrawing.IsBigon.splitFoam`, `GlFoam.BraidDrawing.IsBigon.mergeFoam`: the foams.
* `GlFoam.BraidDrawing.IsBigon.colourMatrix_splitFoam`,
  `GlFoam.BraidDrawing.IsBigon.colourMatrix_mergeFoam`: their matrices through transfer weights.
-/

namespace GlFoam

open Triangulation

namespace DrawnDiagram

namespace IsPieceStep

variable {D : DrawnDiagram} {N : ℕ} {r₀ r₁ r₂ : D.State} {g₀ g₁ g₂ : D.Piece → ℕ}
  {hg₀ : D.IsThinning r₀ g₀} {hg₁ : D.IsThinning r₁ g₁} {hg₂ : D.IsThinning r₂ g₂}
  {F : SlabFoam (D.pieceWeb hg₀) (D.pieceWeb hg₁)} {G : SlabFoam (D.pieceWeb hg₁) (D.pieceWeb hg₂)}

/-- A colouring of two steps stacked changes the pigments twice. -/
theorem exists_changes_stack (hF : IsPieceStep N F) (hG : IsPieceStep N G)
    (y : Colouring N (F.stack G).toFoam) :
    ∃ p q, D.IsPigmentChange p g₀ g₁ (D.webColour g₀ ((F.stack G).bottomPigments y))
        (D.webColour g₁ (F.topPigments (F.lowerColouring G y))) ∧
      D.IsPigmentChange q g₁ g₂ (D.webColour g₁ (F.topPigments (F.lowerColouring G y)))
        (D.webColour g₂ ((F.stack G).topPigments y)) := by
  obtain ⟨p, hp⟩ := hF.change (F.lowerColouring G y)
  obtain ⟨q, hq⟩ := hG.change (F.upperColouring G y)
  rw [← SlabFoam.topPigments_lowerColouring] at hq
  rw [← SlabFoam.bottomPigments_stack] at hp
  rw [← SlabFoam.topPigments_stack] at hq
  exact ⟨p, q, hp, hq⟩

/-- Two changes are coloured by the stack. -/
theorem exists_colouring_stack (hF : IsPieceStep N F) (hG : IsPieceStep N G)
    {γ : Fin (D.pieceWeb hg₀).numEdges → Finset (Fin N)}
    {γ' : Fin (D.pieceWeb hg₂).numEdges → Finset (Fin N)} (hγ : (D.pieceWeb hg₀).IsColouring γ)
    (hγ' : (D.pieceWeb hg₂).IsColouring γ') {κ : D.Piece → Finset (Fin N)}
    (hκ : D.IsPieceColouring g₁ κ) {p q : Fin N}
    (hp : D.IsPigmentChange p g₀ g₁ (D.webColour g₀ γ) κ)
    (hq : D.IsPigmentChange q g₁ g₂ κ (D.webColour g₂ γ')) :
    ∃ y : Colouring N (F.stack G).toFoam,
      (F.stack G).bottomPigments y = γ ∧ (F.stack G).topPigments y = γ' := by
  obtain ⟨δ, hδ, rfl⟩ := hκ.exists_colouring hg₁
  obtain ⟨x, xb, xt⟩ := hF.exists_colouring γ δ hγ hδ p hp
  obtain ⟨z, zb, zt⟩ := hG.exists_colouring δ γ' hδ hγ' q hq
  refine ⟨F.glueColouring G x z (xt.trans zb.symm), ?_, ?_⟩
  · rw [SlabFoam.bottomPigments_stack, (SlabFoam.restrict_glueColouring F G x z _).1, xb]
  · rw [SlabFoam.topPigments_stack, (SlabFoam.restrict_glueColouring F G x z _).2, zt]

/-- Where the pigments between follow from those at the two ends, so does the colouring. -/
theorem ext_stack (hF : IsPieceStep N F) (hG : IsPieceStep N G)
    {y y' : Colouring N (F.stack G).toFoam}
    (hb : (F.stack G).bottomPigments y = (F.stack G).bottomPigments y')
    (ht : (F.stack G).topPigments y = (F.stack G).topPigments y')
    (hmid : ∀ κ κ' p q p' q',
      D.IsPigmentChange p g₀ g₁ (D.webColour g₀ ((F.stack G).bottomPigments y)) κ →
      D.IsPigmentChange q g₁ g₂ κ (D.webColour g₂ ((F.stack G).topPigments y)) →
      D.IsPigmentChange p' g₀ g₁ (D.webColour g₀ ((F.stack G).bottomPigments y)) κ' →
      D.IsPigmentChange q' g₁ g₂ κ' (D.webColour g₂ ((F.stack G).topPigments y)) → κ = κ') :
    y = y' := by
  obtain ⟨p, q, hp, hq⟩ := hF.exists_changes_stack hG y
  obtain ⟨p', q', hp', hq'⟩ := hF.exists_changes_stack hG y'
  rw [← hb] at hp'
  rw [← ht] at hq'
  have em := webColour_injective (hmid _ _ _ _ _ _ hp hq hp' hq')
  have el : F.lowerColouring G y = F.lowerColouring G y' :=
    hF.ext _ _ (by rw [← SlabFoam.bottomPigments_stack, ← SlabFoam.bottomPigments_stack, hb]) em
  have eu : F.upperColouring G y = F.upperColouring G y' :=
    hG.ext _ _ (by rw [← SlabFoam.topPigments_lowerColouring, ← SlabFoam.topPigments_lowerColouring,
      em]) (by rw [← SlabFoam.topPigments_stack, ← SlabFoam.topPigments_stack, ht])
  exact (F.stackColouringEquiv G).injective (Subtype.ext (Prod.ext el eu))

/-- Two steps stacked have no decorations. -/
theorem numerator_stack_eq_one (hF : IsPieceStep N F) (hG : IsPieceStep N G)
    (y : Colouring N (F.stack G).toFoam) : (F.stack G).numerator y = 1 := by
  rw [SlabFoam.numerator_stack, hF.numerator, hG.numerator, one_mul]

end IsPieceStep

end DrawnDiagram

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- **The foam that splits a thick edge in two.** -/
noncomputable def splitFoam : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r') :=
  (h.isCycleStep_move.slab 1).stack (h.isCycleStep_digon.symm.slab 1)

/-- **The foam that merges two thick edges into one.** -/
noncomputable def mergeFoam : SlabFoam ((diagram w).resolution r') ((diagram w).resolution r) :=
  (h.isCycleStep_digon.slab 1).stack (h.isCycleStep_move.symm.slab 1)

/-- The move step is a step of one pigment. -/
theorem isPieceStep_move :
    DrawnDiagram.IsPieceStep (hg := (diagram w).isThinning_pieceThickness r)
      (hg' := h.isThinning_collapsed) N (h.isCycleStep_move.slab 1) :=
  DrawnDiagram.isPieceStep_slab _ _ h.isCycleStep_move

/-- The digon step is a step of one pigment. -/
theorem isPieceStep_digon :
    DrawnDiagram.IsPieceStep (hg := (diagram w).isThinning_pieceThickness r')
      (hg' := h.isThinning_collapsed) N (h.isCycleStep_digon.slab 1) :=
  DrawnDiagram.isPieceStep_slab _ _ h.isCycleStep_digon

/-- The move step backwards is a step of one pigment. -/
theorem isPieceStep_move_symm :
    DrawnDiagram.IsPieceStep (hg := h.isThinning_collapsed)
      (hg' := (diagram w).isThinning_pieceThickness r) N (h.isCycleStep_move.symm.slab 1) :=
  DrawnDiagram.isPieceStep_slab _ _ h.isCycleStep_move.symm

/-- The digon step backwards is a step of one pigment. -/
theorem isPieceStep_digon_symm :
    DrawnDiagram.IsPieceStep (hg := h.isThinning_collapsed)
      (hg' := (diagram w).isThinning_pieceThickness r') N (h.isCycleStep_digon.symm.slab 1) :=
  DrawnDiagram.isPieceStep_slab _ _ h.isCycleStep_digon.symm

/-- The colourings of the two resolutions that meet in the collapsed web. -/
theorem exists_of_meet {γ : Fin ((diagram w).resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin ((diagram w).resolution r').numEdges → Finset (Fin N)}
    (hγ : ((diagram w).resolution r).IsColouring γ)
    (hγ' : ((diagram w).resolution r').IsColouring γ')
    {κ : (diagram w).Piece → Finset (Fin N)} {p q : Fin N}
    (hp : (diagram w).IsPigmentChange p ((diagram w).pieceThickness r) (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r) γ) κ)
    (hq : (diagram w).IsPigmentChange q ((diagram w).pieceThickness r') (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r') γ') κ) :
    ∃ a s, (toColouring w N r a).1 = γ ∧ (toColouring w N r' (h.bigonEquiv (a, s))).1 = γ' ∧
      p = a.1 c.succ (lo w c) := by
  classical
  obtain ⟨a, ha⟩ := (toColouring_bijective w N r).2 ⟨γ, Finset.mem_filter.2
    ⟨Finset.mem_univ _, hγ⟩⟩
  obtain ⟨b, hb⟩ := (toColouring_bijective w N r').2 ⟨γ', Finset.mem_filter.2
    ⟨Finset.mem_univ _, hγ'⟩⟩
  have ea : (toColouring w N r a).1 = γ := congrArg Subtype.val ha
  have eb : (toColouring w N r' b).1 = γ' := congrArg Subtype.val hb
  subst ea eb
  rw [webColour_toColouring] at hp hq
  obtain ⟨e, -, s, rfl⟩ := h.eq_of_changes hp hq
  exact ⟨a, s, rfl, rfl, e⟩

/-- Two colourings meet in one colouring of the collapsed web only. -/
theorem middle_unique {γ : Fin ((diagram w).resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin ((diagram w).resolution r').numEdges → Finset (Fin N)}
    (hγ : ((diagram w).resolution r).IsColouring γ)
    (hγ' : ((diagram w).resolution r').IsColouring γ')
    {κ κ' : (diagram w).Piece → Finset (Fin N)} {p q p' q' : Fin N}
    (hp : (diagram w).IsPigmentChange p ((diagram w).pieceThickness r) (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r) γ) κ)
    (hq : (diagram w).IsPigmentChange q ((diagram w).pieceThickness r') (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r') γ') κ)
    (hp' : (diagram w).IsPigmentChange p' ((diagram w).pieceThickness r) (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r) γ) κ')
    (hq' : (diagram w).IsPigmentChange q' ((diagram w).pieceThickness r') (collapsed w c c' r')
      ((diagram w).webColour ((diagram w).pieceThickness r') γ') κ') : κ = κ' := by
  obtain ⟨a, s, ea, -, e⟩ := h.exists_of_meet hγ hγ' hp hq
  obtain ⟨a', s', ea', -, e'⟩ := h.exists_of_meet hγ hγ' hp' hq'
  obtain rfl := (toColouring_bijective w N r).1 (Subtype.ext (ea.trans ea'.symm))
  subst e e'
  exact hp.unique hp'

/-- **The colourings of the split**: one thick edge and a choice. -/
theorem exists_ends_splitFoam (y : Colouring N h.splitFoam.toFoam) :
    ∃ a s, h.splitFoam.bottomPigments y = (levelColouringEquiv w N r a).1 ∧
      h.splitFoam.topPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1 := by
  obtain ⟨p, q, hp, hq⟩ := h.isPieceStep_move.exists_changes_stack h.isPieceStep_digon_symm y
  obtain ⟨a, s, ea, eb, -⟩ := h.exists_of_meet (h.splitFoam.isColouring_bottomPigments y)
    (h.splitFoam.isColouring_topPigments y) hp hq.symm
  exact ⟨a, s, ea.symm, eb.symm⟩

/-- **The colourings of the merge**: one thick edge and a choice. -/
theorem exists_ends_mergeFoam (y : Colouring N h.mergeFoam.toFoam) :
    ∃ a s, h.mergeFoam.bottomPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1 ∧
      h.mergeFoam.topPigments y = (levelColouringEquiv w N r a).1 := by
  obtain ⟨p, q, hp, hq⟩ := h.isPieceStep_digon.exists_changes_stack h.isPieceStep_move_symm y
  obtain ⟨a, s, ea, eb, -⟩ := h.exists_of_meet (h.mergeFoam.isColouring_topPigments y)
    (h.mergeFoam.isColouring_bottomPigments y) hq.symm hp
  exact ⟨a, s, eb.symm, ea.symm⟩

/-- Every such pair is coloured by the split. -/
theorem exists_colouring_splitFoam (a : LevelColouring w N r) (s : Bool) :
    ∃ y : Colouring N h.splitFoam.toFoam,
      h.splitFoam.bottomPigments y = (levelColouringEquiv w N r a).1 ∧
      h.splitFoam.topPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1 := by
  classical
  obtain ⟨κ, hκ, hp, hq⟩ := h.exists_changes a
  exact h.isPieceStep_move.exists_colouring_stack h.isPieceStep_digon_symm
    (Finset.mem_filter.1 (levelColouringEquiv w N r a).2).2
    (Finset.mem_filter.1 (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).2).2 hκ
    (p := a.1 c.succ (lo w c)) (q := (h.bigonEquiv (a, s)).1 c.succ (lo w c))
    ((webColour_toColouring a).symm ▸ hp) ((webColour_toColouring _).symm ▸ (hq s).symm)

/-- Every such pair is coloured by the merge. -/
theorem exists_colouring_mergeFoam (a : LevelColouring w N r) (s : Bool) :
    ∃ y : Colouring N h.mergeFoam.toFoam,
      h.mergeFoam.bottomPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1 ∧
      h.mergeFoam.topPigments y = (levelColouringEquiv w N r a).1 := by
  classical
  obtain ⟨κ, hκ, hp, hq⟩ := h.exists_changes a
  exact h.isPieceStep_digon.exists_colouring_stack h.isPieceStep_move_symm
    (Finset.mem_filter.1 (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).2).2
    (Finset.mem_filter.1 (levelColouringEquiv w N r a).2).2 hκ
    (p := (h.bigonEquiv (a, s)).1 c.succ (lo w c)) (q := a.1 c.succ (lo w c))
    ((webColour_toColouring _).symm ▸ hq s) ((webColour_toColouring a).symm ▸ hp.symm)

/-- The ends determine the colouring of the split. -/
theorem ext_splitFoam {y y' : Colouring N h.splitFoam.toFoam}
    (hb : h.splitFoam.bottomPigments y = h.splitFoam.bottomPigments y')
    (ht : h.splitFoam.topPigments y = h.splitFoam.topPigments y') : y = y' :=
  h.isPieceStep_move.ext_stack h.isPieceStep_digon_symm hb ht fun _ _ _ _ _ _ hp hq hp' hq' =>
    h.middle_unique (h.splitFoam.isColouring_bottomPigments y)
      (h.splitFoam.isColouring_topPigments y) hp hq.symm hp' hq'.symm

/-- The ends determine the colouring of the merge. -/
theorem ext_mergeFoam {y y' : Colouring N h.mergeFoam.toFoam}
    (hb : h.mergeFoam.bottomPigments y = h.mergeFoam.bottomPigments y')
    (ht : h.mergeFoam.topPigments y = h.mergeFoam.topPigments y') : y = y' :=
  h.isPieceStep_digon.ext_stack h.isPieceStep_move_symm hb ht fun _ _ _ _ _ _ hp hq hp' hq' =>
    h.middle_unique (h.mergeFoam.isColouring_topPigments y)
      (h.mergeFoam.isColouring_bottomPigments y) hq.symm hp hq'.symm hp'

/-- **The matrix of the split** at a colouring is its transfer weight. -/
theorem colourMatrix_splitFoam (y : Colouring N h.splitFoam.toFoam) :
    SlabFoam.colourMatrix N h.splitFoam (h.splitFoam.bottomPigments y)
        (h.splitFoam.topPigments y) =
      SlabFoam.transferWeight h.splitFoam y := by
  classical
  refine (Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) y ?_ ?_).trans ?_
  · intro y' hy hne
    obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hy
    exact absurd (h.ext_splitFoam hb ht) hne
  · intro hy
    exact absurd ((@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, rfl, rfl⟩) hy
  · rw [show h.splitFoam.numerator y = 1 from
      h.isPieceStep_move.numerator_stack_eq_one h.isPieceStep_digon_symm y, map_one, one_mul]

/-- **The matrix of the merge** at a colouring is its transfer weight. -/
theorem colourMatrix_mergeFoam (y : Colouring N h.mergeFoam.toFoam) :
    SlabFoam.colourMatrix N h.mergeFoam (h.mergeFoam.bottomPigments y)
        (h.mergeFoam.topPigments y) =
      SlabFoam.transferWeight h.mergeFoam y := by
  classical
  refine (Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) y ?_ ?_).trans ?_
  · intro y' hy hne
    obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hy
    exact absurd (h.ext_mergeFoam hb ht) hne
  · intro hy
    exact absurd ((@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, rfl, rfl⟩) hy
  · rw [show h.mergeFoam.numerator y = 1 from
      h.isPieceStep_digon.numerator_stack_eq_one h.isPieceStep_move_symm y, map_one, one_mul]

/-- The split has no entry away from these pairs. -/
theorem colourMatrix_splitFoam_eq_zero {a : LevelColouring w N r} {b : LevelColouring w N r'}
    (hab : (h.bigonEquiv.symm b).1 ≠ a) :
    SlabFoam.colourMatrix N h.splitFoam (levelColouringEquiv w N r a).1
      (levelColouringEquiv w N r' b).1 = 0 := by
  classical
  refine Finset.sum_eq_zero fun y hy => absurd ?_ hab
  obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hy
  obtain ⟨a', s, ea, eb⟩ := h.exists_ends_splitFoam y
  obtain rfl := (levelColouringEquiv w N r).injective (Subtype.ext (hb.symm.trans ea))
  obtain rfl := (levelColouringEquiv w N r').injective (Subtype.ext (ht.symm.trans eb))
  rw [Equiv.symm_apply_apply]

/-- The merge has no entry away from these pairs. -/
theorem colourMatrix_mergeFoam_eq_zero {a : LevelColouring w N r} {b : LevelColouring w N r'}
    (hab : (h.bigonEquiv.symm b).1 ≠ a) :
    SlabFoam.colourMatrix N h.mergeFoam (levelColouringEquiv w N r' b).1
      (levelColouringEquiv w N r a).1 = 0 := by
  classical
  refine Finset.sum_eq_zero fun y hy => absurd ?_ hab
  obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hy
  obtain ⟨a', s, eb, ea⟩ := h.exists_ends_mergeFoam y
  obtain rfl := (levelColouringEquiv w N r).injective (Subtype.ext (ht.symm.trans ea))
  obtain rfl := (levelColouringEquiv w N r').injective (Subtype.ext (hb.symm.trans eb))
  rw [Equiv.symm_apply_apply]

end IsBigon

end BraidDrawing

end GlFoam
