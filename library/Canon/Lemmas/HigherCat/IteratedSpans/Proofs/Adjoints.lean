import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Composition
import Canon.Lemmas.HigherCat.IteratedSpans.Monoidal
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.LegAdjoints
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.LegComparison

/-!
# Adjoints of iterated spans

A span `G ← M → G'` is the composite of the spans `G ← M = M` and `M = M → G'`.  These are spans of
maps of spaces, which have adjoints, so every span has them.

## Main definitions

* `HigherCat.SpanLegs.gridPoint F`: a grid of iterated spans as a point of the cells.

## Main results

* `HigherCat.hasAdjoints_spans`
-/

open CategoryTheory Simplicial Opposite CobordismGeneral.Algebras Supplements HigherCat.Bridge
  CobordismLow.DimensionTwo

namespace HigherCat

variable {n p : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] {S : Set R}

namespace SpanLegs

section Points

variable {a : ℕ} {F G : EquivalenceCategory
  (IsSpanDiagram S m ((cellIndexFunctor (p + 1) n).obj (⦋a⦌, ⦋0⦌)))}

/-- A grid of iterated spans as a point of the cells. -/
noncomputable def gridPoint (F : EquivalenceCategory
    (IsSpanDiagram S m ((cellIndexFunctor (p + 1) n).obj (⦋a⦌, ⦋0⦌)))) :
    levelPoint (((spans n S).obj m).cells (p + 1)) a :=
  mapPoint (cellsUnit n m S (p + 1)) (ComposableArrows.mk₀ F)

/-- Every string of cells is joined to a grid of iterated spans. -/
theorem exists_π₀_mk_gridPoint_eq (f : levelPoint (((spans n S).obj m).cells (p + 1)) a) :
    ∃ F, SSet.π₀.mk (gridPoint F) = SSet.π₀.mk f := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_kanReplacementUnit_app
    (((spanNerves n m S).cells (p + 1) _⦋a⦌) _⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨F, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨F.obj 0, Eq.trans ?_ hc⟩
  exact congrArg (fun x => SSet.π₀.mk (mapPoint (cellsUnit n m S (p + 1)) x))
    (ComposableArrows.ext₀ rfl)

/-- Equivalent grids of iterated spans are joined. -/
theorem π₀_mk_gridPoint_eq (g : F ⟶ G) : SSet.π₀.mk (gridPoint F) = SSet.π₀.mk (gridPoint G) := by
  refine (SSet.mapπ₀_mk (((cellsUnit n m S (p + 1)).app (op ⦋a⦌)).app (op ⦋0⦌)) _).symm.trans
    ((congrArg (SSet.mapπ₀ _) ?_).trans (SSet.mapπ₀_mk _ _))
  exact SSet.π₀.sound (nerve.edgeMk g)

end Points

section Triangle

variable (F : EquivalenceCategory
  (IsSpanDiagram S m ((cellIndexFunctor (p + 1) n).obj (⦋1⦌, ⦋0⦌))))

/-- The sides of the triangle of a span. -/
theorem edgeOf_gridPoint_spread (i l : Fin 3) :
    edgeOf _ (gridPoint ⟨_, isSpanDiagram_spread F.property⟩) i l =
      gridPoint ⟨_, isSpanDiagram_triangleShape F.property
        (SimplexCategory.mkOfLe i (i ⊔ l) le_sup_left)⟩ :=
  (edgeOf_map (cellsUnit n m S (p + 1)) _ i l).trans
    (congrArg (mapPoint (cellsUnit n m S (p + 1))) (ComposableArrows.ext₀ rfl))

/-- The long side is the span. -/
theorem edgeOf_gridPoint_spread_long :
    edgeOf _ (gridPoint ⟨_, isSpanDiagram_spread F.property⟩) 0 2 = gridPoint F := by
  let θ : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 0 (0 ⊔ 2) le_sup_left
  have e (u : Fin 2) : (cellIndexFunctor (p + 1) n).map (Prod.mkHom θ (𝟙 ⦋0⦌)) ≫
      cellDegeneracy n (p + 1) u = 𝟙 _ := by
    refine ((cellIndexFunctor (p + 1) n).map_comp _ _).symm.trans ((congrArg _ (Prod.ext ?_
      (Category.comp_id _))).trans ((cellIndexFunctor (p + 1) n).map_id _))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    revert u x
    decide
  have key : triangleShape n p m θ = .id :=
    OrderHom.ext _ _ (funext fun x => SpanShape.ext (funext fun i => NonemptyInterval.ext (Prod.ext
      (congrArg (fun g => (g i).toOrderHom (x.box i).fst) (e 0))
      (congrArg (fun g => (g i).toOrderHom (x.box i).snd) (e 1)))) rfl)
  exact (edgeOf_gridPoint_spread F 0 2).trans (congrArg gridPoint (EquivalenceCategory.ext
    (congrArg (fun T => (restrictShapes T).obj F.diagram) key)))

end Triangle

variable (hrows : ∀ a, IsSegalSpace ((((spans n S).obj m).cells (p + 1)).obj a))
  (hcols : ∀ b, IsSegalSpace (((spans n S).obj m).cells (p + 1) ⋙ (evaluation _ _).obj b))
  (hc : IsCompleteSegalSpace ((((spans n S).obj m).cells (p + 1)) _⦋2⦌))

include hrows hcols hc in
/-- The short sides of the triangle of a span have adjoints of all orders. -/
theorem isAdjointable_edgeOf_gridPoint_spread (hp : p + 1 < n) (F : EquivalenceCategory
    (IsSpanDiagram S m ((cellIndexFunctor (p + 1) n).obj (⦋1⦌, ⦋0⦌)))) :
    DualPart.IsAdjointable (((spans n S).obj m).cells (p + 1))
      (edgeOf _ (gridPoint ⟨_, isSpanDiagram_spread F.property⟩) 0 1) ∧
    DualPart.IsAdjointable (((spans n S).obj m).cells (p + 1))
      (edgeOf _ (gridPoint ⟨_, isSpanDiagram_spread F.property⟩) 1 2) := by
  rw [edgeOf_gridPoint_spread, edgeOf_gridPoint_spread]
  constructor
  · obtain ⟨M, f, hf, ⟨g⟩⟩ := exists_hom_realize hp F.property
      (SimplexCategory.mkOfLe 0 (0 ⊔ 1) le_sup_left) (chainEdge adjStrings fullString 2 3) 0
      (by decide) (by decide) (by decide) (by decide)
    refine (isAdjointable_leg hp hf hrows hcols hc).2.congr
      (Eq.trans ?_ (π₀_mk_gridPoint_eq g).symm)
    exact congrArg (fun x => SSet.π₀.mk (mapPoint (cellsUnit n m S (p + 1)) x))
      (ComposableArrows.ext₀ rfl)
  · obtain ⟨M, f, hf, ⟨g⟩⟩ := exists_hom_realize hp F.property
      (SimplexCategory.mkOfLe 1 (1 ⊔ 2) le_sup_left) (chainEdge adjStrings fullString 1 2) 2
      (by decide) (by decide) (by decide) (by decide)
    refine (isAdjointable_leg hp hf hrows hcols hc).1.congr
      (Eq.trans ?_ (π₀_mk_gridPoint_eq g).symm)
    exact congrArg (fun x => SSet.π₀.mk (mapPoint (cellsUnit n m S (p + 1)) x))
      (ComposableArrows.ext₀ rfl)

end SpanLegs

/-- **The morphisms of the iterated spans have adjoints.** -/
theorem hasAdjoints_spans : HasAdjoints ((spans n S).obj m) := by
  intro j hj₀ hj
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  have hS := (isSymmetricMonoidalComplete_spans (n := n) S).2 m
  have hc := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hS.2.2 ⟨_, hj⟩)
  have hrows := hS.1.1.isSegalSpace_cells_row hj
  have hcols := hS.1.1.isSegalSpace_cells_column hj₀ hj
  refine AdmitsAdjointCells.admitsAdjoints (fun _ => kanComplex_kanReplacement_obj _) fun f => ?_
  obtain ⟨F, hF⟩ := SpanLegs.exists_π₀_mk_gridPoint_eq f
  obtain ⟨h₁, h₂⟩ := SpanLegs.isAdjointable_edgeOf_gridPoint_spread hrows hcols (hc _) hj F
  have h := (DualPart.isAdjointable_composite hrows hcols (hc _) (hc _) h₁ h₂).congr
    ((congrArg SSet.π₀.mk (SpanLegs.edgeOf_gridPoint_spread_long F)).trans hF)
  exact ⟨h.exists_right.imp fun _ h => ⟨h.1, h.2.1⟩, h.exists_left.imp fun _ h => ⟨h.1, h.2.1⟩⟩

end HigherCat
