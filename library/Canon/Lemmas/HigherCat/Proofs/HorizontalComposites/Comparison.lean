import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.HigherCat.Proofs.HorizontalComposites.Gluing
import Canon.Lemmas.HigherCat.Proofs.HorizontalComposites.UnitWhisker

/-!
# Horizontal composites of 2-morphisms and the homotopy 2-category

Let `X` be a complete (n+2)-fold Segal space. Among its 1-morphisms and 2-morphisms horizontal
composition is the relation `HigherCat.AdmitsAdjoints.IsHorizontalComposite`, which leaves open how
two 2-morphisms are glued at the object where they meet. In the homotopy 2-category of `X` it is the
operation `(α ▷ g) ≫ (f' ◁ β)`. The relation holds exactly for the classes of the composites
`(α ▷ g) ≫ (f' ◁ (ζ · β))`, where `ζ` is a 2-automorphism of the identity of the middle object
inserted between the two 1-morphisms, and `ζ = 𝟙` gives the composite of the bicategory.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.Triangle`: the triangles over three objects.
* `CobordismLurie.HomotopyBicategory.cellArrow`: the class in `X` under a 2-morphism.
* `CobordismLurie.HomotopyBicategory.isHorizontalComposite_iff_exists_whisker`: the comparison.
* `CobordismLurie.HomotopyBicategory.isHorizontalComposite_iff_eq_whisker`: the case in which the
  identity of the middle object has no other 2-automorphism.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismLurie

open LabelledSimplex CategoryTheory.Prod in
/-- The long edge of a morphism over a 2-simplex is the composite of its short edges. -/
theorem IsSegalDiagram.map_edge₀₂ {O : Type*} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat}
    (hP : IsSegalDiagram P) {a b c : O} {s t : level P (triple a b c)} (v : s ⟶ t) :
    (pr P (edge₀₂ a b c)).map v = ((hP.pairIso a b c).app s).inv ≫
      (hP.compFunctor a b c).map ((pr P (edge₀₁ a b c)).map v ×ₘ 𝟙 _) ≫
      (hP.compFunctor a b c).map (𝟙 _ ×ₘ (pr P (edge₁₂ a b c)).map v) ≫
        ((hP.pairIso a b c).app t).hom := by
  refine (Iso.eq_inv_comp _).2 (((hP.pairIso a b c).hom.naturality v).symm.trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (hP.pairIso a b c).hom.app t) (Eq.trans ?_
    ((hP.compFunctor a b c).map_comp _ _))
  exact congrArg (hP.compFunctor a b c).map
    (CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _)).symm

namespace HomotopyBicategory

open LabelledSimplex IsSegalDiagram CategoryTheory.Prod

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The simplices over given objects, seen among all simplices of the cells of `X`: the paths from
the vertices to the objects are forgotten. -/
noncomputable def forgetPaths (X : NUpleSimplicialSpace.{u} (n + 2)) {N : ℕ}
    (v : Fin (N + 1) → X.Obj) : (simplexSpace X v).zeroSlice ⟶ (X.cells 1) _⦋N⦌ :=
  (firstRowFunctor n).map (hoPullbackFunctor.fst (vertexTuple X N) (objTuple X v)) ≫
    (cellsRowsIso X).inv.app (op ⦋N⦌)

variable {hX : IsNFoldSegal X}

section Cells

variable {s t : LabelledSimplex X.Obj}

/-- The simplex of `X` under a simplex over objects. -/
noncomputable def cellPoint (x : level (simplexDiagram hX).toFunctor s) :
    (((X.cells 1) _⦋s.len⦌) _⦋0⦌) _⦋0⦌ :=
  ((forgetPaths X s.vert).app (op ⦋0⦌)).app (op ⦋0⦌)
    ((simplexSpace X s.vert).objZero (FirstHoCat.obj x))

/-- The class of arrows of `X` under a morphism of simplices over objects. For a 2-morphism
`φ : f ⟶ g` of the homotopy 2-category it is the class in `X` of `φ`, whose ends may move. -/
noncomputable def cellArrow {x y : level (simplexDiagram hX).toFunctor s} (φ : x ⟶ y) :
    HoArrow ((X.cells 1) _⦋s.len⦌) :=
  (HoPoint.arrow (FirstHoCat.toPoints.map φ)).map (forgetPaths X s.vert)

/-- The class under a morphism is that of its reading in the pinned cells. -/
theorem cellArrow_eq {x y : level (simplexDiagram hX).toFunctor s} (φ : x ⟶ y) :
    cellArrow φ = (HoPoint.arrow (((cellsReading hX).real s).map φ)).map
      ((pinnedι (X.cells 1)).app (op ⦋s.len⦌)) := by
  refine Eq.trans ?_ (HoArrow.map_map (simplexToPinned X s.vert) _
    (HoPoint.arrow (FirstHoCat.toPoints.map φ))).symm
  exact congrArg (fun k => (HoPoint.arrow (FirstHoCat.toPoints.map φ)).map k)
    (simplexToPinned_comp_pinnedι X s.vert).symm

/-- The simplex under a simplex over objects is that of its reading in the pinned cells. -/
theorem cellPoint_eq (x : level (simplexDiagram hX).toFunctor s) :
    cellPoint x = mapPoint (pinnedι (X.cells 1)) (((cellsReading hX).real s).obj x).point :=
  congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌)
    ((simplexSpace X s.vert).objZero (FirstHoCat.obj x)))
    (simplexToPinned_comp_pinnedι X s.vert).symm

/-- The class of a 2-morphism starts at the 1-morphism of `X` under its source. -/
theorem cellPoint_eq_edge {a b : HomotopyBicategory X hX} (f : a ⟶ b) :
    cellPoint (hX := hX) (s := pair a.obj b.obj) f = edge f :=
  (cellPoint_eq (s := pair a.obj b.obj) f).trans (mapPoint_pinnedι_cellsComparison hX f)

/-- The class under an edge of a morphism is the edge of its class. -/
theorem cellArrow_pr {a b : X.Obj} (e : pair a b ⟶ t) {x y : level (simplexDiagram hX).toFunctor t}
    (φ : x ⟶ y) : cellArrow ((pr (simplexDiagram hX).toFunctor e).map φ) =
      (cellArrow φ).map ((X.cells 1).map e.1.op) := by
  rw [cellArrow_eq, cellArrow_eq]
  refine Eq.trans ?_ (HoArrow.map_map_op (pinnedι (X.cells 1)) e.1 _).symm
  exact congrArg (HoArrow.map _) ((cellsReading hX).arrow_hom_map e φ)

end Cells

/-- The triangles of `X` over three objects: the points of the homotopy fibre over them. -/
abbrev Triangle (a b c : HomotopyBicategory X hX) : Type u :=
  level (simplexDiagram hX).toFunctor (triple a.obj b.obj c.obj)

namespace Triangle

variable {a b c : HomotopyBicategory X hX}

/-- The first edge of a triangle. -/
noncomputable def first (s : Triangle a b c) : a ⟶ b :=
  (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).obj s

/-- The second edge of a triangle. -/
noncomputable def second (s : Triangle a b c) : b ⟶ c :=
  (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).obj s

/-- The long edge of a triangle. -/
noncomputable def long (s : Triangle a b c) : a ⟶ c :=
  (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).obj s

/-- A triangle shows that its long edge is the composite of the two others. -/
noncomputable def comp (s : Triangle a b c) : s.first ≫ s.second ≅ s.long :=
  ((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app s

/-- Two 2-morphisms between the short edges of two triangles come from a morphism of triangles,
whose long edge is their composite. -/
theorem exists_map_eq {s t : Triangle a b c} (α : s.first ⟶ t.first) (β : s.second ⟶ t.second) :
    ∃ v : s ⟶ t, (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).map v = α ∧
      (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).map v = β := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a.obj b.obj c.obj
  obtain ⟨v, hv⟩ := (pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj).map_surjective
    (X := s) (Y := t) (α ×ₘ β)
  exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- The long edge of a morphism of triangles is the composite of its short edges. -/
theorem map_long {s t : Triangle a b c} (v : s ⟶ t) {α : s.first ⟶ t.first}
    {β : s.second ⟶ t.second}
    (hα : (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).map v = α)
    (hβ : (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).map v = β) :
    (show s.long ⟶ t.long from
      (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).map v) =
      s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ β ≫ t.comp.hom := by
  subst hα hβ
  exact (isSegalDiagram_simplexDiagram hX).map_edge₀₂ v

end Triangle

variable {a b c : HomotopyBicategory X hX}

/-- A 2-automorphism `ζ` of the identity of `b` inserted before a 2-morphism between 1-morphisms out
of `b`. -/
noncomputable abbrev insertUnit (ζ : 𝟙 b ≅ 𝟙 b) {g g' : b ⟶ c} (β : g ⟶ g') : g ⟶ g' :=
  (λ_ g).inv ≫ ζ.hom ▷ g ≫ (λ_ g).hom ≫ β

/-- The columns of the cells of a complete space are complete. -/
theorem isCompleteSegalSpace_cellsOne_column (hc : IsCompleteNFoldSegal X) :
    IsCompleteSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj (op ⦋0⦌)) := by
  have h : IsCompleteSegalSpace
      ((Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 (n + 2)).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor one_pos (by omega) ⦋0⦌]
    have := hc.2.2 ⟨1 - 1, by omega⟩ ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))
    rwa [show zeroAfter (⟨1 - 1, by omega⟩ : Fin (n + 2))
        ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) =
      (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) from funext fun i => by
        simp only [zeroAfter, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def]
        split_ifs <;> first | rfl | omega] at this
  exact h

/-- The reading of a composite with an inserted automorphism. -/
theorem map_insertUnit (ζ : 𝟙 b ≅ 𝟙 b) {g g' : b ⟶ c} (β : g ⟶ g') :
    (cellsComparison hX).pseudofunctor.map₂ (insertUnit ζ β) =
      (λ_ ((cellsComparison hX).pseudofunctor.map g)).inv ≫
        (((cellsComparison hX).pseudofunctor.mapId b).inv ≫
          (cellsComparison hX).pseudofunctor.map₂ ζ.hom ≫
            ((cellsComparison hX).pseudofunctor.mapId b).hom) ▷
          (cellsComparison hX).pseudofunctor.map g ≫
        (λ_ ((cellsComparison hX).pseudofunctor.map g)).hom ≫
          (cellsComparison hX).pseudofunctor.map₂ β := by
  have e : insertUnit ζ β = ((λ_ g).inv ≫ ζ.hom ▷ g ≫ (λ_ g).hom) ≫ β := by
    simp only [insertUnit, Category.assoc]
  rw [e, (cellsComparison hX).pseudofunctor.map₂_comp, map₂_unitWhisker]
  simp only [Category.assoc]

/-- In a complete space an automorphism of an identity inserted before a 2-morphism does not change
its class, because the ends of the class may move. -/
theorem cellArrow_insertUnit (hc : IsCompleteNFoldSegal X) (ζ : 𝟙 b ≅ 𝟙 b) {g g' : b ⟶ c}
    (β : g ⟶ g') :
    cellArrow (s := pair b.obj c.obj) (insertUnit ζ β) = cellArrow (s := pair b.obj c.obj) β := by
  let F := (cellsComparison hX).pseudofunctor
  let ζ' : 𝟙 (F.obj b) ≅ 𝟙 (F.obj b) :=
    (F.mapId b).symm ≪≫ (F.mapFunctor b b).mapIso ζ ≪≫ F.mapId b
  obtain ⟨U, Us, Ut, U₀, U₁, U₂⟩ := exists_arrow_whisker (F.map₂ β) ζ'
  have e := (congrArg (fun k : F.map g ⟶ F.map g' =>
    HoPoint.arrow (show MarkedArr.point (F.map g) ⟶ MarkedArr.point (F.map g') from k))
      (map_insertUnit ζ β)).trans U₁.symm
  rw [cellArrow_eq, cellArrow_eq]
  refine (congrArg (HoArrow.map _) e).trans (Eq.trans ?_ (congrArg (HoArrow.map _) U₀))
  have hδ : ∀ i : Fin 3,
      (U.map ((pinned (X.cells 1)).δ i)).map ((pinnedι (X.cells 1)).app (op ⦋1⦌)) =
      (U.map ((pinnedι (X.cells 1)).app (op ⦋2⦌))).map ((X.cells 1).δ i) := fun i =>
    (HoArrow.map_map_op (pinnedι (X.cells 1)) (SimplexCategory.δ i) U).symm
  refine (hδ 1).trans (Eq.trans ?_ (hδ 0).symm)
  let G := mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge (F.map g))
  let G' := mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge (F.map g'))
  have hs : (U.map ((pinnedι (X.cells 1)).app (op ⦋2⦌))).src =
      levelMap (SimplexCategory.σ (0 : Fin 2)) G :=
    (congrArg (mapPoint (pinnedι (X.cells 1))) Us).trans (levelMap_mapPoint _ _ _).symm
  have ht : (U.map ((pinnedι (X.cells 1)).app (op ⦋2⦌))).tgt =
      levelMap (SimplexCategory.σ (0 : Fin 2)) G' :=
    (congrArg (mapPoint (pinnedι (X.cells 1))) Ut).trans (levelMap_mapPoint _ _ _).symm
  have k : ∀ x : levelPoint (X.cells 1) 1, levelMap (SimplexCategory.δ (2 : Fin 3))
      (levelMap (SimplexCategory.σ (0 : Fin 2)) x) =
        levelMap (SimplexCategory.σ (0 : Fin 1)) (startOf x) := fun x =>
    (IsPinned.levelMap_levelMap (by decide) x).trans (IsPinned.levelMap_levelMap rfl x).symm
  obtain ⟨e, es, et, he⟩ := exists_eq_map_σ (isCompleteSegalSpace_cellsOne_row hc (op ⦋1⦌))
    (isCompleteSegalSpace_cellsOne_column hc)
    ((U.map ((pinnedι (X.cells 1)).app (op ⦋2⦌))).map ((X.cells 1).δ 2))
    (by rw [← hδ 2]; exact U₂.map _) ((congrArg (levelMap _) hs).trans (k G))
    ((congrArg (levelMap _) ht).trans (k G'))
  exact (map_δ_zero_eq_map_δ_one (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX)
    hs ht es et he).symm

/-- The operator of the first edge of a triangle. -/
theorem edge₀₁_operator {O : Type*} (x y z : O) :
    (edge₀₁ x y z).1 = SimplexCategory.δ (2 : Fin 3) := by
  ext q; fin_cases q <;> rfl

/-- The operator of the second edge of a triangle. -/
theorem edge₁₂_operator {O : Type*} (x y z : O) :
    (edge₁₂ x y z).1 = SimplexCategory.δ (0 : Fin 3) := by
  ext q; fin_cases q <;> rfl

/-- The operator of the long edge of a triangle. -/
theorem edge₀₂_operator {O : Type*} (x y z : O) :
    (edge₀₂ x y z).1 = SimplexCategory.δ (1 : Fin 3) := by
  ext q; fin_cases q <;> rfl

/-- The composite of `α` with a 2-morphism of the class of `β` is a horizontal composite of the
classes of `α` and `β`. -/
theorem isHorizontalComposite_of_cellArrow_eq {s t : Triangle a b c} (α : s.first ⟶ t.first)
    (β β' : s.second ⟶ t.second)
    (hβ : cellArrow (s := pair b.obj c.obj) β' = cellArrow (s := pair b.obj c.obj) β) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
      (cellArrow (s := pair a.obj b.obj) α) (cellArrow (s := pair b.obj c.obj) β)
      (cellArrow (s := pair a.obj c.obj) (x := s.long) (y := t.long)
        (s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ β' ≫ t.comp.hom)) := by
  obtain ⟨v, h₂, h₀⟩ := Triangle.exists_map_eq α β'
  refine ⟨cellArrow v, rfl, rfl, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ ((cellArrow_pr (edge₀₁ a.obj b.obj c.obj) v).symm.trans
      (congrArg (cellArrow (s := pair a.obj b.obj)) h₂))
    rw [edge₀₁_operator]; rfl
  · refine Eq.trans ?_ (((cellArrow_pr (edge₁₂ a.obj b.obj c.obj) v).symm.trans
      (congrArg (cellArrow (s := pair b.obj c.obj)) h₀)).trans hβ)
    rw [edge₁₂_operator]; rfl
  · refine Eq.trans ?_ ((cellArrow_pr (edge₀₂ a.obj b.obj c.obj) v).symm.trans
      (congrArg (cellArrow (s := pair a.obj c.obj)) (Triangle.map_long v h₂ h₀)))
    rw [edge₀₂_operator]; rfl

/-- A horizontal composite of the classes of `α` and `β` is the class of the composite of `α` and
`β` with an automorphism inserted between them. -/
theorem exists_whisker_of_isHorizontalComposite {s t : Triangle a b c} (α : s.first ⟶ t.first)
    (β : s.second ⟶ t.second) {γ : HoArrow ((X.cells 1) _⦋1⦌)}
    (hγ : AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
      (cellArrow (s := pair a.obj b.obj) α) (cellArrow (s := pair b.obj c.obj) β) γ) :
    ∃ ζ : 𝟙 b ≅ 𝟙 b, γ = cellArrow (s := pair a.obj c.obj) (x := s.long) (y := t.long)
      (s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ insertUnit ζ β ≫ t.comp.hom) := by
  let P := (simplexDiagram hX).toFunctor
  let R := cellsReading hX
  have e₂ := edge₀₁_operator a.obj b.obj c.obj
  have e₀ := edge₁₂_operator a.obj b.obj c.obj
  obtain ⟨W, Ws, Wt, W₂, W₀, rfl⟩ := hγ
  have fs := R.levelMap_real (edge₀₁ a.obj b.obj c.obj) e₂ s
  have ft := R.levelMap_real (edge₀₁ a.obj b.obj c.obj) e₂ t
  have gs := R.levelMap_real (edge₁₂ a.obj b.obj c.obj) e₀ s
  have gt := R.levelMap_real (edge₁₂ a.obj b.obj c.obj) e₀ t
  obtain ⟨V, U, Vs, Vt, VW, V₂, Us, Ut, U₀, U₁, U₂⟩ := exists_glued
    (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX)
    (S := ((R.real (triple a.obj b.obj c.obj)).obj s).point)
    (T := ((R.real (triple a.obj b.obj c.obj)).obj t).point)
    (α := HoPoint.arrow ((R.real (pair a.obj b.obj)).map α))
    (β := HoPoint.arrow ((R.real (pair b.obj c.obj)).map β)) fs.symm ft.symm gs.symm gt.symm
    (Ws.trans (cellPoint_eq s)) (Wt.trans (cellPoint_eq t))
    (W₂.trans (cellArrow_eq (s := pair a.obj b.obj) α))
    (W₀.trans (cellArrow_eq (s := pair b.obj c.obj) β))
  obtain ⟨v', rfl⟩ := HoPoint.exists_arrow_eq V
    (p := (R.real (triple a.obj b.obj c.obj)).obj s)
    (q := (R.real (triple a.obj b.obj c.obj)).obj t) Vs Vt
  obtain ⟨v, rfl⟩ : ∃ v : s ⟶ t, (R.real (triple a.obj b.obj c.obj)).map v = v' :=
    (bijective_mapπ₀_simplexToPinned X hX ![a.obj, b.obj, c.obj] _ _).2 v'
  have := isEquivalence_hom_cellsComparison hX
  have h₂ : (pr P (edge₀₁ a.obj b.obj c.obj)).map v = α := by
    refine ((cellsComparison hX).hom a b).map_injective (X := s.first) (Y := t.first)
      (HoPoint.arrow_injective ?_)
    refine (R.arrow_hom_map (edge₀₁ a.obj b.obj c.obj) v).trans (Eq.trans ?_ V₂)
    rw [e₂]; rfl
  let β' : s.second ⟶ t.second := (pr P (edge₁₂ a.obj b.obj c.obj)).map v
  let F := (cellsComparison hX).pseudofunctor
  have h₁ : U.map ((pinned (X.cells 1)).δ 1) =
      HoPoint.arrow (show MarkedArr.point (F.map s.second) ⟶ MarkedArr.point (F.map t.second) from
        F.map₂ β') := by
    refine U₁.trans (Eq.trans ?_ (R.arrow_hom_map (edge₁₂ a.obj b.obj c.obj) v).symm)
    rw [e₀]; rfl
  obtain ⟨ζ, hζ⟩ := exists_whisker_eq (h := isMarked_pinnedCells hX) (G := F.map s.second)
    (G' := F.map t.second) (F.map₂ β) (F.map₂ β')
    (Us.trans (congrArg (levelMap _) gs)) (Ut.trans (congrArg (levelMap _) gt)) U₀ h₁ U₂
  have (x y : HomotopyBicategory X hX) : (F.mapFunctor x y).IsEquivalence :=
    isEquivalence_hom_cellsComparison hX x y
  obtain ⟨ζ', hζ'⟩ := exists_eq_unitWhisker F ζ hζ
  refine ⟨ζ', (Eq.trans ?_ (cellArrow_pr (edge₀₂ a.obj b.obj c.obj) v).symm).trans
    (congrArg (cellArrow (s := pair a.obj c.obj)) (Triangle.map_long v h₂ hζ'))⟩
  rw [edge₀₂_operator, cellArrow_eq v]
  exact congrArg (HoArrow.map _) VW.symm

/-- **Horizontal composites and the homotopy 2-category.** Let `X` be a complete (n+2)-fold Segal
space, `s` and `t` triangles over the objects `a`, `b`, `c`, and `α : f ⟶ f'` and `β : g ⟶ g'`
2-morphisms of the homotopy 2-category between their short edges. The class `γ` is a horizontal
composite of the classes of `α` and `β` exactly when it is the class of
`(α ▷ g) ≫ (f' ◁ (ζ · β))`, read between the long edges of `s` and `t`, for some 2-automorphism `ζ`
of the identity of `b`, inserted between the two 1-morphisms. The horizontal composite
`(α ▷ g) ≫ (f' ◁ β)` of the bicategory is always one. -/
theorem isHorizontalComposite_iff_exists_whisker (hc : IsCompleteNFoldSegal X)
    {s t : Triangle a b c} (α : s.first ⟶ t.first) (β : s.second ⟶ t.second) :
    (∀ γ : HoArrow ((X.cells 1) _⦋1⦌),
      AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
          (cellArrow (s := pair a.obj b.obj) α) (cellArrow (s := pair b.obj c.obj) β) γ ↔
        ∃ ζ : 𝟙 b ≅ 𝟙 b, γ = cellArrow (s := pair a.obj c.obj) (x := s.long) (y := t.long)
          (s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ insertUnit ζ β ≫ t.comp.hom)) ∧
      AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
        (cellArrow (s := pair a.obj b.obj) α) (cellArrow (s := pair b.obj c.obj) β)
        (cellArrow (s := pair a.obj c.obj) (x := s.long) (y := t.long)
          (s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ β ≫ t.comp.hom)) := by
  have h := isHorizontalComposite_of_cellArrow_eq α β
  refine ⟨fun γ => ⟨exists_whisker_of_isHorizontalComposite α β, ?_⟩, h β rfl⟩
  rintro ⟨ζ, rfl⟩
  exact h _ (cellArrow_insertUnit hc ζ β)

/-- If the identity of the middle object has no 2-automorphism but its identity, the horizontal
composite of the bicategory is the only one. -/
theorem isHorizontalComposite_iff_eq_whisker (hc : IsCompleteNFoldSegal X)
    (hb : ∀ ζ : 𝟙 b ≅ 𝟙 b, ζ = Iso.refl _) {s t : Triangle a b c} (α : s.first ⟶ t.first)
    (β : s.second ⟶ t.second) (γ : HoArrow ((X.cells 1) _⦋1⦌)) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
        (cellArrow (s := pair a.obj b.obj) α) (cellArrow (s := pair b.obj c.obj) β) γ ↔
      γ = cellArrow (s := pair a.obj c.obj) (x := s.long) (y := t.long)
        (s.comp.inv ≫ α ▷ s.second ≫ t.first ◁ β ≫ t.comp.hom) := by
  obtain ⟨h, h'⟩ := isHorizontalComposite_iff_exists_whisker hc α β
  refine ⟨fun hγ => ?_, fun e => e ▸ h'⟩
  obtain ⟨ζ, rfl⟩ := (h γ).1 hγ
  rw [hb ζ]
  simp [insertUnit]

end HomotopyBicategory

end CobordismLurie
