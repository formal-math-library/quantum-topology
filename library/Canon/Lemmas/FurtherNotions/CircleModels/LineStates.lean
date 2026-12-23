/-
States of the constant theory with values in the even and the odd line.
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates
import Canon.Lemmas.FurtherNotions.CircleModels.LineGrids

/-!
# States in the two lines

The constant theory in the 3-category of the even and the odd line sends every closed curve to the
identity of the unit. So its states are lines, and planar surfaces do not change them: the state
that two families of discs give together is the sum of their lines.

* `AdditionalLemmas.Discs.lineTheory`: the constant theory.
* `AdditionalLemmas.Discs.IsPair.circleLine_add`: the line of a product of states is the sum of lines.
* `AdditionalLemmas.Discs.lineValue`: the category of states is that of lines.
* `AdditionalLemmas.Discs.lineProduct`, `AdditionalLemmas.Discs.lineUnit`: products of states, and their unit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion FurtherNotions.CircleModels
open scoped Prod

noncomputable section

namespace AdditionalLemmas.Discs

/-- The constant theory in the 3-category of the two lines. -/
abbrev lineTheory : PBordFrGamma 3 3 ⟶ gradedLines := evenTheory _

/-! ### The line of a state -/

/-- The lines of a chain of `a` surfaces in one colour with a state. -/
def Filled.lines₁ {a k : ℕ} (u : Filled lineTheory 1 a k) :
    Fin ((a + 1) * (1 * 1)) → ZMod 2 × signCocycles k :=
  gridLines u.cell.1

/-- The line of a surface is even. -/
theorem Filled.lines_surface {k : ℕ} (u : Filled lineTheory 1 1 k) :
    u.lines₁ (1 : Fin 2) = 0 := by
  have h := gridLines_eq_zero_of_mem_constCells
    (s := objMap ((gridsHom lineTheory).app _) u.bordism) rfl u.cell.2.1
  rw [gridLines_gridsMap] at h
  exact (gammaPush_eq_single (m := 2) (k := 1) _ 0 1 (by decide) u.lines₁).symm.trans
    (congrFun h (0 : Fin 1))

/-- A surface does not change the line of the state below it. -/
theorem Filled.lines_face_zero {k : ℕ} (u : Filled lineTheory 1 1 k) :
    (u.face 0).lines₁ (0 : Fin 1) = u.lines₁ (0 : Fin 2) := by
  have h := gridLines_gridsMap (m := (1 : ℕ)) (m' := (1 : ℕ)) (𝟙 _) (𝟙 ⦋1⦌)
    (SimplexCategory.δ (1 : Fin 3)) u.cell.1
  refine (congrFun h (0 : Fin 1)).trans ?_
  refine (gammaPush_eq_pair (m := 2) (k := 1) _ 0 (i₀ := 0) (i₁ := 1) (by decide) (by decide)
    u.lines₁).trans ?_
  exact (congrArg (_ + ·) u.lines_surface).trans (add_zero _)

/-- The line of the state below a surface. -/
theorem Filled.lines_face_one {k : ℕ} (u : Filled lineTheory 1 1 k) :
    (u.face 1).lines₁ (0 : Fin 1) = u.lines₁ (0 : Fin 2) := by
  have h := gridLines_gridsMap (m := (1 : ℕ)) (m' := (1 : ℕ)) (𝟙 _) (𝟙 ⦋1⦌)
    (SimplexCategory.δ (2 : Fin 3)) u.cell.1
  exact (congrFun h (0 : Fin 1)).trans
    (gammaPush_eq_single (m := 2) (k := 1) _ 0 0 (by decide) u.lines₁)

/-- The lines of a state in two colours. -/
def Filled.lines₂ {k : ℕ} (v : Filled lineTheory 2 0 k) : Fin 2 → ZMod 2 × signCocycles k :=
  gridLines v.cell.1

/-- A change of colours adds up lines. -/
theorem Filled.lines_fold {k : ℕ} (v : Filled lineTheory 2 0 k) (γ : Fin 2 → Fin 2) :
    (v.fold (m' := 1) γ).lines₁ (0 : Fin 1) =
      gammaPush (m := 2) (k := 1) (lineCells.map
        ((SegalGamma.ofFun γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) ×ₘ
          (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op ×ₘ (𝟙 ⦋0 + 1⦌ : ⦋0 + 1⦌ ⟶ ⦋0 + 1⦌).op)).hom.toFun v.lines₂ 0 :=
  congrFun (gridLines_gridsMap (m := (2 : ℕ)) (m' := (1 : ℕ)) (SegalGamma.ofFun γ) (𝟙 ⦋1⦌)
    (𝟙 ⦋0 + 1⦌) v.cell.1) (0 : Fin 1)

/-- The line of a state on the bounding circle. -/
def circleLine {k : ℕ} (r : Chain (Fill lineTheory circle) k) : ZMod 2 × signCocycles k :=
  Filled.lines₁ (a := 0) ⟨circle, r⟩ (0 : Fin 1)

/-- The line of a state on the bounding circle is that of the state on the discs below it. -/
theorem circleLine_eq {k : ℕ} {r : Chain (Fill lineTheory circle) k}
    (c : Continuation lineTheory r) :
    circleLine r = (c.chain.face 1).lines₁ (0 : Fin 1) := by
  rw [Filled.lines_face_one, ← Filled.lines_face_zero]
  exact congrFun (congrArg gridLines c.2.2.symm) (0 : Fin 1)

/-- The state of a disc without holes is the even line. -/
theorem circleLine_eq_zero {k : ℕ} {r : Chain (Fill lineTheory circle) k}
    (c : Continuation lineTheory r)
    (h : (c.chain.face 1).cell.1 ∈ (unitCells gradedLines _ _).obj _) : circleLine r = 0 :=
  (circleLine_eq c).trans (congrFun (gridLines_eq_zero_of_mem_unitCells h) (0 : Fin 1))

/-- The line of a product of states is the sum of lines. -/
theorem IsPair.circleLine_add {k : ℕ} {v : Filled lineTheory 2 0 k}
    {r₁ r₂ r : Chain (Fill lineTheory circle) k} {c₁ : Continuation lineTheory r₁}
    {c₂ : Continuation lineTheory r₂} {c : Continuation lineTheory r} (h : IsPair v c₁ c₂ c) :
    circleLine r₁ + circleLine r₂ = circleLine r := by
  rw [circleLine_eq c₁, circleLine_eq c₂, circleLine_eq c, h.first, h.second, h.union,
    Filled.lines_fold, Filled.lines_fold, Filled.lines_fold]
  exact (congrArg₂ (· + ·) (gammaPush_eq_single (m := 2) (k := 1) _ 0 0 (by decide) v.lines₂)
    (gammaPush_eq_single (m := 2) (k := 1) _ 0 1 (by decide) v.lines₂)).trans
      (gammaPush_eq_pair (m := 2) (k := 1) _ 0 (i₀ := 0) (i₁ := 1) (by decide) (by decide)
        v.lines₂).symm

/-! ### The category of states -/

/-- Every 2-morphism of the 3-category of the two lines is a state on a closed curve. -/
instance isIso_fillingsι_gradedLines
    (s : ((grids gradedLines).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj) :
    IsIso (CircleCore.fillingsι s) := by
  let i := CircleCore.fillingsLift (s := s) nonempty_unique_gradedLines (𝟙 _)
    (hom_ext_gradedLines (m := 1) (a := 1) (b := 0) rfl _ _)
    (hom_ext_gradedLines (m := 1) (a := 1) (b := 0) rfl _ _)
    fun _ => hom_ext_gradedLines (m := 1) (a := 0) (b := 1) rfl _ _
  exact ⟨i, (cancel_mono (CircleCore.fillingsι s)).1 (Category.id_comp _).symm, rfl⟩

/-- The lines of the states on the bounding circle. -/
def lineStates : Fill lineTheory circle ⟶ lineGamma.obj (1 : ℕ) :=
  CircleCore.fillingsι _ ≫ (levelIso ⦋1⦌ ⦋1⦌).hom

theorem isIso_lineStates : IsIso lineStates :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_fillingsι_gradedLines _)
    (inferInstanceAs (IsIso (levelIso ⦋1⦌ ⦋1⦌).hom))

/-- There are states on the bounding circle. -/
theorem nonempty_lineStates : Nonempty (Fill lineTheory circle).Obj :=
  have := isIso_lineStates
  ⟨objMap (inv lineStates) fun _ => 0⟩

variable (b : ZMod 2 →+ ZMod 2 →+ ZMod 2)

/-- The value of a state on the bounding circle. -/
def lineValue : hoCat (Fill lineTheory circle) ⥤ Labelled b :=
  hoCat.map lineStates ⋙ readLine b

/-- The states on the bounding circle are the two lines. -/
instance isEquivalence_lineValue : (lineValue b).IsEquivalence :=
  have := isIso_lineStates
  @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_hoCat_map_of_isIso lineStates)
    (inferInstanceAs (readLine b).IsEquivalence)

/-- The degree of the value of a state. -/
theorem deg_lineValue (r : Chain (Fill lineTheory circle) 0) :
    ((lineValue b).obj (hoCat.mk r)).deg = (circleLine r).1 :=
  rfl

/-- The label of the value of a 3-morphism. -/
theorem label_lineValue (r : Chain (Fill lineTheory circle) 1) :
    Labelled.label ((lineValue b).map r.hom) = lineEdgeSign (circleLine r) := by
  let φ : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ fun _ => ⦋1⦌ :=
    Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0
  have e := congrArg (fun t => t.app (op ⦋0⦌) r) (lineStates.naturality φ.op)
  rw [r.hom_eq]
  obtain ⟨_, _, h⟩ := hoCat.exists_map_homOfEdge_eq lineStates _ _ _
  exact (congrArg (lineSgn 0) h).trans ((lineSgn_homOfEdge 0 _ _ _).trans
    (congrArg (fun t : Fin 1 → ZMod 2 × signCocycles 1 => lineEdgeSign (t 0)) e))

/-- The product of two states, up to the sum of their lines. -/
def lineProduct {v : Filled lineTheory 2 0 0} {r₁ r₂ r : Chain (Fill lineTheory circle) 0}
    {c₁ : Continuation lineTheory r₁} {c₂ : Continuation lineTheory r₂}
    {c : Continuation lineTheory r} (h : IsPair v c₁ c₂ c) :
    (lineValue b).obj (hoCat.mk r₁) ⊗ (lineValue b).obj (hoCat.mk r₂) ≅
      (lineValue b).obj (hoCat.mk r) :=
  Labelled.isoMk 0 (congrArg Prod.fst h.circleLine_add)

/-- The product of states is natural. -/
theorem lineProduct_natural {v : Filled lineTheory 2 0 1}
    {r₁ r₂ r : Chain (Fill lineTheory circle) 1} {c₁ : Continuation lineTheory r₁}
    {c₂ : Continuation lineTheory r₂} {c : Continuation lineTheory r} (h : IsPair v c₁ c₂ c) :
    ((lineValue b).map r₁.hom ⊗ₘ (lineValue b).map r₂.hom) ≫ (lineProduct b (h.vertex 1)).hom =
      (lineProduct b (h.vertex 0)).hom ≫ (lineValue b).map r.hom :=
  Labelled.hom_ext <| by
    rw [Labelled.label_comp, Labelled.label_comp, Labelled.label_tensorHom, label_lineValue,
      label_lineValue, label_lineValue, ← h.circleLine_add, map_add]
    exact (add_zero _).trans (zero_add _).symm

/-- The state of a disc without holes is a unit. -/
def lineUnit {r : Chain (Fill lineTheory circle) 0} (c : Continuation lineTheory r)
    (h : (c.chain.face 1).cell.1 ∈ (unitCells gradedLines _ _).obj _) :
    𝟙_ (Labelled b) ≅ (lineValue b).obj (hoCat.mk r) :=
  Labelled.isoMk 0 (congrArg Prod.fst (circleLine_eq_zero c h)).symm

end AdditionalLemmas.Discs
