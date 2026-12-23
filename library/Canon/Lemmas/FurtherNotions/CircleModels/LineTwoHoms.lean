/-
2-morphisms of the 3-category of the even and the odd line, read as lines.
-/
import Canon.Lemmas.CircleCore.Fillings.StrictStates
import Canon.Lemmas.FurtherNotions.CircleModels.LineStates

/-!
# 2-morphisms as lines

In the 3-category of the even and the odd line every 2-morphism has a line. This reads the category
of 2-morphisms as that of the two lines, and the 2-morphism of a state as the line of the state.

* `AdditionalLemmas.Discs.twoHomFst`: the cell of a 2-morphism.
* `AdditionalLemmas.Discs.readTwoHom`: 2-morphisms as lines.
* `AdditionalLemmas.Discs.exists_strict`: states are 2-morphisms with constant paths.
-/

universe u

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion FurtherNotions.CircleModels

noncomputable section

namespace AdditionalLemmas.Discs

/-- The cell of a 2-morphism. -/
def twoHomFst (X : NUpleSimplicialSpace.{u} 3) {x : X.Obj} (g h : (X.homSpace x x).Obj) :
    (X.homSpace x x).homSpace g h ⟶ (X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌) :=
  homSpaceFst (X.homSpace x x) g h ≫ (curryMap (homSpaceFst X x x)).app (op ⦋1⦌)

/-- With one object and one 1-morphism, the 2-morphisms are the cells. -/
theorem isIso_twoHomFst {X : NUpleSimplicialSpace.{u} 3} {x : X.Obj} (g h : (X.homSpace x x).Obj)
    (h₀ : ∀ j, Limits.IsTerminal ((X.curry.obj (op ⦋0⦌)).obj j))
    (h₁ : ∀ j, Limits.IsTerminal (((X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj j)) :
    IsIso (twoHomFst X g h) :=
  have := isIso_homSpaceFst X x x h₀
  have h' := isIso_curryMap_app (homSpaceFst X x x)
  have := h' ⦋0⦌
  @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_homSpaceFst (X.homSpace x x) g h fun j =>
    (h₁ j).ofIso (asIso (((curryMap (homSpaceFst X x x)).app (op ⦋0⦌)).app j)).symm) (h' ⦋1⦌)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The cell of the 2-morphism of a state. -/
theorem comp_twoHomFst {f : PBordFrGamma 3 3 ⟶ R} {x : (R.obj (1 : ℕ)).Obj}
    {g h : ((R.obj (1 : ℕ)).homSpace x x).Obj}
    (s : Fill f circle ⟶ ((R.obj (1 : ℕ)).homSpace x x).homSpace g h)
    (hs : ∀ k, ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _)) :
    s ≫ twoHomFst (R.obj (1 : ℕ)) g h = CircleCore.fillingsι _ := by
  ext1
  funext k
  obtain ⟨a, ⟨b, hb, h₁⟩, b', hb', h₂⟩ := hs k
  have e₁ : s.app k ≫ (homSpaceFst _ g h).app k = a := by
    rw [h₁]
    exact hoPullback.lift_fst _
  have e₂ : a ≫ ((curryMap (homSpaceFst _ x x)).app (op ⦋1⦌)).app k = SSet.Subcomplex.ι _ := by
    rw [h₂]
    exact hoPullback.lift_fst _
  exact (congrArg (· ≫ ((curryMap (homSpaceFst _ x x)).app (op ⦋1⦌)).app k) e₁).trans e₂

/-- States are 2-morphisms with constant paths. -/
theorem exists_strict (f : PBordFrGamma 3 3 ⟶ R)
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) :
    ∃ (x : (R.obj (1 : ℕ)).Obj) (g h : ((R.obj (1 : ℕ)).homSpace x x).Obj)
      (s : Fill f circle ⟶ ((R.obj (1 : ℕ)).homSpace x x).homSpace g h),
        ∀ k, ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _) :=
  ⟨_, _, _, _, exists_isStrict_fillToTwoHom (f := f) (fun K L => (h₀ K L).some.instSubsingleton)
    (h₀ _ _).some.default (bordLoop boundingCircle hasEmptyEnds_boundingCircle)⟩

/-- The line of a cell. -/
def cellLine : (lineSpace.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌) ⟶ lineGamma.obj (1 : ℕ) :=
  show (grids gradedLines).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌) ⟶ _ from (levelIso ⦋1⦌ ⦋1⦌).hom

variable {x : lineSpace.Obj} (b : ZMod 2 →+ ZMod 2 →+ ZMod 2)

/-- 2-morphisms as lines. -/
def readTwoHom (g h : (lineSpace.homSpace x x).Obj) :
    hoCat ((lineSpace.homSpace x x).homSpace g h) ⥤ Labelled b :=
  hoCat.map (twoHomFst lineSpace g h ≫ cellLine) ⋙ readLine b

/-- The category of 2-morphisms is that of the two lines. -/
theorem isEquivalence_readTwoHom (g h : (lineSpace.homSpace x x).Obj) :
    (readTwoHom b g h).IsEquivalence := by
  have : IsIso (twoHomFst lineSpace g h ≫ cellLine) := @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_twoHomFst g h isTerminalFirst (isTerminalSecond ⦋1⦌))
    (inferInstanceAs (IsIso (levelIso ⦋1⦌ ⦋1⦌).hom))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (isEquivalence_hoCat_map_of_isIso (twoHomFst lineSpace g h ≫ cellLine))
    (inferInstanceAs (readLine b).IsEquivalence)

/-- The 2-morphism of a state is read as the line of the state. -/
theorem map_comp_readTwoHom {g h : (lineSpace.homSpace x x).Obj}
    (s : Fill lineTheory circle ⟶ (lineSpace.homSpace x x).homSpace g h)
    (hs : ∀ k, ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _)) :
    hoCat.map s ⋙ readTwoHom b g h = lineValue b :=
  have e : s ≫ twoHomFst lineSpace g h ≫ cellLine = lineStates :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cellLine) (comp_twoHomFst s hs))
  congrArg (· ⋙ readLine b) ((hoCat.map_comp s _).symm.trans (congrArg hoCat.map e))

end AdditionalLemmas.Discs

end
