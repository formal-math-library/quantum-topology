import Canon.Lemmas.InfinityCat.Proofs.RelativeNerveTowerConstants
import Canon.Lemmas.InfinityCat.RelativeNerveEvaluation
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsDiagram
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Series are the pointwise right Kan extension of a crystal

On points with sheets under a source `t` a series in a simplicial crystal is evaluated at the
displacement of the source coordinate.  Over the points under `t` and a point `z` this identifies
the series at `z` with the maps to the crystal: the thickenings of `z` are left anodyne there and a
series is the limit of its truncations.  So sections of series have the extension properties of
the crystal at `t`.

## Main results

* `LanglandsStatement.FormalLine.exists_comp_eq_seriesSections`
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen InfinityCat InfinityCat.Monadicity InfinityCat.RelativeNerve

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine
open Export (relativeNerve)

universe u

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
  {V : SheetsOf J ⥤ SimplicialObject AddCommGrpCat.{u + 1}}
  [∀ (z : SheetsOf J) (n : SimplexCategoryᵒᵖ), Module (sheetAlg z) ((V.obj z).obj n)]

omit [∀ (z : SheetsOf J) (n : SimplexCategoryᵒᵖ), Module (sheetAlg z) ((V.obj z).obj n)] in
/-- The values of a crystal are Kan complexes. -/
theorem kanComplex_crystal (z : SheetsOf J) :
    KanComplex ((V ⋙ underlyingSSet).obj z) :=
  DerivedGeometry.kanComplex_simplicialAddCommGrp _

/-- Maps to the maps to a crystal vanishing at every value are equal. -/
theorem mapOver_hom_ext_of_subsingleton {K B : SSet.{u + 1}} {b : K ⟶ nerve (SheetsOf J)}
    (h : ∀ (n : SimplexCategory) (a : K.obj (op n)), Subsingleton (sheetAlg (lastObj b a)))
    (f g : B ⟶ mapOver b (Export.relativeNerve.proj (V ⋙ underlyingSSet))) : f = g := by
  refine mapOver.hom_ext _ _ (Monadicity.hom_ext (b := CartesianMonoidalCategory.fst _ _ ≫ b)
    (by rw [Category.assoc, mapOver.ev_comp, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [Category.assoc, mapOver.ev_comp, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    fun n a => ?_)
  have := h n a.1
  have : Subsingleton ((V.obj (lastObj b a.1)).obj (op n)) :=
    Module.subsingleton (sheetAlg (lastObj b a.1)) _
  exact Subsingleton.elim (α := (V.obj (lastObj b a.1)).obj (op n)) _ _

variable [Algebra ℚ k]

/-- The series are Kan complexes. -/
theorem kanComplex_seriesDiagram (hV : IsThickeningCrystal hQ V) (z : SheetsOf J) :
    KanComplex ((seriesGroup hV ⋙ underlyingSSet).obj z) :=
  DerivedGeometry.kanComplex_simplicialAddCommGrp _

variable (hV : IsThickeningCrystal hQ V) (t : SheetsOf J)

/-- Evaluation at the displacement of the source coordinate, naturally. -/
def evaluationGroup : Under.forget t ⋙ seriesGroup hV ⟶ Under.forget t ⋙ V where
  app w :=
    { app := fun n => AddCommGrpCat.ofHom (evaluate V w.hom n)
      naturality := fun _ _ θ => by
        ext s
        exact (hV.map_evaluate θ w.hom s).symm }
  naturality w w' g := by
    ext n s
    refine (congrArg (fun q => evaluate V q n (seriesTransfer V g.right n s))
      (Under.w g).symm).trans ?_
    exact hV.evaluate_seriesTransfer w.hom g.right s

/-- Evaluation on the underlying simplicial sets. -/
abbrev evaluationNat :
    Under.forget t ⋙ seriesGroup hV ⋙ underlyingSSet ⟶ Under.forget t ⋙ V ⋙ underlyingSSet :=
  Functor.whiskerRight (evaluationGroup hV t) underlyingSSet

variable {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)
  (z : SheetsOf J)

/-- The tower of thickenings among the points with sheets. -/
abbrev pointTower : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ SheetsOf J :=
  jointTower t hQ hp hext z ⋙ imageProjection (Under.forget t) z ⋙ Under.forget t

/-- The truncations of the series at a point, as a cone over the tower of the crystal. -/
def truncationCone :
    Cone (TowerSections.valueTower (pointTower t hp hext z) (V ⋙ underlyingSSet)) where
  pt := (seriesGroup hV ⋙ underlyingSSet).obj z
  π :=
    { app := fun m =>
        (seriesGroup hV ⋙ underlyingSSet).map (jointArrow t z (jointObj t hQ p z m.unop)) ≫
          (evaluationNat hV t).app (jointObj t hQ p z m.unop).1
      naturality := fun m n f => by
        let g := (jointTower t hQ hp hext z).map (AsSmall.up.map f)
        refine (Category.id_comp _).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg ((seriesGroup hV ⋙ underlyingSSet).map _ ≫ ·)
          ((evaluationNat hV t).naturality g.1))
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine congrArg (· ≫ (evaluationNat hV t).app _) ?_
        exact (congrArg (seriesGroup hV ⋙ underlyingSSet).map g.2).symm.trans
          ((seriesGroup hV ⋙ underlyingSSet).map_comp _ _) }

/-- The truncations of a series in the cone are the truncations. -/
theorem truncationCone_app (m : ℕ) (n : SimplexCategoryᵒᵖ) (s : ℕ → (V.obj z).obj n) :
    ((truncationCone hV t hp hext z).π.app (op m)).app n s = truncate hQ V z m n s :=
  IsThickeningCrystal.evaluate_toThickPoint z m (p z m) (hp z m) s

/-- **A series is the limit of its truncations.** -/
def isLimitTruncationCone : IsLimit (truncationCone hV t hp hext z) :=
  evaluationJointlyReflectsLimits _ fun n => ((Types.isLimit_iff _).2 fun s hs => by
    let x : ∀ m, (V.obj (thickPoint hQ z m)).obj n := fun m => s (op m)
    obtain ⟨a, ha, hu⟩ := hV.existsUnique_truncate z x fun {m l} h => hs (homOfLE h).op
    exact ⟨a, fun m => (truncationCone_app hV t hp hext z m.unop n a).trans (ha m.unop),
      fun a' ha' => hu a' fun m => (truncationCone_app hV t hp hext z m n a').symm.trans
        (ha' (op m))⟩).some

include hp hext in
/-- **At every point the series are the maps to the crystal.** -/
theorem isWeakEquivalence_imageConstants_evaluation :
    HigherCat.IsWeakEquivalence (imageConstants (Under.forget t) (evaluationNat hV t) z) := by
  rcases subsingleton_or_nontrivial (sheetAlg z) with hz | hz
  · have hv : ∀ (n : SimplexCategory) (a : (imageNerve (Under.forget t) z).obj (op n)),
        Subsingleton (sheetAlg (lastObj (imageMap (Under.forget t) z) a)) :=
      fun n a => by
        let f := sheetAlgHom (lastObj (𝟙 (imageNerve (Under.forget t) z)) a).2
        refine subsingleton_of_zero_eq_one ?_
        exact (map_zero f).symm.trans ((congrArg f (Subsingleton.elim _ _)).trans (map_one f))
    have hF : ∀ n, Subsingleton (ℕ → (V.obj z).obj n) := fun n =>
      have : Subsingleton ((V.obj z).obj n) := Module.subsingleton (sheetAlg z) _
      inferInstance
    have : IsIso (imageConstants (Under.forget t) (evaluationNat hV t) z) := by
      refine ⟨SSet.const (X := mapOver _ _)
        (show ((seriesGroup hV ⋙ underlyingSSet).obj z) _⦋0⦌ from
          (0 : ℕ → (V.obj z).obj (op ⦋0⦌))), ?_,
        mapOver_hom_ext_of_subsingleton hv _ _⟩
      ext n s
      exact (hF n).elim _ _
    exact HigherCat.isWeakEquivalence_of_isIso _
  · let h := jointTower t hQ hp hext z
    have hq := leftFibrations_proj (V ⋙ underlyingSSet) kanComplex_crystal
    have : Mono (nerveMap h) :=
      InfinityCat.mono_nerveMap_of_retraction (jointTower_comp_jointClass t hQ hp hext z)
    have ha := leftAnodyne_jointTower t hQ hp hext z
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (hq.isWeakEquivalence_precomp (nerveMap h) ha
        (rfl : nerveMap h ≫ imageMap (Under.forget t) z = _)) ?_
    have hw := TowerSections.isWeakEquivalence_constantsOn_tower
      (truncationCone hV t hp hext z) kanComplex_crystal
      (fun m => fibration_thickPointMap hV z (Nat.le_succ m))
      (isLimitTruncationCone hV t hp hext z)
    refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_) hw
    refine Eq.symm ?_
    refine (constantsOn_precomp (imageMap (Under.forget t) z) _
      (image_compat (Under.forget t) (evaluationNat hV t) z) (nerveMap h)).trans ?_
    rfl

include hp hext in
/-- **Sections of series have the extension properties of the crystal at the source.** -/
theorem exists_comp_eq_seriesSections {A B : SSet.{u + 1}} (j : A ⟶ B) [Mono j]
    (h : ∀ a : A ⟶ (V ⋙ underlyingSSet).obj t, ∃ b, j ≫ b = a)
    (a : A ⟶ mapOver (𝟙 (nerve (SheetsOf J)))
      (Export.relativeNerve.proj (seriesGroup hV ⋙ underlyingSSet))) : ∃ b, j ≫ b = a :=
  exists_comp_eq_sections (Under.forget t) (evaluationNat hV t) (kanComplex_seriesDiagram hV)
    kanComplex_crystal
    (fun z => isWeakEquivalence_imageConstants_evaluation hV t hp hext z) Under.mkIdInitial j h a

end LanglandsStatement.FormalLine

end
