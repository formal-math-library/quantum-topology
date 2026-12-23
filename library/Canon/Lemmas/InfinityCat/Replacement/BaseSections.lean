import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityCat.Replacement.Sections

/-!
# Sections from the base over a replacement

For a diagram `P` over `K`, a section over `v : K ⟶ S` restricts to all values of `P`.  Under
the identification of sections over the replacement with sections of the relative nerve, its
restriction to the replacement has these restrictions as values, with degenerate edges.

## Main results

* `InfinityCat.replacement.lastValue_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Monadicity (lastObj lastValue simplexAt)
open InfinityCat.RelativeNerve (OverSimplex overObj overSimplices sectionsEquiv)
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)

noncomputable section

namespace InfinityCat.replacement

open Export (RelativeNerveSimplex relativeNerve)

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}

/-- The parameter of a simplex over an index. -/
def overForget (T : SSet.{u}) (j : J) : overObj (fst (nerve J) T) j ⟶ T where
  app _ := ↾fun x => x.simplex.2
  naturality _ _ _ := rfl

variable [Quasicategory S] (hq : IsCoCartesianFibration q)

/-- The sections of the relative nerve of a section over the base lie over the indices. -/
theorem restriction_sectionsIso_proj :
    (nerve J ◁ (restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫
        (sectionsIso v ε hq).hom) ≫ familyOver _ (𝟙 (nerve J))) ≫
      Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _ := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← Category.assoc (nerve J ◁ (sectionsIso v ε hq).hom), sectionsIso_hom_proj, whiskerLeft_fst]

/-- The components of a section over the base are its restrictions. -/
theorem sectionsEquiv_restriction (j : J) :
    (sectionsEquiv _ _ ⟨_, restriction_sectionsIso_proj (ε := ε) (v := v) hq⟩).app j =
      overForget (sectionsOver q v) j ≫
        restriction q (ε.app (op j)) (rfl : ε.app (op j) ≫ v = levelBase ε v j) := by
  let R := restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v)
  have h : (nerve J ◁ R ≫ nerve J ◁ (sectionsIso v ε hq).hom ≫ familyOver _ (𝟙 (nerve J))) ≫
      Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _ := by
    rw [Category.assoc, sectionsIso_hom_proj, whiskerLeft_fst]
  refine Eq.trans (b := (overMap R ≫ sectionsEquiv _ _ ⟨_, sectionsIso_hom_proj hq⟩).app j) ?_ ?_
  · refine congrArg (fun t => NatTrans.app t j) ?_
    refine Eq.trans ?_ (sectionsEquiv_whiskerLeft R _ (sectionsIso_hom_proj hq) h)
    exact congrArg (sectionsEquiv _ _) (Subtype.ext (by
      dsimp only
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]))
  refine MarkedPair.sectionsAt_hom_ext (q := q) ?_
  change P.obj (op j) ◁ ((overMap R).app j ≫
      component (sectionsEquiv _ _ ⟨_, sectionsIso_hom_proj hq⟩) j) ≫
      familyOver q (levelBase ε v j) =
    P.obj (op j) ◁ (overForget _ j ≫ restriction q (ε.app (op j)) rfl) ≫
      familyOver q (levelBase ε v j)
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, MarkedPair.restriction_family]
  refine (congrArg (_ ≫ ·) (sectionsIso_hom_cell hq j)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cell_whiskerLeft _ j).symm).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (MarkedPair.restriction_family (q := q) (desc ε) rfl)).trans ?_
  ext n ⟨w, x⟩
  refine congrArg ((familyOver q v).app n) (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((ε.naturality x.hom.op).trans (Category.comp_id _)) n) w

/-- **The values of a section over the base** are its restrictions to the values of the
diagram. -/
theorem lastValue_restriction {k : SimplexCategory} (c : (nerve J).obj (op k))
    (τ : (sectionsOver q v : SSet.{u}).obj (op k)) {j : J}
    (h : (simplexAt (nerve J ◁ (restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫
        (sectionsIso v ε hq).hom) ≫ familyOver _ (𝟙 (nerve J))) (k := k) (c, τ)).chain.obj
          (Fin.last k.len) = j) :
    lastValue (simplexAt (nerve J ◁ (restriction q (desc ε) (rfl : desc ε ≫ v = desc ε ≫ v) ≫
        (sectionsIso v ε hq).hom) ≫ familyOver _ (𝟙 (nerve J))) (k := k) (c, τ)) h =
      (restriction q (ε.app (op j)) (rfl : ε.app (op j) ≫ v = levelBase ε v j)).app (op k) τ := by
  let a : (nerve J ⊗ (sectionsOver q v : SSet.{u}) : SSet.{u}).obj (op k) := (c, τ)
  have e : lastObj (fst (nerve J) (sectionsOver q v : SSet.{u})) a = j :=
    (congrArg (fun d : ComposableArrows J k.len => d.obj (Fin.last _))
      (Monadicity.simplexAt_chain _ (restriction_sectionsIso_proj (ε := ε) (v := v) hq)
        a)).symm.trans h
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsEquiv_restriction (ε := ε) (v := v) hq j) (op k)) ⟨a, eqToHom e⟩)
  exact (Monadicity.map_eqToHom_lastValue _ _ e).symm

end InfinityCat.replacement
