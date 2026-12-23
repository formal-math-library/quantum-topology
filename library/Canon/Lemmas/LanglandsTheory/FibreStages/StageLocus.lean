import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Stages of an exhausted functor are cut out

Let a functor of sets be exhausted by the points of schemes of finite type along closed
immersions.  The points coming from one of the schemes are cut out among its points.

## Main definitions

* `LanglandsTheory.FibreStages.stageLocus`: the points of one stage.

## Main results

* `LanglandsTheory.FibreStages.cutOut_stageLocus`: they are cut out.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry

noncomputable section

namespace LanglandsTheory.FibreStages

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ Type u}
  {Z : ℕ ⥤ Over (Spec (CommRingCat.of k))}
  (ι : Z ⋙ Scheme.schemePoints (CommRingCat.of k) ⟶ (Functor.const ℕ).obj G)

/-- The points of the functor that come from a stage. -/
def stageLocus (j : ℕ) : Set (ClassicalPrestack.ofFunctor G).obj :=
  {b | ∃ z, ((ι.app j).app b.1 z : G.obj b.1) = b.2}

variable {ι}

/-- The maps of the stages are compatible, on points. -/
theorem app_comp_map {i j : ℕ} (f : i ⟶ j) {A : CommAlgCat.{u} k}
    (z : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Z.obj i) :
    (ι.app j).app A (z ≫ Z.map f) = (ι.app i).app A z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((ι.naturality f).trans (Category.comp_id _)) A) z

/-- The stages pass to targets of morphisms. -/
theorem stageLocus_of_hom {j : ℕ} {b c : (ClassicalPrestack.ofFunctor G).obj} (φ : b ⟶ c)
    (hb : b ∈ stageLocus ι j) : c ∈ stageLocus ι j := by
  obtain ⟨z, hz⟩ := hb
  refine ⟨((Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj j)).map φ.1 z, ?_⟩
  exact (NatTrans.naturality_apply (ι.app j) φ.1 z).trans
    ((congrArg (G.map φ.1) hz).trans φ.2)

/-- The stages increase. -/
theorem stageLocus_mono {i j : ℕ} (h : i ≤ j) : stageLocus ι i ⊆ stageLocus ι j :=
  fun _ ⟨z, hz⟩ => ⟨z ≫ Z.map (homOfLE h), (app_comp_map (homOfLE h) z).trans hz⟩

/-- The points avoiding a stage decrease. -/
theorem avoiding_stageLocus_anti {i j : ℕ} (h : i ≤ j) :
    Kashiwara.avoiding (ClassicalPrestack.ofFunctor G) (stageLocus ι j) ⊆
      Kashiwara.avoiding (ClassicalPrestack.ofFunctor G) (stageLocus ι i) :=
  fun _ ha b φ hb hbS => ha b φ hb (stageLocus_mono h hbS)

variable (hinj : ∀ j A, Function.Injective ((ι.app j).app A))
  (hex : ∀ (A : CommAlgCat.{u} k) (x : G.obj A), ∃ j z, ((ι.app j).app A z : G.obj A) = x)
  [∀ j, IsSeparated (Z.obj j).hom] [∀ j, LocallyOfFiniteType (Z.obj j).hom]
  [∀ j, QuasiCompact (Z.obj j).hom] [∀ i j (f : i ⟶ j), IsClosedImmersion (Z.map f).left]

include hinj hex in
/-- **A stage and the points avoiding it are cut out.** -/
theorem cutOut_stageLocus (j : ℕ) :
    Kashiwara.CutOut (ClassicalPrestack.ofFunctor G) (stageLocus ι j)
      (Kashiwara.avoiding _ (stageLocus ι j)) := by
  refine Kashiwara.cutOut_avoiding_of_isReduced stageLocus_of_hom fun a ha => ?_
  obtain ⟨m, z₀, hz₀⟩ := hex a.1 a.2
  let l := max m j
  let z : (algSpec (CommRingCat.of k)).obj (op a.1) ⟶ Z.obj l :=
    z₀ ≫ Z.map (homOfLE (le_max_left m j))
  have hz : (ι.app l).app a.1 z = a.2 := (app_comp_map (homOfLE (le_max_left m j)) z₀).trans hz₀
  let i : Z.obj j ⟶ Z.obj l := Z.map (homOfLE (le_max_right m j))
  have hT : IsClosed (Set.range i.left) := i.left.isClosedEmbedding.isClosed_range
  obtain ⟨t, ht⟩ := Kashiwara.cutOut_pointRange (X₀ := Z.obj l) (Z.obj l).hom hT.isOpen_compl
    (⟨a.1, z⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj l)).Elements) ha
  refine ⟨t, fun b φ hb => ?_⟩
  let zb : (algSpec (CommRingCat.of k)).obj (op b.1) ⟶ Z.obj l :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj l)).map φ.1 z
  have hzb : (ι.app l).app b.1 zb = b.2 :=
    (NatTrans.naturality_apply (ι.app l) φ.1 z).trans ((congrArg (G.map φ.1) hz).trans φ.2)
  obtain ⟨h₁, -⟩ := ht ⟨b.1, zb⟩ (CategoryOfElements.homMk _ _ φ.1 rfl) hb
  refine Iff.trans ?_ h₁
  change b ∈ stageLocus ι j ↔ Set.range zb.left ⊆ (Set.range i.left)ᶜᶜ
  rw [compl_compl]
  constructor
  · rintro ⟨w, hw⟩
    have e : w ≫ i = zb := hinj l b.1 ((app_comp_map (homOfLE (le_max_right m j)) w).trans
      (hw.trans hzb.symm))
    rw [← e]
    exact Set.range_comp_subset_range w.left i.left
  · intro hsub
    have : _root_.IsReduced b.1 := hb
    have : IsReduced ((algSpec (CommRingCat.of k)).obj (op b.1)).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of b.1)))
    obtain ⟨w, hw⟩ := exists_lift_over_of_range_subset i zb hsub
    exact ⟨w, (app_comp_map (homOfLE (le_max_right m j)) w).symm.trans ((congrArg _ hw).trans hzb)⟩

end LanglandsTheory.FibreStages

end
