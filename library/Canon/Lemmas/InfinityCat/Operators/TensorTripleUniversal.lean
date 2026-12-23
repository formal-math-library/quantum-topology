import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Operators.TripleCounit
import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal

/-!
# Tensor products of universal arrows

Let `f` be a symmetric monoidal functor that satisfies the projection formula and let two tensor
triples, one of the source and one of the target, be compared by a map out of the image of the
first.  If one of the two components of this map is universal for the homotopy categories and the
other is an equivalence, then the map of the products is universal.  So tensor products commute
with pushforward in each variable.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main definitions and results

* `InfinityCat.Operators.colourEdge`: an arrow out of a value of the functor, between colours.
* `InfinityCat.Operators.isHomUniversal_iff_isIso_homEquiv_colourEdge`.
* `InfinityCat.Operators.isHomUniversal_of_isTensorTriple_left`,
  `InfinityCat.Operators.isHomUniversal_of_isTensorTriple_right`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.OplaxMonoidal
open SSet.Truncated (HomotopyCategory)

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}

/-- If the projection map is invertible, an image of `F` tensored with a universal counit is a
universal counit. -/
theorem isIso_homEquiv_whiskerLeft (adj : F ⊣ G) {x : C} {y : D} (f : F.obj x ⟶ y) (b : C)
    [IsIso (adj.homEquiv _ _ f)] [IsIso (adj.projectionMap b y)] :
    IsIso (adj.homEquiv _ _ (δ F b x ≫ F.obj b ◁ f)) := by
  have hf : adj.homEquiv _ _ (δ F b x ≫ F.obj b ◁ f) =
      b ◁ adj.homEquiv _ _ f ≫ adj.projectionMap b y := by
    rw [projectionMap, ← homEquiv_naturality_left, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp,
      show F.map (adj.homEquiv x y f) ≫ adj.counit.app y = f from
        (adj.homEquiv_counit x y _).symm.trans ((adj.homEquiv x y).symm_apply_apply f)]
  rw [hf]
  infer_instance

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
/-- A universal counit between isomorphic objects is a universal counit. -/
theorem isIso_homEquiv_map_comp (adj : F ⊣ G) {x x' : C} {y y' : D} (i : x' ⟶ x) [IsIso i]
    (f : F.obj x ⟶ y) [IsIso (adj.homEquiv _ _ f)] (j : y ⟶ y') [IsIso j] :
    IsIso (adj.homEquiv _ _ (F.map i ≫ f ≫ j)) := by
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  infer_instance

end CategoryTheory.Adjunction

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- The class of an arrow out of a value of the functor, between colours. -/
noncomputable abbrev colourEdge {a : (underlyingQCat C).obj _⦋0⦌}
    {a' : (underlyingQCat D).obj _⦋0⦌} (α : Edge ((underlyingFunctor hf).hom.app _ a) a') :
    (colourMap hf).obj (colourAt C a) ⟶ colourAt D a' :=
  (underlyingToColoursIso hf).hom.app _ ≫
    (underlyingToColours D).map (HomotopyCategory.homMk α.toTruncated)

variable {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)
  {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
  (adjC : colourMap hf ⊣ Γ)

include adj in
/-- An arrow is universal for the homotopy categories exactly when its class has invertible
transpose. -/
theorem isHomUniversal_iff_isIso_homEquiv_colourEdge {a : (underlyingQCat C).obj _⦋0⦌}
    {a' : (underlyingQCat D).obj _⦋0⦌} (α : Edge ((underlyingFunctor hf).hom.app _ a) a') :
    IsHomUniversal (underlyingFunctor hf).hom α ↔
      IsIso (adjC.homEquiv _ _ (colourEdge hf α)) := by
  let adjH := Adjunction.homotopyCategoryAdjunction adj
  have hH : IsHomUniversal (underlyingFunctor hf).hom α ↔
      IsIso (adjH.homEquiv (HomotopyCategory.mk a) (HomotopyCategory.mk a')
        (HomotopyCategory.homMk α.toTruncated)) := by
    refine Iff.trans ?_ (adjH.isIso_homEquiv_iff_bijective _).symm
    refine ⟨fun h z => ?_, fun h x => h (HomotopyCategory.mk x)⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective z
    exact h x
  exact hH.trans ⟨fun h => adjH.isIso_homEquiv_transport adjC (underlyingToColours C)
      (underlyingToColours D) (underlyingToColoursIso hf).symm _ h,
    fun h => adjH.isIso_homEquiv_of_equivalence adjC (underlyingToColours C)
      (underlyingToColours D) (underlyingToColoursIso hf).symm _ h⟩

/-- An invertible arrow has invertible class. -/
theorem isIso_colourEdge {a : (underlyingQCat C).obj _⦋0⦌}
    {a' : (underlyingQCat D).obj _⦋0⦌} {α : Edge ((underlyingFunctor hf).hom.app _ a) a'}
    (h : IsInvertibleEdge α) : IsIso (colourEdge hf α) := by
  have := (isInvertibleEdge_iff_isIso_class α).1 h
  have : IsIso ((underlyingToColours D).map (HomotopyCategory.homMk α.toTruncated)) :=
    inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this

variable {x : C.total _⦋0⦌} {y : D.total _⦋0⦌} {a b w : (underlyingQCat C).obj _⦋0⦌}
  {a' b' w' : (underlyingQCat D).obj _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
  {t : Edge x w.1} {s₀ : Edge y a'.1} {s₁ : Edge y b'.1} {t' : Edge y w'.1}
  (hr : C.IsTensorTriple r₀ r₁ t) (hs : D.IsTensorTriple s₀ s₁ t') (v : Edge (f.app _ x) y)
  {α : Edge ((underlyingFunctor hf).hom.app _ a) a'}
  {β : Edge ((underlyingFunctor hf).hom.app _ b) b'}
  {γ : Edge ((underlyingFunctor hf).hom.app _ w) w'}
  (h₀ : edgeClass D v ≫ edgeClass D s₀ =
    edgeClass D (r₀.map f) ≫ edgeClass D (α.map (underlying D.proj).ι))
  (h₁ : edgeClass D v ≫ edgeClass D s₁ =
    edgeClass D (r₁.map f) ≫ edgeClass D (β.map (underlying D.proj).ι))
  (ht : edgeClass D v ≫ edgeClass D t' =
    edgeClass D (t.map f) ≫ edgeClass D (γ.map (underlying D.proj).ι))

include hr hs v h₀ h₁ ht in
/-- The class of the map of the products is the tensor product of the classes of the components,
read through the comparisons of tensor products. -/
theorem colourEdge_eq_of_isTensorTriple :
    colourEdge hf γ = (colourMap hf).map (tripleIso hr).hom ≫
      (δ (colourMap hf) (colourAt C a) (colourAt C b) ≫
        (colourEdge hf α ⊗ₘ colourEdge hf β)) ≫ (tripleIso hs).inv := by
  have hn := tripleIso_natural (a := (underlyingMap f hf.1).app _ a)
    (b := (underlyingMap f hf.1).app _ b) (w := (underlyingMap f hf.1).app _ w)
    (isTensorTriple_map hf hr) hs (edgeClass D v)
    (α := colourEdge hf α) (β := colourEdge hf β) (γ := colourEdge hf γ)
    (h₀.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
    (h₁.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
    (ht.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  have hm := (Iso.eq_comp_inv _).2 (tripleIso_map hf hr)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Iso.eq_comp_inv _).2 ?_
  refine hn.trans ((congrArg (· ≫ _) hm).trans ?_)
  exact Category.assoc _ _ _

variable (hpf : SatisfiesProjectionFormula hf adj)

include hr hs v h₀ h₁ ht hpf in
/-- **Tensor products of universal arrows with equivalences.**  If the first component of a map
from the image of a tensor triple to a tensor triple is universal and the second is an
equivalence, then the map of the products is universal. -/
theorem isHomUniversal_of_isTensorTriple_left
    (hα : IsHomUniversal (underlyingFunctor hf).hom α) (hβ : IsInvertibleEdge β) :
    IsHomUniversal (underlyingFunctor hf).hom γ := by
  have := isLeftAdjoint_colourFunctor hf adj
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hf)
  have := (isHomUniversal_iff_isIso_homEquiv_colourEdge hf adj adjC α).1 hα
  have := isIso_projectionMapRight hf adj hpf adjC (colourAt D a') (colourAt C b)
  have := isIso_colourEdge hf hβ
  have := adjC.isIso_homEquiv_whiskerRight (colourEdge hf α) (colourAt C b)
  rw [isHomUniversal_iff_isIso_homEquiv_colourEdge hf adj adjC γ,
    colourEdge_eq_of_isTensorTriple hf hr hs v h₀ h₁ ht, MonoidalCategory.tensorHom_def]
  simpa only [Category.assoc] using adjC.isIso_homEquiv_map_comp (tripleIso hr).hom
    (δ (colourMap hf) (colourAt C a) (colourAt C b) ≫
      colourEdge hf α ▷ (colourMap hf).obj (colourAt C b))
    (colourAt D a' ◁ colourEdge hf β ≫ (tripleIso hs).inv)

include hr hs v h₀ h₁ ht hpf in
/-- **Tensor products of equivalences with universal arrows.**  If the first component of a map
from the image of a tensor triple to a tensor triple is an equivalence and the second is
universal, then the map of the products is universal. -/
theorem isHomUniversal_of_isTensorTriple_right
    (hα : IsInvertibleEdge α) (hβ : IsHomUniversal (underlyingFunctor hf).hom β) :
    IsHomUniversal (underlyingFunctor hf).hom γ := by
  have := isLeftAdjoint_colourFunctor hf adj
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hf)
  have := (isHomUniversal_iff_isIso_homEquiv_colourEdge hf adj adjC β).1 hβ
  have := isIso_projectionMap hf adj hpf adjC (colourAt C a) (colourAt D b')
  have := isIso_colourEdge hf hα
  have := adjC.isIso_homEquiv_whiskerLeft (colourEdge hf β) (colourAt C a)
  rw [isHomUniversal_iff_isIso_homEquiv_colourEdge hf adj adjC γ,
    colourEdge_eq_of_isTensorTriple hf hr hs v h₀ h₁ ht, MonoidalCategory.tensorHom_def']
  simpa only [Category.assoc] using adjC.isIso_homEquiv_map_comp (tripleIso hr).hom
    (δ (colourMap hf) (colourAt C a) (colourAt C b) ≫
      (colourMap hf).obj (colourAt C a) ◁ colourEdge hf β)
    (colourEdge hf α ▷ colourAt D b' ≫ (tripleIso hs).inv)

end Operators

end InfinityCat
