/-
The dicategory object of the morphisms of a symmetric monoidal groupoid.
-/
import Canon.Lemmas.FurtherNotions.Dicategory.ArrowMonoidal
import Canon.Lemmas.FurtherNotions.Dicategory.CategoryObject
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Morphisms as 1-cells

The objects and the morphisms of a symmetric monoidal groupoid are the 0-cells and the 1-cells of a
dicategory object in symmetric monoidal categories. Its 1-cells have a composition and a tensor
product with known values, and no 1-cell is isomorphic to another one over the same ends.

## Main definitions

* `FurtherNotions.CategoryObjects.arrowDicategory`: the dicategory object.
-/

universe u

noncomputable section

namespace FurtherNotions.CategoryObjects

open CategoryTheory MonoidalCategory FieldTheoryResults ConcreteTwoCategory Dicategory ArrowMonoidal
  StatementNotions

attribute [local instance] ArrowMonoidal.monoidal ArrowMonoidal.symmetric leftBraided rightBraided

section Ends

/-- Morphisms equal up to equalities of their ends are equal objects. -/
theorem arrow_eq {G : Type*} [Category G] {f g : Arrow G} (h : IsEqUpTo f.hom g.hom) : f = g := by
  obtain ⟨a, b, f⟩ := f
  obtain ⟨a', b', g⟩ := g
  obtain ⟨h, h', e⟩ := h
  obtain rfl : a = a' := h
  obtain rfl : b' = b := h'
  obtain rfl : f = g := by simpa using e
  rfl

/-- Equal functors are related by a 2-morphism. -/
theorem isTwoCell_eqToHom {K : ConcreteTwoCategory} {X Y : K.Obj} {f g : X ⟶ Y} (h : f = g) :
    K.IsTwoCell f.str g.str (eqToHom (congrArg Hom.toFunctor h)) := by
  subst h
  exact K.twoCell_id _

end Ends

variable (G : Type u) [SmallCategory G] [MonoidalCategory G] [SymmetricCategory G]

/-- A symmetric monoidal category as an object. -/
abbrev pointObj : smc.{u, u}.Obj :=
  { carrier := G, str := ⟨inferInstance, inferInstance⟩ }

/-- The morphisms of a symmetric monoidal category as an object. -/
abbrev arrowObj : smc.{u, u}.Obj :=
  { carrier := Arrow G, str := ⟨inferInstance, inferInstance⟩ }

/-- The source of morphisms. -/
abbrev arrowLeft : arrowObj G ⟶ pointObj G :=
  ⟨Arrow.leftFunc, leftBraided⟩

/-- The target of morphisms. -/
abbrev arrowRight : arrowObj G ⟶ pointObj G :=
  ⟨Arrow.rightFunc, rightBraided⟩

variable {G}

/-- A symmetric monoidal structure on a functor to the morphisms of `G` is determined by those on
its source and its target. -/
theorem arrowBraided_ext {X : Type u} [SmallCategory X] [MonoidalCategory X] [SymmetricCategory X]
    {J : X ⥤ Arrow G} (a b : J.Braided)
    (hl : (letI := a; (inferInstance : (J ⋙ Arrow.leftFunc).Braided)) =
      (letI := b; (inferInstance : (J ⋙ Arrow.leftFunc).Braided)))
    (hr : (letI := a; (inferInstance : (J ⋙ Arrow.rightFunc).Braided)) =
      (letI := b; (inferInstance : (J ⋙ Arrow.rightFunc).Braided))) : a = b := by
  refine braided_eq ?_ fun x y => ?_
  · exact Arrow.hom_ext _ _
      ((cancel_epi (𝟙 (𝟙_ G))).1 (congrArg (fun c => c.toLaxMonoidal.ε) hl))
      ((cancel_epi (𝟙 (𝟙_ G))).1 (congrArg (fun c => c.toLaxMonoidal.ε) hr))
  · exact Arrow.hom_ext _ _
      ((cancel_epi (𝟙 ((J.obj x).left ⊗ (J.obj y).left))).1
        (congrArg (fun c => c.toLaxMonoidal.μ x y) hl))
      ((cancel_epi (𝟙 ((J.obj x).right ⊗ (J.obj y).right))).1
        (congrArg (fun c => c.toLaxMonoidal.μ x y) hr))

/-- Functors to the morphisms of `G` are equal when their sources, their targets and the morphisms
are. -/
theorem arrow_hom_ext {X : smc.{u, u}.Obj} {p q : X ⟶ arrowObj G}
    (hl : p ≫ arrowLeft G = q ≫ arrowLeft G) (hr : p ≫ arrowRight G = q ≫ arrowRight G)
    (h : ∀ x, IsEqUpTo (p.toFunctor.obj x).hom (q.toFunctor.obj x).hom) : p = q := by
  obtain ⟨P, a⟩ := p
  obtain ⟨Q, b⟩ := q
  obtain rfl : P = Q := by
    refine CategoryTheory.Functor.ext (fun x => arrow_eq (h x)) fun x y m => Arrow.hom_ext _ _ ?_ ?_
    · simp only [Arrow.comp_left, Arrow.eqToHom_left]
      exact Functor.congr_hom (congrArg Hom.toFunctor hl) m
    · simp only [Arrow.comp_right, Arrow.eqToHom_right]
      exact Functor.congr_hom (congrArg Hom.toFunctor hr) m
  let := X.str.monoidal
  let := X.str.symmetric
  exact congrArg (Hom.mk P) (arrowBraided_ext a b (eq_of_heq (Hom.mk.inj hl).2)
    (eq_of_heq (Hom.mk.inj hr).2))

/-- A monoidal natural transformation of functors to `G` as a functor to the morphisms of `G`. -/
def arrowMk {X : smc.{u, u}.Obj} {F H : X ⟶ pointObj G} (α : F.toFunctor ⟶ H.toFunctor)
    (hα : smc.IsTwoCell F.str H.str α) : X ⟶ arrowObj G :=
  letI := X.str.monoidal
  letI := X.str.symmetric
  letI : F.toFunctor.Braided := F.str
  letI : H.toFunctor.Braided := H.str
  haveI : NatTrans.IsMonoidal α := hα
  ⟨toArrow α, toArrowBraided α⟩

section Mk

variable {X : smc.{u, u}.Obj} {F H : X ⟶ pointObj G} (α : F.toFunctor ⟶ H.toFunctor)
  (hα : smc.IsTwoCell F.str H.str α)

@[reassoc (attr := simp)]
theorem arrowMk_left : arrowMk α hα ≫ arrowLeft G = F := by
  let := X.str.monoidal
  let := X.str.symmetric
  exact congrArg (Hom.mk F.toFunctor) (braided_eq (A := X.carrier) (B := G) (F := F.toFunctor)
    (Category.id_comp _) fun _ _ => Category.id_comp _)

@[reassoc (attr := simp)]
theorem arrowMk_right : arrowMk α hα ≫ arrowRight G = H := by
  let := X.str.monoidal
  let := X.str.symmetric
  exact congrArg (Hom.mk H.toFunctor) (braided_eq (A := X.carrier) (B := G) (F := H.toFunctor)
    (Category.id_comp _) fun _ _ => Category.id_comp _)

end Mk

/-- The morphisms form a monoidal natural transformation. -/
theorem isTwoCell_leftToRight :
    smc.IsTwoCell (arrowLeft G).str (arrowRight G).str (Arrow.leftToRight (C := G)) :=
  NatTrans.IsMonoidal.mk (Category.id_comp (𝟙 (𝟙_ G)))
    fun f g => (Category.id_comp (f.hom ⊗ₘ g.hom)).trans (Category.comp_id (f.hom ⊗ₘ g.hom)).symm

variable (G) [IsGroupoid G]

/-- The morphisms of a symmetric monoidal groupoid as 1-cells. -/
abbrev arrowCells : OneCells smc.{u, u} where
  C₀ := pointObj G
  C₁ := arrowObj G
  s := arrowLeft G
  t := arrowRight G
  isIso₀ _ := inferInstance
  isIso₁ f := Arrow.isIso_of_isIso_left_of_isIso_right f
  lift D a b φ ψ := ⟨Arrow.mk (φ.inv ≫ D.hom ≫ ψ.hom),
    Arrow.isoMk φ ψ (φ.hom_inv_id_assoc (D.hom ≫ ψ.hom)), rfl, rfl, Category.comp_id _,
    Category.comp_id _⟩
  unique h D E φ ψ hs ht := by
    obtain ⟨D₁, D₂, D⟩ := D
    obtain ⟨E₁, E₂, E⟩ := E
    obtain ⟨_, h₁, hs⟩ := hs
    obtain ⟨_, h₂, ht⟩ := ht
    obtain rfl : E₁ = D₁ := h₁
    obtain rfl : E₂ = D₂ := h₂
    have hs : φ.hom.left = ψ.hom.left :=
      hs.trans ((Category.id_comp _).trans (Category.comp_id _))
    have ht : φ.hom.right = ψ.hom.right :=
      ht.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hD : φ.hom.left ≫ D = h.hom ≫ φ.hom.right := φ.hom.w
    have hE : ψ.hom.left ≫ E = h.hom ≫ ψ.hom.right := ψ.hom.w
    obtain rfl : D = E := by rw [← cancel_epi φ.hom.left, hD, hs, hE, ht]
    exact ⟨rfl, (Category.comp_id φ.hom).trans (Arrow.hom_ext _ _ hs ht)⟩

instance : IsIsofibration (arrowLeft G).toFunctor :=
  have h : ∀ D : OneCells smc.{u, u}, IsIsofibration D.s.toFunctor := fun _ => inferInstance
  h (arrowCells G)

/-- The composition of morphisms. -/
abbrev arrowComp : (arrowCells G).cells.H ⟶ arrowObj G :=
  arrowMk (F := (arrowCells G).cells.hLeft ≫ arrowLeft G)
    (H := (arrowCells G).cells.hRight ≫ arrowRight G)
    (Functor.whiskerLeft (arrowCells G).cells.hLeft.toFunctor Arrow.leftToRight ≫
      eqToHom (congrArg Hom.toFunctor (pullback_square (arrowRight G) (arrowLeft G))) ≫
        Functor.whiskerLeft (arrowCells G).cells.hRight.toFunctor Arrow.leftToRight)
    (smc.twoCell_comp (smc.twoCell_whiskerLeft _ isTwoCell_leftToRight)
      (smc.twoCell_comp (isTwoCell_eqToHom (pullback_square (arrowRight G) (arrowLeft G)))
        (smc.twoCell_whiskerLeft _ isTwoCell_leftToRight)))

/-- The composite of two morphisms. -/
theorem arrowComp_hom (p : (arrowCells G).cells.H.carrier) :
    ((arrowComp G).toFunctor.obj p).hom = p.fst.hom ≫ eqToHom p.eq ≫ p.snd.hom :=
  congrArg (p.fst.hom ≫ · ≫ p.snd.hom) (eqToHom_app _ p)

/-- The morphisms of a symmetric monoidal groupoid as a category object. -/
abbrev arrowCategoryObject : CategoryObject smc.{u, u} where
  toOneCells := arrowCells G
  id := arrowMk (F := 𝟙 (pointObj G)) (H := 𝟙 (pointObj G)) (𝟙 (𝟭 G)) (smc.twoCell_id _)
  id_s := arrowMk_left _ _
  id_t := arrowMk_right _ _
  comp := arrowComp G
  comp_s := arrowMk_left _ _
  comp_t := arrowMk_right _ _
  id_comp := arrow_hom_ext (by simp [Cells.leftUnitPair]) (by simp [Cells.leftUnitPair])
    fun x : Arrow G => (isEqUpTo_of_eq (arrowComp_hom G _)).trans ⟨rfl, rfl, by
      show 𝟙 x.left ≫ 𝟙 x.left ≫ x.hom = 𝟙 x.left ≫ x.hom ≫ 𝟙 x.right
      simp⟩
  comp_id := arrow_hom_ext (by simp [Cells.rightUnitPair]) (by simp [Cells.rightUnitPair])
    fun x : Arrow G => (isEqUpTo_of_eq (arrowComp_hom G _)).trans ⟨rfl, rfl, by
      show x.hom ≫ 𝟙 x.right ≫ 𝟙 x.right = 𝟙 x.left ≫ x.hom ≫ 𝟙 x.right
      simp⟩

/-- Composition of morphisms is associative. -/
theorem arrowCategoryObject_assoc : (arrowCategoryObject G).operations.hassocSrc =
    (arrowCategoryObject G).operations.hassocTgt := by
  refine arrow_hom_ext (by simp [Operations.hassocSrc, Operations.hassocTgt])
    (by simp [Operations.hassocSrc, Operations.hassocTgt]) fun x => ?_
  obtain ⟨⟨⟨a, a', f⟩, ⟨b, b', g⟩, e⟩, ⟨c, c', h⟩, e'⟩ := x
  obtain rfl : a' = b := e
  obtain rfl : b' = c := e'
  let c (p q : Arrow G) (e : p.right = q.left) : Arrow G := (arrowComp G).toFunctor.obj ⟨p, q, e⟩
  have hc (p q e) : IsEqUpTo (c p q e).hom (p.hom ≫ eqToHom e ≫ q.hom) :=
    isEqUpTo_of_eq (arrowComp_hom G _)
  show IsEqUpTo (c (c (.mk f) (.mk g) rfl) (.mk h) rfl).hom
    (c (.mk f) (c (.mk g) (.mk h) rfl) rfl).hom
  refine (hc _ _ _).trans (IsEqUpTo.trans ?_ (hc _ _ _).symm)
  refine (isEqUpTo_comp (hc (.mk f) (.mk g) rfl) (isEqUpTo_refl (𝟙 b' ≫ h))).trans
    (IsEqUpTo.trans (isEqUpTo_of_eq ?_) (isEqUpTo_comp (isEqUpTo_refl f)
      (isEqUpTo_comp (isEqUpTo_refl (𝟙 a')) (hc (.mk g) (.mk h) rfl))).symm)
  simp

/-- **The dicategory object of the morphisms of a symmetric monoidal groupoid.** -/
def arrowDicategory : Dicategory smc.{u, u} :=
  (arrowCategoryObject G).dicategory (arrowCategoryObject_assoc G)

end FurtherNotions.CategoryObjects
