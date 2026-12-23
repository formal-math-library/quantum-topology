import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Composition, transport and restriction of adjunctions of quasicategories

An adjunction of quasicategories is an adjunction in the homotopy 2-category, so adjunctions
compose.  They also induce adjunctions of categories of functors by composition on the outside,
and restrict to full subcategories that both functors respect.

## Main results

* `InfinityCat.Adjunction.nonempty_iff_bicategory`: the comparison with the homotopy 2-category.
* `InfinityCat.Adjunction.nonempty_comp`: composition.
* `InfinityCat.Adjunction.funQCat`: the adjunction of categories of functors.
* `InfinityCat.Adjunction.restrict`: restriction to full subcategories.
* `InfinityCat.Adjunction.ofIso`: inverse isomorphisms are adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

namespace Adjunction

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D E : SSet.QCat.{u}}

/-- Adjunctions of quasicategories are the adjunctions of the homotopy 2-category. -/
theorem nonempty_iff_bicategory (F : C ⟶ D) (G : D ⟶ C) :
    Nonempty (Adjunction F G) ↔ Nonempty (Bicategory.Adjunction F G) := by
  constructor
  · rintro ⟨adj⟩
    exact ⟨{
      unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
      counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
      left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
      right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle }⟩
  · rintro ⟨a⟩
    obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq a.unit
    obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq a.counit
    exact ⟨{
      unit := u
      counit := c
      ι₀_unit := u₀
      ι₁_unit := u₁
      ι₀_counit := c₀
      ι₁_counit := c₁
      left_triangle := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact a.left_triangle)
      right_triangle := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact a.right_triangle) }⟩

/-- Adjunctions of quasicategories compose. -/
theorem nonempty_comp {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E} {G' : E ⟶ D} (adj : Adjunction F G)
    (adj' : Adjunction F' G') : Nonempty (Adjunction (F ≫ F') (G' ≫ G)) := by
  obtain ⟨a⟩ := (nonempty_iff_bicategory F G).1 ⟨adj⟩
  obtain ⟨a'⟩ := (nonempty_iff_bicategory F' G').1 ⟨adj'⟩
  exact (nonempty_iff_bicategory _ _).2 ⟨a.comp a'⟩

/-- An adjunction induces one of the quasicategories of functors out of a simplicial set. -/
def funQCat (K : SSet.{u}) {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G) :
    Adjunction (funQCatMap K F) (funQCatMap K G) where
  unit := postcompTransformation K adj.unit
  counit := postcompTransformation K adj.counit
  ι₀_unit := by
    refine (lift_const_postcompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      adj.unit = 𝟙 _ from adj.ι₀_unit]
    exact (ihom K).map_id _
  ι₁_unit := by
    refine (lift_const_postcompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      adj.unit = F.hom ≫ G.hom from adj.ι₁_unit]
    exact (ihom K).map_comp _ _
  ι₀_counit := by
    refine (lift_const_postcompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      adj.counit = G.hom ≫ F.hom from adj.ι₀_counit]
    exact (ihom K).map_comp _ _
  ι₁_counit := by
    refine (lift_const_postcompTransformation _ _).trans ?_
    rw [show CartesianMonoidalCategory.lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      adj.counit = 𝟙 _ from adj.ι₁_counit]
    exact (ihom K).map_id _
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨postcompTransformation K σ, ?_, ?_, ?_⟩
    · exact (whiskerLeft_postcompTransformation _ σ).trans
        ((congrArg (postcompTransformation K) h₂).trans (postcompTransformation_comp _ _).symm)
    · exact (whiskerLeft_postcompTransformation _ σ).trans
        ((congrArg (postcompTransformation K) h₀).trans (whiskerRight_postcompTransformation _ _).symm)
    · exact (whiskerLeft_postcompTransformation _ σ).trans
        ((congrArg (postcompTransformation K) h₁).trans (postcompTransformation_fst_comp _))
  right_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨postcompTransformation K τ, ?_, ?_, ?_⟩
    · exact (whiskerLeft_postcompTransformation _ τ).trans
        ((congrArg (postcompTransformation K) h₂).trans (whiskerRight_postcompTransformation _ _).symm)
    · exact (whiskerLeft_postcompTransformation _ τ).trans
        ((congrArg (postcompTransformation K) h₀).trans (postcompTransformation_comp _ _).symm)
    · exact (whiskerLeft_postcompTransformation _ τ).trans
        ((congrArg (postcompTransformation K) h₁).trans (postcompTransformation_fst_comp _))

end Adjunction

/-- The full subcategory of a quasicategory spanned by a set of objects. -/
def fullQCat (C : SSet.QCat.{u}) (P : Set (C.obj _⦋0⦌)) : SSet.QCat.{u} :=
  haveI : Quasicategory C.obj := C.property
  ⟨(fullSubcomplex C.obj P : SSet.{u}), quasicategory_fullSubcomplex P⟩

/-- The inclusion of a full subcategory. -/
def fullQCatι (C : SSet.QCat.{u}) (P : Set (C.obj _⦋0⦌)) : fullQCat C P ⟶ C :=
  ObjectProperty.homMk (fullSubcomplex C.obj P).ι

section Restrict

variable {C D : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)} {Q : Set (D.obj _⦋0⦌)}

omit C D P Q in
/-- A map followed by a corestriction to a subcomplex is determined by its composite with the
inclusion. -/
theorem comp_lift_eq {A X Y : SSet.{u}} {S : Y.Subcomplex} (a : A ⟶ X) (f : X ⟶ Y)
    (h : Subcomplex.range f ≤ S) (b : A ⟶ S) (e : a ≫ f = b ≫ S.ι) :
    a ≫ Subcomplex.lift f h = b := by
  rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, e]

/-- A functor that sends `P` into `Q`, on the full subcategories. -/
def fullQCatMap (F : C ⟶ D) (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q) :
    fullQCat C P ⟶ fullQCat D Q :=
  ObjectProperty.homMk (Subcomplex.lift ((fullSubcomplex C.obj P).ι ≫ F.hom)
    (range_le_fullSubcomplex _ fun x => hF _ ((vertex_mem_fullSubcomplex_iff _).1 x.2)))

/-- The functor on full subcategories lies over the functor. -/
theorem fullQCatMap_ι (F : C ⟶ D) (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q) :
    (fullQCatMap F hF).hom ≫ (fullSubcomplex D.obj Q).ι = (fullSubcomplex C.obj P).ι ≫ F.hom :=
  Subcomplex.lift_ι ((fullSubcomplex C.obj P).ι ≫ F.hom) (range_le_fullSubcomplex _ fun x =>
    hF _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))

/-- A map into a product with a simplex carries the vertices of a full subcategory into `P` when
it does so at each vertex of the simplex. -/
theorem range_restrict_le {n : ℕ} (h : C.obj ⊗ Δ[n] ⟶ D.obj)
    (hv : ∀ x ∈ P, ∀ i : Fin (n + 1), h.app _ (x, stdSimplex.obj₀Equiv.symm i) ∈ Q) :
    Subcomplex.range (((fullSubcomplex C.obj P).ι ▷ Δ[n]) ≫ h) ≤ fullSubcomplex D.obj Q := by
  refine range_le_fullSubcomplex _ ?_
  rintro ⟨x, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  exact hv _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) i

/-- The value of a transformation at an end. -/
theorem app_vertex_zero {X Y : SSet.{u}} {h : X ⊗ Δ[1] ⟶ Y} {f : X ⟶ Y} (h₀ : ι₀ ≫ h = f)
    (x : X _⦋0⦌) : h.app _ (x, stdSimplex.obj₀Equiv.symm 0) = f.app _ x := by
  rw [← h₀]
  rfl

/-- The value of a transformation at the other end. -/
theorem app_vertex_one {X Y : SSet.{u}} {h : X ⊗ Δ[1] ⟶ Y} {f : X ⟶ Y} (h₁ : ι₁ ≫ h = f)
    (x : X _⦋0⦌) : h.app _ (x, stdSimplex.obj₀Equiv.symm 1) = f.app _ x := by
  rw [← h₁]
  rfl

/-- The values of a map out of a prism at the vertices are values of its sides. -/
theorem app_vertex_prism {X Y : SSet.{u}} {σ : X ⊗ Δ[2] ⟶ Y} {a b : X ⊗ Δ[1] ⟶ Y}
    (h₂ : (X ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (X ◁ stdSimplex.δ 0) ≫ σ = b) (x : X _⦋0⦌)
    (i : Fin 3) :
    (∃ j, σ.app _ (x, stdSimplex.obj₀Equiv.symm i) = a.app _ (x, stdSimplex.obj₀Equiv.symm j)) ∨
      ∃ j, σ.app _ (x, stdSimplex.obj₀Equiv.symm i) =
        b.app _ (x, stdSimplex.obj₀Equiv.symm j) := by
  have hv : ∀ (l : Fin 3) (j : Fin 2),
      ((X ◁ stdSimplex.δ l) ≫ σ).app _ (x, stdSimplex.obj₀Equiv.symm j) =
        σ.app _ (x, stdSimplex.obj₀Equiv.symm (l.succAbove j)) := fun l j => by
    refine congrArg (fun t => σ.app (op ⦋0⦌) (x, t)) ?_
    refine stdSimplex.ext _ _ fun r => ?_
    rfl
  fin_cases i
  · exact Or.inl ⟨0, by rw [← h₂, hv]; rfl⟩
  · exact Or.inl ⟨1, by rw [← h₂, hv]; rfl⟩
  · exact Or.inr ⟨1, by rw [← h₀, hv]; rfl⟩

/-- An adjunction restricts to full subcategories that both functors respect. -/
def Adjunction.restrict {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G)
    (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q) (hG : ∀ y ∈ Q, G.hom.app _ y ∈ P) :
    Adjunction (fullQCatMap F hF) (fullQCatMap G hG) where
  unit := Subcomplex.lift (((fullSubcomplex C.obj P).ι ▷ Δ[1]) ≫ adj.unit)
    (range_restrict_le adj.unit fun x hx i => by
      fin_cases i
      · exact (app_vertex_zero adj.ι₀_unit x).symm ▸ hx
      · exact (app_vertex_one adj.ι₁_unit x).symm ▸ hG _ (hF x hx))
  counit := Subcomplex.lift (((fullSubcomplex D.obj Q).ι ▷ Δ[1]) ≫ adj.counit)
    (range_restrict_le adj.counit fun y hy i => by
      fin_cases i
      · exact (app_vertex_zero adj.ι₀_counit y).symm ▸ hF _ (hG y hy)
      · exact (app_vertex_one adj.ι₁_counit y).symm ▸ hy)
  ι₀_unit := comp_lift_eq _ _ _ _
    ((ι₀_comp_assoc (fullSubcomplex C.obj P).ι adj.unit).trans
      ((congrArg (_ ≫ ·) adj.ι₀_unit).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
  ι₁_unit := comp_lift_eq _ _ _ _
    ((ι₁_comp_assoc (fullSubcomplex C.obj P).ι adj.unit).trans
      ((congrArg (_ ≫ ·) adj.ι₁_unit).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ G.hom) (fullQCatMap_ι F hF).symm)).trans ((Category.assoc _ _ _).trans
          ((congrArg ((fullQCatMap F hF).hom ≫ ·) (fullQCatMap_ι G hG).symm).trans
            (Category.assoc _ _ _).symm)))))
  ι₀_counit := comp_lift_eq _ _ _ _
    ((ι₀_comp_assoc (fullSubcomplex D.obj Q).ι adj.counit).trans
      ((congrArg (_ ≫ ·) adj.ι₀_counit).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F.hom) (fullQCatMap_ι G hG).symm)).trans ((Category.assoc _ _ _).trans
          ((congrArg ((fullQCatMap G hG).hom ≫ ·) (fullQCatMap_ι F hF).symm).trans
            (Category.assoc _ _ _).symm)))))
  ι₁_counit := comp_lift_eq _ _ _ _
    ((ι₁_comp_assoc (fullSubcomplex D.obj Q).ι adj.counit).trans
      ((congrArg (_ ≫ ·) adj.ι₁_counit).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨Subcomplex.lift (((fullSubcomplex C.obj P).ι ▷ Δ[2]) ≫ σ)
      (range_restrict_le σ fun x hx i => ?_), ?_, ?_, ?_⟩
    · rcases app_vertex_prism h₂ h₀ x i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]
        fin_cases j
        · exact (congrArg (F.hom.app _) (app_vertex_zero adj.ι₀_unit x)).symm ▸ hF x hx
        · exact (congrArg (F.hom.app _) (app_vertex_one adj.ι₁_unit x)).symm ▸
            hF _ (hG _ (hF x hx))
      · rw [hj]
        fin_cases j
        · exact (app_vertex_zero adj.ι₀_counit (F.hom.app _ x)).symm ▸ hF _ (hG _ (hF x hx))
        · exact (app_vertex_one adj.ι₁_counit (F.hom.app _ x)).symm ▸ hF x hx
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (fullQCatMap_ι F hF).symm)
      exact (congrArg (· ≫ F.hom) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _)
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₀).trans ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm)
      exact (congrArg (fun f => f ▷ Δ[1] ≫ adj.counit) (fullQCatMap_ι F hF).symm).trans
        (comp_whiskerRight_assoc _ _ _ _)
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₁).trans ((whiskerRight_fst_assoc _ _ _).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ (fullQCatMap F hF).hom (fullSubcomplex D.obj Q).ι).symm
      exact congrArg (fst _ _ ≫ ·) (fullQCatMap_ι F hF).symm
  right_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨Subcomplex.lift (((fullSubcomplex D.obj Q).ι ▷ Δ[2]) ≫ τ)
      (range_restrict_le τ fun y hy i => ?_), ?_, ?_, ?_⟩
    · rcases app_vertex_prism h₂ h₀ y i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]
        fin_cases j
        · exact (app_vertex_zero adj.ι₀_unit (G.hom.app _ y)).symm ▸ hG y hy
        · exact (app_vertex_one adj.ι₁_unit (G.hom.app _ y)).symm ▸ hG _ (hF _ (hG y hy))
      · rw [hj]
        fin_cases j
        · exact (congrArg (G.hom.app _) (app_vertex_zero adj.ι₀_counit y)).symm ▸
            hG _ (hF _ (hG y hy))
        · exact (congrArg (G.hom.app _) (app_vertex_one adj.ι₁_counit y)).symm ▸ hG y hy
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₂).trans ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm)
      exact (congrArg (fun f => f ▷ Δ[1] ≫ adj.unit) (fullQCatMap_ι G hG).symm).trans
        (comp_whiskerRight_assoc _ _ _ _)
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₀).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (fullQCatMap_ι G hG).symm)
      exact (congrArg (· ≫ G.hom) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _)
    · refine comp_lift_eq _ _ _ _ ((whisker_exchange_assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) h₁).trans ((whiskerRight_fst_assoc _ _ _).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ (fullQCatMap G hG).hom (fullSubcomplex C.obj P).ι).symm
      exact congrArg (fst _ _ ≫ ·) (fullQCatMap_ι G hG).symm

end Restrict

/-- Inverse isomorphisms of quasicategories are adjoint, with constant unit and counit. -/
def Adjunction.ofIso {C D : SSet.QCat.{u}} (F : C ⟶ D) (G : D ⟶ C) (h : F.hom ≫ G.hom = 𝟙 _)
    (h' : G.hom ≫ F.hom = 𝟙 _) : Adjunction F G where
  unit := fst _ _
  counit := fst _ _
  ι₀_unit := ι₀_fst _
  ι₁_unit := (ι₁_fst _).trans h.symm
  ι₀_counit := (ι₀_fst _).trans h'.symm
  ι₁_counit := ι₁_fst _
  left_triangle := ⟨fst _ _ ≫ F.hom, whiskerLeft_fst_assoc _ _ _, by
    rw [whiskerLeft_fst_assoc, whiskerRight_fst], whiskerLeft_fst_assoc _ _ _⟩
  right_triangle := ⟨fst _ _ ≫ G.hom, by rw [whiskerLeft_fst_assoc, whiskerRight_fst],
    whiskerLeft_fst_assoc _ _ _, whiskerLeft_fst_assoc _ _ _⟩

end InfinityCat

end
