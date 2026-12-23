import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# 2-cells of quasicategories as natural transformations of homotopy categories

A 2-cell of the homotopy 2-category of quasicategories gives a natural transformation of the
functors induced on homotopy categories, compatibly with composition and whiskering, and it is
invertible exactly when all its components are.  So the mate of a square of left adjoints, the
exchange transformation of the right adjoints, is invertible as soon as the composite of unit,
square and counit is so at every vertex in the homotopy category.

## Main results

* `InfinityCat.TwoCells.toHo`: the functor to natural transformations of homotopy categories.
* `InfinityCat.TwoCells.isIso_iff_forall_app`: invertibility is tested on components.
* `InfinityCat.TwoCells.toHo_mateEquiv_app`: the components of a mate.
* `InfinityCat.TwoCells.isIso_mateEquiv_iff_forall_app`: invertibility of the mate.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatHo (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {A B C D : SSet.QCat.{u}}

/-- The natural transformation of functors of homotopy categories given by a homotopy. -/
def homotopyNatTrans {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) : HoCat.functor f ⟶ HoCat.functor g :=
  Truncated.HomotopyCategory.mkNatTrans (fun k => HoCat.component h h₀ h₁ k)
    fun _ _ e => HoCat.component_natural h h₀ h₁ (SSet.Edge.ofTruncated e)

/-- Homotopies with the same 2-cell have the same components on homotopy categories. -/
theorem component_eq_of_twoCell_eq {f g : C ⟶ D} {h h' : C.obj ⊗ Δ[1] ⟶ D.obj}
    {h₀ : ι₀ ≫ h = f.hom} {h₁ : ι₁ ≫ h = g.hom} {h₀' : ι₀ ≫ h' = f.hom}
    {h₁' : ι₁ ≫ h' = g.hom} (e : twoCell h h₀ h₁ = twoCell h' h₀' h₁') (k : C.obj _⦋0⦌) :
    HoCat.component h h₀ h₁ k = HoCat.component h' h₀' h₁' k := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (twoCell_comp_twoCell_iff (fst C.obj Δ[1] ≫ f.hom) h h'
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) h₀ h₁ h₀' h₁').1
      (by rw [twoCell_fst, Category.id_comp, e])
  have key := HoCat.component_trans (f := f) (g := f) (j := g) (a₀ := ι₀_fst_assoc _ _)
    (a₁ := ι₁_fst_assoc _ _) (b₀ := h₀) (b₁ := h₁) (c₀ := h₀') (c₁ := h₁') s₂ s₀ s₁ k
  rwa [HoCat.component_fst, Category.id_comp] at key

/-- A homotopy representing a 2-cell. -/
def homotopyOf {f g : C ⟶ D} (m : f ⟶ g) : C.obj ⊗ Δ[1] ⟶ D.obj :=
  (exists_twoCell_eq m).choose

/-- The start of the representing homotopy. -/
theorem ι₀_homotopyOf {f g : C ⟶ D} (m : f ⟶ g) : ι₀ ≫ homotopyOf m = f.hom :=
  (exists_twoCell_eq m).choose_spec.choose

/-- The end of the representing homotopy. -/
theorem ι₁_homotopyOf {f g : C ⟶ D} (m : f ⟶ g) : ι₁ ≫ homotopyOf m = g.hom :=
  (exists_twoCell_eq m).choose_spec.choose_spec.choose

/-- The 2-cell of the representing homotopy. -/
theorem twoCell_homotopyOf {f g : C ⟶ D} (m : f ⟶ g) :
    twoCell (homotopyOf m) (ι₀_homotopyOf m) (ι₁_homotopyOf m) = m :=
  (exists_twoCell_eq m).choose_spec.choose_spec.choose_spec

/-- The components of the representing homotopy of a composite compose. -/
theorem component_homotopyOf_comp {f g j : C ⟶ D} (m : f ⟶ g) (n : g ⟶ j) (k : C.obj _⦋0⦌) :
    HoCat.component (homotopyOf m) (ι₀_homotopyOf m) (ι₁_homotopyOf m) k ≫
        HoCat.component (homotopyOf n) (ι₀_homotopyOf n) (ι₁_homotopyOf n) k =
      HoCat.component (homotopyOf (m ≫ n)) (ι₀_homotopyOf _) (ι₁_homotopyOf _) k := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (twoCell_comp_twoCell_iff _ _ _ (ι₀_homotopyOf m) (ι₁_homotopyOf m)
    (ι₀_homotopyOf n) (ι₁_homotopyOf n) (ι₀_homotopyOf _) (ι₁_homotopyOf _)).1
      (by rw [twoCell_homotopyOf m, twoCell_homotopyOf n, twoCell_homotopyOf (m ≫ n)])
  exact HoCat.component_trans (a₀ := ι₀_homotopyOf m) (a₁ := ι₁_homotopyOf m)
    (b₀ := ι₀_homotopyOf n) (b₁ := ι₁_homotopyOf n) (c₀ := ι₀_homotopyOf (m ≫ n))
    (c₁ := ι₁_homotopyOf (m ≫ n)) s₂ s₀ s₁ k

/-- A 2-cell as a natural transformation of functors of homotopy categories. -/
def toHo : (C ⟶ D) ⥤ (((truncation 2).obj C.obj).HomotopyCategory ⥤
    ((truncation 2).obj D.obj).HomotopyCategory) where
  obj f := HoCat.functor f
  map m := homotopyNatTrans (homotopyOf m) (ι₀_homotopyOf m) (ι₁_homotopyOf m)
  map_id f := by
    ext X
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    refine (component_eq_of_twoCell_eq (h₀ := ι₀_homotopyOf (𝟙 f)) (h₁ := ι₁_homotopyOf (𝟙 f))
      (h₀' := ι₀_fst_assoc _ _) (h₁' := ι₁_fst_assoc _ _)
      ((twoCell_homotopyOf _).trans (twoCell_fst f _ _).symm) k).trans ?_
    exact HoCat.component_fst f k
  map_comp m n := by
    ext X
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact (component_homotopyOf_comp m n k).symm

/-- The components of the 2-cell of a homotopy. -/
theorem toHo_twoCell_app {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) (k : C.obj _⦋0⦌) :
    (toHo.map (twoCell h h₀ h₁)).app (Truncated.HomotopyCategory.mk k) =
      HoCat.component h h₀ h₁ k :=
  component_eq_of_twoCell_eq (twoCell_homotopyOf _) k

/-- The components of an equality of functors are identities. -/
theorem toHo_eqToHom_app {f g : C ⟶ D} (e : f = g) (X) :
    (toHo.map (eqToHom e)).app X = eqToHom (by rw [e]) := by
  subst e
  simp

/-- Restricting a 2-cell along a functor restricts its components. -/
theorem toHo_whiskerLeft_app (j : B ⟶ C) {f g : C ⟶ D} (m : f ⟶ g) (k : B.obj _⦋0⦌) :
    (toHo.map (Bicategory.whiskerLeft j m)).app (Truncated.HomotopyCategory.mk k) =
      (toHo.map m).app (Truncated.HomotopyCategory.mk (j.hom.app _ k)) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [whiskerLeft_twoCell h h₀ h₁ j (by rw [ι₀_comp_assoc, h₀]; rfl)
    (by rw [ι₁_comp_assoc, h₁]; rfl)]
  refine (toHo_twoCell_app _ _ _ k).trans (Eq.trans ?_ (toHo_twoCell_app h h₀ h₁ _).symm)
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (HoCat.component_whiskerRight h j.hom k))

/-- Composing a 2-cell with a functor applies the functor to its components. -/
theorem toHo_whiskerRight_app {f g : C ⟶ D} (m : f ⟶ g) (j : D ⟶ A) (k : C.obj _⦋0⦌) :
    (toHo.map (Bicategory.whiskerRight m j)).app (Truncated.HomotopyCategory.mk k) =
      (HoCat.functor j).map ((toHo.map m).app (Truncated.HomotopyCategory.mk k)) := by
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  rw [twoCell_whiskerRight h h₀ h₁ j (by rw [← Category.assoc, h₀]; rfl)
    (by rw [← Category.assoc, h₁]; rfl), toHo_twoCell_app h h₀ h₁ k]
  refine (toHo_twoCell_app _ _ _ k).trans ?_
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (HoCat.component_comp_map h j.hom k))

/-- An equality of functors has identities as components. -/
theorem toHo_eqToIso_app {f g : C ⟶ D} (i : f ≅ g) (e : f = g) (hi : i = eqToIso e) (X) :
    (toHo.map i.hom).app X = eqToHom (by rw [e]) ∧
      (toHo.map i.inv).app X = eqToHom (by rw [e]) := by
  subst hi
  exact ⟨toHo_eqToHom_app e X, toHo_eqToHom_app e.symm X⟩

/-- The components of the associativity isomorphism are identities. -/
theorem toHo_associator_app {E : SSet.QCat.{u}} (f : B ⟶ C) (g : C ⟶ D) (j : D ⟶ E) (X) :
    (toHo.map (Bicategory.associator f g j).hom).app X = 𝟙 ((toHo.obj ((f ≫ g) ≫ j)).obj X) ∧
      (toHo.map (Bicategory.associator f g j).inv).app X = 𝟙 ((toHo.obj (f ≫ g ≫ j)).obj X) := by
  have h := toHo_eqToIso_app _ _ (Bicategory.Strict.associator_eqToIso f g j) X
  exact ⟨h.1.trans rfl, h.2.trans rfl⟩

/-- The components of the left unit isomorphism are identities. -/
theorem toHo_leftUnitor_app (f : B ⟶ C) (X) :
    (toHo.map (Bicategory.leftUnitor f).hom).app X = 𝟙 ((toHo.obj (𝟙 B ≫ f)).obj X) :=
  (toHo_eqToIso_app _ _ (Bicategory.Strict.leftUnitor_eqToIso f) X).1.trans rfl

/-- The components of the inverse right unit isomorphism are identities. -/
theorem toHo_rightUnitor_app (f : B ⟶ C) (X) :
    (toHo.map (Bicategory.rightUnitor f).inv).app X = 𝟙 ((toHo.obj f).obj X) :=
  (toHo_eqToIso_app _ _ (Bicategory.Strict.rightUnitor_eqToIso f) X).2.trans rfl

/-- A 2-cell is invertible exactly when its components on homotopy categories are. -/
theorem isIso_iff_forall_app {f g : C ⟶ D} (m : f ⟶ g) :
    IsIso m ↔ ∀ k, IsIso ((toHo.map m).app (Truncated.HomotopyCategory.mk k)) := by
  refine ⟨fun _ k => inferInstance, fun hm => ?_⟩
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
  refine isIso_twoCell h h₀ h₁ ((isInvertibleTransformation_iff_isIso h h₀ h₁).2 fun k => ?_)
  have := hm k
  rwa [toHo_twoCell_app] at this

/-- The components of a composite compose. -/
theorem toHo_comp_app {f g j : C ⟶ D} (m : f ⟶ g) (n : g ⟶ j) (X) :
    (toHo.map (m ≫ n)).app X = (toHo.map m).app X ≫ (toHo.map n).app X := by
  rw [Functor.map_comp, NatTrans.comp_app]

/-- The components of an identity are identities. -/
theorem toHo_id_app (f : C ⟶ D) (X) : (toHo.map (𝟙 f)).app X = 𝟙 ((toHo.obj f).obj X) := by
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The functor of a composite is the composite of the functors. -/
theorem functor_comp_map (j : B ⟶ C) (k : C ⟶ D) {X Y} (m : X ⟶ Y) :
    (HoCat.functor (j ≫ k)).map m = (HoCat.functor k).map ((HoCat.functor j).map m) := by
  have := B.property
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨e, rfl⟩ := exists_homMk_eq m
  rfl

/-- Identities drop out of the composite of the components of a mate. -/
theorem mate_components_assoc {V : Type*} [Category V] {w x y z : V} (p : w ⟶ x) (q : x ⟶ y)
    (r : y ⟶ z) :
    (𝟙 w ≫ (𝟙 w ≫ p ≫ 𝟙 x ≫ q) ≫ 𝟙 y) ≫ 𝟙 y ≫ r ≫ 𝟙 z = p ≫ q ≫ r := by
  simp

variable {a b c d : SSet.QCat.{u}} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₂ : c ⟶ d} {r₂ : d ⟶ c}

open Truncated.HomotopyCategory in
/-- **The components of a mate**: the unit of the second adjunction, the square and the counit of
the first. -/
theorem toHo_mateEquiv_app (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) (y : b.obj _⦋0⦌) :
    (toHo.map (Bicategory.mateEquiv adj₁ adj₂ α)).app (mk y) =
      (toHo.map adj₂.unit).app (mk (g.hom.app _ (r₁.hom.app _ y))) ≫
        (HoCat.functor r₂).map ((toHo.map α).app (mk (r₁.hom.app _ y))) ≫
          (HoCat.functor r₂).map
            ((HoCat.functor h).map ((toHo.map adj₁.counit).app (mk y))) := by
  change (toHo.map (Bicategory.whiskerLeft r₁ (𝟙 _ ≫ ((Bicategory.rightUnitor g).inv ≫
      Bicategory.whiskerLeft g adj₂.unit ≫ (Bicategory.associator g l₂ r₂).inv ≫
      Bicategory.whiskerRight α r₂) ≫ (Bicategory.associator l₁ h r₂).hom) ≫
      (Bicategory.associator r₁ l₁ (h ≫ r₂)).inv ≫
      Bicategory.whiskerRight adj₁.counit (h ≫ r₂) ≫
      (Bicategory.leftUnitor (h ≫ r₂)).hom)).app (mk y) = _
  refine (toHo_comp_app _ _ _).trans ((congrArg₂ (· ≫ ·)
    (((toHo_whiskerLeft_app r₁ _ y).trans (toHo_comp_app _ _ _)).trans
      (congrArg₂ (· ≫ ·) (toHo_id_app g _)
        ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
          ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_rightUnitor_app g _)
            ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
              (toHo_whiskerLeft_app g adj₂.unit _)
              ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_associator_app g l₂ r₂ _).2
                (toHo_whiskerRight_app α r₂ _)))))))
          (toHo_associator_app l₁ h r₂ _).1))))
    ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·) (toHo_associator_app r₁ l₁ (h ≫ r₂) _).2
      ((toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
        ((toHo_whiskerRight_app adj₁.counit (h ≫ r₂) y).trans
          (functor_comp_map h r₂ _)) (toHo_leftUnitor_app (h ≫ r₂) _)))))).trans ?_)
  exact mate_components_assoc _ _ _

open Truncated.HomotopyCategory in
/-- The mate of a square of left adjoints is invertible exactly when the composites of unit,
square and counit are so in the homotopy category at every vertex. -/
theorem isIso_mateEquiv_iff_forall_app (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    IsIso (Bicategory.mateEquiv adj₁ adj₂ α) ↔ ∀ y : b.obj _⦋0⦌, IsIso
      ((toHo.map adj₂.unit).app (mk (g.hom.app _ (r₁.hom.app _ y))) ≫
        (HoCat.functor r₂).map ((toHo.map α).app (mk (r₁.hom.app _ y))) ≫
          (HoCat.functor r₂).map
            ((HoCat.functor h).map ((toHo.map adj₁.counit).app (mk y)))) :=
  (isIso_iff_forall_app _).trans (forall_congr' fun y => Iff.of_eq (congrArg (fun m => IsIso m) (toHo_mateEquiv_app adj₁ adj₂ α y)))

end InfinityCat.TwoCells
