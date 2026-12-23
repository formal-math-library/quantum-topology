import Canon.Lemmas.FurtherTheory.Gray.CubicalLaws
import Canon.CategoryTheory.Tricategory.Gray

/-!
# The written-out laws of a Gray category

The composition of a Gray category is associative and unital on cells of every dimension, the
Gray product of 3-morphisms is functorial, and the tensorator is natural, compatible with
composition in both arguments and compatible with the product with a third 1-morphism.

## Main results

* `FurtherTheory.GrayLaws.tensorator_natural`, `FurtherTheory.GrayLaws.tensorator_comp_left`,
  `FurtherTheory.GrayLaws.tensorator_comp_right`.
* `FurtherTheory.GrayLaws.tensorator_map_left`, `FurtherTheory.GrayLaws.tensorator_map_middle`,
  `FurtherTheory.GrayLaws.tensorator_map_right`.
-/

universe w v u u₀

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayLaws

section Congr

variable {B C : Type*} [Bicategory B] [Bicategory C] {F F' : B ⥤ᵖ C}

/-- Equal homomorphisms agree on 1-cells. -/
theorem map_of_eq (h : F = F') {x y : B} (f : x ⟶ y) : HEq (F.map f) (F'.map f) := by
  subst h; rfl

/-- Equal homomorphisms agree on 2-cells. -/
theorem map₂_of_eq (h : F = F') {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (F.map₂ η) (F'.map₂ η) := by
  subst h; rfl

/-- Equal homomorphisms have equal comparison cells. -/
theorem mapComp_of_eq (h : F = F') {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    HEq (F.mapComp f g).hom (F'.mapComp f g).hom := by
  subst h; rfl

/-- Equal 2-cells over equal pairs of ends have equal images. -/
theorem map₂_congr (F : B ⥤ᵖ C) {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : HEq η θ) : HEq (F.map₂ η) (F.map₂ θ) := by
  subst hx hy; cases hf; cases hg; cases h; rfl

/-- Comparison cells of equal pairs over equal ends are equal. -/
theorem mapComp_congr (F : B ⥤ᵖ C) {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (F.mapComp f g).hom (F.mapComp f' g').hom := by
  subst hx hy hz; cases hf; cases hg; rfl

/-- A comparison cell after the image of an identification is the comparison cell. -/
theorem map₂_eqToHom_comp (F : B ⥤ᵖ C) {x y : B} {f f' : x ⟶ y} (e : f = f') {k : F.obj x ⟶ F.obj y}
    (θ : F.map f' ⟶ k) : HEq (F.map₂ (eqToHom e) ≫ θ) θ := by
  subst e; simp

/-- If the first homomorphism compares by an identification, a composite compares by the second. -/
theorem comp_mapComp_left {D : Type*} [Bicategory D] (P : B ⥤ᵖ C) (R : C ⥤ᵖ D) {x y z : B}
    (f : x ⟶ y) (g : y ⟶ z) (h : ∃ e, P.mapComp f g = eqToIso e) :
    HEq ((P.comp R).mapComp f g).hom (R.mapComp (P.map f) (P.map g)).hom := by
  obtain ⟨e, he⟩ := h
  change HEq (R.map₂ (P.mapComp f g).hom ≫ (R.mapComp (P.map f) (P.map g)).hom) _
  rw [he]
  exact map₂_eqToHom_comp R e _

/-- If the second homomorphism compares by an identification, a composite compares by the image of
the first. -/
theorem comp_mapComp_right {D : Type*} [Bicategory D] (P : B ⥤ᵖ C) (R : C ⥤ᵖ D) {x y z : B}
    (f : x ⟶ y) (g : y ⟶ z) (h : ∃ e, R.mapComp (P.map f) (P.map g) = eqToIso e) :
    HEq ((P.comp R).mapComp f g).hom (R.map₂ (P.mapComp f g).hom) := by
  obtain ⟨e, he⟩ := h
  change HEq (R.map₂ (P.mapComp f g).hom ≫ (R.mapComp (P.map f) (P.map g)).hom) _
  rw [he]
  exact comp_eqToHom_heq _ e

/-- A pair of identifications is an identification. -/
theorem eqToHom_pair {C₁ C₂ : Type*} [Category C₁] [Category C₂] {x x' : C₁} {y y' : C₂}
    (h₁ : x = x') (h₂ : y = y') :
    (eqToHom h₁ ×ₘ eqToHom h₂ : (x, y) ⟶ (x', y')) = eqToHom (Prod.ext h₁ h₂) := by
  subst h₁ h₂; rfl

/-- A product of homomorphisms compares by an identification when both factors do. -/
theorem prod_mapComp_triv {B' C' : Type*} [Bicategory B'] [Bicategory C'] (P : B ⥤ᵖ C)
    (Q : B' ⥤ᵖ C') {x y z : B × B'} (f : x ⟶ y) (g : y ⟶ z)
    (hP : ∃ e, P.mapComp f.1 g.1 = eqToIso e) (hQ : ∃ e, Q.mapComp f.2 g.2 = eqToIso e) :
    ∃ e, (P.prod Q).mapComp f g = eqToIso e := by
  obtain ⟨e₁, h₁⟩ := hP
  obtain ⟨e₂, h₂⟩ := hQ
  refine ⟨Prod.ext e₁ e₂, Iso.ext ?_⟩
  change ((P.mapComp f.1 g.1).hom, (Q.mapComp f.2 g.2).hom) = _
  rw [h₁, h₂]
  exact eqToHom_pair e₁ e₂

end Congr

variable (G : GrayCategory.{w, v, u, u₀}) {a b c d : G.Obj}

/-- Composition of 1-morphisms is associative. -/
theorem obj_assoc (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) :
    (G.comp a c d).obj ((G.comp a b c).obj (f, g), h) =
      (G.comp a b d).obj (f, (G.comp b c d).obj (g, h)) :=
  congrArg (fun F : (G.Hom a b × G.Hom b c) × G.Hom c d ⥤ᵖ G.Hom a d => F.obj ((f, g), h))
    (G.assoc a b c d)

/-- The product of 2-morphisms is associative. -/
theorem map_assoc {f f' : G.Hom a b} {g g' : G.Hom b c} {h h' : G.Hom c d} (X : f ⟶ f')
    (Y : g ⟶ g') (Z : h ⟶ h') :
    HEq ((G.comp a c d).map ((G.comp a b c).map (X ×ₘ Y) ×ₘ Z))
      ((G.comp a b d).map (X ×ₘ (G.comp b c d).map (Y ×ₘ Z))) :=
  map_of_eq (G.assoc a b c d) ((X ×ₘ Y) ×ₘ Z)

/-- The product of 3-morphisms is associative. -/
theorem map₂_assoc {f f' : G.Hom a b} {g g' : G.Hom b c} {h h' : G.Hom c d} {X X' : f ⟶ f'}
    {Y Y' : g ⟶ g'} {Z Z' : h ⟶ h'} (φ : X ⟶ X') (ψ : Y ⟶ Y') (χ : Z ⟶ Z') :
    HEq ((G.comp a c d).map₂ ((G.comp a b c).map₂ (φ ×ₘ ψ : (X ×ₘ Y) ⟶ (X' ×ₘ Y')) ×ₘ χ :
        ((G.comp a b c).map (X ×ₘ Y) ×ₘ Z) ⟶ ((G.comp a b c).map (X' ×ₘ Y') ×ₘ Z')))
      ((G.comp a b d).map₂ (φ ×ₘ (G.comp b c d).map₂ (ψ ×ₘ χ : (Y ×ₘ Z) ⟶ (Y' ×ₘ Z')) :
        (X ×ₘ (G.comp b c d).map (Y ×ₘ Z)) ⟶ (X' ×ₘ (G.comp b c d).map (Y' ×ₘ Z')))) :=
  map₂_of_eq (G.assoc a b c d) (f := (X ×ₘ Y) ×ₘ Z) (g := (X' ×ₘ Y') ×ₘ Z') ((φ ×ₘ ψ) ×ₘ χ)

/-- The identity 1-morphism is a left unit on 2-morphisms. -/
theorem map_id_comp {f f' : G.Hom a b} (X : f ⟶ f') :
    HEq ((G.comp a a b).map (𝟙 (G.id a) ×ₘ X)) X :=
  map_of_eq (G.id_comp a b) X

/-- The identity 1-morphism is a right unit on 2-morphisms. -/
theorem map_comp_id {f f' : G.Hom a b} (X : f ⟶ f') :
    HEq ((G.comp a b b).map (X ×ₘ 𝟙 (G.id b))) X :=
  map_of_eq (G.comp_id a b) X

/-- The identity 1-morphism is a left unit on 3-morphisms. -/
theorem map₂_id_comp {f f' : G.Hom a b} {X X' : f ⟶ f'} (φ : X ⟶ X') :
    HEq ((G.comp a a b).map₂ (𝟙 (𝟙 (G.id a)) ×ₘ φ :
      (𝟙 (G.id a) ×ₘ X) ⟶ (𝟙 (G.id a) ×ₘ X'))) φ :=
  map₂_of_eq (G.id_comp a b) φ

/-- The identity 1-morphism is a right unit on 3-morphisms. -/
theorem map₂_comp_id {f f' : G.Hom a b} {X X' : f ⟶ f'} (φ : X ⟶ X') :
    HEq ((G.comp a b b).map₂ (φ ×ₘ 𝟙 (𝟙 (G.id b)) :
      (X ×ₘ 𝟙 (G.id b)) ⟶ (X' ×ₘ 𝟙 (G.id b)))) φ :=
  map₂_of_eq (G.comp_id a b) φ

/-- The tensorator is the comparison cell of the pair in which the second factor comes first. -/
theorem tensorator_heq {f f' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    HEq (G.tensorator X Y).hom ((G.comp a b c).mapComp (𝟙 f ×ₘ Y) (X ×ₘ 𝟙 g')).hom :=
  Cubical.interchange_heq (G.comp_isCubical a b c) X Y _

/-- The Gray product of 3-morphisms is the image of the pair. -/
theorem grayProduct₂_heq {f f' : G.Hom a b} {g g' : G.Hom b c} {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    HEq (G.grayProduct₂ φ ψ) ((G.comp a b c).map₂ (φ ×ₘ ψ : (X ×ₘ Y) ⟶ (X' ×ₘ Y'))) :=
  (Cubical.map₂_eq (G.comp_isCubical a b c) φ ψ).symm

/-- The tensorator is natural. -/
theorem tensorator_natural {f f' : G.Hom a b} {g g' : G.Hom b c} {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    G.grayProduct₂ φ ψ ≫ (G.tensorator X' Y').hom = (G.tensorator X Y).hom ≫
      ((G.comp a b c).map₂ (𝟙 (𝟙 f) ×ₘ ψ) ▷ (G.comp a b c).map (X ×ₘ 𝟙 g') ≫
        (G.comp a b c).map (𝟙 f ×ₘ Y') ◁ (G.comp a b c).map₂ (φ ×ₘ 𝟙 (𝟙 g'))) := by
  have h := Cubical.natural (G.comp_isCubical a b c) φ ψ
  have e₁ := (Cubical.map_eq (G.comp_isCubical a b c) X Y).symm.trans (congrArg (G.comp a b c).map
    (Prod.ext (Category.id_comp X).symm (Category.comp_id Y).symm : X ×ₘ Y =
      (𝟙 f ×ₘ Y) ≫ (X ×ₘ 𝟙 g')))
  refine eq_of_heq (HEq.trans ?_ (h.trans (Pasting.vcomp_heq rfl rfl (heq_of_eq e₁.symm) HEq.rfl
    HEq.rfl (tensorator_heq G X Y).symm HEq.rfl)))
  exact Pasting.vcomp_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    ((tensorator_heq G X' Y').trans (eqToHom_comp_heq _ _).symm)

/-- The tensorator of a composite in the first argument is the paste of the two tensorators. -/
theorem tensorator_comp_left {f f' f'' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f')
    (X' : f' ⟶ f'') (Y : g ⟶ g') :
    HEq (G.tensorator (X ≫ X') Y).hom
      ((G.comp a b c).map (X ×ₘ 𝟙 g) ◁ (G.tensorator X' Y).hom ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        (G.tensorator X Y).hom ▷ (G.comp a b c).map (X' ×ₘ 𝟙 g')) := by
  have e₁ := Cubical.map_eq (G.comp_isCubical a b c) X' Y
  have e₂ := Cubical.map_eq (G.comp_isCubical a b c) X Y
  refine (tensorator_heq G (X ≫ X') Y).trans
    ((Cubical.comp_left (G.comp_isCubical a b c) X X' Y).trans ?_)
  have e₁' : (G.comp a b c).map ((𝟙 f' ×ₘ Y) ≫ (X' ×ₘ 𝟙 g')) =
      (G.comp a b c).map (X' ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f'' ×ₘ Y) :=
    (congrArg (G.comp a b c).map (Prod.ext (Category.id_comp X') (Category.comp_id Y) :
      (𝟙 f' ×ₘ Y) ≫ (X' ×ₘ 𝟙 g') = X' ×ₘ Y)).trans e₁
  refine Pasting.vcomp_heq rfl rfl (heq_of_eq (congrArg _ e₁')) HEq.rfl HEq.rfl
    (Pasting.whiskerLeft_heq rfl rfl rfl HEq.rfl (heq_of_eq e₁') HEq.rfl
      (tensorator_heq G X' Y).symm) ?_
  exact heq_of_eq (congrArg _ (congrArg (· ▷ _)
    (eq_of_heq ((eqToHom_comp_heq _ _).trans (tensorator_heq G X Y).symm))))

/-- The tensorator of a composite in the second argument is the paste of the two tensorators. -/
theorem tensorator_comp_right {f f' : G.Hom a b} {g g' g'' : G.Hom b c} (X : f ⟶ f')
    (Y : g ⟶ g') (Y' : g' ⟶ g'') :
    HEq (G.tensorator X (Y ≫ Y')).hom
      ((G.tensorator X Y).hom ▷ (G.comp a b c).map (𝟙 f' ×ₘ Y') ≫
        eqToHom (Category.assoc _ _ _) ≫
        (G.comp a b c).map (𝟙 f ×ₘ Y) ◁ (G.tensorator X Y').hom) := by
  refine (tensorator_heq G X (Y ≫ Y')).trans
    ((Cubical.comp_right (G.comp_isCubical a b c) X Y Y').trans (heq_of_eq ?_))
  rw [eq_of_heq ((eqToHom_comp_heq _ _).trans (tensorator_heq G X Y).symm),
    eq_of_heq ((eqToHom_comp_heq _ _).trans (tensorator_heq G X Y').symm)]

/-- The tensorator of a cell times a 1-morphism and a third cell. -/
theorem tensorator_map_left {f f' : G.Hom a b} (X : f ⟶ f') (g : G.Hom b c) {h h' : G.Hom c d}
    (Z : h ⟶ h') :
    HEq (G.tensorator ((G.comp a b c).map (X ×ₘ 𝟙 g)) Z).hom
      (G.tensorator X ((G.comp b c d).map (𝟙 g ×ₘ Z))).hom := by
  let s : ((f, g), h) ⟶ ((f, g), h') := (𝟙 f ×ₘ 𝟙 g) ×ₘ Z
  let t : ((f, g), h') ⟶ ((f', g), h') := (X ×ₘ 𝟙 g) ×ₘ 𝟙 h'
  have key := mapComp_of_eq (G.assoc a b c d) s t
  refine (tensorator_heq G _ Z).trans (HEq.trans ?_ (key.trans (HEq.trans ?_
    (tensorator_heq G X _).symm)))
  · refine HEq.trans ?_ (comp_mapComp_left _ _ s t (prod_mapComp_triv _ _ s t
      ((G.comp_isCubical a b c).2.2 (𝟙 f) X (𝟙 g)) ⟨rfl, rfl⟩)).symm
    exact mapComp_congr _ rfl rfl rfl
      (heq_of_eq (congrArg (· ×ₘ Z) (Cubical.map_id (G.comp_isCubical a b c) f g).symm)) HEq.rfl
  · refine (comp_mapComp_left _ _ s t ⟨rfl, rfl⟩).trans ?_
    refine (comp_mapComp_left _ _ _ _ (prod_mapComp_triv _ _ _ _ ⟨rfl, rfl⟩
      ((G.comp_isCubical b c d).2.1 (𝟙 g) Z (𝟙 h')))).trans ?_
    exact mapComp_congr _ rfl rfl rfl HEq.rfl
      (heq_of_eq (congrArg (X ×ₘ ·) (Cubical.map_id (G.comp_isCubical b c d) g h')))

/-- The tensorator of a 1-morphism times a cell and a third cell. -/
theorem tensorator_map_middle (f : G.Hom a b) {g g' : G.Hom b c} (Y : g ⟶ g') {h h' : G.Hom c d}
    (Z : h ⟶ h') :
    HEq (G.tensorator ((G.comp a b c).map (𝟙 f ×ₘ Y)) Z).hom
      ((G.comp a b d).map₂ (𝟙 (𝟙 f) ×ₘ (G.tensorator Y Z).hom :
        (𝟙 f ×ₘ ((G.comp b c d).map (Y ×ₘ 𝟙 h) ≫ (G.comp b c d).map (𝟙 g' ×ₘ Z))) ⟶
          (𝟙 f ×ₘ ((G.comp b c d).map (𝟙 g ×ₘ Z) ≫ (G.comp b c d).map (Y ×ₘ 𝟙 h'))))) := by
  let s : ((f, g), h) ⟶ ((f, g), h') := (𝟙 f ×ₘ 𝟙 g) ×ₘ Z
  let t : ((f, g), h') ⟶ ((f, g'), h') := (𝟙 f ×ₘ Y) ×ₘ 𝟙 h'
  have key := mapComp_of_eq (G.assoc a b c d) s t
  refine (tensorator_heq G _ Z).trans (HEq.trans ?_ (key.trans ?_))
  · refine HEq.trans ?_ (comp_mapComp_left _ _ s t (prod_mapComp_triv _ _ s t
      ((G.comp_isCubical a b c).2.1 (𝟙 f) (𝟙 g) Y) ⟨rfl, rfl⟩)).symm
    exact mapComp_congr _ rfl rfl rfl
      (heq_of_eq (congrArg (· ×ₘ Z) (Cubical.map_id (G.comp_isCubical a b c) f g).symm)) HEq.rfl
  · refine (comp_mapComp_left _ _ s t ⟨rfl, rfl⟩).trans ?_
    refine (comp_mapComp_right _ _ _ _ ((G.comp_isCubical a b d).2.1 (𝟙 f) _ _)).trans ?_
    refine map₂_congr _ rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) ?_
    · refine Prod.ext (Category.comp_id (𝟙 f)) ?_
      show (G.comp b c d).map ((𝟙 g ×ₘ Z) ≫ (Y ×ₘ 𝟙 h')) = _
      rw [← Cubical.map_eq (G.comp_isCubical b c d) Y Z]
      exact congrArg _ (Prod.ext (Category.id_comp Y) (Category.comp_id Z))
    · exact Prod.ext (Category.comp_id (𝟙 f)) rfl
    · refine Cubical.mkHom_heq (Category.comp_id (𝟙 f)) (Category.comp_id (𝟙 f)) ?_ rfl ?_
        (tensorator_heq G Y Z).symm
      · rw [← Cubical.map_eq (G.comp_isCubical b c d) Y Z]
        exact congrArg _ (Prod.ext (Category.id_comp Y) (Category.comp_id Z))
      · show HEq (𝟙 (𝟙 f ≫ 𝟙 f)) (𝟙 (𝟙 f))
        rw [Category.comp_id]

/-- The tensorator of two cells times a third 1-morphism. -/
theorem tensorator_map_right {f f' : G.Hom a b} (X : f ⟶ f') {g g' : G.Hom b c} (Y : g ⟶ g')
    (h : G.Hom c d) :
    HEq ((G.comp a c d).map₂ ((G.tensorator X Y).hom ×ₘ 𝟙 (𝟙 h) :
        (((G.comp a b c).map (X ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ Y)) ×ₘ 𝟙 h) ⟶
          (((G.comp a b c).map (𝟙 f ×ₘ Y) ≫ (G.comp a b c).map (X ×ₘ 𝟙 g')) ×ₘ 𝟙 h)))
      (G.tensorator X ((G.comp b c d).map (Y ×ₘ 𝟙 h))).hom := by
  let s : ((f, g), h) ⟶ ((f, g'), h) := (𝟙 f ×ₘ Y) ×ₘ 𝟙 h
  let t : ((f, g'), h) ⟶ ((f', g'), h) := (X ×ₘ 𝟙 g') ×ₘ 𝟙 h
  have key := mapComp_of_eq (G.assoc a b c d) s t
  refine HEq.trans ?_ (key.trans (HEq.trans ?_ (tensorator_heq G X _).symm))
  · refine HEq.trans ?_ (comp_mapComp_right _ _ s t ((G.comp_isCubical a c d).2.2 _ _ _)).symm
    refine map₂_congr _ rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) ?_
    · refine Prod.ext ?_ (Category.comp_id (𝟙 h)).symm
      show _ = (G.comp a b c).map ((𝟙 f ×ₘ Y) ≫ (X ×ₘ 𝟙 g'))
      rw [← Cubical.map_eq (G.comp_isCubical a b c) X Y]
      exact congrArg _ (Prod.ext (Category.id_comp X) (Category.comp_id Y) :
        (𝟙 f ×ₘ Y) ≫ (X ×ₘ 𝟙 g') = X ×ₘ Y).symm
    · exact Prod.ext rfl (Category.comp_id (𝟙 h)).symm
    · refine Cubical.mkHom_heq ?_ rfl (Category.comp_id (𝟙 h)).symm (Category.comp_id (𝟙 h)).symm
        (tensorator_heq G X Y) ?_
      · rw [← Cubical.map_eq (G.comp_isCubical a b c) X Y]
        exact congrArg _ (Prod.ext (Category.id_comp X) (Category.comp_id Y) :
        (𝟙 f ×ₘ Y) ≫ (X ×ₘ 𝟙 g') = X ×ₘ Y).symm
      · show HEq (𝟙 (𝟙 h)) (𝟙 (𝟙 h ≫ 𝟙 h))
        rw [Category.comp_id]
  · refine (comp_mapComp_left _ _ s t ⟨rfl, rfl⟩).trans ?_
    refine (comp_mapComp_left _ _ _ _ (prod_mapComp_triv _ _ _ _ ⟨rfl, rfl⟩
      ((G.comp_isCubical b c d).2.1 Y (𝟙 h) (𝟙 h)))).trans ?_
    exact mapComp_congr _ rfl rfl rfl HEq.rfl
      (heq_of_eq (congrArg (X ×ₘ ·) (Cubical.map_id (G.comp_isCubical b c d) g' h)))

end FurtherTheory.GrayLaws
