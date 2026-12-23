import Canon.Lemmas.InfinityCat.DiagramPoints
import Canon.Lemmas.InfinityCat.ProductDescent
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural

/-!
# Locality of a mapping object from sections

For a family `T` the map from maps `T ⟶ Maps(N, W)` to sections of `W` over `T × K` is a weak
equivalence as soon as it is one at every vertex of `T`: maps into the mapping object and sections
are the sections over `T` of two left fibrations, and the map is composition with a map of these.
Hence the mapping object is local along a monomorphism of families when `W` is local along the
diagrams of common ends over every vertex of `K`.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_toSections_of_vertices`
* `InfinityCat.mappingFibration.isLocalAlong_of_sections`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat

variable {S T K T' : SSet.{u}} {W : Over S} (k : T' ⟶ T) (F : T ⊗ K ⟶ S)

/-- The coordinates of a cylinder of a product, the second factor first. -/
def diagramCylinder (T' K A : SSet.{u}) : (T' ⊗ K) ⊗ A ⟶ (T' ⊗ A) ⊗ K :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- Exchanging the last two coordinates twice gives them back. -/
theorem diagramCylinder_diagramCylinder (T' K A : SSet.{u}) :
    diagramCylinder T' K A ≫ diagramCylinder T' A K = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
    simp [diagramCylinder]

/-- A simplex of maps into the points over diagrams, as one of maps out of the product. -/
def productSectionsSimplex {n : SimplexCategoryᵒᵖ}
    (h : (mapOver k (diagramPoints ((β_ K T).hom ≫ F) W).hom).obj n) :
    (mapOver ((k ▷ K) ≫ F) W.hom).obj n :=
  ⟨diagramCylinder T' K _ ≫ (β_ _ K).hom ≫ uncurry (h.1 ≫ pullback.fst _ _), by
    have e : uncurry (h.1 ≫ pullback.fst _ _) ≫ W.hom =
        (K ◁ (fst T' _ ≫ k)) ≫ (β_ K T).hom ≫ F := by
      rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
        uncurry_natural_left, uncurry_curry]
      exact congrArg (fun z ↦ (K ◁ z) ≫ (β_ K T).hom ≫ F) h.2
    simp only [Category.assoc, e]
    simp only [← Category.assoc]
    exact congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ (by simp [diagramCylinder])
      (by simp [diagramCylinder]))⟩

/-- Maps into the points over diagrams give maps out of the product. -/
def productSectionsMap :
    mapOver k (diagramPoints ((β_ K T).hom ≫ F) W).hom ⟶ mapOver ((k ▷ K) ≫ F) W.hom where
  app _ := ↾(productSectionsSimplex k F)
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
    change diagramCylinder _ _ _ ≫ (β_ _ K).hom ≫
        uncurry (((T' ◁ SSet.stdSimplex.map θ.unop) ≫ h.1) ≫ pullback.fst _ _) =
      ((T' ⊗ K) ◁ SSet.stdSimplex.map θ.unop) ≫ diagramCylinder _ _ _ ≫ (β_ _ K).hom ≫
        uncurry (h.1 ≫ pullback.fst _ _)
    rw [Category.assoc, uncurry_natural_left]
    rfl)

theorem productSectionsMap_app_val {n : SimplexCategoryᵒᵖ}
    (h : (mapOver k (diagramPoints ((β_ K T).hom ≫ F) W).hom).obj n) :
    ((productSectionsMap k F).app n h).1 = diagramCylinder T' K _ ≫ (β_ _ K).hom ≫
      uncurry (h.1 ≫ pullback.fst ((ihom K).map W.hom) (curry ((β_ K T).hom ≫ F))) :=
  rfl

/-- A simplex of a space of maps composed with a map of sources. -/
theorem mapOver.precomp_app_val {A A' X B : SSet.{u}} (i : A ⟶ A') {p : A ⟶ B} {π : A' ⟶ B}
    (hi : i ≫ π = p) (q : X ⟶ B) {n : SimplexCategoryᵒᵖ} (h : (mapOver π q).obj n) :
    ((mapOver.precomp i hi q).app n h).1 = (i ▷ SSet.stdSimplex.obj n.unop) ≫ h.1 :=
  rfl

/-- A simplex of a space of maps composed with a map of targets. -/
theorem mapOver.postcomp_app_val {A B X X' : SSet.{u}} (p : A ⟶ B) {q : X ⟶ B} {q' : X' ⟶ B}
    (f : X ⟶ X') (hf : f ≫ q' = q) {n : SimplexCategoryᵒᵖ} (h : (mapOver p q).obj n) :
    ((mapOver.postcomp p f hf).app n h).1 = h.1 ≫ f :=
  rfl

/-- **Maps into the points over diagrams are maps out of the product.** -/
instance : IsIso (productSectionsMap (W := W) k F) := by
  suffices ∀ n, Function.Bijective ((productSectionsMap (W := W) k F).app n) from by
    have : ∀ n, IsIso ((productSectionsMap (W := W) k F).app n) :=
      fun n ↦ (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  intro n
  let A := SSet.stdSimplex.obj n.unop
  constructor
  · intro a b hab
    have h : diagramCylinder T' K A ≫ (β_ _ K).hom ≫ uncurry (a.1 ≫ pullback.fst _ _) =
        diagramCylinder T' K A ≫ (β_ _ K).hom ≫ uncurry (b.1 ≫ pullback.fst _ _) :=
      congrArg Subtype.val hab
    have : Mono (diagramCylinder T' K A) :=
      mono_of_mono_fac (diagramCylinder_diagramCylinder T' K A)
    have : Epi (diagramCylinder T' K A) :=
      epi_of_epi_fac (diagramCylinder_diagramCylinder T' A K)
    have h' := uncurry_injective ((cancel_epi _).1 ((cancel_epi _).1 h))
    exact Subtype.ext (pullback.hom_ext h' (a.2.trans b.2.symm))
  · intro g
    let v : K ⊗ (T' ⊗ A) ⟶ W.left :=
      (β_ K _).hom ≫ diagramCylinder T' A K ≫ g.1
    refine ⟨⟨pullback.lift (curry v) (fst _ _ ≫ k) ?_, pullback.lift_snd _ _ _⟩, Subtype.ext ?_⟩
    · rw [← curry_natural_right, ← curry_natural_left]
      refine congrArg curry ?_
      simp only [v, Category.assoc]
      refine (congrArg (fun z ↦ (β_ K _).hom ≫ diagramCylinder T' A K ≫ z) g.2).trans ?_
      simp only [← Category.assoc]
      exact congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [diagramCylinder, A]) (by simp [diagramCylinder, A]))
    · change diagramCylinder T' K A ≫ (β_ _ K).hom ≫ uncurry (pullback.lift _ _ _ ≫ _) = g.1
      rw [pullback.lift_fst, uncurry_curry]
      simp only [v, SymmetricCategory.symmetry_assoc]
      rw [← Category.assoc, diagramCylinder_diagramCylinder, Category.id_comp]

namespace mappingFibration

variable {S : SSet.{u}} {N W K T T' : Over S}
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

include hα in
/-- The first arrows restricted along a map of families start at the smaller one. -/
theorem whiskerRight_source_left (j : T' ⟶ T) :
    ((j.left ▷ K.left) ≫ α) ≫ arrowSource S = fst T'.left K.left ≫ T'.hom := by
  rw [Category.assoc, hα, whiskerRight_fst_assoc, Over.w j]

include hβ in
/-- The second arrows restricted along a map of families start at the diagram. -/
theorem whiskerRight_source_right (j : T' ⟶ T) :
    ((j.left ▷ K.left) ≫ β) ≫ arrowSource S = snd T'.left K.left ≫ K.hom := by
  rw [Category.assoc, hβ, whiskerRight_snd_assoc]

include hαβ in
/-- The restricted arrows have common ends. -/
theorem whiskerRight_common_target (j : T' ⟶ T) :
    ((j.left ▷ K.left) ≫ β) ≫ arrowTarget S = ((j.left ▷ K.left) ≫ α) ≫ arrowTarget S := by
  rw [Category.assoc, hαβ, Category.assoc]

/-- A vertex of a family, as a map of families. -/
abbrev familyVertex (T : Over S) (t : T.left _⦋0⦌) :
    Over.mk ((SSet.const t : (Δ[0] : SSet.{u}) ⟶ T.left) ≫ T.hom) ⟶ T :=
  Over.homMk (SSet.const t) rfl

/-- The map to sections restricted along a map of families. -/
abbrev restrictedToSections (j : T' ⟶ T) :
    mapOver T'.hom (mappingFibration N W).hom ⟶
      mapOver (((j.left ▷ K.left) ≫ α) ≫ arrowTarget S) W.hom :=
  toSections W ρ hρ u ((j.left ▷ K.left) ≫ α) ((j.left ▷ K.left) ≫ β)
    (whiskerRight_source_left α hα j) (whiskerRight_source_right β hβ j)
    (whiskerRight_common_target α β hαβ j)

/-- The triples of a cylinder of sections are those of the sections of the cylinder. -/
theorem sectionsTriple_cylinderTriple (A : SSet.{u}) :
    (sectionsTriple ρ hρ u α β hα hβ hαβ ▷ A) ≫ cylinderTriple T.hom N.hom A =
      diagramCylinder T.left K.left A ≫
        sectionsTriple ρ hρ u (T := cylinderOver T A) ((fst T.left A ▷ K.left) ≫ α)
          ((fst T.left A ▷ K.left) ≫ β)
          (by rw [Category.assoc, hα, whiskerRight_fst_assoc]; rfl)
          (by rw [Category.assoc, hβ, whiskerRight_snd_assoc]; rfl)
          (by rw [Category.assoc, hαβ, Category.assoc]) := by
  let i : arrowTriples (cylinderOver T A).hom N.hom ⟶ arrowTriples T.hom N.hom ⊗ A :=
    lift (arrowTriplesMap (fst T.left A) rfl N.hom)
      (triplePoint (cylinderOver T A).hom N.hom ≫ snd T.left A)
  have hi : cylinderTriple T.hom N.hom A ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap, triplesLift_point,
          ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, lift_fst]
      · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, cylinderTriple_arrow]
      · rw [Category.assoc, arrowTriplesMap, triplesLift_end, cylinderTriple_end]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) (cylinderTriple_point T.hom N.hom A)).trans (lift_snd _ _))
  have : IsIso i := IsIso.of_isIso_fac_left hi
  rw [← cancel_mono i, Category.assoc, hi, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [i, Category.assoc, lift_fst, whiskerRight_fst]
    refine Eq.symm ((congrArg (diagramCylinder _ _ _ ≫ ·) (sectionsTriple_natural ρ hρ u α β hα hβ
      hαβ (T' := cylinderOver T A) (Over.homMk (fst T.left A) rfl))).trans ?_)
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [diagramCylinder]
  · simp only [i, Category.assoc, lift_snd, whiskerRight_snd, sectionsTriple,
      triplesLift_point_assoc]
    simp [diagramCylinder]

/-- A simplex of the map to sections. -/
theorem toSections_app_val {n : SimplexCategoryᵒᵖ}
    (h : (mapOver T.hom (mappingFibration N W).hom).obj n) :
    ((toSections W ρ hρ u α β hα hβ hαβ).app n h).1 =
      (sectionsTriple ρ hρ u α β hα hβ hαβ ▷ SSet.stdSimplex.obj n.unop) ≫
        cylinderTriple T.hom N.hom (SSet.stdSimplex.obj n.unop) ≫
          adjunctMap (cylinderHom h) :=
  rfl

variable (W)

/-- Points of the mapping object over `T` as maps out of the product. -/
def pointsSection : pullback (mappingFibration N W).hom T.hom ⊗ K.left ⟶ W.left :=
  sectionsTriple ρ hρ u
      (T := Over.mk (pullback.snd (mappingFibration N W).hom T.hom ≫ T.hom))
      ((pullback.snd (mappingFibration N W).hom T.hom ▷ K.left) ≫ α)
      ((pullback.snd (mappingFibration N W).hom T.hom ▷ K.left) ≫ β)
      (by rw [Category.assoc, hα, whiskerRight_fst_assoc]; rfl)
      (by rw [Category.assoc, hβ, whiskerRight_snd_assoc]; rfl)
      (by rw [Category.assoc, hαβ, Category.assoc]) ≫
    adjunctMap (Over.homMk (pullback.fst (mappingFibration N W).hom T.hom) pullback.condition)

/-- It lies over the common ends. -/
theorem pointsSection_hom : pointsSection W ρ hρ u α β hα hβ hαβ ≫ W.hom =
    (pullback.snd (mappingFibration N W).hom T.hom ▷ K.left) ≫ α ≫ arrowTarget S := by
  rw [pointsSection, Category.assoc, adjunctMap_hom]
  exact (sectionsTriple_hom ρ hρ u _ _ _ _ _).trans (Category.assoc _ _ _)

/-- The map to sections, as a map of left fibrations over the family. -/
def sectionsOver :
    Over.mk (pullback.snd (mappingFibration N W).hom T.hom) ⟶
      diagramPoints ((β_ K.left T.left).hom ≫ α ≫ arrowTarget S) W :=
  Over.homMk (pullback.lift (curry ((β_ K.left _).hom ≫ pointsSection W ρ hρ u α β hα hβ hαβ))
      (pullback.snd _ _) (by
        rw [← curry_natural_right, ← curry_natural_left, Category.assoc, pointsSection_hom,
          BraidedCategory.braiding_naturality_right_assoc]))
    (pullback.lift_snd _ _ _)

variable {W}

/-- Restriction along an identity is an isomorphism of spaces of maps. -/
theorem isIso_precomp_of_eq_id {A X : SSet.{u}} {p p' : A ⟶ S} (f : A ⟶ A) (hf : f ≫ p' = p)
    (e : f = 𝟙 A) (q : X ⟶ S) : IsIso (mapOver.precomp f hf q) := by
  subst e
  obtain rfl : p' = p := (Category.id_comp _).symm.trans hf
  rw [precomp_id q _ _ rfl]
  exact inferInstance

/-- **The map to sections is composition with a map of left fibrations over the family.** -/
theorem postcomp_sectionsOver_productSectionsMap {A : SSet.{u}} (j : A ⟶ T.left) :
    mapOver.postcomp j (sectionsOver W ρ hρ u α β hα hβ hαβ).left
        (Over.w (sectionsOver W ρ hρ u α β hα hβ hαβ)) ≫
        productSectionsMap (W := W) j (α ≫ arrowTarget S) ≫
        mapOver.precomp (p := ((j ▷ K.left) ≫ α) ≫ arrowTarget S)
          (π := (j ▷ K.left) ≫ α ≫ arrowTarget S) (𝟙 (A ⊗ K.left))
          ((Category.id_comp _).trans (Category.assoc _ _ _).symm) W.hom =
      (mapOverIsoOfIsPullback
          (IsPullback.of_hasPullback (mappingFibration N W).hom T.hom) j).hom ≫
        restrictedToSections ρ hρ u α β hα hβ hαβ
          (Over.homMk j rfl : Over.mk (j ≫ T.hom) ⟶ T) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  let B := SSet.stdSimplex.obj n.unop
  let T₀ : Over S := Over.mk (j ≫ T.hom)
  let hC : cylinderOver T₀ B ⟶
      Over.mk (pullback.snd (mappingFibration N W).hom T.hom ≫ T.hom) :=
    Over.homMk h.1 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) h.2).trans
      (Category.assoc _ _ _)))
  let g : cylinderOver T₀ B ⟶ mappingFibration N W :=
    hC ≫ Over.homMk (pullback.fst (mappingFibration N W).hom T.hom) pullback.condition
  let h' : (mapOver (j ≫ T.hom) (mappingFibration N W).hom).obj n :=
    (mapOverIsoOfIsPullback
      (IsPullback.of_hasPullback (mappingFibration N W).hom T.hom) j).hom.app n h
  have hg : cylinderHom (T := T₀) h' = g := Over.OverMorphism.ext (by
    change (A ◁ SSet.yonedaEquiv.symm h) ≫ mapOver.ev _ _ ≫ pullback.fst _ _ = _
    rw [← Category.assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev]
    rfl)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [mapOver.precomp_app_val, productSectionsMap_app_val, mapOver.postcomp_app_val]
  refine Eq.trans ?_ (toSections_app_val (T := T₀) ρ hρ u _ _ _ _ _ h').symm
  erw [id_whiskerRight, Category.id_comp, Category.assoc, pullback.lift_fst,
    uncurry_natural_left, uncurry_curry]
  rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc, hg]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ adjunctMap g)
      (sectionsTriple_cylinderTriple (T := T₀) ρ hρ u _ _ _ _ _ B)).trans
      (Category.assoc _ _ _))).symm
  rw [pointsSection]
  refine congrArg (diagramCylinder _ _ _ ≫ ·) ?_
  have e : adjunctMap g = arrowTriplesMap hC.left (Over.w hC) N.hom ≫
      adjunctMap (Over.homMk (pullback.fst (mappingFibration N W).hom T.hom) pullback.condition) :=
    adjunctMap_comp hC _
  rw [e, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine Eq.trans (sectionsTriple_natural ρ hρ u _ _ _ _ _ hC).symm ?_
  refine congrArg (· ≫ _) ?_
  have hcomp : ∀ (a : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S),
      (hC.left ▷ K.left) ≫ (pullback.snd (mappingFibration N W).hom T.hom ▷ K.left) ≫ a =
        (fst A B ▷ K.left) ≫ (j ▷ K.left) ≫ a := fun a ↦ by
    simp only [← comp_whiskerRight_assoc]
    exact congrArg (fun z ↦ (z ▷ K.left) ≫ a) h.2
  simp only [hcomp]
  rfl

/-- **The map to sections is a weak equivalence when it is one at every vertex of the family.** -/
theorem isWeakEquivalence_toSections_of_vertices [SSet.Quasicategory S]
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ t : T.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (restrictedToSections (W := W) ρ hρ u α β hα hβ hαβ
        (familyVertex T t))) :
    HigherCat.IsWeakEquivalence (toSections W ρ hρ u α β hα hβ hαβ) := by
  let M := Over.mk (pullback.snd (mappingFibration N W).hom T.hom)
  let P := diagramPoints ((β_ K.left T.left).hom ≫ α ≫ arrowTarget S) W
  let Φ : M ⟶ P := sectionsOver W ρ hρ u α β hα hβ hαβ
  have hM : SSet.leftFibrations M.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback (mappingFibration N W).hom T.hom) (leftFibrations_hom hW)
  have hP : SSet.leftFibrations P.hom := leftFibrations_diagramPoints hW
  have hfwd : ∀ {A : SSet.{u}} (j : A ⟶ T.left),
      HigherCat.IsWeakEquivalence (mapOver.postcomp j Φ.left (Over.w Φ)) ↔
        HigherCat.IsWeakEquivalence (restrictedToSections (W := W) ρ hρ u α β hα hβ hαβ
          (Over.homMk j rfl : Over.mk (j ≫ T.hom) ⟶ T)) := by
    intro A j
    have key := postcomp_sectionsOver_productSectionsMap (W := W) ρ hρ u α β hα hβ hαβ j
    let q := mapOver.precomp (p := ((j ▷ K.left) ≫ α) ≫ arrowTarget S)
      (π := (j ▷ K.left) ≫ α ≫ arrowTarget S) (𝟙 (A ⊗ K.left))
      ((Category.id_comp _).trans (Category.assoc _ _ _).symm) W.hom
    have : IsIso q := isIso_precomp_of_eq_id _ _ rfl _
    let i := mapOverIsoOfIsPullback
      (IsPullback.of_hasPullback (mappingFibration N W).hom T.hom) j
    have hs : HigherCat.IsWeakEquivalence (productSectionsMap (W := W) j (α ≫ arrowTarget S) ≫ q) :=
      HigherCat.isWeakEquivalence_of_isIso _
    refine ⟨fun h' ↦ (HigherCat.isWeakEquivalence_of_isIso i.hom).of_comp_left ?_,
      fun h' ↦ HigherCat.IsWeakEquivalence.of_comp_right hs ?_⟩
    · erw [← key]
      exact h'.comp hs
    · erw [key]
      exact (HigherCat.isWeakEquivalence_of_isIso i.hom).comp h'
  have hfib : ∀ t : T.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map M.hom (SSet.const (X := Δ[0]) t) P.hom (SSet.const t) Φ.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w Φ).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    intro t
    refine HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso M.hom t).hom) ?_
    rw [← mapOver.pointIso_hom_naturality t Φ.left (Over.w Φ)]
    exact ((hfwd _).2 (h t)).comp (HigherCat.isWeakEquivalence_of_isIso _)
  have hT := (hfwd (𝟙 T.left)).1
    (mapOver.isWeakEquivalence_postcomp_of_fibrewise (𝟙 T.left) hM hP Φ.left (Over.w Φ)
      fun t ↦ hfib t)
  let e : Over.mk (𝟙 T.left ≫ T.hom) ⟶ T := Over.homMk (𝟙 T.left) rfl
  have : IsIso (mapOver.precomp e.left (Over.w e) (mappingFibration N W).hom) :=
    isIso_precomp_of_eq_id _ _ rfl _
  have : IsIso (mapOver.precomp (p := ((e.left ▷ K.left) ≫ α) ≫ arrowTarget S) (e.left ▷ K.left)
      (Category.assoc _ _ _).symm W.hom) :=
    isIso_precomp_of_eq_id _ _ (id_whiskerRight _ _) _
  have key := toSections_natural ρ hρ u α β hα hβ hαβ (W := W) e
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.precomp
      (p := ((e.left ▷ K.left) ≫ α) ≫ arrowTarget S) (e.left ▷ K.left)
      (Category.assoc _ _ _).symm W.hom)) ?_
  rw [← key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp hT

/-- The comparison at a vertex, from initial sections. -/
theorem isWeakEquivalence_toSections_point [SSet.Quasicategory S] (hN : SSet.leftFibrations N.hom)
    (hW : SSet.leftFibrations W.hom)
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (hu : ∀ s : S _⦋0⦌, SSet.IsLocalAlong u (mappingFibration (Over.mk (sliceEnd s)) W))
    {p : (Δ[0] : SSet.{u}) ⟶ S} (s : S _⦋0⦌) (hp : SSet.const s = p)
    (a b : (Δ[0] : SSet.{u}) ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (ha : a ≫ arrowSource S = fst _ _ ≫ p)
    (hb : b ≫ arrowSource S = snd _ _ ≫ K.hom)
    (hab : b ≫ arrowTarget S = a ≫ arrowTarget S)
    (hinit : ∀ x, IsInitialOver (triplePoint K.hom (sliceEnd s))
      ((pointSection s a b (hp ▸ ha) hb hab).app _ x)) :
    HigherCat.IsWeakEquivalence
      (toSections W ρ hρ u (T := Over.mk p) a b ha hb hab) := by
  subst hp
  exact isWeakEquivalence_toSections ρ hρ u s a b ha hb hab hN hW hρc (hu s) hinit

include hρ in
/-- **Locality of a mapping object from sections.** The mapping object of `N` and `W` is local
along a monomorphism `g` of families when the common ends are coproducts at every vertex of the
family and `W` is local along them at every vertex of `K`. -/
theorem isLocalAlong_of_sections [SSet.Quasicategory S] (hN : SSet.leftFibrations N.hom)
    (hW : SSet.leftFibrations W.hom)
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (hu : ∀ s : S _⦋0⦌, SSet.IsLocalAlong u (mappingFibration (Over.mk (sliceEnd s)) W))
    (hinit : ∀ (t : T.left _⦋0⦌) (x : K.left _⦋0⦌),
      IsInitialOver (triplePoint K.hom (sliceEnd (T.hom.app _ t)))
      ((pointSection (T.hom.app _ t) ((SSet.const t ▷ K.left) ≫ α) ((SSet.const t ▷ K.left) ≫ β)
        ((whiskerRight_source_left α hα
          (familyVertex T t)).trans
          (congrArg (fst _ _ ≫ ·) (SSet.const_comp _ _)))
        (whiskerRight_source_right β hβ
          (familyVertex T t))
        (whiskerRight_common_target α β hαβ
          (familyVertex T t))).app _ x))
    (g : T' ⟶ T) [Mono g.left]
    (h : ∀ a : K.left _⦋0⦌, SSet.IsLocalAlong
      (Over.homMk g.left rfl :
        Over.mk (g.left ≫ lift (𝟙 T.left) (SSet.const a) ≫ α ≫ arrowTarget S) ⟶
          Over.mk (lift (𝟙 T.left) (SSet.const a) ≫ α ≫ arrowTarget S)) W) :
    SSet.IsLocalAlong g (mappingFibration N W) := by
  have hs : HigherCat.IsWeakEquivalence (toSections W ρ hρ u α β hα hβ hαβ) :=
    isWeakEquivalence_toSections_of_vertices ρ hρ u α β hα hβ hαβ hW fun t ↦
      isWeakEquivalence_toSections_point ρ hρ u hN hW hρc hu _ (SSet.const_comp _ _).symm
        _ _ _ _ _ (hinit t)
  let α' := (g.left ▷ K.left) ≫ α
  let β' := (g.left ▷ K.left) ≫ β
  have hs' : HigherCat.IsWeakEquivalence (restrictedToSections (W := W) ρ hρ u α β hα hβ hαβ g) :=
    isWeakEquivalence_toSections_of_vertices ρ hρ u α' β' _ _ _ hW fun t ↦ by
      have e : ∀ a : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S,
          (SSet.const (g.left.app _ t) ▷ K.left) ≫ a =
            ((SSet.const t : (Δ[0] : SSet.{u}) ⟶ T'.left) ▷ K.left) ≫ (g.left ▷ K.left) ≫ a :=
        fun a ↦ by rw [← comp_whiskerRight_assoc, SSet.const_comp]
      refine isWeakEquivalence_toSections_point ρ hρ u hN hW hρc hu (T.hom.app _ (g.left.app _ t))
        ?_ _ _ _ _ _ ?_
      · exact (SSet.const_comp _ _).symm.trans
          ((congrArg (· ≫ T.hom) (SSet.const_comp t g.left).symm).trans
            ((Category.assoc _ _ _).trans (congrArg (SSet.const t ≫ ·) (Over.w g))))
      · simp only [α', β', Over.homMk_left, ← e]
        exact hinit _
  have hloc := SSet.isLocalAlong_whiskerRight_of_forall_vertex hW g.left
    (α ≫ arrowTarget S) h
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp] at hloc ⊢
  have hM : SSet.leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  have := hM.kanComplex_mapOver T.hom
  have := hM.kanComplex_mapOver T'.hom
  have : SSet.KanComplex (mapOver (Over.mk (α ≫ arrowTarget S)).hom W.hom) :=
    hW.kanComplex_mapOver _
  have : SSet.KanComplex
      (mapOver (Over.mk ((g.left ▷ K.left) ≫ α ≫ arrowTarget S)).hom W.hom) :=
    hW.kanComplex_mapOver _
  rw [SSet.isEquivalence_iff_isWeakEquivalence] at hloc ⊢
  refine HigherCat.IsWeakEquivalence.of_comp_right hs' ?_
  erw [toSections_natural ρ hρ u α β hα hβ hαβ g]
  exact hs.comp hloc

end mappingFibration

end InfinityCat

end
