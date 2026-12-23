import Canon.Lemmas.DerivedGeometry.MappingPrestack.TransformationTriples
import Canon.Lemmas.InfinityCat.MapOverHomotopy
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.SectionsLocality

/-!
# Maps into a mapping object from sections

The map to sections sends a family of maps into the mapping object to the adjunct restricted to
the triples of sections.  So when it is a weak equivalence every section over the common ends is,
up to homotopy over the base, the restricted adjunct of a map into the mapping object.

## Main results

* `InfinityCat.mappingFibration.curry_toSections`
* `InfinityCat.mappingFibration.exists_hom_of_sections`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W K T T₀ : Over S}
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- The sections of a map into the mapping object: its adjunct on the triples of sections. -/
def sectionsAdjunct (f : T ⟶ mappingFibration N W) : T.left ⊗ K.left ⟶ W.left :=
  sectionsTriple ρ hρ u α β hα hβ hαβ ≫ adjunctMap f

/-- They lie over the common ends. -/
theorem sectionsAdjunct_hom (f : T ⟶ mappingFibration N W) :
    sectionsAdjunct ρ hρ u α β hα hβ hαβ f ≫ W.hom = α ≫ arrowTarget S :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (adjunctMap_hom f)).trans
    (sectionsTriple_hom ρ hρ u α β hα hβ hαβ))

/-- The sections of the restriction along a map of families. -/
theorem sectionsAdjunct_comp (k : T₀ ⟶ T) (f : T ⟶ mappingFibration N W) :
    sectionsAdjunct ρ hρ u ((k.left ▷ K.left) ≫ α) ((k.left ▷ K.left) ≫ β)
        (whiskerRight_source_left α hα k) (whiskerRight_source_right β hβ k)
        (whiskerRight_common_target α β hαβ k) (k ≫ f) =
      (k.left ▷ K.left) ≫ sectionsAdjunct ρ hρ u α β hα hβ hαβ f := by
  rw [sectionsAdjunct, adjunctMap_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ adjunctMap f) (sectionsTriple_natural ρ hρ u α β hα hβ hαβ k)).trans
      (Category.assoc _ _ _))

/-- The sections depend only on the arrows. -/
theorem sectionsAdjunct_congr {α' β' : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
    (ha : α = α') (hb : β = β') (f : T ⟶ mappingFibration N W) :
    sectionsAdjunct ρ hρ u α β hα hβ hαβ f =
      sectionsAdjunct ρ hρ u α' β' (ha ▸ hα) (hb ▸ hβ) (ha ▸ hb ▸ hαβ) f := by
  subst ha hb
  rfl

section Families

variable {A : SSet.{u}} (α₀ β₀ : T₀.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα₀ : α₀ ≫ arrowSource S = fst T₀.left K.left ≫ T₀.hom)
  (hβ₀ : β₀ ≫ arrowSource S = snd T₀.left K.left ≫ K.hom)
  (hαβ₀ : β₀ ≫ arrowTarget S = α₀ ≫ arrowTarget S)
  (k : cylinderOver T₀ A ⟶ T)

/-- The arrows of a family of families have the ends of those of the family. -/
theorem diagramCylinder_common_target
    (ha : (fst T₀.left A ▷ K.left) ≫ α₀ = (k.left ▷ K.left) ≫ α) :
    diagramCylinder T₀.left K.left A ≫ (k.left ▷ K.left) ≫ α ≫ arrowTarget S =
      fst _ _ ≫ α₀ ≫ arrowTarget S := by
  rw [← reassoc_of% ha, ← Category.assoc]
  exact congrArg (· ≫ α₀ ≫ arrowTarget S)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [diagramCylinder]) (by simp [diagramCylinder]))

/-- **The sections of a family of maps into the mapping object** are the restricted adjunct, read
on the family. -/
theorem curry_toSections (ha : (fst T₀.left A ▷ K.left) ≫ α₀ = (k.left ▷ K.left) ≫ α)
    (hb : (fst T₀.left A ▷ K.left) ≫ β₀ = (k.left ▷ K.left) ≫ β)
    (f : T ⟶ mappingFibration N W) :
    mapOver.curry T₀.hom (mappingFibration N W).hom (k ≫ f).left (Over.w (k ≫ f)) ≫
        toSections W ρ hρ u α₀ β₀ hα₀ hβ₀ hαβ₀ =
      mapOver.curry (α₀ ≫ arrowTarget S) W.hom
        (diagramCylinder T₀.left K.left A ≫ (k.left ▷ K.left) ≫
          sectionsAdjunct ρ hρ u α β hα hβ hαβ f)
        (by
          rw [Category.assoc, Category.assoc, sectionsAdjunct_hom]
          exact diagramCylinder_common_target α α₀ k ha) := by
  let τ := sectionsTriple ρ hρ u α₀ β₀ hα₀ hβ₀ hαβ₀
  let c := mapOver.curry T₀.hom (mappingFibration N W).hom (k ≫ f).left (Over.w (k ≫ f))
  refine mapOver.hom_ext _ _ ?_
  rw [mapOver.whiskerLeft_curry_ev, toSections, ← Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_curry_curriedMap_ev, cylinderAdjunct, ← Category.assoc,
    sectionsTriple_cylinderTriple ρ hρ u α₀ β₀ hα₀ hβ₀ hαβ₀ A, Category.assoc]
  refine congrArg (diagramCylinder T₀.left K.left A ≫ ·) ?_
  exact (sectionsAdjunct_congr ρ hρ u _ _ _ _ _ ha hb (k ≫ f)).trans
    (sectionsAdjunct_comp ρ hρ u α β hα hβ hαβ k f)

end Families

/-- **Every section is the section of a map into the mapping object**, up to homotopy over the
base, when the map to sections is a weak equivalence. -/
theorem exists_hom_of_sections [SSet.Quasicategory S] (hW : SSet.leftFibrations W.hom)
    (hw : HigherCat.IsWeakEquivalence (toSections W ρ hρ u α β hα hβ hαβ))
    (E : T.left ⊗ K.left ⟶ W.left) (hE : E ≫ W.hom = α ≫ arrowTarget S) :
    ∃ (f : T ⟶ mappingFibration N W) (H : (T.left ⊗ K.left) ⊗ Δ[1] ⟶ W.left),
      SSet.ι₀ ≫ H = sectionsAdjunct ρ hρ u α β hα hβ hαβ f ∧ SSet.ι₁ ≫ H = E ∧
      H ≫ W.hom = fst _ _ ≫ α ≫ arrowTarget S := by
  have hM : SSet.leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  have := hM.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver (α ≫ arrowTarget S)
  obtain ⟨g, -, hg⟩ := hw.exists_homotopyInverse
  let v : (Δ[0] : SSet.{u}) ⟶ mapOver (α ≫ arrowTarget S) W.hom :=
    mapOver.curry _ _ (fst _ _ ≫ E) (by rw [Category.assoc, hE])
  let x := v ≫ g
  let pt : ∀ A : SSet.{u}, A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
    fun A => lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hpt : ∀ A : SSet.{u}, fst A (Δ[0] : SSet.{u}) ≫ pt A = 𝟙 _ := fun A =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [pt])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let f : T ⟶ mappingFibration N W := Over.homMk (pt _ ≫ (T.left ◁ x) ≫ mapOver.ev _ _) (by
    rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp])
  let k : cylinderOver T (Δ[0] : SSet.{u}) ⟶ T := Over.homMk (fst _ _) rfl
  have hx : mapOver.curry T.hom (mappingFibration N W).hom (k ≫ f).left (Over.w (k ≫ f)) = x := by
    refine mapOver.hom_ext _ _ ?_
    rw [mapOver.whiskerLeft_curry_ev]
    exact (congrArg (· ≫ (T.left ◁ x) ≫ mapOver.ev _ _) (hpt _)).trans (Category.id_comp _) |>
      (Category.assoc _ _ _).symm.trans
  let E₀ := sectionsAdjunct ρ hρ u α β hα hβ hαβ f
  have hdc : diagramCylinder T.left K.left (Δ[0] : SSet.{u}) ≫ (k.left ▷ K.left) ≫ E₀ =
      fst _ _ ≫ E₀ := by
    rw [← Category.assoc]
    exact congrArg (· ≫ E₀) (CartesianMonoidalCategory.hom_ext _ _
      (by simp [diagramCylinder, k]) (by simp [diagramCylinder, k]))
  have key := curry_toSections ρ hρ u α β hα hβ hαβ α β hα hβ hαβ k rfl rfl f
  rw [hx] at key
  have hmk : HigherCat.HomotopyClass.mk (x ≫ toSections W ρ hρ u α β hα hβ hαβ) =
      HigherCat.HomotopyClass.mk v := by
    rw [Category.assoc]
    exact (HigherCat.HomotopyClass.mk_comp_congr_right v hg).trans
      (congrArg HigherCat.HomotopyClass.mk (Category.comp_id _))
  obtain ⟨K'⟩ := nonempty_homotopy_of_eqvGen (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hmk)
  obtain ⟨G, hG₀, hG₁⟩ : ∃ G : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ mapOver (α ≫ arrowTarget S) W.hom,
      SSet.ι₀ ≫ G = x ≫ toSections W ρ hρ u α β hα hβ hαβ ∧ SSet.ι₁ ≫ G = v :=
    ⟨K'.h, K'.h₀, K'.h₁⟩
  let a := lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _)
  refine ⟨f, ((T.left ⊗ K.left) ◁ (a ≫ G)) ≫ mapOver.ev _ _, ?_, ?_, ?_⟩
  · have e : SSet.ι₀ ≫ (T.left ⊗ K.left) ◁ (a ≫ G) =
        pt _ ≫ (T.left ⊗ K.left) ◁ (x ≫ toSections W ρ hρ u α β hα hβ hαβ) := by
      rw [← hG₀]
      simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
      exact congrArg (fun z => z ≫ (T.left ⊗ K.left) ◁ G) (CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, whiskerLeft_fst, SSet.ι₀_fst, pt, lift_fst])
        (CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [a, pt])))
    rw [reassoc_of% e, key, mapOver.whiskerLeft_curry_ev, hdc, lift_fst_assoc, Category.id_comp]
  · have e : SSet.ι₁ ≫ (T.left ⊗ K.left) ◁ (a ≫ G) = pt _ ≫ (T.left ⊗ K.left) ◁ v := by
      rw [← hG₁]
      simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
      exact congrArg (fun z => z ≫ (T.left ⊗ K.left) ◁ G) (CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, whiskerLeft_fst, SSet.ι₁_fst, pt, lift_fst])
        (CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [a, pt])))
    rw [reassoc_of% e, mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]

end InfinityCat.mappingFibration
