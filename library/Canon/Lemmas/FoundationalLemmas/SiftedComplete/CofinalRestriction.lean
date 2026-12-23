import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.LeftStraighten.TrivialOfFibrewise
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Colimit cocones restrict along cofinal maps

The cocones with vertex `z` under a diagram are the sections of the fat slice over `z`, pulled
back to the index, and that slice is a right fibration.  So restriction along a cofinal map is
fibrewise a weak equivalence of slices under diagrams, hence keeps and reflects colimit cocones;
along a monomorphism it is even a trivial fibration (Lurie, *Higher topos theory*,
Proposition 4.1.1.8).

## Main results

* `FoundationalLemmas.rlp_restrict_of_isCofinal`: restriction of slices is a trivial fibration.
* `FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal`: colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace FoundationalLemmas

open InfinityCat

variable {A W C : SSet.{u}}

/-- The fat slice over an object, pulled back to the index of a diagram. -/
noncomputable abbrev sectionsBase (p : W ⟶ C) (z : C _⦋0⦌) :
    pullback p (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) ⟶ W :=
  pullback.fst _ _

/-- It is a right fibration. -/
theorem isRightFibration_sectionsBase [Quasicategory C] (p : W ⟶ C) (z : C _⦋0⦌) :
    IsRightFibration (sectionsBase p z) :=
  ((LiftsHomotopiesFromOne.altSliceOver_forget z).of_isPullback
    (IsPullback.of_hasPullback p _).flip).isRightFibration

variable (p : W ⟶ C) (z : C _⦋0⦌) (j : A ⟶ W)

/-- The cylinder of the tautological family of cocones on sections. -/
noncomputable def sectionCylinder : (A ⊗ mapOver j (sectionsBase p z)) ⊗ Δ[1] ⟶ C :=
  (mapOver.ev j (sectionsBase p z) ≫ pullback.snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone z

/-- The cylinder starts at the restricted diagram. -/
theorem ι₀_sectionCylinder {r : A ⟶ C} (hr : j ≫ p = r) :
    ι₀ ≫ sectionCylinder p z j = fst _ _ ≫ r := by
  rw [sectionCylinder, ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc,
    ← pullback.condition, ← Category.assoc, mapOver.ev_comp, Category.assoc, hr]

/-- The cylinder ends at `z`. -/
theorem ι₁_sectionCylinder :
    ι₁ ≫ sectionCylinder p z j = snd _ _ ≫
      stdSimplex.isTerminalObj₀.from (mapOver j (sectionsBase p z)) ≫ SSet.const z := by
  rw [sectionCylinder, ι₁_comp_assoc, altSliceOver.ι₁_cocone]
  simp only [comp_const]

/-- Sections of the pulled back slice as cocones with vertex `z`. -/
noncomputable def sectionsToCocones {r : A ⟶ C} (hr : j ≫ p = r) :
    mapOver j (sectionsBase p z) ⟶ sliceOver (SSet.const z : Δ[0] ⟶ C) r :=
  sliceOver.hom (sectionCylinder p z j) _ (ι₀_sectionCylinder p z j hr) (ι₁_sectionCylinder p z j)

/-- Sections and cocones with vertex `z` are the same. -/
theorem isIso_sectionsToCocones {r : A ⟶ C} (hr : j ≫ p = r) :
    IsIso (sectionsToCocones p z j hr) := by
  let π := sectionsBase p z
  let F := sectionsToCocones p z j hr
  have inj : ∀ {Z : SSet.{u}} (a b : Z ⟶ mapOver j π), a ≫ F = b ≫ F → a = b := by
    intro Z a b hab
    simp only [F, sectionsToCocones, sliceOver.comp_hom] at hab
    have e := sliceOver.hom_inj hab
    simp only [sectionCylinder] at e
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc] at e
    have e' := altSliceOver.hom_ext_cocone e
    refine mapOver.hom_ext j π (pullback.hom_ext ?_ ?_)
    · change (_ ≫ mapOver.ev j π) ≫ π = (_ ≫ mapOver.ev j π) ≫ π
      simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
    · simpa only [Category.assoc] using e'
  obtain ⟨G, h₀, h₁, hG⟩ := sliceOver.exists_hom_eq (𝟙 (sliceOver (SSet.const z : Δ[0] ⟶ C) r))
  obtain ⟨g, hg, hgr⟩ := exists_lift_of_cocone (z := z) (fst A _ ≫ r) G h₀
    (by rw [h₁]; simp only [comp_const])
  have hcond : (fst A (sliceOver (SSet.const z : Δ[0] ⟶ C) r) ≫ j) ≫ p =
      g ≫ altSliceOver.forget (SSet.yonedaEquiv.symm z) := by
    rw [hgr, Category.assoc, hr]
  let B := mapOver.curry j π (pullback.lift _ _ hcond) (pullback.lift_fst _ _ _)
  have hBF : B ≫ F = 𝟙 _ := by
    refine Eq.trans ?_ hG
    simp only [F, sectionsToCocones, sliceOver.comp_hom]
    congr 1
    · simp only [sectionCylinder]
      rw [← comp_whiskerRight_assoc, ← Category.assoc (A ◁ B), mapOver.whiskerLeft_curry_ev,
        pullback.lift_snd, hg]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨B, inj _ _ (by rw [Category.assoc, hBF, Category.comp_id, Category.id_comp]), hBF⟩

/-- Restriction of sections is restriction of cocones. -/
theorem restrict_comp_sectionsToCocones (i : A ⟶ W) :
    mapOver.restrict i (sectionsBase p z) ≫ sectionsToCocones p z i rfl =
      sectionsToCocones p z (𝟙 W) (Category.id_comp p) ≫
        sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i rfl := by
  simp only [sectionsToCocones, sliceOver.comp_hom, sliceOver.hom_restrict, sectionCylinder]
  congr 1

variable [Quasicategory C] {i : A ⟶ W} (hi : IsCofinal i)
include hi

/-- Restriction of cocones with a fixed vertex along a cofinal map is a weak equivalence. -/
theorem isWeakEquivalence_restrict_of_isCofinal :
    HigherCat.IsWeakEquivalence
      (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) := by
  have := isIso_sectionsToCocones p z (𝟙 W) (Category.id_comp p)
  have := isIso_sectionsToCocones p z i rfl
  refine (HigherCat.isWeakEquivalence_of_isIso
    (sectionsToCocones p z (𝟙 W) (Category.id_comp p))).of_comp_left ?_
  rw [← restrict_comp_sectionsToCocones]
  exact (hi _ _ (isRightFibration_sectionsBase p z)).isWeakEquivalence.comp
    (HigherCat.isWeakEquivalence_of_isIso _)

variable [Mono i]

/-- Restriction of slices along a cofinal monomorphism is a trivial fibration. -/
theorem rlp_restrict_of_isCofinal :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (altSlice.restrict i p) := by
  refine (altSlice.leftFibrations_restrict i p).rlp_monomorphisms_of_fibrewise_isWeakEquivalence
    (altSlice.leftFibrations_forget (i ≫ p)) (altSlice.restrict_forget i p) fun b => ?_
  have e : pullbackFibreMap (altSlice.restrict i p) (altSlice.restrict_forget i p)
      (SSet.const b : Δ[0] ⟶ C) = sliceOver.restrict (SSet.const b) i rfl := by
    apply pullback.hom_ext <;> simp [pullbackFibreMap, sliceOver.restrict]
  exact e ▸ isWeakEquivalence_restrict_of_isCofinal p b hi

omit [Mono i] p in
/-- A cocone is a colimit cocone exactly when its restriction along a cofinal map is one. -/
theorem isColimitCocone_whiskerRight_iff_of_isCofinal {h : W ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (i ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x := by
  have hp : ι₀ ≫ i ▷ Δ[1] ≫ h = i ≫ ι₀ ≫ h := ι₀_comp_assoc i h
  have hx' : ι₁ ≫ i ▷ Δ[1] ≫ h = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have key : altSlice.coconeVertexOf (i ▷ Δ[1] ≫ h) x hp hx' =
      (altSlice.restrict i (ι₀ ≫ h)).app _ (altSlice.coconeVertex h x hx) :=
    Subtype.ext (Prod.ext (by
      change fst A Δ[0] ▷ Δ[1] ≫ i ▷ Δ[1] ≫ h = (i ▷ _) ▷ Δ[1] ≫ fst W Δ[0] ▷ Δ[1] ≫ h
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]) rfl)
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ hp hx', key,
    leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget (ι₀ ≫ h))
      (altSlice.leftFibrations_forget (i ≫ ι₀ ≫ h)) _ (altSlice.restrict_forget i _) fun b => ?_]
  · exact ⟨fun h' => ⟨hx, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · obtain ⟨b, rfl⟩ : ∃ b₀ : C _⦋0⦌, (SSet.const b₀ : (Δ[0] : SSet.{u}) ⟶ C) = b :=
      ⟨SSet.yonedaEquiv b, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
    have e : leftFibrations.onFibre (altSlice.restrict i (ι₀ ≫ h))
        (altSlice.restrict_forget i _) (SSet.const b) =
          sliceOver.restrict (SSet.const b) i rfl := by
      apply pullback.hom_ext
      · exact (leftFibrations.onFibre_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact (leftFibrations.onFibre_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    exact e ▸ isWeakEquivalence_restrict_of_isCofinal _ b hi

end FoundationalLemmas
