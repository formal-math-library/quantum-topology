import Canon.Lemmas.InfinityCat.MappingFibrationPaths
import Canon.Lemmas.LanglandsSpectral.SL.RelativeSections
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PointwiseAffine

/-!
# Paths of maps out of a family are sections of paths

Over a quasicategory with a strongly initial vertex every section of the mapping object of a
family `N` and a left fibration `W` is homotopic to the composition with a map `N ⟶ W`.  Paths
between two such compositions are the sections over the family of the paths of `W` between their
values.  So if the sections of affine left fibrations over the family are affine and `W` has
affine paths, the mapping object has affine paths over pairs at the initial vertex.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `LanglandsSpectral.composeSection`: composition with a map, as a section.
* `LanglandsSpectral.exists_homotopy_composeSection`: every section is one up to homotopy.
* `LanglandsSpectral.sectionPathsIso`: the comparison.
* `LanglandsSpectral.exists_isStronglyInitial_underObjects_ends_of_sections`: affineness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory VerticalPath)

noncomputable section

namespace LanglandsSpectral

variable {K : SSet.{u}} {N W : Over K}

/-- Composition with a map out of the family, as a section of the mapping object. -/
def composeSection (G : N ⟶ W) : Over.mk (𝟙 K) ⟶ mappingFibration N W :=
  ofAdjunct (Over.homMk (tripleEnd (𝟙 K) N.hom ≫ G.left) (by
    rw [Category.assoc, Over.w G]
    rfl))

/-- The maps out of triples of a composition. -/
theorem adjunctMap_comp_composeSection (G : N ⟶ W) {T : Over K} (k : T ⟶ Over.mk (𝟙 K)) :
    adjunctMap (k ≫ composeSection G) = tripleEnd T.hom N.hom ≫ G.left := by
  rw [adjunctMap_comp, composeSection, adjunctMap_ofAdjunct]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.left) (arrowTriplesMap_end _ _ _))

/-- The end of a map out of a cylinder is known by its map out of triples. -/
theorem comp_cylinder_eq {T : Over K} (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (c : cylinderOver T (Δ[1] : SSet.{u}) ⟶ mappingFibration N W)
    (f : T ⟶ mappingFibration N W)
    (h : lift (𝟙 _) (SSet.const v) ≫ cylinderAdjunct c = adjunctMap f) :
    lift (𝟙 _) (SSet.const v) ≫ c.left = f.left := by
  let a : T ⟶ mappingFibration N W := Over.homMk (lift (𝟙 _) (SSet.const v) ≫ c.left) (by
    rw [Category.assoc, Over.w c]
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp _))
  exact congrArg CommaMorphism.left (hom_ext_adjunctMap (f := a) (g := f)
    ((adjunctMap_section v c a rfl).trans h))

/-- **Every section is a composition up to homotopy.** -/
theorem exists_homotopy_composeSection [Quasicategory K]
    (c : Over.mk (𝟙 K) ⟶ mappingFibration N W) :
    ∃ (G : N ⟶ W) (H : K ⊗ Δ[1] ⟶ (mappingFibration N W).left),
      H ≫ (mappingFibration N W).hom = fst _ _ ∧ SSet.ι₀ ≫ H = c.left ∧
        SSet.ι₁ ≫ H = (composeSection G).left := by
  obtain ⟨r, H, hr, -, hH₀, hH₁, hH⟩ := exists_deformation_over_ends (𝟙 K) N.hom
    (MorphismProperty.id_mem leftHornInclusions.rlp K)
  let e : N.left ⟶ pullback (𝟙 K) N.hom :=
    pullback.lift N.hom (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  have he : r = tripleEnd (𝟙 K) N.hom ≫ e := by
    have hfst : ∀ {Z : SSet.{u}} (a : Z ⟶ pullback (𝟙 K) N.hom),
        a ≫ pullback.fst _ _ = a ≫ pullback.snd _ _ ≫ N.hom := fun a => by
      rw [← pullback.condition]
      simp
    refine pullback.hom_ext ?_ ?_
    · rw [hfst, hfst, reassoc_of% hr, Category.assoc]
      erw [pullback.lift_snd_assoc]
      rw [Category.id_comp]
    · rw [hr, Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.comp_id]
  let G : N ⟶ W := Over.homMk (e ≫ constTriple (𝟙 K) N.hom ≫ adjunctMap c) (by
    rw [Category.assoc, Category.assoc, adjunctMap_hom]
    refine (congrArg (e ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ N.hom) (mappingFibration.constTriple_end _ _)))).trans ?_
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _))
  have hG : (H ≫ adjunctMap c) ≫ W.hom = fst _ _ ≫ arrowTriples.hom (𝟙 K) N.hom := by
    rw [Category.assoc, adjunctMap_hom]
    exact (reassoc_of% hH) N.hom
  let cyl := cylinderOfAdjunct (T := Over.mk (𝟙 K)) (N := N) (H ≫ adjunctMap c) hG
  refine ⟨G, cyl.left, (Over.w cyl).trans (Category.comp_id _),
    comp_cylinder_eq (SSet.stdSimplex.obj₀Equiv.symm 0) cyl c ?_,
    comp_cylinder_eq (SSet.stdSimplex.obj₀Equiv.symm 1) cyl _ ?_⟩
  · rw [cylinderAdjunct_cylinderOfAdjunct, ← Category.assoc]
    exact (congrArg (· ≫ adjunctMap c) hH₀).trans (Category.id_comp _)
  · rw [cylinderAdjunct_cylinderOfAdjunct, ← Category.id_comp (composeSection G),
      adjunctMap_comp_composeSection, ← Category.assoc]
    refine (congrArg (· ≫ adjunctMap c) hH₁).trans ?_
    rw [he]
    simp only [G, Over.homMk_left, Category.assoc]
    rfl

variable (G₀ G₁ : N ⟶ W)

/-- The two values of two maps out of the family. -/
abbrev valuesPair : N.left ⟶ pullback W.hom W.hom :=
  pullback.lift G₀.left G₁.left ((Over.w G₀).trans (Over.w G₁).symm)

/-- The two compositions with two maps out of the family. -/
abbrev composePair :
    K ⟶ pullback (mappingFibration N W).hom (mappingFibration N W).hom :=
  pullback.lift (composeSection G₀).left (composeSection G₁).left
    ((Over.w (composeSection G₀)).trans (Over.w (composeSection G₁)).symm)

/-- The paths of the mapping object between two compositions. -/
abbrev composedPaths : Over K :=
  Over.mk (pullback.snd (VerticalPath.ends (mappingFibration N W).hom) (composePair G₀ G₁))

/-- The sections over the family of the paths between the values. -/
abbrev valuePathSections : Over K :=
  relativeSections N.hom (valuesPair G₀ G₁) (VerticalPath.ends W.hom)

/-- The values of sections of paths start and end at the values of the maps. -/
theorem value_ends {T : Over K} (f : T ⟶ valuePathSections G₀ G₁) :
    relativeSections.value f ≫ VerticalPath.source W.hom = tripleEnd T.hom N.hom ≫ G₀.left ∧
      relativeSections.value f ≫ VerticalPath.target W.hom =
        tripleEnd T.hom N.hom ≫ G₁.left := by
  have h := relativeSections.value_comp f
  constructor
  · rw [← VerticalPath.ends_fst, ← Category.assoc, h, Category.assoc, pullback.lift_fst]
  · rw [← VerticalPath.ends_snd, ← Category.assoc, h, Category.assoc, pullback.lift_snd]

/-- The path of compositions of a family of sections of paths. -/
def sectionsCylinder :
    cylinderOver (valuePathSections G₀ G₁) (Δ[1] : SSet.{u}) ⟶ mappingFibration N W :=
  cylinderOfAdjunct ((relativeSections.value (𝟙 (valuePathSections G₀ G₁)) ▷ Δ[1]) ≫
    VerticalPath.ev W.hom) (by
      rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
        ← VerticalPath.source_comp, reassoc_of% (value_ends G₀ G₁ (𝟙 _)).1, Over.w G₀])

/-- From sections of paths to paths of compositions. -/
def sectionsToPaths : valuePathSections G₀ G₁ ⟶ composedPaths G₀ G₁ :=
  Over.homMk (pullback.lift
    (VerticalPath.curry _ (sectionsCylinder G₀ G₁).left (Over.w (sectionsCylinder G₀ G₁)))
    (valuePathSections G₀ G₁).hom (by
      let k : valuePathSections G₀ G₁ ⟶ Over.mk (𝟙 K) :=
        Over.homMk (valuePathSections G₀ G₁).hom (Category.comp_id _)
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, VerticalPath.ends_fst,
          VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
        refine comp_cylinder_eq _ _ (k ≫ composeSection G₀) ?_
        rw [sectionsCylinder, cylinderAdjunct_cylinderOfAdjunct, adjunctMap_comp_composeSection]
        exact (VerticalPath.comp_source _ _).symm.trans (value_ends G₀ G₁ (𝟙 _)).1
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, VerticalPath.ends_snd,
          VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
        refine comp_cylinder_eq _ _ (k ≫ composeSection G₁) ?_
        rw [sectionsCylinder, cylinderAdjunct_cylinderOfAdjunct, adjunctMap_comp_composeSection]
        exact (VerticalPath.comp_target _ _).symm.trans (value_ends G₀ G₁ (𝟙 _)).2))
    (pullback.lift_snd _ _ _)

/-- The path of a family of paths of compositions. -/
def pathsCylinder :
    cylinderOver (composedPaths G₀ G₁) (Δ[1] : SSet.{u}) ⟶ mappingFibration N W :=
  Over.homMk ((pullback.fst _ (composePair G₀ G₁) ▷ Δ[1]) ≫ VerticalPath.ev _) (by
    rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
      ← VerticalPath.source_comp, ← VerticalPath.ends_fst, Category.assoc,
      pullback.condition_assoc, pullback.lift_fst_assoc, Over.w (composeSection G₀)]
    exact congrArg (fst _ _ ≫ ·) (Category.comp_id _))

/-- From paths of compositions to sections of paths. -/
def pathsToSections : composedPaths G₀ G₁ ⟶ valuePathSections G₀ G₁ :=
  relativeSections.lift _
    (VerticalPath.curry W.hom (cylinderAdjunct (pathsCylinder G₀ G₁))
      (h := arrowTriples.hom _ _) (cylinderTriple_comp _ _ _ _ (adjunctMap_hom _)))
    (by
      let k : composedPaths G₀ G₁ ⟶ Over.mk (𝟙 K) :=
        Over.homMk (composedPaths G₀ G₁).hom (Category.comp_id _)
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, VerticalPath.ends_fst,
          VerticalPath.comp_source]
        erw [VerticalPath.whiskerRight_curry_ev]
        rw [← adjunctMap_comp_composeSection G₀ k]
        refine (adjunctMap_section _ (pathsCylinder G₀ G₁) _ ?_).symm
        refine Eq.trans ?_ (VerticalPath.comp_source _ _)
        rw [← VerticalPath.ends_fst, pullback.condition_assoc, pullback.lift_fst]
        rfl
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, VerticalPath.ends_snd,
          VerticalPath.comp_target]
        erw [VerticalPath.whiskerRight_curry_ev]
        rw [← adjunctMap_comp_composeSection G₁ k]
        refine (adjunctMap_section _ (pathsCylinder G₀ G₁) _ ?_).symm
        refine Eq.trans ?_ (VerticalPath.comp_target _ _)
        rw [← VerticalPath.ends_snd, pullback.condition_assoc, pullback.lift_snd]
        rfl)

/-- The path of a family of sections of paths. -/
theorem sectionsToPaths_fst :
    (sectionsToPaths G₀ G₁).left ≫
        pullback.fst (VerticalPath.ends (mappingFibration N W).hom) (composePair G₀ G₁) =
      VerticalPath.curry _ (sectionsCylinder G₀ G₁).left (Over.w (sectionsCylinder G₀ G₁)) :=
  pullback.lift_fst _ _ _

/-- The cylinder of compositions is that of paths pulled back to the sections. -/
theorem whiskerRight_sectionsToPaths :
    ((sectionsToPaths G₀ G₁).left ▷ Δ[1]) ≫ (pathsCylinder G₀ G₁).left =
      (sectionsCylinder G₀ G₁).left := by
  refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
  refine (congrArg (fun a => (a ▷ Δ[1]) ≫ _) (sectionsToPaths_fst G₀ G₁)).trans ?_
  exact VerticalPath.whiskerRight_curry_ev _ _ _

/-- The path of a family of paths of compositions, read in the target. -/
theorem value_pathsToSections :
    (relativeSections.value (pathsToSections G₀ G₁) ▷ Δ[1]) ≫ VerticalPath.ev W.hom =
      cylinderAdjunct (pathsCylinder G₀ G₁) := by
  rw [pathsToSections, relativeSections.value_lift]
  exact VerticalPath.whiskerRight_curry_ev _ _ _

/-- **Paths of compositions are sections of paths.** -/
def sectionPathsIso : valuePathSections G₀ G₁ ≅ composedPaths G₀ G₁ where
  hom := sectionsToPaths G₀ G₁
  inv := pathsToSections G₀ G₁
  hom_inv_id := by
    refine relativeSections.hom_ext (VerticalPath.hom_ext _ ?_)
    rw [relativeSections.value_naturality, comp_whiskerRight_assoc, value_pathsToSections]
    exact ((cylinderAdjunct_natural (sectionsToPaths G₀ G₁) (pathsCylinder G₀ G₁)
      (sectionsCylinder G₀ G₁) (whiskerRight_sectionsToPaths G₀ G₁).symm).symm.trans
        (cylinderAdjunct_cylinderOfAdjunct _ _))
  inv_hom_id := by
    refine Over.OverMorphism.ext (pullback.hom_ext (VerticalPath.hom_ext _ ?_) ?_)
    · let c : cylinderOver (composedPaths G₀ G₁) (Δ[1] : SSet.{u}) ⟶ mappingFibration N W :=
        Over.homMk ((pathsToSections G₀ G₁).left ▷ Δ[1] ≫ (sectionsCylinder G₀ G₁).left)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (sectionsCylinder G₀ G₁)))).trans
            ((whiskerRight_fst_assoc _ _ _).trans
              (congrArg (fst _ _ ≫ ·) (Over.w (pathsToSections G₀ G₁)))))
      have hc : cylinderAdjunct c = cylinderAdjunct (pathsCylinder G₀ G₁) := by
        refine (cylinderAdjunct_natural (pathsToSections G₀ G₁) _ c rfl).trans ?_
        rw [sectionsCylinder, cylinderAdjunct_cylinderOfAdjunct, ← comp_whiskerRight_assoc,
          ← relativeSections.value_naturality, Category.comp_id, value_pathsToSections]
      have h₁ : ((pathsToSections G₀ G₁ ≫ sectionsToPaths G₀ G₁).left ≫
          pullback.fst (VerticalPath.ends (mappingFibration N W).hom) (composePair G₀ G₁)) ▷
            Δ[1] ≫ VerticalPath.ev _ = c.left := by
        rw [Over.comp_left, Category.assoc, sectionsToPaths_fst, comp_whiskerRight_assoc]
        exact congrArg (_ ≫ ·) (VerticalPath.whiskerRight_curry_ev _ _ _)
      refine h₁.trans ((congrArg CommaMorphism.left (cylinderAdjunct_injective hc)).trans ?_)
      exact congrArg (fun a => (a ▷ Δ[1]) ≫ VerticalPath.ev _) (Category.id_comp _).symm
    · exact (Over.w (pathsToSections G₀ G₁ ≫ sectionsToPaths G₀ G₁)).trans
        (Category.id_comp _).symm

omit G₀ G₁ in
/-- **Paths of maps out of a family are affine at a strongly initial vertex** when sections over
the family of affine left fibrations are affine and the paths of the target are. -/
theorem exists_isStronglyInitial_underObjects_ends_of_sections [Quasicategory K] {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (hN : leftFibrations N.hom) (hW : leftFibrations W.hom)
    (hdiag : IsAffineMorphism (VerticalPath.ends W.hom))
    (hsec : ∀ {P : SSet.{u}} (p : P ⟶ N.left), leftFibrations p → IsAffineMorphism p →
      IsAffineMorphism (endsPushforward N.hom p).hom)
    (w : (pullback (mappingFibration N W).hom (mappingFibration N W).hom) _⦋0⦌)
    (hw : (pullback.fst _ _ ≫ (mappingFibration N W).hom).app _ w = x) :
    ∃ v : (underObjects (VerticalPath.ends (mappingFibration N W).hom) w) _⦋0⦌,
      IsStronglyInitial v := by
  have hq := mappingFibration.leftFibrations_hom (N := N) hW
  have hp := leftFibrations_diagonalObj hq
  obtain ⟨c, hc, hcx⟩ := hp.exists_map_of_isStronglyInitial (𝟙 K) hx w hw
  have hc' : c ≫ pullback.snd _ _ ≫ (mappingFibration N W).hom = 𝟙 K := by
    rw [← pullback.condition]
    exact hc
  obtain ⟨G₀, H₀, hH₀, h₀₀, h₀₁⟩ := exists_homotopy_composeSection
    (Over.homMk (c ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hc) :
      Over.mk (𝟙 K) ⟶ mappingFibration N W)
  obtain ⟨G₁, H₁, hH₁, h₁₀, h₁₁⟩ := exists_homotopy_composeSection
    (Over.homMk (c ≫ pullback.snd _ _) ((Category.assoc _ _ _).trans hc') :
      Over.mk (𝟙 K) ⟶ mappingFibration N W)
  rw [← hcx]
  refine exists_isStronglyInitial_underObjects_of_section hx hp hq.leftFibrations_ends c hc
    (exists_isStronglyInitial_pullback_of_homotopy hq.leftFibrations_ends hp
      (MorphismProperty.id_mem leftHornInclusions.rlp K) (pullback.lift H₀ H₁ (hH₀.trans hH₁.symm))
      (by rw [pullback.lift_fst_assoc, hH₀, Category.comp_id])
      (b := composePair G₀ G₁) ?_ ?_ ?_)
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, h₀₀]
      rfl
    · rw [Category.assoc, pullback.lift_snd, h₁₀]
      rfl
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, h₀₁, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, h₁₁, pullback.lift_snd]
  · have he : leftFibrations (pullback.snd (VerticalPath.ends W.hom) (valuesPair G₀ G₁)) :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW.leftFibrations_ends
    have hea : IsAffineMorphism (pullback.snd (VerticalPath.ends W.hom) (valuesPair G₀ G₁)) :=
      hdiag.of_isPullback_over hW.leftFibrations_ends (leftFibrations_diagonalObj hW)
        (by rw [pullback.lift_fst_assoc, Over.w G₀]; exact hN) (IsPullback.of_hasPullback _ _)
    have h := (hsec _ he hea).exists_isStronglyInitial_pullback
      (MorphismProperty.id_mem leftHornInclusions.rlp K) hx
    have h' : ∃ v : (valuePathSections G₀ G₁).left _⦋0⦌, IsStronglyInitial v :=
      (exists_isStronglyInitial_iff_of_iso
        (asIso (pullback.snd (𝟙 K) (valuePathSections G₀ G₁).hom))).1 h
    exact (exists_isStronglyInitial_iff_of_iso
      ((Over.forget K).mapIso (sectionPathsIso G₀ G₁))).1 h'

end LanglandsSpectral

end
