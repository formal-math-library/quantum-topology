import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CospanLoops

/-!
# Naturality of sections over cospans and of loops

A map of left fibrations acts on their sections over a family of diagrams, compatibly with values
and restrictions, and the comparisons of sections over cospans and of loops at the ends with the
sections over the legs are natural in it.

## Main definitions

* `LanglandsSpectral.sectionsMap`, `LanglandsSpectral.pullbackMap`, `LanglandsSpectral.legsMap`.

## Main results

* `LanglandsSpectral.cospanToLegs_naturality`, `LanglandsSpectral.loopsToLegs_naturality`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A B S S' : SSet.{u}} {D D' : Over B} (r : D ⟶ D')

section Shapes

variable (θ : S ⊗ A ⟶ B)

/-- A map over the base on sections over diagrams. -/
def sectionsMap :
    Over.mk (shapeSections.proj D.hom θ) ⟶ Over.mk (shapeSections.proj D'.hom θ) :=
  Over.homMk (pullback.map _ _ _ _ ((ihom S).map r.left) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp, Over.w r])
    ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

/-- The underlying map of the map of sections. -/
@[reassoc (attr := simp)]
theorem sectionsMap_fst :
    (sectionsMap r θ).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (ihom S).map r.left :=
  pullback.lift_fst _ _ _

/-- The values of mapped sections are the mapped values. -/
theorem sectionsMap_evalAt (v : S _⦋0⦌) :
    (sectionsMap r θ).left ≫ shapeSections.evalAt D'.hom θ v =
      shapeSections.evalAt D.hom θ v ≫ r.left := by
  let σ : shapeSections D.hom θ ⟶ shapeSections D'.hom θ := (sectionsMap r θ).left
  have e : σ ≫ lift (SSet.const v) (𝟙 _) = lift (SSet.const v) (𝟙 _) ≫ S ◁ σ := by
    ext : 1 <;> simp [SSet.comp_const]
  change σ ≫ _ = _
  rw [shapeSections.evalAt, ← Category.assoc, e, Category.assoc, shapeSections.value,
    ← MonoidalClosed.uncurry_natural_left, show σ = _ from rfl, sectionsMap_fst,
    MonoidalClosed.uncurry_natural_right,
    ← Category.assoc]
  rfl

/-- The map of sections commutes with restriction. -/
theorem sectionsMap_restrict (j : S' ⟶ S) :
    (sectionsMap r θ).left ≫ shapeSections.restrict D'.hom θ j =
      shapeSections.restrict D.hom θ j ≫ (sectionsMap r (j ▷ A ≫ θ)).left := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, shapeSections.restrict, pullback.lift_fst, sectionsMap_fst]
    rw [sectionsMap_fst_assoc, (MonoidalClosed.pre j).naturality,
      reassoc_of% pullback.lift_fst, Category.assoc]
  · simp only [Category.assoc, shapeSections.restrict, pullback.lift_snd]
    erw [Over.w (sectionsMap r (j ▷ A ≫ θ)), Over.w (sectionsMap r θ)]
    exact (pullback.lift_snd _ _ _).symm

/-- The sections of a section go to those of its image. -/
theorem sectionOfSection_sectionsMap (s : Over.mk (𝟙 B) ⟶ D) :
    sectionOfSection θ s ≫ sectionsMap r θ = sectionOfSection θ (s ≫ r) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · simp only [Over.comp_left, Category.assoc, sectionsMap_fst, sectionOfSection, Over.homMk_left]
    rw [pullback.lift_fst_assoc, ← MonoidalClosed.curry_natural_right, Category.assoc]
    exact (pullback.lift_fst _ _ _).symm
  · exact (Over.w (sectionOfSection θ s ≫ sectionsMap r θ)).trans
      (Over.w (sectionOfSection θ (s ≫ r))).symm

end Shapes

variable (w : A ⟶ B)

/-- A pulled back map of left fibrations. -/
def pullbackMap : pullbackOver w D ⟶ pullbackOver w D' :=
  Over.homMk (pullback.map _ _ _ _ r.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w r).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

/-- The first projection of a pulled back map. -/
@[reassoc (attr := simp)]
theorem pullbackMap_fst :
    (pullbackMap r w).left ≫ pullback.fst D'.hom w = pullback.fst D.hom w ≫ r.left :=
  pullback.lift_fst _ _ _

/-- A pulled back section goes to that of the image. -/
theorem pullbackSection_pullbackMap (s : Over.mk (𝟙 B) ⟶ D) :
    pullbackSection w s ≫ pullbackMap r w = pullbackSection w (s ≫ r) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · simp only [Over.comp_left, Category.assoc, pullbackMap_fst, pullbackSection_fst_assoc,
      pullbackSection_fst]
  · exact (Over.w (pullbackSection w s ≫ pullbackMap r w)).trans
      (Over.w (pullbackSection w (s ≫ r))).symm

/-- The paths of a map into a fibre product by paths lie over the base. -/
theorem whiskerRight_homotopy_hom {X U V T : Over A} {f : X ⟶ V} {g : U ⟶ V}
    (φ : T ⟶ pathFibreProduct f g) :
    φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy f g ≫ V.hom = fst T.left Δ[1] ≫ T.hom := by
  rw [pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc, Over.w φ]

/-- The loops of a map commute with pullback. -/
theorem loopsAlong_naturality (s : Over.mk (𝟙 B) ⟶ D) :
    loopsAlong w s ≫ pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) (pullbackMap r w)
        ((pullbackSection_pullbackMap r w s).trans (Category.id_comp _).symm)
        ((pullbackSection_pullbackMap r w s).trans (Category.id_comp _).symm) =
      pullbackMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r (Category.id_comp (s ≫ r)).symm
          (Category.id_comp (s ≫ r)).symm) w ≫ loopsAlong w (s ≫ r) := by
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · rw [(loops_legs _).1]
    exact (Over.w _).trans (Over.w _).symm
  · rw [(loops_legs _).2]
    exact (Over.w _).trans (Over.w _).symm
  · simp only [Over.comp_left, comp_whiskerRight, Category.assoc,
      pathFibreProduct.mapTerms_homotopy]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullbackMap_fst, loopsAlong_homotopy]
      rw [reassoc_of% loopsAlong_homotopy, ← comp_whiskerRight_assoc, pullbackMap_fst,
        comp_whiskerRight_assoc, pathFibreProduct.mapTerms_homotopy]
    · have h₁ : (pullbackMap r w).left ≫ pullback.snd D'.hom w = pullback.snd D.hom w :=
        Over.w (pullbackMap r w)
      rw [Category.assoc, Category.assoc]
      refine Eq.trans ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h₁)).trans
        (whiskerRight_homotopy_hom (loopsAlong w s))) ?_
      rw [Category.assoc]
      exact (whiskerRight_homotopy_hom (pullbackMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r
        (Category.id_comp (s ≫ r)).symm (Category.id_comp (s ≫ r)).symm) w ≫
          loopsAlong w (s ≫ r))).symm

variable (θ : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⊗ A ⟶ B)

/-- The values at a vertex commute with maps. -/
theorem sectionsMap_evalOver (θ : S ⊗ A ⟶ B) (v : S _⦋0⦌) {w : A ⟶ B} (h : alongVertex θ v = w) :
    sectionsMap r θ ≫ evalOver θ v h = evalOver θ v h ≫ pullbackMap r w := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · simp only [Over.comp_left, Category.assoc, evalOver_fst, pullbackMap_fst]
    rw [sectionsMap_evalAt, evalOver_fst_assoc]
  · exact (Over.w (sectionsMap r θ ≫ evalOver θ v h)).trans
      (Over.w (evalOver θ v h ≫ pullbackMap r w)).symm

/-- A map on pairs of sections over the legs and paths at the end. -/
def legsMap : pathFibreProduct (leftValue (D := D) θ) (rightValue θ) ⟶
    pathFibreProduct (leftValue (D := D') θ) (rightValue θ) :=
  pathFibreProduct.mapTerms (sectionsMap r _) (sectionsMap r _) (pullbackMap r (cospanEnd θ))
    (sectionsMap_evalOver r _ _ _).symm (sectionsMap_evalOver r _ _ _).symm

/-- **Restriction to the legs is natural.** -/
theorem cospanToLegs_naturality :
    sectionsMap r θ ≫ cospanToLegs θ = cospanToLegs θ ≫ legsMap r θ := by
  have hlift : ∀ {T : Over A} (α : T ⟶ Over.mk (shapeSections.proj D.hom (leftLeg.ι ▷ A ≫ θ)))
      (β : T ⟶ Over.mk (shapeSections.proj D.hom (rightLeg.ι ▷ A ≫ θ)))
      (e : α ≫ leftValue (D := D) θ = β ≫ rightValue θ),
      pathFibreProduct.lift α β e ≫ legsMap r θ = pathFibreProduct.lift (α ≫ sectionsMap r _)
        (β ≫ sectionsMap r _) (by
          rw [Category.assoc, Category.assoc, sectionsMap_evalOver, sectionsMap_evalOver,
            ← Category.assoc, ← Category.assoc, e]) := by
    intro T α β e
    obtain ⟨h₁, h₂, h₃⟩ := pathFibreProduct.lift_projections α β e
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
    · rw [(pathFibreProduct.lift_projections _ _ _).1, Over.comp_left, Category.assoc,
        ← Over.comp_left, legsMap, pathFibreProduct.mapTerms_fst, Over.comp_left, ← Category.assoc,
        h₁, Over.comp_left]
    · rw [(pathFibreProduct.lift_projections _ _ _).2.1, Over.comp_left, Category.assoc,
        ← Over.comp_left, legsMap, pathFibreProduct.mapTerms_snd, Over.comp_left, ← Category.assoc,
        h₂, Over.comp_left]
    · rw [(pathFibreProduct.lift_projections _ _ _).2.2, Over.comp_left, comp_whiskerRight,
        Category.assoc, legsMap, pathFibreProduct.mapTerms_homotopy, reassoc_of% h₃]
      simp only [Over.comp_left, Category.assoc]
      rw [← Over.comp_left, ← sectionsMap_evalOver, Over.comp_left]
  rw [cospanToLegs, cospanToLegs, hlift]
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · rw [Over.comp_left, Category.assoc, (pathFibreProduct.lift_projections _ _ _).1,
      (pathFibreProduct.lift_projections _ _ _).1, Over.comp_left]
    exact sectionsMap_restrict r θ _
  · rw [Over.comp_left, Category.assoc, (pathFibreProduct.lift_projections _ _ _).2.1,
      (pathFibreProduct.lift_projections _ _ _).2.1, Over.comp_left]
    exact sectionsMap_restrict r θ _
  · rw [Over.comp_left, comp_whiskerRight, Category.assoc,
      (pathFibreProduct.lift_projections _ _ _).2.2, (pathFibreProduct.lift_projections _ _ _).2.2,
      whiskerRight_fst_assoc]
    simp only [Over.comp_left, Over.homMk_left, ← Category.assoc, sectionsMap_restrict]

/-- **The loops at the ends, by sections over the legs, are natural.** -/
theorem loopsToLegs_naturality (s : Over.mk (𝟙 B) ⟶ D) :
    loopsToLegs θ s ≫ legsMap r θ =
      pullbackMap (pathFibreProduct.mapTerms (𝟙 _) (𝟙 _) r (Category.id_comp (s ≫ r)).symm
          (Category.id_comp (s ≫ r)).symm) (cospanEnd θ) ≫ loopsToLegs θ (s ≫ r) := by
  rw [loopsToLegs, loopsToLegs, ← reassoc_of% loopsAlong_naturality, legsMap, Category.assoc,
    ← pathFibreProduct.mapTerms_comp, ← pathFibreProduct.mapTerms_comp]
  congr 2 <;> simp [sectionOfSection_sectionsMap]

end LanglandsSpectral

end
