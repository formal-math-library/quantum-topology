import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Cartan
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Flasque

/-!
# Sheaves with exact Čech complexes compute right derived functors

The class of sheaves with exact Čech complexes is adapted to sections and to direct images, so
complexes of such sheaves compute the right derived functors. Direct images keep exact Čech
complexes.

## Main definitions

* `cechAcyclicSheaves`: the class of sheaves with exact Čech complexes.

## Main results

* `isAcyclicClass_cechAcyclicSheaves`: the class is adapted to all functors that take maps that are
  surjective on sections to epimorphisms.
* `IsCechAcyclic.comp`: direct images.
-/

universe u

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {A : ObjectProperty C}

section Adapted

variable [HasPullbacks C]

variable (J A) in
/-- The sheaves with exact Čech complexes. -/
def cechAcyclicSheaves : ObjectProperty (Sheaf J AddCommGrpCat.{u + 1}) :=
  fun M ↦ IsCechAcyclic J A M.obj

variable [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  (hA : HasEnoughCovers J A)

include hA

/-- The class of sheaves with exact Čech complexes is adapted to a functor if it takes the maps that
are surjective on objects in `A` to epimorphisms. -/
theorem isAcyclicClass_cechAcyclicSheaves {E : Type*} [Category* E] [Abelian E]
    {F : Sheaf J AddCommGrpCat.{u + 1} ⥤ E}
    (hF : ∀ {M N : Sheaf J AddCommGrpCat.{u + 1}} (g : M ⟶ N),
      (∀ U, A U → Function.Surjective (g.hom.app (op U))) → Epi (F.map g)) :
    F.IsAcyclicClass (cechAcyclicSheaves J A) where
  of_isZero {M} hM := by
    have : Injective M := hM.injective
    exact isCechAcyclic_of_injective M
  of_injective M _ := isCechAcyclic_of_injective M
  of_iso {M N} e hM U V p hU hV hp := by
    have h (E : Cᵒᵖ) : IsIso (e.hom.hom.app E) :=
      inferInstanceAs (IsIso ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj E).map e.hom))
    exact (IsAmitsurExact.iff_of_bijective (α := Functor.whiskerLeft (Over.forget U).op e.hom.hom)
      fun q ↦ (ConcreteCategory.isIso_iff_bijective _).1 (h _)).1 (hM p hU hV hp)
  biprod {M N} hM hN := IsCechAcyclic.of_shortExact₂
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact hA hM hN
  epi_map hS h₁ := hF _ fun _ hU ↦ surjective_app_g hS hA h₁ hU
  of_shortExact hS h₁ h₂ := h₁.of_shortExact hS hA h₂

/-- The class of sheaves with exact Čech complexes is adapted to the sections over an object in
`A`. -/
theorem isAcyclicClass_sections {U : C} (hU : A U) :
    (sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙ (evaluation _ _).obj (op U)).IsAcyclicClass
      (cechAcyclicSheaves J A) :=
  isAcyclicClass_cechAcyclicSheaves hA fun _ hg ↦ (AddCommGrpCat.epi_iff_surjective _).2 (hg U hU)

end Adapted

section DirectImage

variable (G : C ⥤ D) [G.IsContinuous J K]

/-- A continuous functor takes a cover by one morphism to a cover by one morphism. -/
lemma generate_singleton_map_mem {U V : C} {p : V ⟶ U}
    (hp : Sieve.generate (Presieve.singleton p) ∈ J U) :
    Sieve.generate (Presieve.singleton (G.map p)) ∈ K (G.obj U) := by
  refine K.superset_covering ?_ ((CoverPreserving.of_isContinuous (F := G) J K).cover_preserve hp)
  rintro W _ ⟨_, _, g, ⟨_, a, _, ⟨⟩, rfl⟩, rfl⟩
  exact ⟨_, g ≫ G.map a, _, .mk, by rw [Category.assoc, ← G.map_comp]⟩

variable [HasPullbacks C] [HasPullbacks D]

omit [G.IsContinuous J K] in
/-- The comparison of fibre products under a functor. -/
def fibreProductComparison {U V : C} (p : V ⟶ U) :
    (Over.post G).op ⋙ fibreProduct (G.map p) ⟶ fibreProduct p ⋙ (Over.post (X := U) G).op where
  app E := Quiver.Hom.op (Over.homMk (U := Over.mk (G.map (pullback.snd E.unop.hom p ≫ p)))
    (V := Over.mk (pullback.snd (G.map E.unop.hom) (G.map p) ≫ G.map p))
    (pullbackComparison G E.unop.hom p) (by simp))
  naturality E E' f := by
    refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
    have h₁ : ((fibreProduct p).map f).unop.left ≫ pullback.fst E.unop.hom p =
      pullback.fst E'.unop.hom p ≫ f.unop.left := pullback.lift_fst _ _ _
    have h₂ : ((fibreProduct p).map f).unop.left ≫ pullback.snd E.unop.hom p =
      pullback.snd E'.unop.hom p := pullback.lift_snd _ _ _
    refine pullback.hom_ext (f := G.map E.unop.hom) (g := G.map p) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (pullbackComparison_comp_fst_assoc G E'.unop.hom p _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullbackComparison_comp_fst G E.unop.hom p).symm)
      exact (G.map_comp _ _).symm.trans ((congrArg G.map h₁.symm).trans (G.map_comp _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullbackComparison_comp_snd G E'.unop.hom p).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullbackComparison_comp_snd G E.unop.hom p).symm)
      exact (congrArg G.map h₂.symm).trans (G.map_comp _ _)

variable {G} in
/-- The direct image of a presheaf with exact Čech complexes has exact Čech complexes. -/
theorem IsCechAcyclic.comp [PreservesLimitsOfShape WalkingCospan G] {B : ObjectProperty D}
    (hAB : ∀ U, A U → B (G.obj U)) {P : Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (hP : IsCechAcyclic K B P) :
    IsCechAcyclic J A (G.op ⋙ P) := by
  intro U V p hU hV hp
  have h := hP (G.map p) (hAB U hU) (hAB V hV) (generate_singleton_map_mem G hp)
  have e : (Over.post G).obj (Over.mk (𝟙 U)) ≅ Over.mk (𝟙 (G.obj U)) :=
    Over.isoMk (Iso.refl _) ((Category.comp_id _).trans (G.map_id U).symm)
  refine IsAmitsurExact.of_comparison (c := fibreProductComparison G p) _ (fun E ↦ ?_) (fun q ↦ ?_)
    (h.of_iso e.op)
  · refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
    refine Eq.trans ?_ ((pullbackComparison_comp_fst G E.unop.hom p).trans
      (congrArg G.map (left_toObj_unop E).symm))
    exact congrArg (pullbackComparison G E.unop.hom p ≫ ·) (left_toObj_unop _)
  · have (E : (Over U)ᵒᵖ) : IsIso ((fibreProductComparison G p).app E).unop :=
      have : IsIso ((Over.forget _).map ((fibreProductComparison G p).app E).unop) :=
        inferInstanceAs (IsIso (pullbackComparison G E.unop.hom p))
      isIso_of_reflects_iso _ (Over.forget _)
    exact (isIso_unop_iff _).1 (this _)

end DirectImage

end ComparisonTheorems.GeometricCanonicalBasis
