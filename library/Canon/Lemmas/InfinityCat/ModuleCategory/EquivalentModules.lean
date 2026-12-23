import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Uniqueness
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness

/-!
# Equivalent modules among presentable infinity-categories

Equivalent left modules among presentable infinity-categories are the same left-tensored
infinity-categories.  An associative algebra is a module over its enveloping algebra in one way
only, up to equivalence, so it is the same left-tensored infinity-category for all these ways.

## Main results

* `InfinityCat.isAssociatedMap_iff_exists_isEquivalence`
* `InfinityCat.IsModuleCategory.of_areNaturallyEquivalent`
* `InfinityCat.IsModuleCategory.of_isRegularBimodule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A map is associated to a coCartesian fibration over a cylinder if it is equivalent to the map
that takes targets, where the equivalence of the sources need not be asked over the base. -/
theorem isAssociatedMap_iff_exists_isEquivalence {K E X Y : SSet.{u}} [Quasicategory K]
    {P : E ⟶ K ⊗ Δ[1]} (hP : IsCoCartesianFibration P) {q : Y ⟶ K} {r : X ⟶ Y}
    (hr : IsCoCartesianFibration (r ≫ q)) : IsAssociatedMap P q r ↔
      ∃ (m : transportArrows P ⟶ X) (t : (lastPart P : SSet.{u}) ⟶ Y), IsEquivalence m ∧
        IsEquivalenceOver (lastPart.proj P) q t ∧
          AreNaturallyEquivalentOver q (m ≫ r) (transportArrows.target P ≫ t) := by
  have hT : IsCoCartesianFibration (transportArrows.proj P) :=
    coCartesianArrowsOver.isCoCartesianFibration_proj hP
  refine exists₂_congr fun m t => ⟨fun ⟨hm, h⟩ => ⟨?_, h⟩, fun ⟨hm, ht, h⟩ =>
    ⟨hm.isEquivalenceOver hT hr ?_, ht, h⟩⟩
  · have := hT.1
    have := hr.1
    have := quasicategory_of_innerFibration (transportArrows.proj P)
    have := quasicategory_of_innerFibration (r ≫ q)
    exact hm.isEquivalence
  · obtain ⟨-, H, h₀, h₁, hq, -⟩ := h
    have key := congrArg (ι₁ ≫ ·) hq
    rw [← Category.assoc, ← Category.assoc ι₁, h₁, ι₁_fst, Category.id_comp, Category.assoc,
      ht.1, transportArrows.target_proj] at key
    rw [← Category.assoc, ← key]

/-- Naturally equivalent families of maps give naturally equivalent maps of two variables. -/
theorem AreNaturallyEquivalent.uncurry {A X Y : SSet.{u}} {f g : X ⟶ (ihom A).obj Y}
    (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (MonoidalClosed.uncurry f) (MonoidalClosed.uncurry g) := by
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  exact ((h.comp_left (snd A X)).lift (fst A X)).comp_right _

/-- **Equivalent modules are the same left-tensored infinity-categories.** -/
theorem IsModuleCategory.of_areNaturallyEquivalent
    {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {T M : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} (h : IsModuleCategory χ' p r)
    (hχ : AreNaturallyEquivalent χ' χ) : IsModuleCategory χ p r := by
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_cylinder (NDelta.{u} 1)
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hχ
  exact ⟨h.1, h.2.of_isEquivalenceOver hf (isCoCartesianFibration_catElementsProj _)⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}

/-- Equivalent modules have equivalent diagrams of infinity-categories. -/
theorem areNaturallyEquivalent_moduleDiagram {N N' : NDelta.{u + 1} 1 ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent N N') :
    AreNaturallyEquivalent (moduleDiagram q U N) (moduleDiagram q U N') :=
  ((((h.comp_right (Subcomplex.ι _)).uncurry.comp_right _).comp_left _).comp_left _).comp_left _

/-- All the ways in which an algebra is a bimodule over itself give the same left-tensored
infinity-category. -/
theorem IsModuleCategory.of_isRegularBimodule [IsSymmetricMonoidal q]
    {A : {A : NDelta.{u + 1} 1 ⟶ pullback q (NDelta.cut.{u + 1} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u + 1} 1)) A}} {N N'}
    (hN : IsRegularBimodule q A N) (hN' : IsRegularBimodule q A N') {T M : SSet.{u}}
    {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} (h : IsModuleCategory (moduleDiagram q U N.1) p r) :
    IsModuleCategory (moduleDiagram q U N'.1) p r := by
  obtain ⟨H, h₀, h₁, -, hH⟩ :=
    FoundationalLemmas.RegularBimodule.exists_invertible_between_regularBimodules q A hN hN'
  exact h.of_areNaturallyEquivalent (areNaturallyEquivalent_moduleDiagram ⟨H, h₀, h₁, hH⟩)

end InfinityCat
