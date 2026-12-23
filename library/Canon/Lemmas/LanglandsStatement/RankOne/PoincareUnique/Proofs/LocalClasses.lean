import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SingleModuleStack
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative

/-!
# Classes of sheaves do not see maps inverted by derived stacks

Classes of sheaves are the maps to a derived stack.  So pullback of classes along a map for which
all derived stacks are local is bijective; products with any prestack keep this property of a map.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_map_id`, `DerivedGeometry.Prestack.isLocalAlong_prodMap`:
  products.
* `LanglandsSpectral.RankOne.bijective_pullbackClass_of_isLocalAlong`: classes.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W : Prestack k}

/-- **Products with a prestack** keep the maps for which all derived stacks are local. -/
theorem isLocalAlong_map_id (T : Prestack k) {f : Y ⟶ W}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalAlong f.hom V)
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) :
    IsLocalAlong (prod.map f (𝟙 T)).hom V := by
  have hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hM := isDerivedStack_mappingFibration_of_isEquivalence hE T.property hV
  have := hM.1.kanComplex_mapOver Y.proj
  have := hM.1.kanComplex_mapOver W.proj
  have := hV.1.kanComplex_mapOver (prod Y T).proj
  have := hV.1.kanComplex_mapOver (prod W T).proj
  have key := mappingFibration.isWeakEquivalence_precomp_pairsMap f.hom W.property Y.property
    ((SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((isLocalAlong_iff_isEquivalence_precomp _ _).1 (h _ hM)))
  exact (isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((SSet.isEquivalence_iff_isWeakEquivalence _).2 key)

/-- **Products with a prestack**, as the first factor. -/
theorem isLocalAlong_prodMap (T : Prestack k) {f : Y ⟶ W}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalAlong f.hom V)
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) :
    IsLocalAlong (prod.map (𝟙 T) f).hom V := by
  have hs (S : Prestack k) : IsIso (prod.lift (prod.snd T S) (prod.fst T S)) :=
    ⟨prod.lift (prod.snd S T) (prod.fst S T), prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp])
      (by rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp]), prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp])
      (by rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp])⟩
  have := hs Y
  have := hs W
  have e : prod.lift (prod.snd T Y) (prod.fst T Y) ≫ prod.map f (𝟙 T) =
      prod.map (𝟙 T) f ≫ prod.lift (prod.snd T W) (prod.fst T W) :=
    prod.hom_ext
      (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.assoc,
        prod.lift_fst, prod.map_snd])
      (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.assoc,
        prod.lift_snd, prod.map_fst])
  have h₂ (S : Prestack k) : IsLocalAlong (prod.lift (prod.snd T S) (prod.fst T S)).hom V := by
    obtain ⟨g, hg, hg'⟩ := hs S
    have : IsIso (prod.lift (prod.snd T S) (prod.fst T S)).hom :=
      ⟨g.hom, congrArg (·.hom) hg, congrArg (·.hom) hg'⟩
    exact isLocalAlong_of_isIso hV.1 _
  have h₃ := (h₂ Y).comp (isLocalAlong_map_id T h hV)
  rw [← ObjectProperty.FullSubcategory.comp_hom, e, ObjectProperty.FullSubcategory.comp_hom] at h₃
  exact IsLocalAlong.of_comp_right (h₂ W) h₃

end DerivedGeometry.Prestack

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] {Y W : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- Pullback of classes along a map along which the stack of single modules is local is
bijective. -/
theorem bijective_pullbackClass_of_singleModules {S : Prestack k}
    {Φ : Frame.singleModuleFamilies k ⟶ S.points} (hΦ : InfinityCat.IsEquivalence Φ)
    (hΦp : Φ ≫ S.proj = LineBundleMaps.familiesProj k ≫ toAnimated k) {f : Y ⟶ W}
    (h : IsLocalAlong f.hom S.obj) : Function.Bijective (pullbackClass f) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨T₀, hT, hTe, -⟩ := LineBundleMaps.exists_tautologicalSheaf hΦ hΦp
  refine ⟨fun c d e => ?_, fun c => ?_⟩
  · obtain ⟨v, rfl⟩ := hT c
    obtain ⟨w, rfl⟩ := hT d
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass] at e
    exact (hTe _ _).2 (h.areNaturallyEquivalentOver S.property (f := v.hom) (f' := w.hom)
      ((hTe _ _).1 e))
  · obtain ⟨v, rfl⟩ := hT c
    obtain ⟨z, hz⟩ := h.exists_comp_areNaturallyEquivalentOver S.property v.hom
    let z' : W ⟶ S := ObjectProperty.homMk z
    exact ⟨pullbackClass z' (sheafClass T₀), (pullbackClass_pullbackClass _ _ _).trans
      ((hTe (f ≫ z') v).2 hz)⟩

/-- **Pullback of classes** along a map for which all derived stacks are local is bijective. -/
theorem bijective_pullbackClass_of_isLocalAlong {f : Y ⟶ W}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalAlong f.hom V) :
    Function.Bijective (pullbackClass f) := by
  obtain ⟨S₀, -, Φ, hS, hΦ, hΦp, -⟩ := LineBundleMaps.exists_singleModuleStack_loops k
  exact bijective_pullbackClass_of_singleModules (S := ⟨S₀, hS.1⟩) hΦ hΦp (h S₀ hS)

end LanglandsSpectral.RankOne

end
