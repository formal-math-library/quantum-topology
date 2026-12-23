import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# The homotopy category of the derived infinity-category is the derived category

Fibrant complexes are K-injective, so classes of chain maps between them are the maps of the
derived category, and every complex has a fibrant replacement.  So for a Grothendieck abelian
category the functor to the homotopy category of complexes, followed by localisation, is an
equivalence with the derived category, and cohomology is carried along.

## Main definitions and results

* `InfinityCat.DerivedHo.toDerived A`: the functor, an equivalence.
* `InfinityCat.DerivedHo.exists_obj_quasiIso`: fibrant replacement as a vertex.
* `InfinityCat.DerivedHo.toDerivedHomologyIso`: cohomology of the image.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet EnrichedDGCategory

noncomputable section

namespace InfinityCat.DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Every cochain complex maps quasi-isomorphically to the complex of an object of the derived
infinity-category. -/
theorem exists_obj_quasiIso [IsGrothendieckAbelian.{w} A] (K : CochainComplex A ℤ) :
    ∃ (x : (derivedInfinityCategory A) _⦋0⦌) (φ : K ⟶ complexOf x), QuasiIso φ := by
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w} A
  let E := ChainComplex.cochainComplexEquivalence A
  have hfib : IsFibrantComplex A (E.inverse.obj (R.obj K)) :=
    (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (E.counitIso.app (R.obj K)) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
      ((CochainComplex.rlp_zero_iff_isKInjective _).2 (hR K).2.2))
  let x : (derivedInfinityCategory A) _⦋0⦌ :=
    ⟨(nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ZeroCycles.mk (E.inverse.obj (R.obj K)))), fun _ => hfib⟩
  let i : R.obj K ≅ complexOf x := (E.counitIso.app (R.obj K)).symm
  have : QuasiIso (η.app K) := (hR K).2.1
  exact ⟨x, η.app K ≫ i.hom, inferInstance⟩

variable (A) [HasDerivedCategory.{w'} A]

/-- The functor from the homotopy category of the derived infinity-category to the derived
category. -/
def toDerived : ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory ⥤
    DerivedCategory A :=
  toHomotopy A ⋙ DerivedCategory.Qh

variable {A}

/-- An object goes to the class of its complex. -/
def toDerivedObjIso (x : (derivedInfinityCategory A) _⦋0⦌) :
    (toDerived A).obj (hoObj x) ≅ DerivedCategory.Q.obj (complexOf x) :=
  (DerivedCategory.quotientCompQhIso A).app (complexOf x)

/-- The cohomology of the image is that of the complex. -/
def toDerivedHomologyIso (x : (derivedInfinityCategory A) _⦋0⦌) (n : ℤ) :
    (DerivedCategory.homologyFunctor A n).obj ((toDerived A).obj (hoObj x)) ≅
      (complexOf x).homology n :=
  (DerivedCategory.homologyFunctor A n).mapIso (toDerivedObjIso x) ≪≫
    (DerivedCategory.homologyFunctorFactors A n).app (complexOf x)

instance full_toDerived : (toDerived A).Full := by
  refine ⟨fun {a b} g => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  have := isKInjective_derivedUnderlying x
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((toHomotopy A).obj a) (complexOf x)).2 g
  obtain ⟨f', hf'⟩ := (toHomotopy A).map_surjective (X := a) (Y := hoObj x) f
  exact ⟨f', (congrArg DerivedCategory.Qh.map hf').trans hf⟩

instance faithful_toDerived : (toDerived A).Faithful := by
  refine ⟨fun {a b} g g' h => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  have := isKInjective_derivedUnderlying x
  exact (toHomotopy A).map_injective ((CochainComplex.IsKInjective.Qh_map_bijective
    ((toHomotopy A).obj a) (complexOf x)).1 h)

instance essSurj_toDerived [IsGrothendieckAbelian.{w} A] : (toDerived A).EssSurj := by
  refine ⟨fun X => ?_⟩
  obtain ⟨K, ⟨e⟩⟩ := (Localization.essSurj DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).mem_essImage X
  obtain ⟨x, φ, hφ⟩ := exists_obj_quasiIso.{w} K
  exact ⟨hoObj x, ⟨toDerivedObjIso x ≪≫ (asIso (DerivedCategory.Q.map φ)).symm ≪≫ e⟩⟩

/-- For a Grothendieck abelian category the functor to the derived category is an equivalence. -/
theorem isEquivalence_toDerived [IsGrothendieckAbelian.{w} A] :
    (toDerived A).IsEquivalence where
  essSurj := essSurj_toDerived.{w', w}

end InfinityCat.DerivedHo

end
