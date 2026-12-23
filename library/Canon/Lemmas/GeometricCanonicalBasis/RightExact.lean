import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Right exact functors

Two facts on functors that preserve finite colimits.

* `preservesFiniteColimits_of_comp`: a functor on a reflective subcategory preserves finite colimits
  if its composition with the reflector does.
* `nonempty_homology_map_iso`: an additive functor that preserves finite colimits commutes with the
  highest cohomology of complexes that are bounded above.
-/

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A functor on a reflective subcategory preserves finite colimits if its composition with the
reflector does. -/
theorem preservesFiniteColimits_of_comp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [HasFiniteColimits A] {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) [IsIso adj.counit] (E : B ⥤ D)
    [PreservesFiniteColimits (L ⋙ E)] : PreservesFiniteColimits E where
  preservesFiniteColimits J _ _ := by
    have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
    refine ⟨fun {K} ↦ ?_⟩
    have hc := colimit.isColimit (K ⋙ G)
    have : PreservesColimit ((K ⋙ G) ⋙ L) E := preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L hc) (isColimitOfPreserves (L ⋙ E) hc)
    exact preservesColimit_of_iso_diagram (K₁ := (K ⋙ G) ⋙ L) E
      (Functor.isoWhiskerLeft K (asIso adj.counit))

/-- An additive functor that preserves finite colimits commutes with the highest cohomology of
complexes that are bounded above. -/
theorem nonempty_homology_map_iso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ D) [T.Additive] [PreservesFiniteColimits T] (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyLE n] :
    Nonempty (((T.mapHomologicalComplex (.up ℤ)).obj K).homology n ≅ T.obj (K.homology n)) := by
  have h : (K.sc n).g = 0 := (K.isZero_of_isStrictlyLE n _ (by simp)).eq_of_tgt _ _
  have h' : ((K.sc n).map T).g = 0 := (congrArg T.map h).trans (T.map_zero _ _)
  exact ⟨(ShortComplex.HomologyData.ofIsColimitCokernelCofork ((K.sc n).map T) h' _
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (K.sc n).f) T)).left.homologyIso ≪≫
      T.mapIso (ShortComplex.HomologyData.ofIsColimitCokernelCofork (K.sc n) h _
        (cokernelIsCokernel (K.sc n).f)).left.homologyIso.symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
