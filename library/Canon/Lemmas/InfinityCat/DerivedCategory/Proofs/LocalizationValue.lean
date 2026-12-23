import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse

/-!
# The values of the localisation of chain complexes

The derived infinity-category is a localisation of all chain complexes at quasi-isomorphisms by a
map that sends a complex to an object with the same homology: a fibrant replacement becomes an
isomorphism, and on fibrant complexes the map is the inclusion.

## Main results

* `InfinityCat.exists_isLocalizationAt_homology_iso`
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet EnrichedDGCategory

noncomputable section

namespace InfinityCat

open CobordismGeneral.Localisation

/-- Naturally equivalent maps into a quasicategory have isomorphic values. -/
theorem nonempty_iso_app_of_natEquiv {X D : SSet.{u}} [Quasicategory X] [Quasicategory D]
    {f g : X ⟶ D} (h : NatEquiv f g) (v : X _⦋0⦌) :
    Nonempty (hoObj (f.app _ v) ≅ hoObj (g.app _ v)) := by
  obtain ⟨e⟩ := (areNaturallyEquivalent_of_natEquiv h).nonempty_iso_hoFunctor
  exact ⟨e.app (hoObj v)⟩

/-- The derived infinity-category is a localisation of chain complexes at quasi-isomorphisms by a
map that keeps homology. -/
theorem exists_isLocalizationAt_homology_iso (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    ∃ q : nerve (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.down ℤ))) q ∧
        ∀ (M : ChainComplex A ℤ) (i : ℤ),
          Nonempty ((DerivedHo.complexOf (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M))).homology i ≅
            (reindexUp A M).homology i) := by
  obtain ⟨q, hq, hι⟩ :=
    exists_isLocalization_chainComplex.{w} A (isLocalizationAt_derivedOfFibrant A)
  have hq' := isLocalizationAt_mem_of_isLocalization hq
  refine ⟨q, hq', fun M i => ?_⟩
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let e : Edge (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
      (q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ))) :=
    (nerve.edgeMk (η.app M)).map q
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e).1 (hq'.1 _ (hη M).2)
  obtain ⟨a⟩ := nonempty_iso_app_of_natEquiv hι (ComposableArrows.mk₀ (R.obj M))
  let v : (derivedInfinityCategory A) _⦋0⦌ :=
    (derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M))
  have hv : DerivedHo.complexOf v = reindexUp A (R.obj M).obj := rfl
  have hqR : (nerveMap (IsFibrantComplex A).ι ≫ q).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M)) =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ)) :=
    congrArg (q.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let b : hoObj (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M)) ≅ hoObj v :=
    @asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg hoObj hqR).symm ≪≫ a.symm
  obtain ⟨h⟩ := DerivedHo.nonempty_homology_iso ⟨b⟩ (-i)
  have : QuasiIso ((ChainComplex.cochainComplexEquivalence A).functor.map (η.app M)) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη M).2
  exact ⟨homologyReindexIso _ i (-i) rfl ≪≫ h ≪≫ (homologyReindexIso _ i (-i) rfl).symm ≪≫
    eqToIso (congrArg (fun K => HomologicalComplex.homology K i) hv) ≪≫
    (isoOfQuasiIsoAt ((ChainComplex.cochainComplexEquivalence A).functor.map (η.app M)) i).symm⟩

end InfinityCat

end
