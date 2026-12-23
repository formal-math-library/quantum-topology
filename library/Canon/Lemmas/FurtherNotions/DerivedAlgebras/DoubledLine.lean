import Canon.Lemmas.DerivedGeometry.Laft.SpecPushout
import Canon.Lemmas.FurtherNotions.AffineLine.SpecLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LiftedSpec
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DoubledLine

/-!
# The line with two origins as a derived scheme

The line with two origins is not separated.  It underlies a quasi-compact derived scheme locally
almost of finite type.

## Main results

* `FurtherNotions.DerivedAlgebras.not_isSeparated_doubledLine`
* `FurtherNotions.DerivedAlgebras.exists_isUnderlyingScheme_doubledLine`
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial DerivedGeometry WebsterWilliamson

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable (k : Type) [Field k]

/-- **The line with two origins is not separated.** -/
theorem not_isSeparated_doubledLine : ¬ IsSeparated (doubledLine k).hom := fun _ => by
  have : IsDomain (Localization.Away (X : k[X])) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have : Nonempty (Spec (.of (Localization.Away (X : k[X])))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away (X : k[X]))))
  have : IsDominant (puncture k) :=
    ⟨(puncture k).opensRange.isOpen.dense (Set.range_nonempty (puncture k))⟩
  have hw := (Over.w (lineInclusion k true)).trans (Over.w (lineInclusion k false)).symm
  exact lineInclusion_ne k (Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated
    (X := Spec (.of k[X])) (doubledLine k).hom hw (puncture k) (puncture_lineInclusion k)))

/-- The map from the line with two origins to the line. -/
def foldLine : doubledLine k ⟶ (algSpec (.of k)).obj (op (.of k k[X])) :=
  Over.homMk (pushout.desc (𝟙 _) (𝟙 _) rfl) (by
    refine pushout.hom_ext ?_ ?_
    · exact (pushout.inl_desc_assoc _ _ _ _).trans
        ((Category.id_comp _).trans (inl_doubledLine_hom k).symm)
    · exact (pushout.inr_desc_assoc _ _ _ _).trans
        ((Category.id_comp _).trans (inr_doubledLine_hom k).symm))

/-- Both lines are sections of it. -/
theorem lineInclusion_foldLine : ∀ b, lineInclusion k b ≫ foldLine k = 𝟙 _
  | true => Over.OverMorphism.ext (pushout.inl_desc (𝟙 (Spec (.of k[X]))) _ _)
  | false => Over.OverMorphism.ext (pushout.inr_desc _ (𝟙 (Spec (.of k[X]))) _)

instance : ∀ b, IsOpenImmersion (lineInclusion k b).left
  | true => inferInstanceAs
      (IsOpenImmersion (colimit.ι (span (puncture k) (puncture k)) WalkingSpan.left))
  | false => inferInstanceAs
      (IsOpenImmersion (colimit.ι (span (puncture k) (puncture k)) WalkingSpan.right))

/-- The two lines cover. -/
theorem exists_mem_range_lineInclusion (x : (doubledLine k).left) :
    ∃ b, x ∈ Set.range (lineInclusion k b).left := by
  obtain ⟨_ | _ | _, y, hy⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective (span (puncture k) (puncture k)) x
  · refine ⟨true, puncture k y, Eq.trans ?_ hy⟩
    exact congrArg (fun f : Spec (.of (Localization.Away (X : k[X]))) ⟶ _ ↦ f y)
      (colimit.w (span (puncture k) (puncture k)) WalkingSpan.Hom.fst)
  · exact ⟨true, y, hy⟩
  · exact ⟨false, y, hy⟩

instance : LocallyOfFinitePresentation (doubledLine k).hom :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance

instance : LocallyOfFinitePresentation ((algSpec (.of k)).obj (op (.of k k[X]))).hom :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 (locallyOfFiniteType_lineMap k)

open Simplicial in
/-- The spectrum of the polynomials in one variable is locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_spec_polynomial :
    (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k[X])))).IsLocallyAlmostOfFiniteType := by
  let i : CommAlgCat.of k (MvPolynomial (Fin 1) k) ≅ CommAlgCat.of k k[X] :=
    CommAlgCat.isoMk (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_edgeMk_of_isIso i.hom).map
    (animatedAlgebras.ofAlgebraFunctor k)).nonempty_invStruct
  refine Prestack.isLocallyAlmostOfFiniteType_spec_of_invStruct I ?_
  exact (congrArg (fun a => (Prestack.Spec a).IsLocallyAlmostOfFiniteType)
    (DiscreteValues.discreteSimplex_mk₀ (k := k) (MvPolynomial (Fin 1) k))).mpr
      (isLocallyAlmostOfFiniteType_spec_polynomials k)

/-- **The line with two origins underlies a quasi-compact derived scheme locally almost of finite
type.** -/
theorem exists_isUnderlyingScheme_doubledLine [CharZero k] :
    ∃ (Z : Prestack k) (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve (doubledLine k)),
      Z.IsQuasiCompactScheme ∧ Z.IsLocallyAlmostOfFiniteType ∧
        IsUnderlyingScheme Z.obj (doubledLine k) e := by
  obtain ⟨p, hp⟩ := exists_specToPoints (CommAlgCat.of k k[X])
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_liftedSpec (foldLine k) p hp
  exact ⟨_, e, isQuasiCompactScheme_liftedSpec (lineInclusion_foldLine k)
    (exists_mem_range_lineInclusion k), isLocallyAlmostOfFiniteType_liftedSpec (foldLine k) p
      (isLocallyAlmostOfFiniteType_spec_polynomial k), he⟩

end FurtherNotions.DerivedAlgebras

end
