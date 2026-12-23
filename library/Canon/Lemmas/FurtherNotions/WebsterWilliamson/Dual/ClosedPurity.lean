import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedFunctions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GenericDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TargetTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StratumDual

/-!
# Purity for complexes on a closed substack

Let a closed substack have smooth coordinates on an open substack `V`. There the sheaves of the maps
from the direct image of a complex on the closed substack to the constant sheaf are the direct
images of the sheaves of the maps to the constant sheaf of the closed substack, with a shift and a
twist.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.nonempty_openRestriction_directImage_iso`: the direct
  image of a constant sheaf.
* `WebsterWilliamson.QuotientStack.Equations.isZero_extension_directImage`: direct images vanish on
  the open complement.
* `WebsterWilliamson.QuotientStack.Equations.nonempty_sheafMaps_directImage_twist_iso`: purity.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- An exact functor on a shifted object. -/
def mapDerivedPlusSingleShiftIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (X : A) (d : ℤ) :
    T.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj X)⟦d⟧) ≅
      ((Plus.singleFunctor B 0).obj (T.obj X))⟦d⟧ :=
  (T.mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso ((singlePlusIso T).app X)

end WebsterWilliamson

namespace WebsterWilliamson.QuotientStack.Equations

open Charts Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (E : Equations S) {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {V : OpenPart S} {Z : Set (SemiInvariant S)}

/-- The closed part of a chart, as the zeros of functions that generate the equations. -/
def closedLocusHomeomorph {p : Chart S F} (h : E.ideal p.point = p.locusIdeal Z) :
    ((E.closedChart F).obj p).locus ∅ ≃ₜ p.locus Z :=
  let π := Ideal.Quotient.mk (E.ideal p.point)
  have hπ := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ π Ideal.Quotient.mk_surjective
  have hr : Set.range (PrimeSpectrum.comap π ∘ fun P : ((E.closedChart F).obj p).locus ∅ ↦ P.1) =
      p.locus Z := by
    refine Set.ext fun P ↦ ⟨?_, fun hP ↦ ?_⟩
    · rintro ⟨Q, rfl⟩ c hc
      have h₁ : c.value p.point ∈ E.ideal p.point := h ▸ Ideal.subset_span ⟨c, hc, rfl⟩
      exact Ideal.mem_comap.2 ((congrArg (· ∈ Q.1.asIdeal)
        (Ideal.Quotient.eq_zero_iff_mem.2 h₁)).mpr (zero_mem _))
    · obtain ⟨Q, hQ⟩ := exists_comap_quotientMk_eq (I := E.ideal p.point) (P := P)
        (h ▸ Ideal.span_le.2 (Set.image_subset_iff.2 hP))
      exact ⟨⟨Q, fun _ h ↦ h.elim⟩, hQ⟩
  (hπ.isEmbedding.comp .subtypeVal).toHomeomorph.trans (.setCongr hr)

variable {R : Type} [CommRing R]

/-- The direct image of the sheaf of locally constant functions is on an open substack the sheaf of
the locally constant functions on the zeros of the functions that generate the equations there. -/
theorem nonempty_openRestriction_directImage_iso
    (h : ∀ p : Chart S F, p.point ∈ V.1 p.ring → E.ideal p.point = p.locusIdeal Z)
    (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) :
    Nonempty ((openRestriction F R V).obj (locallyConstantSheaf F M θ Z) ≅
      (openRestriction F R V).obj ((E.directImage F R).obj (locallyConstantSheaf F M θ ∅))) :=
  ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun p ↦ (LocallyConstant.congrLeftₗ R (E.closedLocusHomeomorph
      (h _ ((openCharts F V).obj p.unop).property)).symm).toModuleIso) fun _ ↦ rfl)⟩

variable (F R) in
/-- Direct images from a closed substack vanish on the open complement. -/
theorem isZero_restriction_directImage (K : Charts.WeilSheaf E.closedStack F R) :
    IsZero ((Charts.restriction F R E.openPart).obj ((E.directImage F R).obj K)) :=
  (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ by
    have : Subsingleton ((E.closedChart F).obj p).ring := Ideal.Quotient.subsingleton_iff.2 hp
    exact subsingleton_section K

/-- Direct images of complexes on a closed substack vanish on the open complement. -/
theorem isZero_extension_directImage (K : Plus (Charts.WeilSheaf E.closedStack F R)) :
    IsZero ((Charts.extension F R E.openPart true).obj
      ((E.directImage F R).mapDerivedPlus.obj K)) :=
  (isZero_extension_true_iff _).2 fun n ↦ (E.isZero_restriction_directImage F R _).of_iso
    ((Charts.restriction F R E.openPart).mapIso
      (((E.directImage F R).mapDerivedPlusHomologyIso n).app K))

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {r : ℕ} {c : Fin r → SemiInvariant S}

/-- **Purity**: on an open substack with smooth coordinates for a closed substack, the sheaves of
the maps from direct images to the constant sheaf are those to the direct image of the constant
sheaf, with a shift and a twist. -/
theorem nonempty_sheafMaps_directImage_iso
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
      E.ideal x = Ideal.span (Set.range fun i ↦ (c i).value x))
    (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))
    {q : Oˣ} (hq : (q : O) = Nat.card k) (d : ℤ) :
    Nonempty ((E.directImage F O).mapDerivedPlus.op ⋙ (sheafMaps (etaleTopology S F) O).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧) ⋙
          Charts.restriction F O V ≅
      (E.directImage F O).mapDerivedPlus.op ⋙ (sheafMaps (etaleTopology S F) O).obj
        ((E.directImage F O).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (q ^ r)) ∅))⟦d - 2 * r⟧)) ⋙
            Charts.restriction F O V) := by
  obtain ⟨e₁⟩ := RefinedNotions.nonempty_extension_closedPart_constant_iso (F := F) (ℓ := ℓ)
    (U := E.openPart) (V := V) (c := c) (fun A _ _ x hx ↦ by rw [← hV A x hx]; rfl) hc hq d
  obtain ⟨T, -, ⟨e₂⟩⟩ := exists_extension_false_iso F V O
  obtain ⟨e₃⟩ := E.nonempty_openRestriction_directImage_iso (F := F) (V := V) (Z := Set.range c)
    (fun p hp ↦ (hV _ _ hp).trans (by rw [Chart.locusIdeal, ← Set.range_comp]; rfl))
      (adicQuotients ℓ O) (scalarAut _ (q ^ r))
  refine nonempty_sheafMaps_restriction_iso (e₁ ≪≫ e₂.app _ ≪≫ T.mapIso ?_ ≪≫ (e₂.app _).symm)
    (E.directImage F O).mapDerivedPlus E.isZero_extension_directImage
  exact mapDerivedPlusSingleShiftIso _ _ _ ≪≫ (shiftFunctor _ _).mapIso
    ((Plus.singleFunctor _ 0).mapIso e₃) ≪≫ (mapDerivedPlusSingleShiftIso _ _ _).symm ≪≫
      (openRestriction F O V).mapDerivedPlus.mapIso (mapDerivedPlusSingleShiftIso _ _ _).symm

/-- **Purity**: let direct images commute with the sheaves of the maps from a complex `K`. On an
open substack with smooth coordinates for a closed substack, the sheaf of the maps from the direct
image of `K` to the constant sheaf is the direct image of the sheaf of the maps from `K`, with a
shift and a twist. -/
theorem nonempty_sheafMaps_directImage_twist_iso
    {K : Plus (Charts.WeilSheaf E.closedStack F O)}
    (hK : ∀ L, Nonempty (((sheafMaps (etaleTopology S F) O).obj
        ((E.directImage F O).mapDerivedPlus.obj L)).obj
          (op ((E.directImage F O).mapDerivedPlus.obj K)) ≅
      (E.directImage F O).obj (((sheafMaps (etaleTopology E.closedStack F) O).obj L).obj (op K))))
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
      E.ideal x = Ideal.span (Set.range fun i ↦ (c i).value x))
    (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))
    {q : Oˣ} (hq : (q : O) = Nat.card k) (d : ℤ) :
    Nonempty ((Charts.restriction F O V).obj (((sheafMaps (etaleTopology S F) O).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧)).obj
          (op ((E.directImage F O).mapDerivedPlus.obj K))) ≅
      (Charts.restriction F O V).obj ((E.directImage F O).obj ((unitTwist _ F (q ^ r)).obj
        (((sheafMaps (etaleTopology E.closedStack F) O).obj (((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d - 2 * r⟧)).obj (op K))))) := by
  obtain ⟨e₁⟩ := E.nonempty_sheafMaps_directImage_iso (F := F) (ℓ := ℓ) hV hc hq d
  let L := locallyConstantSheaf (S := E.closedStack) F (adicQuotients ℓ O) 1 ∅
  obtain ⟨e₂⟩ := hK ((unitTwist _ F (q ^ r)).mapDerivedPlus.obj
    (((Plus.singleFunctor _ 0).obj L)⟦d - 2 * r⟧))
  obtain ⟨e₃⟩ := nonempty_sheafMaps_unitTwist_iso (q ^ r)
    (((Plus.singleFunctor _ 0).obj L)⟦d - 2 * r⟧)
  have e₄ : (unitTwist E.closedStack F (q ^ r)).obj L ≅
      locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (q ^ r)) ∅ := by
    have h := locallyConstantTwistIso (S := E.closedStack) F (adicQuotients ℓ O) 1 (q ^ r) ∅
    rwa [map_one, mul_one] at h
  let e₅ := mapDerivedPlusSingleShiftIso (unitTwist E.closedStack F (q ^ r)) L (d - 2 * r) ≪≫
    (shiftFunctor _ _).mapIso ((Plus.singleFunctor _ 0).mapIso e₄)
  exact ⟨e₁.app (op K) ≪≫ (Charts.restriction F O V).mapIso
    (((sheafMaps (etaleTopology S F) O).mapIso
      ((E.directImage F O).mapDerivedPlus.mapIso e₅.symm)).app _ ≪≫ e₂ ≪≫
        (E.directImage F O).mapIso (e₃.app (op K)))⟩

end WebsterWilliamson.QuotientStack.Equations
