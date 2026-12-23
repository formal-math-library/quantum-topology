import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.QuotientFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenExtensions

/-!
# Restrictions to a closed substack as quotients

The restriction of a sheaf to the complement of an open substack is its quotient by the sections
that vanish off the open substack. This description is compatible with inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.isOpenQuotient_cokernel_π`: the description.
* `FurtherNotions.WebsterWilliamson.nonempty_inverseImage_closedPart_iso`: inverse images of constant
  sheaves on closed substacks.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The restriction of a sheaf to the complement of an open substack is the quotient by the sections
that vanish off the open substack. -/
theorem isOpenQuotient_cokernel_π (U : OpenPart S) (X : Charts.WeilSheaf S F R) :
    IsOpenQuotient (Charts.openSubstack_of_hom F U)
      ((cokernel.π (Charts.extensionByZeroAdjunction F R U).counit).app X) := by
  let adj := Charts.extensionByZeroAdjunction F R U
  let π := (cokernel.π adj.counit).app X
  have hπ : IsColimit (CokernelCofork.ofπ π (cokernel_condition_app adj.counit X)) :=
    isColimitCokernelApp adj.counit X
  refine ⟨epi_of_isColimit_cofork hπ, fun {q} x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hs := isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U) X
    let s := toClosedPart (Charts.openSubstack_of_hom F U) X
    have h : IsZero ((Charts.restriction F R U).obj
        (closedPartObj (Charts.openSubstack_of_hom F U) X)) := by
      refine (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
        subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨T, hT, h⟩ := exists_toClosedPart_eq y
      refine section_ext _ hT fun q' f hf ↦ ?_
      obtain ⟨x, hx⟩ := h f hf
      rw [← hx, hs.app_eq_zero (Charts.openSubstack_of_hom F U f hp), map_zero]
    have h' : adj.counit.app X ≫ s = 0 := (counit_comp_eq_zero_iff adj).2 (h.eq_of_tgt _ _)
    have h₁ : π ≫ hπ.desc (CokernelCofork.ofπ s h') = s := hπ.fac _ .one
    refine (hs.app_eq_zero_iff x).1 ((ConcreteCategory.congr_hom
      (congr(($h₁).hom.app (op q))) x).symm.trans ?_)
    exact (congrArg ((hπ.desc (CokernelCofork.ofπ s h')).hom.app (op q)) hx).trans (map_zero _)
  · have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
    have : PreservesFiniteColimits (Charts.restriction F R U) := inferInstance
    have h := (isZero_restriction_iff_subsingleton _).1 (kernel_cokernel_counit adj X)
    refine section_ext _ hx fun q' f hf ↦ hf.elim (fun hf ↦ (h q' hf).elim _ _) fun hf ↦ ?_
    have h₁ := ConcreteCategory.congr_hom (π.hom.naturality f.op) x
    exact h₁.symm.trans ((congrArg (π.hom.app (op q')) hf).trans ((map_zero _).trans
      (map_zero _).symm))

/-- The restriction of a sheaf to the complement of an open substack, as a complex. -/
theorem nonempty_closedPart_single_iso {U : OpenPart S} {X Y : Charts.WeilSheaf S F R} {s : X ⟶ Y}
    (hs : IsOpenQuotient (Charts.openSubstack_of_hom F U) s) :
    Nonempty ((Charts.closedPart F R U false).obj ((Plus.singleFunctor _ 0).obj X) ≅
      (Plus.singleFunctor _ 0).obj Y) := by
  let adj := Charts.extensionByZeroAdjunction F R U
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R U)
  obtain ⟨e, -⟩ := (isOpenQuotient_cokernel_π U X).exists_iso hs
  exact ⟨(rightDerivedSingleIso (cokernel adj.counit)).app X ≪≫ (Plus.singleFunctor _ 0).mapIso e⟩

variable {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)
  (θ : Aut M) {U : OpenPart T} {Z : Set (SemiInvariant S)}

variable (hZ : ∀ p : Chart S F, φ.onPoints p.point ∈ U.1 p.ring ↔ p.locusIdeal Z = ⊤)

include hZ

/-- The inverse image of the restriction of a constant sheaf to the complement of an open substack
is the constant sheaf on the zeros of some functions, if the preimage of the open substack is the
open substack where the functions have no common zero. -/
theorem nonempty_inverseImage_closedPartObj_iso : Nonempty ((inverseImage hφ R).obj
    (closedPartObj (Charts.openSubstack_of_hom F U) (locallyConstantSheaf F M θ ∅)) ≅
      locallyConstantSheaf F M θ Z) := by
  have hs := isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U)
    (locallyConstantSheaf F M θ ∅)
  let r := locallyConstantPullback hφ (Z := ∅) (Z' := ∅) (F := F) (fun _ h ↦ h.elim) M θ
  have : IsIso r := isIso_locallyConstantPullback _ _ _ (Set.empty_subset _)
  have ht : IsOpenQuotient (P := (Charts.openSubstack F U).inverseImage (chartMap hφ))
      (fun _ _ f ↦ Charts.openSubstack_of_hom F U ((chartMap hφ).map f))
        (locallyConstantRestriction (F := F) M θ (Set.empty_subset Z)) := by
    refine isOpenQuotient_locallyConstantRestriction _ _ _ (fun q Q hq hQ ↦ ?_) fun q Q hQ ↦ ?_
    · exact Q.2.ne_top (top_le_iff.1 (((hZ q).1 hq).ge.trans ((q.mem_locus_iff Z).1 hQ)))
    · obtain ⟨c, hc, hcQ⟩ : ∃ c ∈ Z, c.value q.point ∉ Q.asIdeal := by simpa [Chart.locus] using hQ
      refine ⟨q.away c, q.awayMap c, (hZ _).2 (Ideal.eq_top_of_isUnit_mem _
        ((q.away c).value_mem_locusIdeal hc) (q.openSubstack_away c)), q.isEtale_awayMap c, ?_⟩
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (c.value q.point))
        (c.value q.point)).ge hcQ
  obtain ⟨e, -⟩ := (hs.inverseImage hφ).exists_iso (ht.iso_comp r)
  exact ⟨e⟩

/-- The same for complexes. -/
theorem nonempty_inverseImage_closedPart_iso :
    Nonempty ((inverseImage hφ R).mapDerivedPlus.obj ((Charts.closedPart F R U false).obj
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅))) ≅
        (Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z)) := by
  obtain ⟨e⟩ := nonempty_closedPart_single_iso (isOpenQuotient_toClosedPart
    (Charts.openSubstack_of_hom F U) (locallyConstantSheaf F M θ ∅))
  obtain ⟨e'⟩ := nonempty_inverseImage_closedPartObj_iso hφ M θ hZ
  exact ⟨(inverseImage hφ R).mapDerivedPlus.mapIso e ≪≫ (singlePlusIso (inverseImage hφ R)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso e'⟩

end FurtherNotions.WebsterWilliamson
