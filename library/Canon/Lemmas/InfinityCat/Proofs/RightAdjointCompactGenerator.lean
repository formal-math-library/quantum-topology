import Canon.InfinityCat.CompactGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Right adjoints of functors that keep a compact generator compact

Let `F ⊣ G` be an adjunction of cocomplete stable quasicategories and `x` a compact generator of
the source with compact image.  Then `G` preserves small colimits; unlike in
`InfinityCat.Adjunction.preservesSmallColimits_of_detectsInvertible` nothing is asked of the
target beyond cocompleteness.  In the homotopy categories composition with the comparison from a
coproduct of images to the image of the coproduct is bijective on maps out of the shifts of `x`,
so `G` preserves coproducts; it preserves filtered colimits and, being exact, pushouts, and these
together give all small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1; Gaitsgory–Rozenblyum, Chapter 1,
Lemma 7.1.5.

## Main results

* `CategoryTheory.Adjunction.bijective_comp_sigmaComparison_of_factorsFiniteSums`.
* `InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator`.
-/

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

open Triangulated.CompactThick

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v'} B]
  [Preadditive B] {L : A ⥤ B} {R : B ⥤ A} [R.Additive]

/-- If an object and its image under a left adjoint are compact, composition with the comparison
from a coproduct of values of the right adjoint to its value at the coproduct is bijective on
maps out of the object. -/
theorem bijective_comp_sigmaComparison_of_factorsFiniteSums (adj : L ⊣ R) {J : Type w}
    (Y : J → B) [HasCoproduct Y] [HasCoproduct fun j => R.obj (Y j)] {s : A}
    (hs : factorsFiniteSums.{w} A s) (hLs : factorsFiniteSums.{w} B (L.obj s)) :
    Function.Bijective fun γ : s ⟶ ∐ fun j => R.obj (Y j) => γ ≫ sigmaComparison R Y := by
  classical
  have hproj : ∀ i, sigmaComparison R Y ≫ R.map (sigmaProj Y i) =
      sigmaProj (fun j => R.obj (Y j)) i := fun i => by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [ι_comp_sigmaComparison_assoc, ← R.map_comp]
    by_cases h : j = i
    · subst h
      rw [ι_sigmaProj_self, ι_sigmaProj_self, R.map_id]
    · rw [ι_sigmaProj_of_ne Y h, ι_sigmaProj_of_ne _ h, R.map_zero]
  have hinj : ∀ f : s ⟶ ∐ fun j => R.obj (Y j), f ≫ sigmaComparison R Y = 0 → f = 0 :=
    fun f hf => by
      obtain ⟨t, ht⟩ := hs _ f
      rw [← ht, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hproj i, Category.assoc, reassoc_of% hf, zero_comp]
  refine ⟨fun f g hfg => sub_eq_zero.1 (hinj (f - g) ?_), fun g => ?_⟩
  · rw [Preadditive.sub_comp, sub_eq_zero]
    exact hfg
  · obtain ⟨t, ht⟩ := hLs Y ((adj.homEquiv _ _).symm g)
    refine ⟨∑ i ∈ t, adj.homEquiv _ _ ((adj.homEquiv _ _).symm g ≫ sigmaProj Y i) ≫
      Sigma.ι (fun j => R.obj (Y j)) i, ?_⟩
    dsimp only
    rw [Preadditive.sum_comp]
    refine Eq.trans ?_ ((adj.homEquiv s (∐ Y)).apply_symm_apply g)
    refine Eq.trans ?_ (congrArg (adj.homEquiv s (∐ Y)) ht)
    rw [sigmaRestrict, Preadditive.comp_sum, Adjunction.homEquiv_unit, R.map_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, ι_comp_sigmaComparison, Adjunction.homEquiv_unit, Category.assoc,
      ← R.map_comp, Category.assoc]

end CategoryTheory.Adjunction

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations
open CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)]

/-- The right adjoint of a functor that keeps a compact generator compact preserves colimits of
small discrete diagrams. -/
theorem preservesColimitsOfShape_sset_of_isCompactGenerator (adj : InfinityCat.Adjunction F G)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hCc : SSet.IsCocomplete.{w} C.obj) (hDc : SSet.IsCocomplete.{w} D.obj) {x : C.obj _⦋0⦌}
    (hx : IsCompactGenerator.{w} x)
    (hFx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ x))
    (S : Type u) [Small.{w} S] : PreservesColimitsOfShape (DiscreteDiagram.sset S) G.hom := by
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  obtain ⟨hs, ht⟩ := exists_isTriangulated_suspension hC hD
    (InfinityCat.preservesSmallColimits_of_adjunction adj)
    (hasColimitsOfShape_of_isCocomplete hCc fun _ => inferInstance)
  let L := (hoFunctor.map F.hom).toFunctor
  let R := (hoFunctor.map G.hom).toFunctor
  let adj₀ : L ⊣ R := adj.homotopyCategoryAdjunction
  have : L.Additive := inferInstance
  have : R.Additive := adj₀.right_adjoint_additive
  have : HasCoproducts.{w} (hoFunctor.obj C.obj) := DiscreteDiagram.hasCoproducts hCc
  have : HasCoproducts.{w} (hoFunctor.obj D.obj) := DiscreteDiagram.hasCoproducts hDc
  have hxc : CompactThick.factorsFiniteSums.{w} (hoFunctor.obj C.obj) (hoObj x) :=
    (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC hCc x).1 hx.1
  have hLxc : CompactThick.factorsFiniteSums.{w} (hoFunctor.obj D.obj) (L.obj (hoObj x)) :=
    (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hD hDc _).1 hFx
  have hR : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) R := fun J => by
    refine ⟨fun {K} => ?_⟩
    let Y : J → hoFunctor.obj D.obj := fun j => K.obj ⟨j⟩
    have : IsIso (sigmaComparison R Y) := by
      refine CategoryTheory.Triangulated.isIso_of_bijective_of_detects
        (fun n : ℤ => (hoObj x)⟦n⟧) (fun n m => ⟨n + m, ⟨?_⟩⟩) (fun Z hZ => ?_) _ fun n => ?_
      · exact (shiftFunctorAdd (hoFunctor.obj C.obj) n m).app (hoObj x)
      · exact isZero_of_isCompactGenerator hC (fun _ => Iff.rfl) hx hZ
      · exact adj₀.bijective_comp_sigmaComparison_of_factorsFiniteSums Y
          (ObjectProperty.le_shift _ n _ hxc)
          ((CompactThick.factorsFiniteSums.{w} (hoFunctor.obj D.obj)).prop_of_iso
            ((L.commShiftIso n).app (hoObj x)).symm (ObjectProperty.le_shift _ n _ hLxc))
    have : PreservesColimit (Discrete.functor Y) R := PreservesCoproduct.of_iso_comparison R Y
    exact preservesColimit_of_iso_diagram R (K₁ := Discrete.functor Y) Discrete.natIsoFunctor.symm
  intro h y hh
  have := hR (Shrink.{w} S)
  have : Limits.PreservesColimitsOfShape (Discrete ((DiscreteDiagram.sset S) _⦋0⦌)) R :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink S).symm) R
  obtain ⟨Lh⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  have : PreservesColimit (Discrete.functor fun s : (DiscreteDiagram.sset S) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) ((ι₀ ≫ h).app _ s)) R :=
    (‹Limits.PreservesColimitsOfShape (Discrete ((DiscreteDiagram.sset S) _⦋0⦌)) R›).preservesColimit
  obtain ⟨h', x', hp', hh'⟩ := hasColimitsOfShape_of_isCocomplete (K := DiscreteDiagram.sset S) hCc
    (fun _ => ‹Small.{w} S›) (ι₀ ≫ h ≫ G.hom)
  have hobj : ∀ s : (DiscreteDiagram.sset S) _⦋0⦌,
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) ((ι₀ ≫ h').app _ s) =
        R.obj (hoObj ((ι₀ ≫ h).app _ s)) := fun s =>
    congrArg (fun φ : DiscreteDiagram.sset S ⟶ C.obj =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) (φ.app _ s)) hp'
  refine DiscreteDiagram.isColimitCocone_of_isColimit_cofan hh' hp'.symm
    (by rw [← Category.assoc, hh.1, const_comp]) ?_
  let e := Discrete.natIso (F := Discrete.functor fun s : (DiscreteDiagram.sset S) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) ((ι₀ ≫ h').app _ s))
    (G := Discrete.functor fun s => R.obj (hoObj ((ι₀ ≫ h).app _ s)))
    fun s => eqToIso (hobj s.as)
  refine ((IsColimit.precomposeHomEquiv e _).symm
    ((isColimitMapCoconeCofanMkEquiv R _ _).1 (isColimitOfPreserves R Lh))).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun s => (Category.comp_id _).trans ?_)
  have key : ∀ {a b z : C.obj _⦋0⦌} (ha : a = b) (d : Edge b z) (d' : Edge a z), d'.edge = d.edge →
      eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj)) ha) ≫
          Truncated.HomotopyCategory.homMk d.toTruncated =
        Truncated.HomotopyCategory.homMk d'.toTruncated := fun {a b z} ha d d' hd => by
    subst ha
    rw [eqToHom_refl, Category.id_comp, SSet.Edge.ext hd]
  exact key (congrArg (fun φ : DiscreteDiagram.sset S ⟶ C.obj => φ.app _ s.as) hp')
    ((DiscreteDiagram.leg hh s.as).map G.hom) _ rfl

/-- The right adjoint of a functor that keeps a compact generator compact preserves small filtered
colimits. -/
theorem preservesColimitsOfShape_filtered_of_isCompactGenerator
    (adj : InfinityCat.Adjunction F G) (hC : IsStableCategory C.obj)
    (hD : IsStableCategory D.obj) (hCc : SSet.IsCocomplete.{w} C.obj)
    (hDc : SSet.IsCocomplete.{w} D.obj) {x : C.obj _⦋0⦌} (hx : IsCompactGenerator.{w} x)
    (hFx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ x))
    (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) :
    PreservesColimitsOfShape K G.hom := by
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  obtain ⟨hs, ht⟩ := exists_isTriangulated_suspension hC hD
    (InfinityCat.preservesSmallColimits_of_adjunction adj)
    (hasColimitsOfShape_of_isCocomplete hCc fun _ => inferInstance)
  let L := (hoFunctor.map F.hom).toFunctor
  have : HasCoproducts.{w} (hoFunctor.obj C.obj) := DiscreteDiagram.hasCoproducts hCc
  have : HasCoproducts.{w} (hoFunctor.obj D.obj) := DiscreteDiagram.hasCoproducts hDc
  have hcpt := isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC hCc
  have hcpt' := isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hD hDc
  have hrep : ∀ n : ℤ, ∃ y : C.obj _⦋0⦌, hoObj y = (hoObj x)⟦n⟧ := fun n =>
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C.obj) _
  choose r hr using hrep
  have hdet : DetectsInvertible (Set.range r) := by
    have hZ₀ : ∀ Z : hoFunctor.obj C.obj,
        (∀ (n : ℤ) (g : hoObj (r n) ⟶ Z), g = 0) → IsZero Z := fun Z hZ =>
      isZero_of_isCompactGenerator hC (fun _ => Iff.rfl) hx fun n g =>
        (cancel_epi (eqToHom (hr n))).1 ((hZ n _).trans comp_zero.symm)
    have hshift : ∀ n : ℤ, Nonempty ((hoObj (r (n - 1)))⟦(1 : ℤ)⟧ ≅ hoObj (r n)) := fun n =>
      ⟨(shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (hr (n - 1))) ≪≫
        ((shiftFunctorAdd' _ (n - 1) (1 : ℤ) n (by omega)).app (hoObj x)).symm ≪≫
        eqToIso (hr n).symm⟩
    exact @detectsInvertible_of_isZero C.obj _
      (hasZeroObject_hoFunctor hC.exists_zero) (suspensionHasShift hC) (hoPreadditive hC)
      (additive_shiftFunctor_hoFunctor hC)
      (cofiberPretriangulated hC (suspensionShiftIso hC)) (Set.range r)
      (by rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n - 1, rfl⟩, hshift n⟩)
      fun Z hZ => hZ₀ Z fun n g => hZ _ ⟨n, rfl⟩ g
  refine adj.preservesColimitsOfShape_of_detectsInvertible hCc (S := Set.range r) ?_ ?_ hdet K hK
  · rintro _ ⟨n, rfl⟩
    refine (hcpt (r n)).2 ?_
    rw [hr n]
    exact ObjectProperty.le_shift _ n _ ((hcpt x).1 hx.1)
  · rintro _ ⟨n, rfl⟩
    refine (hcpt' _).2 ?_
    change CompactThick.factorsFiniteSums.{w} (hoFunctor.obj D.obj) (L.obj (hoObj (r n)))
    rw [hr n]
    exact (CompactThick.factorsFiniteSums.{w} (hoFunctor.obj D.obj)).prop_of_iso
      ((L.commShiftIso n).app (hoObj x)).symm
      (ObjectProperty.le_shift _ n _ ((hcpt' _).1 hFx))

/-- **A right adjoint of a functor that keeps a compact generator compact preserves small
colimits**, between cocomplete stable quasicategories. -/
theorem preservesSmallColimits_of_isCompactGenerator (adj : InfinityCat.Adjunction F G)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hCc : SSet.IsCocomplete.{w} C.obj) (hDc : SSet.IsCocomplete.{w} D.obj) {x : C.obj _⦋0⦌}
    (hx : IsCompactGenerator.{w} x)
    (hFx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ x)) :
    SSet.PreservesSmallColimits.{w} G.hom := by
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  have hspan : HasColimitsOfShape (squareSpan.{u} : SSet.{u}) D.obj :=
    hasColimitsOfShape_of_isCocomplete hDc fun _ => inferInstance
  have hex := adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD) hspan
  rw [preservesSmallColimits_iff]
  refine fun K hK => preservesColimitsOfShape_of_small (fun J _ p => ?_) (fun σ => ?_) K hK
  · let e : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ DiscreteDiagram.sset J :=
      Sigma.desc fun j => SSet.yonedaEquiv.symm j
    have : IsIso e := by
      let e' : DiscreteDiagram.sset J ⟶ ∐ fun _ : J => (Δ[0] : SSet.{u}) :=
        DiscreteDiagram.hom fun j => SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u})) j)
      refine ⟨e', Sigma.hom_ext _ _ fun j => ?_, DiscreteDiagram.hom_ext fun j => ?_⟩
      · rw [Sigma.ι_desc_assoc, Category.comp_id, SSet.yonedaEquiv_symm_comp,
          DiscreteDiagram.hom_app_zero, Equiv.symm_apply_apply]
      · rw [NatTrans.comp_app_apply, DiscreteDiagram.hom_app_zero, ← SSet.yonedaEquiv_comp,
          Sigma.ι_desc, Equiv.apply_symm_apply]
        rfl
    have := altSlice.isIso_restrictTo (p := inv e ≫ p) e (rfl : e ≫ inv e ≫ p = _)
    have := altSlice.isIso_restrictTo (p := (inv e ≫ p) ≫ G.hom) e
      (rfl : e ≫ (inv e ≫ p) ≫ G.hom = _)
    obtain ⟨c, hc⟩ := hasColimitsOfShape_iff_altSlice.1
      (hasColimitsOfShape_of_isCocomplete hDc fun _ => ‹Small.{w} J›) (inv e ≫ p)
    have h : HasPreservedColimit G.hom (inv e ≫ p) :=
      ⟨c, hc, (preservesColimitsOfShape_iff_postcomp _).1
        (adj.preservesColimitsOfShape_sset_of_isCompactGenerator hC hD hCc hDc hx hFx J) _ c hc⟩
    have := altSlice.isIso_restrictTo (p := p) (inv e) (rfl : inv e ≫ p = _)
    have := altSlice.isIso_restrictTo (p := p ≫ G.hom) (inv e) (rfl : inv e ≫ p ≫ G.hom = _)
    exact .of_restrictTo (i := inv e) (fun _ _ _ _ => inferInstance) (fun _ _ _ _ => inferInstance) h
  · obtain ⟨c, hc⟩ := hasColimitsOfShape_iff_altSlice.1
      (hasColimitsOfShape_of_iso_shape squareSpanIsoPushout hspan) σ
    refine ⟨c, hc, (preservesColimitsOfShape_iff_postcomp _).1 ?_ _ c hc⟩
    exact preservesColimitsOfShape_of_iso_shape squareSpanIsoPushout
      ((isRightExact_iff_isColimitCocone G.hom).1 hex (squareSpan.{u} : SSet.{u}))

end InfinityCat.Adjunction
