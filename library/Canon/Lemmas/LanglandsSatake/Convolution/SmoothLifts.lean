import Canon.Lemmas.LanglandsSatake.Convolution.LiftConcentration
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFibreChart
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPairChart
import Canon.Lemmas.LanglandsSatake.Convolution.LiftExact

/-!
# Closed sets with smooth lifts

Let `q : Z ⟶ B` be a map and `E` a closed set of `Z`. If `E` is locally a closed subvariety that is
smooth of relative dimension `d` over `B`, at least over the support of a holonomic module `M` on
`B`, the sections of `q^! M` with support on `E` are in the single degree `-d`. The hypothesis is
kept by products with a further factor.

## Main definitions

* `LanglandsSatake.HasSmoothLifts`: `E` is locally smooth over `B`, off the preimage of an open `W`.

## Main results

* `LanglandsSatake.HasSmoothLifts.prod`: smooth lifts times a further factor.
* `LanglandsSatake.HasSmoothLifts.isZero_homology`: the sections with support are in one degree.
-/

noncomputable section

universe t w u v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Square

variable {k : Type u} [Field k] {T Z Z' B : SmoothVariety k} {p : T ⟶ Z} {p' : T ⟶ Z'} {q : Z ⟶ B}
  {q' : Z' ⟶ B}

/-- A cartesian square remains one with a further factor. -/
theorem isPullback_prodVarietyMap (h : IsPullback (toSchemeHom p) (toSchemeHom p') (toSchemeHom q)
    (toSchemeHom q')) (V : SmoothVariety k) :
    IsPullback (toSchemeHom (prodVarietyMap p V)) (toSchemeHom (prodVarietyMap p' V))
      (toSchemeHom (prodVarietyMap q V)) (toSchemeHom (prodVarietyMap q' V)) := by
  have e {X Y : SmoothVariety k} (f : X ⟶ Y) : toSchemeHom (prodVarietyMap f V) ≫
      toSchemeHom (prodVarietyFst Y V) = toSchemeHom (prodVarietyFst X V) ≫ toSchemeHom f :=
    (isPullback_prodVarietyFst X Y V f).w.symm
  refine IsPullback.of_right ?_ ?_ (isPullback_prodVarietyFst Z B V q)
  · rw [e, e]
    exact (isPullback_prodVarietyFst T Z' V p').paste_horiz h
  · have h' : p ≫ q = p' ≫ q' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
    have : prodVarietyMap p V ≫ prodVarietyMap q V = prodVarietyMap p' V ≫ prodVarietyMap q' V := by
      refine ObjectProperty.hom_ext _ ?_
      show prod.map p.hom (𝟙 _) ≫ prod.map q.hom (𝟙 _) =
        prod.map p'.hom (𝟙 _) ≫ prod.map q'.hom (𝟙 _)
      rw [prod.map_map, prod.map_map]
      exact congrArg (fun f : T ⟶ B => prod.map f.hom _) h'
    exact congrArg toSchemeHom this

end Square

section Lifts

variable {k : Type u} [Field k] {Z B : SmoothVariety k}

/-- **Smooth lifts of a closed set.** Round every point of `E` an open of `Z` has a closed
subvariety, smooth of relative dimension `d` over `B`, that contains `E` there and lies in `E` off
the preimage of `W`. -/
def HasSmoothLifts (q : Z ⟶ B) (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens) (d : ℕ) :
    Prop :=
  ∀ p ∈ E, ∃ (U : Z.obj.left.Opens) (Y : SmoothVariety k) (i : Y ⟶ restrictOpen Z U), p ∈ U ∧
    IsClosedImmersion (toSchemeHom i) ∧
    SmoothOfRelativeDimension d (toSchemeHom ((i ≫ openInclusion Z U) ≫ q)) ∧
    (∀ y : (restrictOpen Z U).obj.left, U.ι y ∈ E → y ∈ Set.range (toSchemeHom i)) ∧
    ∀ x, toSchemeHom ((i ≫ openInclusion Z U) ≫ q) x ∈ W ∨ toSchemeHom (i ≫ openInclusion Z U) x ∈ E

variable {q : Z ⟶ B} {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {d : ℕ}

/-- Smooth lifts times a further factor. -/
theorem HasSmoothLifts.prod (h : HasSmoothLifts q E W d) (V : SmoothVariety k) :
    HasSmoothLifts (prodVarietyMap q V)
      (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
      (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W) d := by
  intro p hp
  obtain ⟨U, Y, i, hpU, hi, hd, hrange, hover⟩ := h _ hp
  let f := prodVarietyFst Z V
  let j := i ≫ openInclusion Z U
  have hsq (X X' : SmoothVariety k) (g : X ⟶ X') :
      prodVarietyMap g V ≫ prodVarietyFst X' V = prodVarietyFst X V ≫ g :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  obtain ⟨i', hi'j, hi'i⟩ := exists_hom_of_isPullback (Operations.isPullback_restrictHom f U)
    (prodVarietyMap j V) (prodVarietyFst Y V ≫ i) ((hsq _ _ j).trans (Category.assoc _ _ _).symm)
  have hpull : IsPullback (toSchemeHom i') (toSchemeHom (prodVarietyFst Y V))
      (toSchemeHom (restrictHom f U _ le_rfl)) (toSchemeHom i) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hi'i)
      (Operations.isPullback_restrictHom f U)
    have h₁ : toSchemeHom i' ≫ toSchemeHom (openInclusion _ (toSchemeHom f ⁻¹ᵁ U)) =
      toSchemeHom (prodVarietyMap j V) := congrArg toSchemeHom hi'j
    rw [h₁]
    exact (isPullback_prodVarietyFst Y Z V j).flip
  refine ⟨toSchemeHom f ⁻¹ᵁ U, prodVariety Y V, i', hpU,
    MorphismProperty.of_isPullback hpull.flip hi, ?_, ?_, ?_⟩
  · have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
    rw [hi'j]
    have e : prodVarietyMap j V ≫ prodVarietyMap q V = prodVarietyMap (j ≫ q) V :=
      ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _)))
    rw [e]
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (isPullback_prodVarietyFst Y B V (j ≫ q)) hd
  · intro y hy
    have hy' : U.ι (toSchemeHom (restrictHom f U _ le_rfl) y) ∈ E := by
      have e : U.ι (toSchemeHom (restrictHom f U _ le_rfl) y) =
          toSchemeHom f ((toSchemeHom f ⁻¹ᵁ U).ι y) :=
        congrArg (fun g => toSchemeHom g y) (restrictHom_comp f U _ le_rfl)
      rw [e]
      exact hy
    obtain ⟨x, hx⟩ := hrange _ hy'
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hpull y x hx.symm
    exact ⟨z, hz⟩
  · intro x
    have e₁ : ((i' ≫ openInclusion _ _) ≫ prodVarietyMap q V) ≫ prodVarietyFst B V =
        prodVarietyFst Y V ≫ j ≫ q := by
      rw [hi'j, Category.assoc, hsq, ← Category.assoc, hsq, Category.assoc]
    have e₂ : (i' ≫ openInclusion _ _) ≫ f = prodVarietyFst Y V ≫ j := by rw [hi'j, hsq]
    refine (hover (toSchemeHom (prodVarietyFst Y V) x)).imp (fun h => ?_) fun h => ?_
    · exact (congrArg (fun g => toSchemeHom g x) e₁ ▸ h :)
    · exact (congrArg (fun g => toSchemeHom g x) e₂ ▸ h :)

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- The sections of `q^! M` with support on a set with smooth lifts are in degree `-d`. -/
theorem HasSmoothLifts.isZero_homology (h : HasSmoothLifts q E W d)
    {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hM : haveI := B.property.1; IsHolonomicDModule M) (hW : IsZeroOn M W) {n : ℤ}
    (hn : n ≠ -(d : ℤ)) :
    IsZero ((homologyFunctor _ n).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M)))) := by
  have := Z.property.1
  have := B.property.1
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  obtain ⟨J, adjJ, _, -⟩ := exists_derived_restrictModules_adjunction E.compl
    (differentialOperatorSheaf Z.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adjJ
    ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  choose U Y i hU hi hd hrange hover using fun p : E => h p.1 p.2
  have hMW : IsZero ((restrictModules W (differentialOperatorSheaf B.obj)).obj M) :=
    (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O =>
      ModuleCat.hom_ext <| LinearMap.ext fun s => by
        have := hW (W.ι ''ᵁ O.unop) (fun y hy => by
          obtain ⟨x, -, rfl⟩ := hy
          exact x.2)
        exact Subsingleton.elim (α := dSections M (W.ι ''ᵁ O.unop)) _ _
  refine isZero_homology_sectionsSupport P I q D adjJ W (holonomicComplexes_single _ hM) hMW _ δ hΔ
    (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) _) d U
    (fun p => ?_) Y i (fun l p => ?_) (fun l x hx => (hover l x).resolve_right hx) hn
  · by_cases hp : p ∈ E
    · exact Or.inr ⟨⟨p, hp⟩, hU _⟩
    · exact Or.inl hp
  · by_cases hp : (U l).ι p ∈ E
    · exact Or.inr (hrange l p hp)
    · exact Or.inl hp

end Lifts

end LanglandsSatake
end
