import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExtensionValues

/-!
# Extensions of sections preserve colimits

Colimits of sections are computed value by value, and the values of an extension along an affine
map are right adjoints of transports.  So when these right adjoints preserve colimits of a shape,
so does the extension: pushforward along an affine morphism is continuous.

## Main results

* `InfinityCat.LocalComma.exists_value_extension`: the values at a vertex with an affine slice.
* `InfinityCat.LocalComma.preservesColimitsOfShape_extension`: the extension preserves colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.LocalComma

open MarkedPair

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {X S K Z L : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K} [Quasicategory S]
  [Quasicategory K] (hq : IsCoCartesianFibration q)
  {G : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq v}
  (adj : InfinityCat.Adjunction
    (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v)) G)
  (hz : leftFibrations z)
  (hfin : ∀ d, IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d)))

include hz hfin in
/-- At a vertex `y` under which the base change of `z` has a strongly initial vertex, the value of
an extension is a right adjoint of transport applied to the value at the end of that vertex. -/
theorem exists_value_extension (y : K _⦋0⦌)
    {w : (pullback z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))) _⦋0⦌} (hw : IsStronglyInitial w)
    {s t : S _⦋0⦌} (hs : v.app _ y = s)
    (ht : v.app _ (z.app _ ((pullback.fst _ _ : pullback z _ ⟶ Z).app _ w)) = t) :
    ∃ f : Edge s t, ∀ {F : fibreQCatAt hq s ⟶ fibreQCatAt hq t}
        {G' : fibreQCatAt hq t ⟶ fibreQCatAt hq s},
      IsAssociatedFunctor q f F.hom → InfinityCat.Adjunction F G' →
        AreNaturallyEquivalent (G.hom ≫ valueIn v q y hs)
          (valueIn (z ≫ v) q ((pullback.fst _ _ : pullback z _ ⟶ Z).app _ w) ht ≫ G'.hom) := by
  let g := altSlice.forget (SSet.const y : Δ[0] ⟶ K)
  have hg : leftFibrations g := altSlice.leftFibrations_forget _
  have := hg.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ K)) :=
    SSet.quasicategory_of_innerFibration g
  have hW : leftFibrations (pullback.snd z g) :=
    show SSet.leftHornInclusions.{u}.rlp (pullback.snd z g) from
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback z g) hz
  have := hW.innerFibration
  have : Quasicategory (pullback z g : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (pullback.snd z g)
  obtain ⟨o, ho, hoy⟩ := exists_isStronglyInitial_slice y
  obtain ⟨f, hf⟩ := exists_areNaturallyEquivalent_extensionValue hq adj hfin hg
    (IsPullback.of_hasPullback z g) ho hw ((congrArg (v.app _) hoy).trans hs) ht
  refine ⟨f, fun {F G'} hF aF => ?_⟩
  have key : ∀ {y' : K _⦋0⦌} (_ : g.app _ o = y') (hs' : v.app _ y' = s),
      AreNaturallyEquivalent (G.hom ≫ valueIn v q y' hs')
        (valueIn (z ≫ v) q ((pullback.fst z g).app _ w) ht ≫ G'.hom) := by
    intro y' e hs'
    subst e
    exact hf hF aF
  exact key hoy hs

include hz hfin in
/-- **Extensions along affine maps preserve colimits** of a shape that the fibres have, when
transports and their right adjoints preserve them. -/
theorem preservesColimitsOfShape_extension
    (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (hright : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ (F : fibreQCatAt hq s ⟶ fibreQCatAt hq t)
      (G' : fibreQCatAt hq t ⟶ fibreQCatAt hq s), IsAssociatedFunctor q f F.hom ∧
        Nonempty (InfinityCat.Adjunction F G') ∧ PreservesColimitsOfShape L G'.hom)
    (haff : ∀ y : K _⦋0⦌, ∃ w : (pullback z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))) _⦋0⦌,
      IsStronglyInitial w) :
    PreservesColimitsOfShape L G.hom := by
  intro h x hh
  refine (isColimitCocone_sectionsOver_iff hq hcol hF (ι₁_comp_comp_eq_const _ hh.1)).2 fun c => ?_
  obtain ⟨w, hw⟩ := haff c
  obtain ⟨f, hf⟩ := exists_value_extension hq adj hz hfin c hw rfl rfl
  obtain ⟨F, G', hFf, ⟨aF⟩, hG'⟩ := hright f
  let c' := (pullback.fst z (altSlice.forget (SSet.const c : Δ[0] ⟶ K))).app _ w
  have hval : PreservesColimitsOfShape L
      (valueIn (z ≫ v) q c' (rfl : (z ≫ v).app _ c' = _) ≫ G'.hom) := fun h' x' hh' => by
    have h₁ := (isColimitCocone_sectionsOver_iff hq hcol hF hh'.1).1 hh' c'
    exact (congrArg (IsColimitCocone · _) (Category.assoc h' _ _)).mp (hG' _ _ h₁)
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := G ≫ (ObjectProperty.homMk (valueIn v q c rfl) :
      sectionsQCat hq v ⟶ fibreQCatAt hq (v.app _ c)))
    (g := (ObjectProperty.homMk (valueIn (z ≫ v) q c' rfl) :
      sectionsQCat hq (z ≫ v) ⟶ fibreQCatAt hq _) ≫ G') (hf hFf aF)
  have key := TwoCells.preservesColimitsOfShape_of_iso i.symm (hcol _) hval h x hh
  rw [Category.assoc]
  exact key

end InfinityCat.LocalComma
