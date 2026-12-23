import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Extension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EquivalenceCancel
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit

/-!
# Filtered colimits in products and along equivalences

Filtered colimits in a product of infinity-categories that have them are computed componentwise,
and they pass along equivalences.  Exhibiting an Ind-completion is invariant under equivalences of
the source and of the target.

## Main results

* `FurtherTheorems.SmallTensor.preservesFilteredColimits_lift`: maps into a product of two factors.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_fst`,
  `FurtherTheorems.SmallTensor.preservesFilteredColimits_snd`: the projections.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_tensor`: functors of two variables.
* `FurtherTheorems.SmallTensor.isIndCompletion_of_square`: equivalences of source and target.
* `FurtherTheorems.SmallTensor.isIndCompletion_tensorHom`: products of two Ind-completions.
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy PreservesFilteredColimits

namespace FurtherTheorems.SmallTensor

open InfinityCat

attribute [local instance] InfinityCat.quasicategory_tensorObj

variable {K X Y Z : SSet.{u}}

/-- Small filtered colimits in the form of colimit cocones on cylinders. -/
theorem hasFilteredColimits_iff [Quasicategory X] :
    HasFilteredColimits.{w} X ↔ ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} ℵ₀ K → HasColimitsOfShape K X := by
  refine ⟨fun h K hK hfil => h.hasColimitsOfShape hK hfil, fun h K hK hfil p => ?_⟩
  obtain ⟨k, x, rfl, hk⟩ := h K hK hfil p
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ k) k x rfl hk.choose
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, hx])⟩

/-- Small filtered colimits pass along equivalences. -/
theorem hasFilteredColimits_of_isEquivalence {F : X ⟶ Y} (hF : IsEquivalence F)
    (hY : HasFilteredColimits.{w} Y) : HasFilteredColimits.{w} X := by
  obtain ⟨_, _, G, h₁, h₂⟩ := hF
  exact hasFilteredColimits_iff.2 fun K hK hfil =>
    IsEquivalence.hasColimitsOfShape (F := G) ⟨‹_›, ‹_›, F, h₂.symm, h₁.symm⟩
      (hasFilteredColimits_iff.1 hY K hK hfil)

/-- A product of infinity-categories with small filtered colimits has them. -/
theorem hasFilteredColimits_tensor [Quasicategory X] [Quasicategory Y]
    (hX : HasFilteredColimits.{w} X) (hY : HasFilteredColimits.{w} Y) :
    HasFilteredColimits.{w} (X ⊗ Y) :=
  hasFilteredColimits_iff.2 fun K hK hfil p => by
    obtain ⟨a, x, ha, hA⟩ := hX.hasColimitsOfShape hK hfil (p ≫ fst X Y)
    obtain ⟨b, y, hb, hB⟩ := hY.hasColimitsOfShape hK hfil (p ≫ snd X Y)
    exact ⟨lift a b, (x, y), by rw [comp_lift, ha, hb, ← comp_lift, lift_fst_snd, Category.comp_id],
      FoundationalLemmas.isColimitCocone_lift hA hB⟩

/-- A product of any family of infinity-categories with small filtered colimits has them. -/
theorem hasFilteredColimits_pi {ι : Type v} [HasProductsOfShape ι SSet.{u}] {D : ι → SSet.{u}}
    [∀ i, Quasicategory (D i)] (hD : ∀ i, HasFilteredColimits.{w} (D i)) :
    HasFilteredColimits.{w} (∏ᶜ D) :=
  have : Quasicategory (∏ᶜ D) := quasicategory_of_isLimit_fan (productIsProduct D)
  hasFilteredColimits_iff.2 fun K hK hfil p => by
    obtain ⟨k, y, h₀, hk, -⟩ := exists_isColimitCocone_fan (productIsProduct D)
      (fun i => (hD i).hasColimitsOfShape hK hfil) p
    exact ⟨k, y, h₀, hk⟩

/-- The projections of a product of infinity-categories with small filtered colimits preserve
them. -/
theorem preservesFilteredColimits_pi {ι : Type v} [HasProductsOfShape ι SSet.{u}]
    {D : ι → SSet.{u}} [∀ i, Quasicategory (D i)] (hD : ∀ i, HasFilteredColimits.{w} (D i))
    (i : ι) : PreservesFilteredColimits.{w} (Pi.π D i) :=
  have : Quasicategory (∏ᶜ D) := quasicategory_of_isLimit_fan (productIsProduct D)
  preservesFilteredColimits_of_isColimitCocone_comp fun _ hK hfil =>
    preservesColimitsOfShape_fan_proj (productIsProduct D)
      (fun i => (hD i).hasColimitsOfShape hK hfil) i

variable [Quasicategory K] [Quasicategory X] [Quasicategory Y]

/-- A map into a product of two factors preserves small filtered colimits if its components do. -/
theorem preservesFilteredColimits_lift {f : K ⟶ X} {g : K ⟶ Y}
    (hf : PreservesFilteredColimits.{w} f) (hg : PreservesFilteredColimits.{w} g) :
    PreservesFilteredColimits.{w} (lift f g) :=
  preservesFilteredColimits_of_isColimitCocone_comp fun S hS hfil h x hh => by
    rw [comp_lift]
    exact FoundationalLemmas.isColimitCocone_lift (hf.isColimitCocone_comp hS hfil hh)
      (hg.isColimitCocone_comp hS hfil hh)

/-- The first projection of a product preserves small filtered colimits. -/
theorem preservesFilteredColimits_fst (hX : HasFilteredColimits.{w} X)
    (hY : HasFilteredColimits.{w} Y) : PreservesFilteredColimits.{w} (fst X Y) :=
  preservesFilteredColimits_of_isColimitCocone_comp fun S hS hfil =>
    preservesColimitsOfShape_of_exists _ fun p => by
      obtain ⟨a, x, ha, hA⟩ := hX.hasColimitsOfShape hS hfil (p ≫ fst X Y)
      obtain ⟨b, y, hb, hB⟩ := hY.hasColimitsOfShape hS hfil (p ≫ snd X Y)
      exact ⟨lift a b, (x, y),
        by rw [comp_lift, ha, hb, ← comp_lift, lift_fst_snd, Category.comp_id],
        FoundationalLemmas.isColimitCocone_lift hA hB, by rw [lift_fst]; exact hA⟩

/-- The second projection of a product preserves small filtered colimits. -/
theorem preservesFilteredColimits_snd (hX : HasFilteredColimits.{w} X)
    (hY : HasFilteredColimits.{w} Y) : PreservesFilteredColimits.{w} (snd X Y) :=
  preservesFilteredColimits_of_isColimitCocone_comp fun S hS hfil =>
    preservesColimitsOfShape_of_exists _ fun p => by
      obtain ⟨a, x, ha, hA⟩ := hX.hasColimitsOfShape hS hfil (p ≫ fst X Y)
      obtain ⟨b, y, hb, hB⟩ := hY.hasColimitsOfShape hS hfil (p ≫ snd X Y)
      exact ⟨lift a b, (x, y),
        by rw [comp_lift, ha, hb, ← comp_lift, lift_fst_snd, Category.comp_id],
        FoundationalLemmas.isColimitCocone_lift hA hB, by rw [lift_snd]; exact hB⟩

/-- A functor preserves small filtered colimits if it does so after an equivalence. -/
theorem preservesFilteredColimits_of_comp_isEquivalence {f : K ⟶ X} {e : X ⟶ Y}
    (he : IsEquivalence e) (h : PreservesFilteredColimits.{w} (f ≫ e)) :
    PreservesFilteredColimits.{w} f := by
  obtain ⟨-, -, g, h₁, h₂⟩ := he
  have hg : IsEquivalence g := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  refine (h.comp_preserves hg.preservesFilteredColimits).of_areNaturallyEquivalent ?_
  simpa only [Category.assoc, Category.comp_id] using (h₁.comp_left f).symm

/-- A functor of two variables that preserves small colimits in each of them preserves small
filtered colimits. -/
theorem preservesFilteredColimits_tensor [Quasicategory Z] (hX : HasFilteredColimits.{w} X)
    (hY : HasFilteredColimits.{w} Y) (hZ : HasFilteredColimits.{w} Z) {H : X ⊗ Y ⟶ Z}
    (hH : PreservesColimitsInEachVariable.{w} H) : PreservesFilteredColimits.{w} H :=
  preservesFilteredColimits_of_isColimitCocone_comp fun S hS hfil =>
    (FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted
      (isSifted_of_isCardinalFiltered isRegular_aleph0 hfil) (hX.hasColimitsOfShape hS hfil)
      (hY.hasColimitsOfShape hS hfil) (hZ.hasColimitsOfShape hS hfil) H).2
      ⟨fun y => (preservesSmallColimits_iff _).1 (hH.1 y) S hS,
        fun x => (preservesSmallColimits_iff _).1 (hH.2 x) S hS⟩

section IndCompletion

variable {C C' D D' : SSet.{u}}

/-- Exhibiting an Ind-completion is invariant under natural equivalence. -/
theorem isIndCompletion_of_areNaturallyEquivalent {f g : C ⟶ D} (hf : IsIndCompletion.{w} f)
    (h : AreNaturallyEquivalent f g) : IsIndCompletion.{w} g := by
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := hf
  have hv : ∀ a, D.VertexIso (g.app _ a) (f.app _ a) :=
    vertexIso_app_of_areNaturallyEquivalent h.symm
  have hf : InfinityCat.IsFullyFaithful f := hff.toInfinityCat
  exact ⟨inferInstance, inferInstance, hcol, (hf.of_areNaturallyEquivalent h).toQuasicategory,
    fun a => isCardinalCompact_of_vertexIso (hv a) (hcpt a), fun P hP hcl =>
      hgen P (fun a => of_vertexIso_of_closed hcl (hv a) (hP a)) hcl⟩

/-- A functor that corresponds, under equivalences of the sources and of the targets, to one that
exhibits an Ind-completion exhibits one. -/
theorem isIndCompletion_of_square {i : C ⟶ D} {i' : C' ⟶ D'} {e : C ⟶ C'} {e' : D ⟶ D'}
    (hi : IsIndCompletion.{w} i') (he : IsEquivalence e) (he' : IsEquivalence e')
    (h : AreNaturallyEquivalent (i ≫ e') (e ≫ i')) : IsIndCompletion.{w} i := by
  have := he.1
  have := he'.2.1
  exact (isIndCompletion_of_areNaturallyEquivalent (hi.equivalence_comp he) h.symm
    ).of_comp_isEquivalence he' fun K hK p hfil =>
      hasFilteredColimits_of_isEquivalence he' hi.hasFilteredColimits K hK hfil p

/-- The product of two functors that exhibit Ind-completions exhibits one. -/
theorem isIndCompletion_tensorHom {f : C ⟶ D} {g : C' ⟶ D'} (hf : IsIndCompletion.{w} f)
    (hg : IsIndCompletion.{w} g) : IsIndCompletion.{w} (f ⊗ₘ g) :=
  IsIndCompletion.fan (C := fun j => WalkingPair.casesOn j C C')
    (D := fun j => WalkingPair.casesOn j D D')
    (f := fun j => WalkingPair.rec (motive := fun j =>
      (WalkingPair.casesOn j C C' : SSet.{u}) ⟶ WalkingPair.casesOn j D D') f g j)
    (tensorProductIsBinaryProduct C C') (tensorProductIsBinaryProduct D D')
    (by rintro (_ | _); exacts [hf, hg])
    (by rintro (_ | _); exacts [tensorHom_fst _ _, tensorHom_snd _ _])

end IndCompletion

end FurtherTheorems.SmallTensor
