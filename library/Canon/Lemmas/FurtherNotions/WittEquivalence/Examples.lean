import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherNotions.WittEquivalence.GradedSpaces
import Canon.Lemmas.FurtherNotions.WittEquivalence.Identity

/-!
# Examples of Witt equivalences

Let `B` be a braided multifusion category that is nondegenerate over `E`.  Then `B` is a Witt
equivalence from itself to itself.  If `B` is the Drinfeld centre of a multifusion category `C`,
then `C` is a Witt equivalence from `B` to `E`.

Over vector spaces the nondegenerate categories are the fusion categories with trivial Müger
centre.

## Main results

* `TensorCat.IsNondegenerateOver.isWittEquivalenceOver_self`: the identity Witt equivalence.
* `TensorCat.isWittEquivalenceOver_centre`: the Witt equivalence of a centre.
* `TensorCat.isNondegenerateOver_iff_hasTrivialMugerCenter`: nondegeneracy over vector spaces.
* `TensorCat.VecG.isWittEquivalenceOver_centre`: graded vector spaces as a Witt equivalence.
* `TensorCat.VecG.not_isWittEquivalenceOver`: they are none between vector spaces.
-/

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

section General

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {B : Type u₁} [Category.{v₁} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B]

/-- **The identity Witt equivalence.**  A braided multifusion category that is nondegenerate over
`E` is a Witt equivalence over `E` from itself to itself, for the action on the one side by the
braiding and on the other by the inverse braiding. -/
theorem IsNondegenerateOver.isWittEquivalenceOver_self {e : E ⥤ B} [e.Braided]
    (h : IsNondegenerateOver k e) :
    IsWittEquivalenceOver k e e (DrinfeldCenter.ofBraided B) (DrinfeldCenter.ofReverseBraided B)
      (selfIso h.essImage_eq) where
  isMultifusion := h.isMultifusion
  linear_left := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  linear_right := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  braided_right := DrinfeldCenter.μ_comp_map_braiding_ofReverseBraided
  centralize := DrinfeldCenter.centralize_ofBraided_ofReverseBraided
  isMonoidal := isMonoidal_selfIso h.essImage_eq
  fullyFaithful := by
    have := DrinfeldCenter.faithful_ofBraided (C := B)
    have := DrinfeldCenter.full_ofBraided (C := B)
    have := h.fullyFaithful.1
    have := h.fullyFaithful.2
    exact ⟨inferInstance, inferInstance⟩
  essImage_eq := essImage_comp_ofBraided h.essImage_eq

/-- **The Witt equivalence of a centre.**  Let the Drinfeld centre of a multifusion category `C` be
nondegenerate over `E`.  Then `C` is a Witt equivalence over `E` from its centre to `E`. -/
theorem isWittEquivalenceOver_centre {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (hC : IsMultifusion k C)
    (e : E ⥤ DrinfeldCenter C) [e.Braided] (h : IsNondegenerateOver k e) :
    IsWittEquivalenceOver k e (𝟭 E) (𝟭 (DrinfeldCenter C)) e
      (e.leftUnitor ≪≫ e.rightUnitor.symm) where
  isMultifusion := hC
  linear_left := ⟨inferInstance, inferInstance⟩
  linear_right := by
    have := h.linear.1
    have := h.linear.2
    exact ⟨inferInstance, inferInstance⟩
  braided_right := by
    have := h.fullyFaithful.2
    exact braided_reverse_of_essImage_eq h.essImage_eq
  centralize a b := (centralize_of_essImage_eq h.essImage_eq b a).symm
  isMonoidal := by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  fullyFaithful := h.fullyFaithful
  essImage_eq := by
    have : (𝟭 (DrinfeldCenter C)).essImage = ⊤ := by
      ext X
      exact ⟨fun _ => trivial, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩
    rw [this, top_sup_eq]
    exact h.essImage_eq

/-- **Nondegenerate over vector spaces.**  Let every object of the fusion category `E` be a finite
direct sum of copies of the unit.  Then a category with a linear braided functor from `E` is
nondegenerate over `E` exactly when it is fusion with trivial Müger centre. -/
theorem isNondegenerateOver_iff_hasTrivialMugerCenter [IsFusion k E]
    (hE : ∀ X : E, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ E),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (e : E ⥤ B) [e.Braided] [e.Additive]
    [e.Linear k] : IsNondegenerateOver k e ↔ IsFusion k B ∧ HasTrivialMugerCenter B := by
  have : HasFiniteBiproducts E := IsLocallyFinite.hasFiniteBiproducts k E
  constructor
  · intro h
    have : MonoidalPreadditive B := h.isMultifusion.monoidalPreadditiveB
    have := h.fullyFaithful.1
    have := h.fullyFaithful.2
    exact ⟨isFusion_of_fullyFaithful k h.isMultifusion e,
      (essImage_eq_mugerCenter_iff hE e).mp h.essImage_eq⟩
  · rintro ⟨hB, hm⟩
    have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB k
    have := IsFusion.simple_unit k B
    exact ⟨hB.toIsMultifusion, ⟨inferInstance, inferInstance⟩, ⟨full_of_unit_sum k hE e,
      faithful_of_isFusion k e (id_nonzero _)⟩, (essImage_eq_mugerCenter_iff hE e).mpr hm⟩

end General

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces are nondegenerate over vector spaces exactly when the pairing of degrees by
the double braiding is nondegenerate. -/
theorem isNondegenerateOver_trivialInclusion_iff [Finite G] :
    IsNondegenerateOver k (trivialInclusion ζ) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [isNondegenerateOver_iff_hasTrivialMugerCenter exists_unit_sum, hasTrivialMugerCenter_iff]
  exact and_iff_right isFusion

/-- **Graded vector spaces as a Witt equivalence.**  If the order of the finite abelian group `G` is
invertible, then the vector spaces graded by `G` are a Witt equivalence over vector spaces from
their Drinfeld centre, which is nondegenerate, to vector spaces. -/
theorem isWittEquivalenceOver_centre [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    IsNondegenerateOver k (trivialInclusion ζ ⋙ DrinfeldCenter.ofBraided _) ∧
      IsWittEquivalenceOver k (trivialInclusion ζ ⋙ DrinfeldCenter.ofBraided _) (𝟭 (Trivial k))
        (𝟭 _) (trivialInclusion ζ ⋙ DrinfeldCenter.ofBraided _)
        ((Functor.leftUnitor _) ≪≫ (Functor.rightUnitor _).symm) := by
  have := DrinfeldCenter.additive_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have := DrinfeldCenter.linear_ofBraided (C := VecG k (mulAbelianCocycles₃.toCocycle ζ)) k
  have h : IsNondegenerateOver k (trivialInclusion ζ ⋙
      DrinfeldCenter.ofBraided (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
    (isNondegenerateOver_iff_hasTrivialMugerCenter exists_unit_sum _).mpr
      ⟨isFusion_drinfeldCenter hG, hasTrivialMugerCenter_drinfeldCenter ζ⟩
  exact ⟨h, TensorCat.isWittEquivalenceOver_centre isFusion.toIsMultifusion _ h⟩

/-- **Graded vector spaces are no Witt equivalence between vector spaces.**  For a group with more
than one element, the objects of the Drinfeld centre of `Vec_G` that centralise the actions of
vector spaces from both sides are not all sums of copies of the unit. -/
theorem not_isWittEquivalenceOver [Nontrivial G]
    (L : Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) [L.Braided]
    (R : Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) [R.Monoidal]
    (α : 𝟭 (Trivial k) ⋙ R ≅ 𝟭 (Trivial k) ⋙ L) :
    ¬ IsWittEquivalenceOver k (𝟭 (Trivial k)) (𝟭 (Trivial k)) L R α := by
  intro h
  have hadd {F : Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))}
      (hF : (F ⋙ DrinfeldCenter.forget _).Additive) : F.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (hF.map_add (f := f) (g := g))⟩
  have := hadd h.linear_left.1
  have := hadd h.linear_right.1
  have hs {F : Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))}
      [F.Monoidal] [F.Additive] {Y} (hY : F.essImage Y) (X) : Centralize X Y :=
    (mugerCenter_of_unit_sum ((essImage_iff_unit_sum exists_unit_sum F Y).mp hY) X trivial).symm
  obtain ⟨Y, hY⟩ := exists_not_essImage ζ (𝟭 (Trivial k) ⋙ L)
  refine hY ?_
  rw [h.essImage_eq]
  rintro Z (hZ | hZ)
  · exact hs hZ Y
  · exact hs hZ Y

end VecG

end TensorCat
