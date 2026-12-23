import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FurtherNotions.WittEquivalence.Examples
import Canon.Lemmas.TensorCat.CentralizerNondegenerate

/-!
# The commutant of the base in a Witt equivalence

Let a fusion category over an algebraically closed field of characteristic zero be a Witt
equivalence over `E` from `A` to `B`.  By the double centraliser theorem the objects of its Drinfeld
centre that centralise `E` are the summands of the products of an object from `A` and one from `B`.
So the functor from the product of `A` and the reverse of `B` over `E` to the centraliser of `E` is
dominant.

See more: Décoppet, Huston, Johnson-Freyd, Nikshych, Penneys, Plavnik, Reutter, Yu, *The
classification of fusion 2-categories*.

## Main definitions and results

* `TensorCat.productSummands L R`: the summands of products of two images.
* `TensorCat.IsWittEquivalenceOver.centralizer_essImage`
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.Monoidal

section Products

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (L : A ⥤ D) (R : B ⥤ D)

/-- The summands of products of an object in the image of `L` and one in the image of `R`. -/
def productSummands : ObjectProperty D := fun X =>
  ∃ a b, Nonempty (Retract X (L.obj a ⊗ R.obj b))

/-- The images of two functors that reach the unit are summands of such products. -/
theorem essImage_sup_le_productSummands [L.Monoidal] [R.Monoidal] :
    L.essImage ⊔ R.essImage ≤ productSummands L R := by
  rintro X (⟨a, ⟨i⟩⟩ | ⟨b, ⟨i⟩⟩)
  · exact ⟨a, 𝟙_ B, ⟨(i.symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (εIso R)).retract⟩⟩
  · exact ⟨𝟙_ A, b, ⟨(i.symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (εIso L) _).retract⟩⟩

/-- The summands of such products form a thick monoidal class. -/
theorem isThickMonoidal_productSummands [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D]
    [Preadditive A] [HasBinaryBiproducts A] [Preadditive B] [HasBinaryBiproducts B] [L.Monoidal]
    [L.Additive] [R.Monoidal] [R.Additive] : IsThickMonoidal (productSummands L R) where
  prop_unit := ⟨𝟙_ A, 𝟙_ B, ⟨((λ_ (𝟙_ D)).symm ≪≫ (εIso L ⊗ᵢ εIso R)).retract⟩⟩
  prop_tensor := by
    rintro X X' ⟨a, b, ⟨r⟩⟩ ⟨a', b', ⟨r'⟩⟩
    refine ⟨a ⊗ a', b ⊗ b', ⟨Retract.trans ?_ (Iso.retract
      ⟨tensorμ (L.obj a) (R.obj b) (L.obj a') (R.obj b') ≫ ((μIso L a a').hom ⊗ₘ (μIso R b b').hom),
        ((μIso L a a').inv ⊗ₘ (μIso R b b').inv) ≫ tensorδ _ _ _ _, ?_, ?_⟩)⟩⟩
    · exact ⟨r.i ⊗ₘ r'.i, r.r ⊗ₘ r'.r, by
        rw [tensorHom_comp_tensorHom, r.retract, r'.retract, id_tensorHom_id]⟩
    · simp
    · simp
  of_retract := fun r ⟨a, b, ⟨r'⟩⟩ => ⟨a, b, ⟨r.trans r'⟩⟩
  prop_biprod := by
    rintro X Y c hc ⟨a, b, ⟨r⟩⟩ ⟨a', b', ⟨r'⟩⟩
    refine ⟨a ⊞ a', b ⊞ b', ⟨⟨c.fst ≫ r.i ≫ (L.map biprod.inl ⊗ₘ R.map biprod.inl) +
      c.snd ≫ r'.i ≫ (L.map biprod.inr ⊗ₘ R.map biprod.inr),
      (L.map biprod.fst ⊗ₘ R.map biprod.fst) ≫ r.r ≫ c.inl +
        (L.map biprod.snd ⊗ₘ R.map biprod.snd) ≫ r'.r ≫ c.inr, ?_⟩⟩⟩
    have h₀ {a a' : A} {b b' : B} (f : b ⟶ b') :
        L.map (0 : a ⟶ a') ⊗ₘ R.map f = 0 := by simp
    have ha := r.retract_assoc c.inl
    have hb := r'.retract_assoc c.inr
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, biprod.inl_fst, biprod.inl_snd,
      biprod.inr_fst, biprod.inr_snd, h₀, zero_comp, comp_zero, add_zero, zero_add,
      CategoryTheory.Functor.map_id, id_tensorHom_id, Category.id_comp, ha, hb]
    exact IsBilimit.binary_total hc

end Products

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [MonoidalCategory E] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u₃} [Category.{v₃} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {eA : E ⥤ A} [eA.Monoidal] {eB : E ⥤ B}
  [eB.Monoidal] {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- **What centralises `E` in a Witt equivalence**: the summands of the products of an object from
`A` and one from `B`. -/
theorem IsWittEquivalenceOver.centralizer_essImage (h : IsWittEquivalenceOver k eA eB L R α)
    (hC : IsFusion k C) (hA : IsMultifusion k A) (hB : IsMultifusion k B) :
    centralizer (eA ⋙ L).essImage = productSummands L R := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter C)
  have : Simple (𝟙_ (DrinfeldCenter C)) := IsFusion.simple_unit k _
  have hZM : HasTrivialMugerCenter (DrinfeldCenter C) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hC
  have : L.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_left.1.map_add (f := f) (g := g))⟩
  have : R.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_right.1.map_add (f := f) (g := g))⟩
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have := hasBinaryBiproducts_of_finite_biproducts A
  have := hasBinaryBiproducts_of_finite_biproducts B
  have := isThickMonoidal_productSummands L R
  rw [h.essImage_eq, ← centralizer_eq_of_le_of_le (essImage_sup_le_productSummands L R) ?_]
  · exact centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit k
      ((hasTrivialMugerCenter_iff_forall_simple k).1 hZM) _
  · rintro X ⟨a, b, ⟨r⟩⟩ Y hY
    exact ((hY _ (Or.inl (L.obj_mem_essImage a))).symm.tensor_left
      (hY _ (Or.inr (R.obj_mem_essImage b))).symm).of_retract r

end TensorCat
