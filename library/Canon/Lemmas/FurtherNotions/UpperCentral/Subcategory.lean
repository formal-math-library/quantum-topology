/-
The upper central series of a tensor Serre subcategory.
-/
import Canon.Lemmas.FurtherNotions.UpperCentral.Functor

/-!
# The upper central series of a tensor Serre subcategory

Let `I : D ⥤ C` be a fully faithful exact monoidal functor between abelian monoidal categories with
duals whose essential image is a Serre subcategory, such as the inclusion of a tensor Serre
subcategory.

* `FurtherNotions.UpperCentral.isSerreTensorSubcategory_map`: tensor Serre subcategories of `D` are
  tensor Serre subcategories of `C`.
* `FurtherNotions.UpperCentral.nonempty_iso_unit_of_fullyFaithful`: if the unit object is the only
  simple object of a term of the upper central series of `C`, then also of that term for `D`.
* `FurtherNotions.UpperCentral.nonempty_iso_unit_of_tensor_dual_mem`: the converse holds, one term
  later, when the image contains `X ⊗ Xᘁ` for every simple object `X` of `C`.
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D]
  [RightRigidCategory D] [LeftRigidCategory D] (I : D ⥤ C) [I.Monoidal] [I.Full] [I.Faithful]
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]

omit [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C] [MonoidalCategory D]
  [RightRigidCategory D] [LeftRigidCategory D] [I.Monoidal] in
/-- The image of a Serre subcategory under a fully faithful exact functor with Serre subcategory as
essential image is a Serre subcategory. -/
theorem isSerreClass_map (hI : I.essImage.IsSerreClass) (Q : ObjectProperty D)
    [hQ : Q.IsSerreClass] : (Q.map I).IsSerreClass where
  exists_zero := by
    obtain ⟨Z, hZ, hQZ⟩ := Q.exists_prop_of_containsZero
    exact ⟨I.obj Z, I.map_isZero hZ, Q.prop_map_obj I hQZ⟩
  prop_of_mono := by
    rintro Z' Z f _ ⟨X, hX, ⟨e⟩⟩
    obtain ⟨X', ⟨e'⟩⟩ := I.essImage.prop_of_mono f ⟨X, ⟨e⟩⟩
    have : Mono (I.map (I.preimage (e'.hom ≫ f ≫ e.inv))) := by
      rw [I.map_preimage]
      infer_instance
    have : Mono (I.preimage (e'.hom ≫ f ≫ e.inv)) := I.mono_of_mono_map this
    exact ⟨X', Q.prop_of_mono (I.preimage (e'.hom ≫ f ≫ e.inv)) hX, ⟨e'⟩⟩
  prop_of_epi := by
    rintro Z Z' f _ ⟨X, hX, ⟨e⟩⟩
    obtain ⟨X', ⟨e'⟩⟩ := I.essImage.prop_of_epi f ⟨X, ⟨e⟩⟩
    have : Epi (I.map (I.preimage (e.hom ≫ f ≫ e'.inv))) := by
      rw [I.map_preimage]
      infer_instance
    have : Epi (I.preimage (e.hom ≫ f ≫ e'.inv)) := I.epi_of_epi_map this
    exact ⟨X', Q.prop_of_epi (I.preimage (e.hom ≫ f ≫ e'.inv)) hX, ⟨e'⟩⟩
  prop_X₂_of_shortExact := by
    rintro S hS ⟨X₁, h₁, ⟨e₁⟩⟩ ⟨X₃, h₃, ⟨e₃⟩⟩
    obtain ⟨X₂, ⟨e₂⟩⟩ := I.essImage.prop_X₂_of_shortExact hS ⟨X₁, ⟨e₁⟩⟩ ⟨X₃, ⟨e₃⟩⟩
    let T : ShortComplex D :=
      { X₁ := X₁, X₂ := X₂, X₃ := X₃
        f := I.preimage (e₁.hom ≫ S.f ≫ e₂.inv)
        g := I.preimage (e₂.hom ≫ S.g ≫ e₃.inv)
        zero := I.map_injective (by simp) }
    have e : T.map I ≅ S := ShortComplex.isoMk e₁ e₂ e₃
      (by
        change e₁.hom ≫ S.f = I.map (I.preimage (e₁.hom ≫ S.f ≫ e₂.inv)) ≫ e₂.hom
        simp)
      (by
        change e₂.hom ≫ S.g = I.map (I.preimage (e₂.hom ≫ S.g ≫ e₃.inv)) ≫ e₃.hom
        simp)
    have hT : (T.map I).ShortExact := ShortComplex.shortExact_of_iso e.symm hS
    have : Mono (I.map T.f) := hT.mono_f
    have : Epi (I.map T.g) := hT.epi_g
    have hT' : T.ShortExact :=
      { exact := (ShortComplex.exact_map_iff_of_faithful T I).1 hT.exact
        mono_f := I.mono_of_mono_map ‹_›
        epi_g := I.epi_of_epi_map ‹_› }
    exact ⟨X₂, Q.prop_X₂_of_shortExact hT' h₁ h₃, ⟨e₂⟩⟩

/-- The image of a tensor Serre subcategory under a fully faithful exact monoidal functor with Serre
subcategory as essential image is a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_map (hI : I.essImage.IsSerreClass) {Q : ObjectProperty D}
    (hQ : Q.IsSerreTensorSubcategory) : (Q.map I).IsSerreTensorSubcategory := by
  have := hQ.1
  have := hQ.2.1
  refine ⟨isSerreClass_map I hI Q, ?_, ?_⟩
  · exact
      { prop_unit := ⟨𝟙_ D, Q.prop_unit, ⟨(Functor.Monoidal.εIso I).symm⟩⟩
        prop_tensor := by
          rintro X Y ⟨X', hX, ⟨e⟩⟩ ⟨Y', hY, ⟨e'⟩⟩
          exact ⟨X' ⊗ Y', Q.prop_tensor hX hY,
            ⟨(Functor.Monoidal.μIso I X' Y').symm ≪≫ (e ⊗ᵢ e')⟩⟩ }
  · rintro X ⟨X', hX, ⟨e⟩⟩
    constructor
    · have : ExactPairing (I.obj X') (I.obj X'ᘁ) := Functor.Monoidal.mapExactPairing I X' X'ᘁ
      have : ExactPairing X (I.obj X'ᘁ) := exactPairingCongrLeft e.symm
      exact ⟨X'ᘁ, (hQ.2.2 X' hX).1, ⟨rightDualIso this inferInstance⟩⟩
    · have : ExactPairing (I.obj (ᘁX')) (I.obj X') := Functor.Monoidal.mapExactPairing I (ᘁX') X'
      have : ExactPairing (I.obj (ᘁX')) X := exactPairingCongrRight e.symm
      exact ⟨ᘁX', (hQ.2.2 X' hX).2, ⟨leftDualIso this inferInstance⟩⟩

omit [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C] [MonoidalCategory D]
  [RightRigidCategory D] [LeftRigidCategory D] [I.Monoidal] [PreservesFiniteColimits I] in
/-- A fully faithful exact functor with Serre subcategory as essential image sends simple objects to
simple objects. -/
theorem simple_obj_of_isSerreClass (hI : I.essImage.IsSerreClass) (X : D) (hX : Simple X) :
    Simple (I.obj X) where
  mono_isIso_iff_nonzero {Z} f _ := by
    obtain ⟨X', ⟨e⟩⟩ := I.essImage.prop_of_mono f (I.obj_mem_essImage X)
    have h1 : I.map (I.preimage (e.hom ≫ f)) = e.hom ≫ f := I.map_preimage _
    have : Mono (I.map (I.preimage (e.hom ≫ f))) := by
      rw [h1]
      infer_instance
    have : Mono (I.preimage (e.hom ≫ f)) := I.mono_of_mono_map this
    have h2 := hX.mono_isIso_iff_nonzero (I.preimage (e.hom ≫ f))
    rwa [← isIso_iff_of_reflects_iso _ I, h1, isIso_comp_left_iff, ne_eq, ← I.map_eq_zero_iff, h1,
      Preadditive.IsIso.comp_left_eq_zero] at h2

/-- If the image of the functor lies in the term `C⁽ᵐ⁾` of the upper central series of `C`, then the
functor sends the term `D⁽ⁿ⁾` into `C⁽ᵐ⁺ⁿ⁾`. -/
theorem adjointSeries_le_inverseImage_add (hI : I.essImage.IsSerreClass) {m : ℕ}
    (hm : I.essImage ≤ adjointSeries C m) :
    ∀ n : ℕ, adjointSeries D n ≤ (adjointSeries C (m + n)).inverseImage I
  | 0 => fun X _ => hm _ (I.obj_mem_essImage X)
  | n + 1 => fun Y hY => hY _ (isSerreTensorSubcategory_inverseImage I
      (isSerreTensorSubcategory_adjointSeries (m + n + 1))) fun X hX hn => by
    have := (isSerreTensorSubcategory_adjointSeries (C := C) (m + n + 1)).1
    have : ExactPairing (I.obj X) (I.obj Xᘁ) := Functor.Monoidal.mapExactPairing I X Xᘁ
    exact (adjointSeries C (m + n + 1)).prop_of_iso (Functor.Monoidal.μIso I X Xᘁ)
      (adjointSeries_succ_tensor (m + n) (I.obj X) (I.obj Xᘁ) (simple_obj_of_isSerreClass I hI X hX)
        (adjointSeries_le_inverseImage_add hI hm n X hn))

/-- If the image of the functor lies in `C⁽ᵐ⁾` and `C⁽ᵐ⁺ⁿ⁾` is trivial, that is, lies in every
tensor Serre subcategory, then `D⁽ⁿ⁾` is trivial. -/
theorem adjointSeries_le_of_le (hI : I.essImage.IsSerreClass) {m : ℕ}
    (hm : I.essImage ≤ adjointSeries C m) {n : ℕ}
    (h : ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → adjointSeries C (m + n) ≤ Q)
    (Q : ObjectProperty D) (hQ : Q.IsSerreTensorSubcategory) : adjointSeries D n ≤ Q := by
  intro X hX
  have := hQ.1
  obtain ⟨X', hX', ⟨e⟩⟩ := h _ (isSerreTensorSubcategory_map I hI hQ) _
    (adjointSeries_le_inverseImage_add I hI hm n X hX)
  exact Q.prop_of_iso (I.preimageIso e) hX'

/-- If the unit object is the only simple object of the `n`-th term of the upper central series of
`C`, then the same holds for every tensor Serre subcategory of `C`. -/
theorem nonempty_iso_unit_of_fullyFaithful (hI : I.essImage.IsSerreClass) {n : ℕ}
    (h : ∀ X : C, Simple X → adjointSeries C n X → Nonempty (X ≅ 𝟙_ C)) (X : D) (hX : Simple X)
    (hn : adjointSeries D n X) : Nonempty (X ≅ 𝟙_ D) :=
  (h _ (simple_obj_of_isSerreClass I hI X hX) (adjointSeries_le_inverseImage I
    (simple_obj_of_isSerreClass I hI) n X hn)).map
      fun e => I.preimageIso (e ≪≫ Functor.Monoidal.εIso I)

/-- If the image of the functor contains `X ⊗ Xᘁ` for every simple object `X` of `C`, then the term
`C⁽ⁿ⁺¹⁾` of the upper central series of `C` lies in the image of the term `D⁽ⁿ⁾`. -/
theorem adjointSeries_succ_le_map (hI : I.essImage.IsSerreClass)
    (h : ∀ X : C, Simple X → I.essImage (X ⊗ Xᘁ)) :
    ∀ n : ℕ, adjointSeries C (n + 1) ≤ (adjointSeries D n).map I
  | 0 => fun Y hY => hY _ (isSerreTensorSubcategory_map I hI
      (isSerreTensorSubcategory_adjointSeries 0)) fun X hX _ => by
    obtain ⟨Z, ⟨e⟩⟩ := h X hX
    exact ⟨Z, trivial, ⟨e⟩⟩
  | n + 1 => fun Y hY => hY _ (isSerreTensorSubcategory_map I hI
      (isSerreTensorSubcategory_adjointSeries (n + 1))) fun X hX hn => by
    obtain ⟨X', hX', ⟨e⟩⟩ := adjointSeries_succ_le_map hI h n X hn
    have : Simple (I.obj X') := Simple.of_iso e
    have : ExactPairing (I.obj X') (I.obj X'ᘁ) := Functor.Monoidal.mapExactPairing I X' X'ᘁ
    have : ExactPairing X (I.obj X'ᘁ) := exactPairingCongrLeft e.symm
    exact ⟨X' ⊗ X'ᘁ, adjointSeries_succ_tensor n X' X'ᘁ (I.simple_of_simple_obj X') hX',
      ⟨(Functor.Monoidal.μIso I X' X'ᘁ).symm ≪≫ (e ⊗ᵢ rightDualIso this inferInstance)⟩⟩

/-- Let the image of the functor contain `X ⊗ Xᘁ` for every simple object `X` of `C`. If the unit
object is the only simple object of the term `D⁽ⁿ⁾`, then it is the only one of `C⁽ⁿ⁺¹⁾`. -/
theorem nonempty_iso_unit_of_tensor_dual_mem (hI : I.essImage.IsSerreClass)
    (h : ∀ X : C, Simple X → I.essImage (X ⊗ Xᘁ)) {n : ℕ}
    (hD : ∀ X : D, Simple X → adjointSeries D n X → Nonempty (X ≅ 𝟙_ D)) (Y : C) (hY : Simple Y)
    (hn : adjointSeries C (n + 1) Y) : Nonempty (Y ≅ 𝟙_ C) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := adjointSeries_succ_le_map I hI h n Y hn
  have : Simple (I.obj X) := Simple.of_iso e
  obtain ⟨f⟩ := hD X (I.simple_of_simple_obj X) hX
  exact ⟨e.symm ≪≫ I.mapIso f ≪≫ (Functor.Monoidal.εIso I).symm⟩

end FurtherNotions.UpperCentral
