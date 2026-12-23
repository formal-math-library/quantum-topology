/-
The algebras of one region as labels of its surfaces.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.RTDefect.FoldedCategory
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central

/-!
# The algebras `A ⊠ 𝟙` and the unit as labels of surfaces

An algebra `A` of a category `C` gives the algebra `A ⊠ 𝟙` of a folded category `C ⊠ D^rev`.  When
the unit of `D` has only scalar endomorphisms, it determines `A` up to an isomorphism of Frobenius
algebras.

## Main results

* `FurtherTheory.RTDefect.pairing`: the functor `(X, Y) ↦ X ⊠ Y`.
* `FurtherTheory.RTDefect.sideAlgebra`, `FurtherTheory.RTDefect.unitAlgebra`: the two labels.
* `FurtherTheory.RTDefect.exists_iso_of_sideAlgebra_eq`: the first determines its algebra.
* `FurtherTheory.RTDefect.exists_iso_of_sideAlgebra_eq_unitAlgebra`: only the unit gives the second.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj DefectTQFT
open scoped TensorProduct CategoryTheory.Obj

noncomputable section

universe v v' w u u'

namespace FurtherTheory.RTDefect

attribute [local instance] PrTensor.sectLMonoidal FrobeniusObj.map Functor.obj.instComonObj
  FrobeniusObj.instTensorUnit

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- An isomorphism of Frobenius algebras between the images of two algebras under a monoidal functor
that is bijective on morphisms comes from one between the algebras. -/
theorem exists_iso_of_map_iso (hb : ∀ X Y : C, Function.Bijective fun f : X ⟶ Y => F.map f)
    {A B : C} [FrobeniusObj A] [FrobeniusObj B] (φ : F.obj A ≅ F.obj B) [IsFrobeniusHom φ.hom] :
    ∃ e : A ≅ B, IsFrobeniusHom e.hom := by
  obtain ⟨f, hf⟩ := (hb A B).2 φ.hom
  obtain ⟨g, hg⟩ := (hb B A).2 φ.inv
  dsimp only at hf hg
  have h₁ : η[A] ≫ f = η[B] := (hb _ _).1 <| by
    have h := IsMonHom.one_hom φ.hom
    rw [← hf] at h
    simpa only [Functor.obj.η_def, Category.assoc, cancel_epi, ← Functor.map_comp] using h
  have h₂ : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[B] := (hb _ _).1 <| by
    have h := IsMonHom.mul_hom φ.hom
    rw [← hf] at h
    simpa only [Functor.obj.μ_def, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
      cancel_epi, ← Functor.map_comp] using h
  have h₃ : f ≫ ε[B] = ε[A] := (hb _ _).1 <| by
    have h := IsComonHom.hom_counit φ.hom
    rw [← hf] at h
    simpa only [Functor.obj.ε_def, ← Category.assoc, cancel_mono, ← Functor.map_comp] using h
  have h₄ : f ≫ Δ[B] = Δ[A] ≫ (f ⊗ₘ f) := (hb _ _).1 <| by
    have h := IsComonHom.hom_comul φ.hom
    rw [← hf] at h
    simpa only [Functor.obj.Δ_def, Category.assoc, Functor.OplaxMonoidal.δ_natural,
      ← Functor.map_comp_assoc, cancel_mono] using h
  exact ⟨⟨f, g, (hb _ _).1 (by simp [hf, hg]), (hb _ _).1 (by simp [hf, hg])⟩,
    { one_hom := h₁, mul_hom := h₂, hom_counit := h₃, hom_comul := h₄ }⟩

open Functor.LaxMonoidal in
/-- The comparison of units of a monoidal functor is an isomorphism of Frobenius algebras. -/
theorem isFrobeniusHom_unitIso : IsFrobeniusHom (Functor.Monoidal.εIso F).hom where
  one_hom := by simp [Functor.obj.η_def]
  mul_hom := by
    simp only [Functor.Monoidal.εIso_hom, Functor.obj.μ_def, mul_def, tensorHom_def']
    simp
  hom_counit := by simp [Functor.obj.ε_def]
  hom_comul := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C))]
    simp only [Functor.Monoidal.εIso_hom, Functor.obj.Δ_def, tensorHom_def, Category.assoc]
    simp [unitors_inv_equal]

end Functors

/-- The unit of a linear ribbon category, as a Δ-separable symmetric Frobenius algebra. -/
def unitAlgebra {k : Type u} [CommRing k] (E : LinearRibbonCat.{v, w} k) :
    SymmetricFrobeniusAlgebra E.Obj where
  obj := 𝟙_ E.Obj
  isDeltaSeparableSymmetric := DefectTQFT.RTDefect.isDeltaSeparableSymmetric_tensorUnit E.isRibbon.1

/-- Equal algebras are isomorphic. -/
theorem exists_iso_of_eq {k : Type u} [CommRing k] {E : LinearRibbonCat.{v, w} k}
    {A B : SymmetricFrobeniusAlgebra E.Obj} (h : A = B) :
    ∃ φ : A.obj ≅ B.obj, IsFrobeniusHom φ.hom := by
  subst h
  exact ⟨Iso.refl _, IsFrobeniusHom.id⟩

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : IsRibbon θ) (h' : IsRibbon θ')

/-- The functor `(X, Y) ↦ X ⊠ Y` into the folded category. -/
def pairing : C × RevBraided D ⥤ (foldedCategory k h h').Obj :=
  DeligneProduct.box k C (RevBraided D)

instance pairingMonoidal : (pairing (k := k) h h').Monoidal :=
  DeligneProduct.boxMonoidal k C (RevBraided D)

/-- The folded category is the Deligne product of the first side and the reverse of the second. -/
theorem isDeligneProduct_pairing : IsDeligneProduct k (pairing (k := k) h h') :=
  DeligneProduct.isDeligneProduct_box k C (RevBraided D)

/-- The folded category has the product braiding. -/
theorem isProdBraided_pairing : IsProdBraided (pairing (k := k) h h') :=
  DeligneProduct.isProdBraided_box k C (RevBraided D)

/-- The folded category has the product twist. -/
theorem isProdTwist_pairing :
    IsProdTwist (pairing (k := k) h h') θ (RevBraided.twist θ') (foldedCategory k h h').twist :=
  DefectTQFT.RTDefect.isProdTwist_pairTwist θ θ'

/-- The functor `X ↦ X ⊠ 𝟙` of the first side into the folded category. -/
abbrev leftInclusion : C ⥤ (foldedCategory k h h').Obj :=
  Prod.sectL C (𝟙_ (RevBraided D)) ⋙ pairing h h'

instance leftInclusionBraided : (leftInclusion (k := k) h h').Braided where
  braided := PrTensorLemmas.braided_sectL (isProdBraided_pairing h h')

/-- The functor of the first side carries the twist to that of the folded category. -/
theorem leftInclusion_map_twist (X : C) :
    (leftInclusion (k := k) h h').map (θ.hom.app X) =
      (foldedCategory k h h').twist.hom.app ((leftInclusion h h').obj X) := by
  refine Eq.trans ?_ (isProdTwist_pairing h h' X (𝟙_ (RevBraided D))).symm
  have e : (RevBraided.twist θ').hom.app (𝟙_ (RevBraided D)) = 𝟙 _ :=
    (RevBraided.isRibbon_twist_iff.2 h').1.app_unit
  exact congrArg (fun g => (pairing h h').map (Prod.mkHom (θ.hom.app X) g)) e.symm

variable {h h'}

/-- When the unit of the second category has only scalar endomorphisms, the functor of the first
side is bijective on morphisms. -/
theorem bijective_leftInclusion_map (hu : Function.Bijective (algebraMap k (End (𝟙_ D))))
    (X Y : C) : Function.Bijective fun f : X ⟶ Y => (leftInclusion (k := k) h h').map f := by
  obtain ⟨e, he⟩ := (isDeligneProduct_pairing (k := k) h h').exists_homEquiv X Y
    (𝟙_ (RevBraided D)) (𝟙_ (RevBraided D))
  let l : k ≃ₗ[k] (𝟙_ (RevBraided D) ⟶ 𝟙_ (RevBraided D)) :=
    LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ D))) hu
  let m : (X ⟶ Y) ≃ₗ[k]
      ((leftInclusion (k := k) h h').obj X ⟶ (leftInclusion (k := k) h h').obj Y) :=
    ((TensorProduct.rid k (X ⟶ Y)).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl k _) l) ≪≫ₗ e
  have hm : ∀ f, m f = (leftInclusion (k := k) h h').map f := fun f => by
    have h1 : l 1 = 𝟙 (𝟙_ (RevBraided D)) := map_one (algebraMap k (End (𝟙_ D)))
    change e (f ⊗ₜ[k] l 1) = _
    rw [h1, he]
    rfl
  exact (funext hm : (m : (X ⟶ Y) → _) = _) ▸ m.bijective

variable (k h h') in
/-- The algebra `A ⊠ 𝟙` of the folded category. -/
def sideAlgebra (A : C) [FrobeniusObj A]
    (hA : letI := twistPivotal θ h.1; IsDeltaSeparableSymmetric A) :
    SymmetricFrobeniusAlgebra (foldedCategory k h h').Obj where
  obj := (leftInclusion h h').obj A
  isDeltaSeparableSymmetric := IsDeltaSeparableSymmetric.image h.1 (foldedCategory k h h').isRibbon.1
    (leftInclusion h h') (leftInclusion_map_twist h h') hA

/-- The algebra `A ⊠ 𝟙` determines the algebra `A`. -/
theorem exists_iso_of_sideAlgebra_eq (hu : Function.Bijective (algebraMap k (End (𝟙_ D)))) {A B : C}
    [FrobeniusObj A] [FrobeniusObj B]
    {hA : letI := twistPivotal θ h.1; IsDeltaSeparableSymmetric A}
    {hB : letI := twistPivotal θ h.1; IsDeltaSeparableSymmetric B}
    (e : sideAlgebra k h h' A hA = sideAlgebra k h h' B hB) : ∃ φ : A ≅ B, IsFrobeniusHom φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_eq e
  let φ' : (leftInclusion (k := k) h h').obj A ≅ (leftInclusion h h').obj B := φ
  have : IsFrobeniusHom φ'.hom := hφ
  exact exists_iso_of_map_iso _ (bijective_leftInclusion_map hu) φ'

/-- If the algebra `A ⊠ 𝟙` is the unit, then `A` is the unit. -/
theorem exists_iso_of_sideAlgebra_eq_unitAlgebra
    (hu : Function.Bijective (algebraMap k (End (𝟙_ D)))) {A : C} [FrobeniusObj A]
    {hA : letI := twistPivotal θ h.1; IsDeltaSeparableSymmetric A}
    (e : sideAlgebra k h h' A hA = unitAlgebra (foldedCategory k h h')) :
    ∃ φ : A ≅ 𝟙_ C, IsFrobeniusHom φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_eq e
  let φ' : (leftInclusion (k := k) h h').obj A ≅ 𝟙_ _ := φ
  have : IsFrobeniusHom φ'.hom := hφ
  have := isFrobeniusHom_unitIso (leftInclusion (k := k) h h')
  have : IsFrobeniusHom (φ' ≪≫ Functor.Monoidal.εIso (leftInclusion (k := k) h h')).hom :=
    IsFrobeniusHom.comp _ _
  exact exists_iso_of_map_iso _ (bijective_leftInclusion_map hu)
    (φ' ≪≫ Functor.Monoidal.εIso (leftInclusion (k := k) h h'))

end FurtherTheory.RTDefect

end
