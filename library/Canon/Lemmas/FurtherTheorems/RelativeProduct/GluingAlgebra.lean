import Canon.Lemmas.Links3.ModularExtension.GluingAlgebra
import Canon.Lemmas.FurtherTheorems.RelativeProduct.PairingAlgebra

/-!
# Pairing algebras exist and are unique

Let `B` be a braided category with a finite split semisimple family `X i` of objects with right
duals `X' i`, and let `E : B × B ⥤ P` be a monoidal functor, linear in each variable, such that
every morphism between two values of `E` is a sum of values of `E`.  Then `⨁ᵢ E (X' i, X i)` is a
pairing algebra for `E` (`FurtherTheorems.IsPairingAlgebra`) when values of `E` vanish only if one of
the two morphisms does, and every pairing algebra is isomorphic to it when epimorphisms of `P`
split.

* `FurtherTheorems.IsPairingAlgebra.of_iso`: an algebra isomorphic to a pairing algebra is one.
* `FurtherTheorems.IsPairingAlgebra.of_natIso`: isomorphic functors have the same pairing algebras.
* `FurtherTheorems.IsPairingAlgebra.coendObj`: the algebra `⨁ᵢ E (X' i, X i)` is one.
* `FurtherTheorems.IsPairingAlgebra.exists_iso_coendObj`: every other is isomorphic to it.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor

namespace FurtherTheorems.IsPairingAlgebra

open TensorCat TensorCat.CanonicalAlgebra Published3 Published3.GluingAlgebra

universe w v v' v₁ v₂ u u' u₁ u₂ w'

section Transport

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] {E : B × B ⥤ P} [E.Monoidal]

/-- An algebra that is isomorphic to a pairing algebra is a pairing algebra. -/
theorem of_iso {A A' : P} [MonObj A] [MonObj A'] (h : IsPairingAlgebra E A) (i : A ≅ A')
    [IsMonHom i.hom] : IsPairingAlgebra E A' := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun x y => (φ x y).trans i.homToEquiv, fun a b f => ?_, ?_, fun f g => ?_,
    fun u v h => ?_⟩
  · simp [h1]
  · simp [reassoc_of% h2]
  · have := h3 f g
    simp only [Equiv.trans_apply, Iso.homToEquiv_apply]
    rw [reassoc_of% this, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
  · rw [← cancel_epi i.hom]
    refine h4 _ _ fun x y f => ?_
    have := h x y f
    simpa using this

/-- A pairing algebra for a functor is one for every monoidally isomorphic functor. -/
theorem of_natIso {A : P} [MonObj A] (h : IsPairingAlgebra E A) {E' : B × B ⥤ P} [E'.Monoidal]
    (e : E' ≅ E) [NatTrans.IsMonoidal e.hom] : IsPairingAlgebra E' A := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun x y => (φ x y).trans (e.app (x, y)).symm.homFromEquiv, fun a b f => ?_, ?_,
    fun {x x' y y'} f g => ?_, fun u v h => h4 _ _ fun x y f => ?_⟩
  · change e.hom.app _ ≫ φ _ _ _ = E'.map _ ≫ e.hom.app _ ≫ φ _ _ _
    rw [h1, e.hom.naturality_assoc]
  · change LaxMonoidal.ε E' ≫ e.hom.app _ ≫ φ _ _ _ = _
    rw [← h2, ← NatTrans.IsMonoidal.unit (τ := e.hom), Category.assoc]
  · change LaxMonoidal.μ E' _ _ ≫ e.hom.app ((x, y) ⊗ (x', y')) ≫ φ _ _ _ =
      ((e.hom.app (x, y) ≫ φ x y f) ⊗ₘ (e.hom.app (x', y') ≫ φ x' y' g)) ≫ _
    rw [← tensorHom_comp_tensorHom_assoc, ← h3 f g,
      ← NatTrans.IsMonoidal.tensor_assoc (τ := e.hom)]
  · have := h x y f
    change (e.hom.app _ ≫ φ x y f) ≫ u = (e.hom.app _ ≫ φ x y f) ≫ v at this
    rwa [Category.assoc, Category.assoc, cancel_epi] at this

end Transport

section Unique

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [RightRigidCategory B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P] {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')] (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

variable (hf : ∀ {x x' y y' : B} (g : E.obj (x, y) ⟶ E.obj (x', y')),
    g ∈ AddSubgroup.closure {g | ∃ a b, emap E a b = g})

include hf

/-- The canonical algebra `⨁ᵢ E (X' i, X i)` is a pairing algebra. -/
theorem coendObj
    (hf' : ∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y'), emap E a b = 0 → a = 0 ∨ b = 0) :
    @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ E _ (CanonicalAlgebra.coendObj E X X')
      (CanonicalAlgebra.monObj E X' hE h) :=
  ⟨fun _ _ => Equiv.ofBijective (toCoend E X' h)
    ⟨toCoend_injective X' hE h hf', toCoend_surjective X' hE h hf⟩,
    fun a b f => toCoend_natural X' hE h a b f, ε_comp_toCoend X' hE h,
    fun f g => (toCoend_tensorHom_mul X' hE h f g).symm, fun _ _ h' => coendObj_hom_ext X' hE h h'⟩

include hE

/-- A pairing algebra is isomorphic, as an algebra, to the canonical algebra `⨁ᵢ E (X' i, X i)`. -/
theorem exists_iso_coendObj
    (hP : ∀ {U V : P} (f : U ⟶ V), Epi f → IsSplitEpi f) {A : P} [MonObj A]
    (hA : @IsPairingAlgebra B _ _ (reverseBraiding B) P _ _ E _ A _) :
    ∃ i : CanonicalAlgebra.coendObj E X X' ≅ A, one E X' h ≫ i.hom = MonObj.one ∧
      mul E X' h ≫ i.hom = (i.hom ⊗ₘ i.hom) ≫ MonObj.mul := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := hA
  let ψ : CanonicalAlgebra.coendObj E X X' ⟶ A :=
    ∑ i, prj E X X' i ≫ φ (X' i) (X i) (ε_ (X i) (X' i))
  have hψ {x y : B} (f : x ⊗ y ⟶ 𝟙_ B) : toCoend E X' h f ≫ ψ = φ x y f := by
    have h5 := map_iota_desc X' (𝟭 P) hE h (fun Z Z' _ => φ Z' Z (ε_ Z Z')) (by
      intro Z Z' W W' _ _ g
      change E.map (Prod.mkHom _ _) ≫ φ Z' Z (ε_ Z Z') = E.map (Prod.mkHom _ _) ≫ φ W' W (ε_ W W')
      rw [← h1, ← h1]
      rw [tensorHom_id, id_tensorHom, rightMate_evaluation]) y yᘁ
    change iota E X' h y yᘁ ≫ ψ = _ at h5
    rw [toCoend, Category.assoc, h5]
    change E.map (Prod.mkHom _ _) ≫ φ yᘁ y (ε_ y yᘁ) = _
    rw [← h1, bend_tensorHom_id_comp_evaluation]
  have hepi : Epi ψ := ⟨fun u v huv => h4 u v fun x y f => by
    rw [← hψ, Category.assoc, huv, Category.assoc]⟩
  have hsplit := hP ψ hepi
  have hs : ψ ≫ section_ ψ = 𝟙 _ := by
    refine coendObj_hom_ext X' hE h fun x y f => ?_
    obtain ⟨g, hg⟩ := toCoend_surjective X' hE h hf (toCoend E X' h f ≫ ψ ≫ section_ ψ)
    have h5 : φ x y g = φ x y f := by
      rw [← hψ, ← hψ, hg, Category.assoc, Category.assoc, IsSplitEpi.id, Category.comp_id]
    rw [← hg, (φ x y).injective h5, Category.comp_id]
  refine ⟨⟨ψ, section_ ψ, hs, IsSplitEpi.id ψ⟩, ?_, ?_⟩
  · change one E X' h ≫ ψ = _
    rw [← ε_comp_toCoend X' hE h, Category.assoc, hψ, h2]
  · change mul E X' h ≫ ψ = (ψ ⊗ₘ ψ) ≫ _
    refine tensorHom_hom_ext X' fun a b => ?_
    have h5 (i : ι) : inj E X X' i = toCoend E X' h (ε_ (X i) (X' i)) := by
      have h6 := tensorHom_comp_iota X' hE h (𝟙 (X' i)) (𝟙 (X i))
      rw [emap_id, Category.id_comp, iota_family X' hE h] at h6
      rw [h6, id_tensorHom_id, Category.id_comp]
    rw [h5, h5, ← Category.assoc, toCoend_tensorHom_mul X' hE h, Category.assoc, hψ,
      tensorHom_comp_tensorHom_assoc, hψ, hψ]
    exact h3 _ _

end Unique

end FurtherTheorems.IsPairingAlgebra
