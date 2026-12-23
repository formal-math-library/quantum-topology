import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Presented
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.CommonCharacter
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LinearHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Point

/-!
# Matched points of two boundaries

Let `K` and `K'` be central homomorphisms from a braided monoidal 2-category to two fusion
2-categories. The point particles of the source are those of a finite supergroup, and those of the
two targets are those of a fermion. Then one algebra of endomorphisms of the unit represents the
points of the images under `K` and those of the images under `K'`.

## Main result

* `FurtherProofs.EmergentFermions.nonempty_matchedPoints`
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion TensorCat
open scoped MonObj

noncomputable section

namespace FurtherProofs.EmergentFermions

section Points

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D}
  {a : A} {T : a ⟶ a} {e : F.map T ⟶ 𝟙 (F.obj a)}

/-- A morphism to the identity that represents those from images gives such a point. -/
theorem bijective_comp_mapId_inv {v : a ⟶ a}
    (h : Function.Bijective fun φ : v ⟶ T => F.map₂ φ ≫ e) :
    Function.Bijective fun φ : v ⟶ T => F.map₂ φ ≫ e ≫ (F.mapId a).inv := by
  simp only [← Category.assoc]
  exact (Iso.homToEquiv (F.mapId a).symm).bijective.comp h

/-- A unital morphism to the identity gives a unital point. -/
theorem map₂_comp_mapId_inv_eq_id {o : 𝟙 a ⟶ T} (h : (F.mapId a).inv ≫ F.map₂ o ≫ e = 𝟙 _) :
    F.map₂ o ≫ e ≫ (F.mapId a).inv = 𝟙 _ := by
  rw [← cancel_epi (F.mapId a).inv, reassoc_of% h, Category.comp_id]

/-- A multiplicative morphism to the identity gives a multiplicative point. -/
theorem map₂_comp_mapId_inv_eq_imageRight {m : T ≫ T ⟶ T} (h : (F.mapComp T T).inv ≫ F.map₂ m ≫ e =
      (e ▷ F.map T ≫ 𝟙 (F.obj a) ◁ e) ≫ (λ_ (𝟙 (F.obj a))).hom) :
    F.map₂ m ≫ e ≫ (F.mapId a).inv = imageRight F (e ≫ (F.mapId a).inv) T ≫
      imageLeft F (𝟙 a) (e ≫ (F.mapId a).inv) ≫ F.map₂ (λ_ (𝟙 a)).hom := by
  rw [← cancel_epi (F.mapComp T T).inv, reassoc_of% h]
  simp only [imageRight, imageLeft, Pseudofunctor.map₂_left_unitor, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]
  simp

end Points

section Boundary

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z} {D : Type u₂}
  [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)]

/-- A simple endomorphism of the unit of a monoidal 2-category with the point particles of a fermion
is the identity or passes itself with the sign `-1`. -/
theorem iso_id_or_endSwap_eq_neg {S : FiniteSupergroup.{0}} (h : HasPointParticles ℂ MD S)
    (h₀ : S.IsFermionic) (h₂ : Nat.card S.carrier = 2)
    (θ : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
    (X : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit) [Simple X] :
    Nonempty (X ≅ 𝟙 _) ∨ (MD.tensorUnit.endSwap θ X X).hom = -𝟙 (X ≫ X) := by
  obtain ⟨Ψ, hΨ, hs⟩ := exists_isFermion_of_hasPointParticles h h₀ h₂
  refine (hΨ.iso_of_simple X ‹_›).imp_right fun ⟨i⟩ => ?_
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  have h₁ := braiding_self_eq_smul_of_iso (C := EndMonoidal MD.tensorUnit.unit) (k := ℂ) i.symm
    (a := -1) ((hs θ).trans (by rw [neg_smul, one_smul]; rfl))
  exact h₁.trans (by rw [neg_smul, one_smul]; rfl)

variable {D' : Type u₃} [Bicategory.{w₃, v₃} D'] {MD' : MonoidalBicategory D'}
  [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Two central homomorphisms to fusion 2-categories with the point particles of a fermion have
matched points.** -/
theorem nonempty_matchedPoints {S S₀ S₀' : FiniteSupergroup.{0}} (hZ : HasPointParticles ℂ MZ S)
    (hD : IsFusionTwoCategory ℂ MD) (hD' : IsFusionTwoCategory ℂ MD')
    (h₀ : S₀.IsFermionic) (h₂ : Nat.card S₀.carrier = 2) (hP : HasPointParticles ℂ MD S₀)
    (h₀' : S₀'.IsFermionic) (h₂' : Nat.card S₀'.carrier = 2) (hP' : HasPointParticles ℂ MD' S₀')
    (K : CentralHomomorphism Br MD) (hK : K.toPseudofunctor.IsLinear ℂ)
    (K' : CentralHomomorphism Br MD') (hK' : K'.toPseudofunctor.IsLinear ℂ) :
    Nonempty (MatchedPoints K K') := by
  obtain ⟨θ, e, _, _, -⟩ := hZ
  obtain ⟨θ₁⟩ := nonempty_unitorsIso MD
  obtain ⟨θ₂⟩ := nonempty_unitorsIso MD'
  let I := MZ.tensorUnit.unit
  let _ := UnitBraiding.endSwapBraided MZ.tensorUnit θ
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ₁
  let _ := UnitBraiding.endSwapBraided MD'.tensorUnit θ₂
  have := hD.isLinear.toLocallyLinear
  have := hD'.isLinear.toLocallyLinear
  have := isFusion_endUnit hD
  have := isFusion_endUnit hD'
  have : IsFusion ℂ (EndMonoidal I) := by
    have := fdRep_isFusion ℂ S.carrier
    have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products e.inverse
    have : e.functor.Additive := e.symm.inverse_additive
    let _ : e.symm.functor.Monoidal := e.inverseMonoidal
    have : e.symm.functor.Linear ℂ := e.inverseLinear ℂ
    exact IsFusion.of_equivalence ℂ e.symm
  let Φ := K.endFunctor I ⋙ K.ι.endFunctor
  let Φ' := K'.endFunctor I ⋙ K'.ι.endFunctor
  let _ : Φ.Monoidal := inferInstanceAs (K.endFunctor I ⋙ K.ι.endFunctor).Monoidal
  let _ : Φ'.Monoidal := inferInstanceAs (K'.endFunctor I ⋙ K'.ι.endFunctor).Monoidal
  let _ : Φ.Braided := ⟨UnitBraiding.map_endSwap K.toMonoidalHomomorphism θ₁⟩
  let _ : Φ'.Braided := ⟨UnitBraiding.map_endSwap K'.toMonoidalHomomorphism θ₂⟩
  have := (additive_and_linear_endFunctor K.toMonoidalHomomorphism hK).1
  have := (additive_and_linear_endFunctor K.toMonoidalHomomorphism hK).2
  have := (additive_and_linear_endFunctor K'.toMonoidalHomomorphism hK').1
  have := (additive_and_linear_endFunctor K'.toMonoidalHomomorphism hK').2
  obtain ⟨T, _, d, d', h, h', hd, hd'⟩ := exists_character_bijective ℂ Φ Φ' two_ne_zero
    (fun X _ => iso_id_or_endSwap_eq_neg hP h₀ h₂ θ₁ X)
    fun X _ => iso_id_or_endSwap_eq_neg hP' h₀' h₂' θ₂ X
  have := endFunctor_isEquivalence K.ι
  have := endFunctor_isEquivalence K'.ι
  obtain ⟨r, h₁, hr⟩ := h.exists_of_comp (F := K.endFunctor I) (G := K.ι.endFunctor) hd
  obtain ⟨r', h₁', hr'⟩ := h'.exists_of_comp (F := K'.endFunctor I) (G := K'.ι.endFunctor) hd'
  exact ⟨{
    obj := T
    one := η[T]
    mul := μ[T]
    point := r ≫ (K.mapId I).inv
    point' := r' ≫ (K'.mapId I).inv
    bijective v := bijective_comp_mapId_inv (hr v)
    bijective' v := bijective_comp_mapId_inv (hr' v)
    one_point := map₂_comp_mapId_inv_eq_id h₁.one
    one_point' := map₂_comp_mapId_inv_eq_id h₁'.one
    mul_point := map₂_comp_mapId_inv_eq_imageRight h₁.mul
    mul_point' := map₂_comp_mapId_inv_eq_imageRight h₁'.mul }⟩

end Boundary

end FurtherProofs.EmergentFermions

end
