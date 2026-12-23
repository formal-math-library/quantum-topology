import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Signs
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.PointEndomorphisms

/-!
# The fermion among the point particles of the delooping of an Ising category

In a monoidal 2-category on the delooping of an Ising category over a group, the fermion of the unit
passes itself with the sign `-1`, for any associator of the tensor product. A fusion 2-category to
which this one maps by equivalences of the categories of 1-morphisms has the point particles of a
fermion.

## Main results

* `FurtherProofs.EmergentFermions.endSwap_loop`: the sign.
* `FurtherProofs.EmergentFermions.exists_hasPointParticles_of_homomorphism`: the point particles.
-/

universe w w₁ v₁ u₁ v u

open CategoryTheory MonoidalCategory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- The passages of two versions of an object, one after the other, on a product that is a multiple
of theirs. -/
theorem Passes.vcomp_of_comp_eq_smul {r s t : ℂ} {X Y Z A : M} {u : X ⟶ Z} {v : Y ⟶ Z}
    {n : X ⊗ A ⟶ A ⊗ Z} {m : Y ⊗ A ⟶ A ⊗ Z} (hn : Passes s u (𝟙 Z) n) (hm : Passes t v (𝟙 Z) m)
    {p : Z ⊗ Z ⟶ X ⊗ Y} (hp : p ≫ (u ⊗ₘ v) = r • 𝟙 (Z ⊗ Z)) :
    p ▷ A ≫ (α_ X Y A).hom ≫ X ◁ m ≫ (α_ X A Z).inv ≫ n ▷ Z ≫ (α_ A Z Z).hom =
      (r * (s * t)) • (β_ (Z ⊗ Z) A).hom := by
  have h := hn.vcomp hm
  rw [Passes, id_tensorHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  rw [h, Linear.comp_smul, ← MonoidalCategory.comp_whiskerRight_assoc, hp,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, mul_comm r,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

variable [TensorCat.IsFusion ℂ M] {F : FermionLines M} {K : Type w} [Group K]
  {c : CentralInvolution K}

open FermionDelooping StepDelooping

/-- **The fermion of the unit passes itself with the sign `-1`.** -/
theorem endSwap_loop
    {a : Bicategory.Equivalence (tensorLeftAssoc (StepDelooping.tensor (F.steps c)))
      (tensorRightAssoc (StepDelooping.tensor (F.steps c)))} (U : TensorUnit (withAssociator a))
    (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    (U.endSwap θ (loop F U.unit) (loop F U.unit)).hom = -𝟙 _ := by
  have hR : TensorCat.IsInvertible (Hom.obj (U.rApp U.unit)) :=
    isInvertible_obj ⟨U.rInvApp U.unit, ⟨(U.rUnitIso U.unit).symm⟩, ⟨U.rCounitIso U.unit⟩⟩
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := F.simple_line 1
  obtain ⟨s, hs⟩ := exists_passes hR (ρ_ (F.line 1)) (Iso.refl (F.line 1))
    (morIso (UnitBraiding.rightSquare U (loop F U.unit)))
  obtain ⟨t, ht⟩ := exists_passes hR (λ_ (F.line 1)) (Iso.refl (F.line 1))
    (morIso (UnitBraiding.leftSquare U θ (loop F U.unit)))
  let L := (U.endTensorLeftFirst θ (loop F U.unit) (loop F U.unit)).inv
  have hL : mor L = (1 * (s * t)) • (β_ (F.line 1 ⊗ F.line 1) (Hom.obj (U.rApp U.unit))).hom := by
    refine (UnitBraiding.endTensorLeftFirst_inv_eq U θ _ _).trans (hs.vcomp_of_comp_eq_smul ht
      (p := ((ρ_ (F.line 1)).inv ⊗ₘ (λ_ (F.line 1)).inv) ≫
        tensorμ (F.line 1) (𝟙_ M) (𝟙_ M) (F.line 1)) ?_)
    rw [tensorμ, braiding_tensorUnit_right, one_smul]
    monoidal
  have hR : mor (U.endTensorRightFirst θ (loop F U.unit) (loop F U.unit)).inv =
      (-1 * (t * s)) • (β_ (F.line 1 ⊗ F.line 1) (Hom.obj (U.rApp U.unit))).hom := by
    refine (UnitBraiding.endTensorRightFirst_inv_eq U θ _ _).trans (ht.vcomp_of_comp_eq_smul hs
      (p := ((λ_ (F.line 1)).inv ⊗ₘ (ρ_ (F.line 1)).inv) ≫
        tensorμ (𝟙_ M) (F.line 1) (F.line 1) (𝟙_ M)) ?_)
    rw [tensorμ, neg_one_smul, ← F.braiding_one]
    monoidal
  have h : (U.endTensorRightFirst θ (loop F U.unit) (loop F U.unit)).inv = -L := by
    refine hR.trans (Eq.trans ?_ (congrArg Neg.neg hL.symm))
    rw [one_mul, neg_one_mul, neg_smul, mul_comm]
    rfl
  have hn {A B R : M} (l : A ⟶ R ⊗ B) : -l = l ≫ R ◁ (-𝟙 B) := by
    have h : R ◁ (-𝟙 B) = -R ◁ 𝟙 B := (tensorLeft R).map_neg
    rw [h, MonoidalCategory.whiskerLeft_id, Preadditive.comp_neg, Category.comp_id]
  exact (precompEquivalenceOfIso (U.rUnitIso U.unit).symm (U.rCounitIso U.unit)
    U.unit).functor.map_injective ((cancel_epi L).1
      ((UnitBraiding.endTensorLeftFirst_inv_endSwap U θ _ _).trans (h.trans (hn _))))

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **The point particles of a fusion 2-category over the delooping of an Ising category** are those
of a fermion. -/
theorem exists_hasPointParticles_of_homomorphism (hF : F.IsIsing) (hc : c.elt ≠ 1)
    {a : Bicategory.Equivalence (tensorLeftAssoc (StepDelooping.tensor (F.steps c)))
      (tensorRightAssoc (StepDelooping.tensor (F.steps c)))}
    {MB : MonoidalBicategory (FermionDelooping F c)}
    (hMB : MB.toTensorAssociator = withAssociator a) (hD : IsFusionTwoCategory ℂ MD)
    (H : MonoidalHomomorphism MB MD) [∀ a b, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (hl : H.toPseudofunctor.IsLinear ℂ) :
    ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
      HasPointParticles ℂ MD S := by
  have hs : ∀ (S : TensorAssociator (FermionDelooping F c)) (_ : S = withAssociator a)
      (U : TensorUnit S) (θ : U.lApp U.unit ≅ U.rApp U.unit),
        (U.endSwap θ (loop F U.unit) (loop F U.unit)).hom = -𝟙 _ := by
    rintro _ rfl U θ
    exact endSwap_loop U θ
  have := hD.isLinear.toLocallyLinear
  have := isFusion_endUnit hD
  let I := MB.tensorUnit.unit
  obtain ⟨θ⟩ := nonempty_unitorsIso MB
  obtain ⟨θ'⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ'
  have hL := isFermion_loop hF hc I
  have hS : IsSoleFermion (C := EndMonoidal I) (loop F I) :=
    ⟨hL.simple, hL.isEmpty_iso, hL.square, hs _ hMB _ θ, hL.iso_of_simple⟩
  have : (H.endFunctor I).IsEquivalence := inferInstanceAs (H.mapFunctor I I).IsEquivalence
  have := endFunctor_isEquivalence H.ι
  have := hl.additive I I
  have : (H.endFunctor I ⋙ H.ι.endFunctor).Additive := ⟨fun {_ _ η η'} => by
    have h : H.map₂ (η + η') = H.map₂ η + H.map₂ η' := (H.mapFunctor I I).map_add
    change H.ι.hom ◁ H.map₂ (η + η') ▷ H.ι.inv =
      H.ι.hom ◁ H.map₂ η ▷ H.ι.inv + H.ι.hom ◁ H.map₂ η' ▷ H.ι.inv
    rw [h, LocallyLinear.add_whiskerRight (k := ℂ), LocallyLinear.whiskerLeft_add (k := ℂ)]⟩
  obtain ⟨S, h₁, h₂, e, he, h₃, h₄⟩ := (hS.map (H.endFunctor I ⋙ H.ι.endFunctor)
    (UnitBraiding.map_endSwap H θ' _ _)).exists_equivalence ℂ
  exact ⟨S, h₁, h₂, θ', e, he, h₃, h₄⟩

end FurtherProofs.EmergentFermions
