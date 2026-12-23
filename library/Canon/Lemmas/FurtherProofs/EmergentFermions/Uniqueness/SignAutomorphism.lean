import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Commutation
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Sides
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.TensorAutomorphism

/-!
# Automorphisms of the identity with given signs

On the delooping of a fermion the identity has automorphisms that pass the fermion of every object
with a given sign, if the involution does not change it. The components are lines, and objects of
charge one absorb a fermion when they pass the line of an element of sign one.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.signTrans`: the automorphism.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.signTrans_loop`: its signs.
* `FurtherProofs.EmergentFermions.FermionDelooping.tensorSigns_comparison`: the signs of a
  comparison of tensor products.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

namespace FermionDelooping

open StepDelooping

variable (P : LineCrossing F) {s i : K → ZMod 2} (hs : ∀ e k, s (c.shift e k) = s k)
  (hi : ∀ e k, i (c.shift e k) = i k + e)

include hs hi in
/-- An object of charge one changes the line of an element of sign one. -/
theorem carries_position {k l : FermionDelooping F c} (f : Hom k l) :
    F.Carries (s k.elt) f.obj (s l.elt * i l.elt) (s k.elt * i k.elt) := by
  obtain hf | ⟨e, he, h⟩ := f.isStep
  · exact .inl hf
  · exact .inr ⟨e, he, by rw [h, hs, hi, mul_add]⟩

/-- **The automorphism of the identity with the given signs.** -/
noncomputable def signTrans : Pseudofunctor.id (FermionDelooping F c) ⟶ Pseudofunctor.id _ where
  app k := (⟨F.line (s k.elt * i k.elt), isStep_line rfl _⟩ : Hom _ _)
  naturality f := homIso (P.cross (s _) (Hom.obj f) (carries_position hs hi f))
  naturality_naturality η := P.cross_natural η _ _
  naturality_id k := by
    change (P.cross (s k.elt) (𝟙_ M) _).hom ≫ _ ◁ 𝟙 (𝟙_ M) = 𝟙 (𝟙_ M) ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [P.cross_unit]
    simp
  naturality_comp {k l m} f g := by
    change (P.cross (s k.elt) (Hom.obj f ⊗ Hom.obj g) _).hom ≫ _ ◁ 𝟙 (Hom.obj f ⊗ Hom.obj g) =
      𝟙 (Hom.obj f ⊗ Hom.obj g) ▷ _ ≫ (α_ _ _ _).hom ≫
        Hom.obj f ◁ (P.cross (s l.elt) (Hom.obj g) _).hom ≫ (α_ _ _ _).inv ≫
          (P.cross (s k.elt) (Hom.obj f) _).hom ▷ Hom.obj g ≫ (α_ _ _ _).hom
    by_cases hf : IsZero (Hom.obj f)
    · exact (isZero_tensor_left (isZero_tensor_left hf _) _).eq_of_src _ _
    have h : s l.elt = s k.elt := by
      obtain ⟨e, -, h⟩ := (Hom.isStep f).resolve_left hf
      rw [h, hs]
    have hg := carries_position hs hi g
    rw [P.cross_tensor (carries_position hs hi f) (h ▸ hg), P.cross_congr h hg (h ▸ hg)]
    simp

/-- Its components are equivalences. -/
theorem isEquivalence_signTrans_app (k : FermionDelooping F c) :
    Bicategory.IsEquivalence ((signTrans P hs hi).app k) :=
  ⟨(⟨F.line (s k.elt * i k.elt), isStep_line rfl _⟩ : Hom _ _),
    ⟨homIso (F.mul (CharTwo.add_self_eq_zero _) ≪≫ F.unit.symm).symm⟩,
    ⟨homIso (F.mul (CharTwo.add_self_eq_zero _) ≪≫ F.unit.symm)⟩⟩

/-- It passes the fermions with the given signs. -/
theorem signTrans_loop (k : FermionDelooping F c) : SquarePasses (sign (s k.elt)) (𝟙 (F.line 1))
    (𝟙 (F.line 1)) ((signTrans P hs hi).naturality (loop F k)) := by
  have h : F.Carries (s k.elt) (F.line 1) (s k.elt * i k.elt) (s k.elt * i k.elt) :=
    carries_position hs hi (loop F k)
  change (P.cross (s k.elt) (F.line 1) h).hom ≫ F.line _ ◁ 𝟙 (F.line 1) =
    sign (s k.elt) • (𝟙 (F.line 1) ▷ F.line _ ≫ (β_ (F.line 1) (F.line _)).hom)
  rw [P.cross_line]
  simp

section Comparison

variable (r : ComparisonCochain c) {k l : FermionDelooping F c}

/-- An object that crosses a line by the braiding up to a sign does so in the comparison. -/
theorem comparisonSquare_hom (f : Hom k k) (g : Hom l l) {a : ℂ}
    (hg : ∀ h, (P.cross (r.twist k.elt) g.obj h).hom =
      a • (β_ g.obj (F.line (r.charge k.elt l.elt))).hom) :
    (comparisonSquare P r f g).hom =
      a • (β_ (f.obj ⊗ g.obj) (F.line (r.charge k.elt l.elt))).hom := by
  by_cases hz : IsZero (f.obj ⊗ g.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  rw [comparisonSquare, dif_neg hz, braiding_tensor_left]
  simp only [crossTensor_hom, hg, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

/-- The signs of the comparison. -/
theorem tensorSigns_comparison : TensorSigns (comparison P (MonoidHom.id K) rfl r).hom
    (fun _ _ => 0) (fun k _ => r.twist k) where
  first k l := by
    change (comparisonSquare P r ⟨F.line 1, isStep_line rfl 1⟩ ⟨𝟙_ M, (F.steps c).unit l.elt⟩).hom ≫
      F.line _ ◁ (ρ_ (F.line 1)).hom = sign 0 •
        ((ρ_ (F.line 1)).hom ▷ F.line _ ≫ (β_ (F.line 1) (F.line _)).hom)
    rw [comparisonSquare_hom P r _ _ (a := 1) fun h => by simp [P.cross_unit], sign_zero,
      Linear.smul_comp, BraidedCategory.braiding_naturality_left]
  second k l := by
    change (comparisonSquare P r ⟨𝟙_ M, (F.steps c).unit k.elt⟩ ⟨F.line 1, isStep_line rfl 1⟩).hom ≫
      F.line _ ◁ (λ_ (F.line 1)).hom = sign (r.twist k.elt) •
        ((λ_ (F.line 1)).hom ▷ F.line _ ≫ (β_ (F.line 1) (F.line _)).hom)
    rw [comparisonSquare_hom P r _ _ (a := sign (r.twist k.elt * 1)) fun h => P.cross_line h,
      mul_one, Linear.smul_comp, BraidedCategory.braiding_naturality_left]

end Comparison

section Composites

open Bicategory Pseudofunctor.StrongTrans

variable {Λ : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _)} {l₁ l₂ : K → K → ZMod 2}

/-- The signs of a comparison of tensor products change by those of the product, if the automorphism
follows it. -/
theorem tensorSigns_comp_signTrans (h : TensorSigns Λ l₁ l₂) :
    TensorSigns (Λ ≫ preWhisker (tensor (F.steps c)) (signTrans P hs hi))
      (fun k l => l₁ k l + s (k * l)) (fun k l => l₂ k l + s (k * l)) where
  first k l := by
    have h₁ := h.first' (f := loop F k) (g := 𝟙 l) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))
    have h₂ := (signTrans_loop P hs hi ((tensor (F.steps c)).obj (k, l))).map₂ (signTrans P hs hi)
      (f := (tensor (F.steps c)).map (loop F k ×ₘ 𝟙 l)) (fstLoop k l).hom
    refine (h₁.pasteNat h₂ ?_).congr (sign_add _ _).symm ?_ ?_
    · change _ = (ρ_ (F.line 1)).hom ≫ 𝟙 (F.line 1)
      monoidal
    · change _ = (ρ_ (F.line 1)).hom
      monoidal
    · exact Category.comp_id (obj := M) (ρ_ (F.line 1)).hom
  second k l := by
    have h₁ := h.second' (f := 𝟙 k) (g := loop F l) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))
    have h₂ := (signTrans_loop P hs hi ((tensor (F.steps c)).obj (k, l))).map₂ (signTrans P hs hi)
      (f := (tensor (F.steps c)).map (𝟙 k ×ₘ loop F l)) (sndLoop k l).hom
    refine (h₁.pasteNat h₂ ?_).congr (sign_add _ _).symm ?_ ?_
    · change _ = (λ_ (F.line 1)).hom ≫ 𝟙 (F.line 1)
      monoidal
    · change _ = (λ_ (F.line 1)).hom
      monoidal
    · exact Category.comp_id (obj := M) (λ_ (F.line 1)).hom

/-- The signs of a comparison of tensor products change by those of either variable, if the
automorphism precedes it. -/
theorem tensorSigns_signTrans_comp (hc : c.elt ≠ 1) (h : TensorSigns Λ l₁ l₂) :
    TensorSigns (postWhisker (Checks.MonoidalBicategory.prodTransformation (signTrans P hs hi)
      (signTrans P hs hi)) (tensor (F.steps c)) ≫ Λ)
      (fun k l => s k + l₁ k l) (fun k l => s l + l₂ k l) where
  first k l := by
    have h₁ : SquarePasses (sign (s k.elt) * 1 * 1)
        ((𝟙 (F.line 1) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom)
        ((𝟙 (F.line 1) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom)
        ((postWhisker (Checks.MonoidalBicategory.prodTransformation (signTrans P hs hi)
          (signTrans P hs hi)) (tensor (F.steps c))).naturality (loop F k ×ₘ 𝟙 l)) :=
      (Passes.tensor (signTrans_loop P hs hi k)
        (SquarePasses.naturality_id (signTrans P hs hi) l) (braiding_unit_inv _)).comp _
    refine (h₁.pasteNat (h.first' (f := loop F k) (g := 𝟙 l) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))) rfl).congr
      (by rw [mul_one, mul_one, sign_add]) ?_ ?_ <;>
    · change _ = (ρ_ (F.line 1)).hom
      monoidal
  second k l := by
    have h₁ : SquarePasses (1 * sign (s l.elt) * 1)
        ((𝟙 (𝟙_ M) ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom)
        ((𝟙 (𝟙_ M) ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom)
        ((postWhisker (Checks.MonoidalBicategory.prodTransformation (signTrans P hs hi)
          (signTrans P hs hi)) (tensor (F.steps c))).naturality (𝟙 k ×ₘ loop F l)) :=
      (Passes.tensor (SquarePasses.naturality_id (signTrans P hs hi) k)
        (signTrans_loop P hs hi l) (braiding_inv hc _ rfl)).comp _
    refine (h₁.pasteNat (h.second' (f := 𝟙 k) (g := loop F l) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))) rfl).congr
      (by rw [mul_one, one_mul, sign_add]) ?_ ?_ <;>
    · change _ = (λ_ (F.line 1)).hom
      monoidal

end Composites

end FermionDelooping

end FurtherProofs.EmergentFermions
