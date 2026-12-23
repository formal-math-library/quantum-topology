import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Signs
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor

/-!
# Invariance of the signs of an associator

On the delooping of an Ising category there are 1-morphisms of charge one from every object to its
translate by the involution. They pass the fermions of the variables of an associator with the same
sign on both of its sides. So the signs of the associator do not change when the involution acts on
its variables.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns.shift`: the invariance.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]

theorem not_isZero_tensor [TensorCat.IsFusion ℂ M] {X Y : M} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) :=
  fun h => hY ((IsZero.iff_id_eq_zero _).2
    (TensorCat.IsFusion.eq_of_whiskerLeft_eq (k := ℂ) hX (h.eq_of_src _ _)))

variable [BraidedCategory M] {F : FermionLines M}

/-- An object that has a charge passes a line in both ways, up to a sign. -/
theorem FermionLines.HasCharge.braiding_inv {X L : M} {e d : ZMod 2} (h : F.HasCharge e X)
    (i : L ≅ F.line d) : (β_ X L).inv = sign (e * d) • (β_ L X).hom := by
  rw [← cancel_epi (β_ X L).hom, Iso.hom_inv_id, Linear.comp_smul]
  obtain rfl | rfl := bit_cases d
  · rw [mul_zero, sign_zero, one_smul]
    exact Eq.symm ((TensorCat.centralize_unit_right X).of_iso_right (F.unit ≪≫ i.symm))
  · rw [mul_one, ← cancel_mono (X ◁ i.hom), Linear.smul_comp, Category.assoc,
      ← BraidedCategory.braiding_naturality_left, ← BraidedCategory.braiding_naturality_right_assoc,
      h, Linear.comp_smul, smul_smul, sign_mul_self, one_smul, Category.id_comp, Category.comp_id]

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type w} [Group K]
  {c : CentralInvolution K} {a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))} {x x' y y' z z' : FermionDelooping F c}

/-- The sign of an associator at lines does not change along 1-morphisms that have a charge. -/
theorem sign_eq_of_hasCharge {p : x ⟶ x'} {q : y ⟶ y'} {r : z ⟶ z'} {X Y Z W : M}
    {d₁ d₂ e₁ e₂ ε ε' : ZMod 2} (hp : F.HasCharge e₁ (Hom.obj p)) (hq : F.HasCharge e₂ (Hom.obj q))
    (hz : ¬ IsZero (W ⊗
      (Hom.obj ((withAssociator a).assocApp x y z) ⊗ (Hom.obj p ⊗ (Hom.obj q ⊗ Hom.obj r)))))
    {hX : (F.steps c).IsStep x.elt x.elt X} {hX' : (F.steps c).IsStep x'.elt x'.elt X}
    {hY : (F.steps c).IsStep y.elt y.elt Y} {hY' : (F.steps c).IsStep y'.elt y'.elt Y}
    {hZ : (F.steps c).IsStep z.elt z.elt Z} {hZ' : (F.steps c).IsStep z'.elt z'.elt Z}
    (i : Y ≅ F.line d₁) (j : Z ≅ F.line d₂) (u : (X ⊗ Y) ⊗ Z ≅ W) {v : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : SquarePasses (sign ε) u.hom v
      ((withAssociator a).assocNat (⟨X, hX⟩ : Hom x x) (⟨Y, hY⟩ : Hom y y) (⟨Z, hZ⟩ : Hom z z)))
    (h' : SquarePasses (sign ε') u.hom v
      ((withAssociator a).assocNat (⟨X, hX'⟩ : Hom x' x') (⟨Y, hY'⟩ : Hom y' y')
        (⟨Z, hZ'⟩ : Hom z' z'))) : ε' = ε := by
  have key {x x' : FermionDelooping F c} (p : x ⟶ x') {X : M}
      (hX : (F.steps c).IsStep x.elt x.elt X) (hX' : (F.steps c).IsStep x'.elt x'.elt X) :
      ∃ σ : (⟨X, hX⟩ : Hom x x) ≫ p ≅ p ≫ (⟨X, hX'⟩ : Hom x' x'),
        SquarePasses (sign 0) (𝟙 X) (𝟙 X) σ :=
    ⟨homIso (β_ X (Hom.obj p)), by simp [SquarePasses, Passes, mor, homIso]⟩
  obtain ⟨σ, hσ⟩ := key p hX hX'
  obtain ⟨τ, hτ⟩ := key q hY hY'
  obtain ⟨υ, hυ⟩ := key r hZ hZ'
  have hu : ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ u.hom = u.hom := by simp
  have hv : (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ v = v := by simp
  have h₁ := ((((hσ.tensorNat a hτ (hp.braiding_inv i)).tensorNat a hυ
    ((hp.tensor hq).braiding_inv j)).comp u.hom).congr rfl hu hu).pasteNat h' rfl
  have h₂ := h.pasteNat (((hσ.tensorNat a (hτ.tensorNat a hυ (hq.braiding_inv j))
    (hp.braiding_inv ((i ⊗ᵢ j) ≪≫ F.mul rfl))).comp v).congr rfl hv hv) rfl
  have e := Passes.unique (X := (X ⊗ Y) ⊗ Z) (u := u.hom)
    (h₁.conj ((withAssociator a).assocNat p q r) ((withAssociator a).assocNat_squareComm σ τ υ)) h₂
    hz
  simp only [← sign_add] at e
  linear_combination sign_injective e

variable [TensorCat.IsFusion ℂ M]

/-- **The signs do not see the involution.** -/
theorem AssociatorSigns.shift {κ₁ κ₂ κ₃ : K → K → K → ZMod 2} (h : AssociatorSigns a κ₁ κ₂ κ₃)
    (hF : F.IsIsing) (e e' e'' : ZMod 2) (x y z : K) :
    κ₁ (c.shift e x) (c.shift e' y) (c.shift e'' z) = κ₁ x y z ∧
      κ₂ (c.shift e x) (c.shift e' y) (c.shift e'' z) = κ₂ x y z ∧
      κ₃ (c.shift e x) (c.shift e' y) (c.shift e'' z) = κ₃ x y z := by
  obtain ⟨σ, hσ, hσ₁, -⟩ := hF
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := F.simple_line 1
  have key (e : ZMod 2) (k : K) : ∃ p : (⟨k⟩ : FermionDelooping F c) ⟶ ⟨c.shift e k⟩,
      F.HasCharge e (Hom.obj p) ∧ ¬ IsZero (Hom.obj p) := by
    obtain rfl | rfl := bit_cases e
    · exact ⟨⟨𝟙_ M, .inr ⟨0, F.hasCharge_unit, rfl⟩⟩, F.hasCharge_unit, Simple.not_isZero (𝟙_ M)⟩
    · exact ⟨⟨σ, .inr ⟨1, hσ₁, rfl⟩⟩, hσ₁, Simple.not_isZero σ⟩
  obtain ⟨p, hp, hp'⟩ := key e x
  obtain ⟨q, hq, hq'⟩ := key e' y
  obtain ⟨r, -, hr'⟩ := key e'' z
  have hA := isInvertible_obj (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a)
    ⟨x⟩ ⟨y⟩ ⟨z⟩)
  have hz := not_isZero_tensor (Simple.not_isZero (F.line 1)) (not_isZero_tensor
    (fun hz => TensorCat.not_isInvertible_of_isZero hz (id_nonzero _) hA)
      (not_isZero_tensor hp' (not_isZero_tensor hq' hr')))
  exact ⟨sign_eq_of_hasCharge (X := F.line 1) hp hq hz F.unit F.unit
      ((ρ_ (F.line 1) ⊗ᵢ .refl (𝟙_ M)) ≪≫ ρ_ (F.line 1))
      (v := (𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (F.line 1)).hom) (h.first ⟨x⟩ ⟨y⟩ ⟨z⟩)
      (h.first _ _ _),
    sign_eq_of_hasCharge (X := 𝟙_ M) hp hq hz (.refl (F.line 1)) F.unit
      ((λ_ (F.line 1) ⊗ᵢ .refl (𝟙_ M)) ≪≫ ρ_ (F.line 1))
      (v := (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom) (h.second ⟨x⟩ ⟨y⟩ ⟨z⟩)
      (h.second _ _ _),
    sign_eq_of_hasCharge (X := 𝟙_ M) hp hq hz F.unit (.refl (F.line 1))
      ((λ_ (𝟙_ M) ⊗ᵢ .refl (F.line 1)) ≪≫ λ_ (F.line 1))
      (v := (𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom) (h.third ⟨x⟩ ⟨y⟩ ⟨z⟩)
      (h.third _ _ _)⟩

end FermionDelooping

end FurtherProofs.EmergentFermions
