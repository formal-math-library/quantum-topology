import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.HasCrossing

/-!
# The cells of an object that absorbs lines

In the delooping over a fermion an object of charge one is a 1-morphism from the strict
half-braiding of a central element to the crossed one of its product with the involution. We prove
that its cells are monoidal, and that they are natural if the object is central.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.cellNatural_absorbCell`
* `FurtherProofs.EmergentFermions.FermionDelooping.cellMonoidal_absorbCell`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

section Interchange

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

/-- The interchange of two objects with units is their braiding. -/
theorem interchange_units (X Y : M) :
    tensorδ X (𝟙_ M) (𝟙_ M) Y ≫ (((ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ ((λ_ Y).hom ≫ (ρ_ Y).inv)) ≫
        tensorμ (𝟙_ M) X Y (𝟙_ M) =
      ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) ≫ (β_ X Y).hom ≫ ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) := by
  rw [tensorμ, tensorδ, braiding_inv_tensorUnit_left]
  monoidal

theorem interchange_units_inv (X Y : M) :
    (tensorδ (𝟙_ M) X Y (𝟙_ M) ≫
        (((λ_ X).hom ≫ (ρ_ X).inv) ⊗ₘ ((ρ_ Y).hom ≫ (λ_ Y).inv))) ≫ tensorμ X (𝟙_ M) (𝟙_ M) Y =
      ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X Y).inv ≫ ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) := by
  rw [tensorμ, tensorδ, braiding_tensorUnit_left]
  monoidal

/-- The square of an object that absorbs lines, with the units of the delooping. -/
theorem absorb_square {X σ L L' : M} {p' : σ ⊗ L' ≅ σ} {p : σ ⊗ L ≅ σ} {s : X ⊗ L' ≅ L ⊗ X}
    (h : X ◁ p'.hom ≫ (β_ X σ).hom = (crossPair (β_ σ X).symm s).hom ≫ p.hom ▷ X) :
    (𝟙_ M ⊗ X) ◁ ((ρ_ σ).hom ▷ L' ≫ p'.hom ≫ (λ_ σ).inv ≫ (λ_ (𝟙_ M ⊗ σ)).inv) ≫
        (α_ (𝟙_ M ⊗ X) (𝟙_ M) (𝟙_ M ⊗ σ)).inv ≫ (α_ (𝟙_ M) X (𝟙_ M)).hom ▷ (𝟙_ M ⊗ σ) ≫
        (α_ (𝟙_ M) (X ⊗ 𝟙_ M) (𝟙_ M ⊗ σ)).hom ≫ 𝟙_ M ◁ (tensorδ X (𝟙_ M) (𝟙_ M) σ ≫
          (((ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ ((λ_ σ).hom ≫ (ρ_ σ).inv)) ≫
            tensorμ (𝟙_ M) X σ (𝟙_ M)) ≫ (α_ (𝟙_ M) (𝟙_ M ⊗ σ) (X ⊗ 𝟙_ M)).inv =
      ((α_ (𝟙_ M ⊗ X) (σ ⊗ 𝟙_ M) L').inv ≫ ((tensorδ (𝟙_ M) σ X (𝟙_ M) ≫
          (((λ_ σ).hom ≫ (ρ_ σ).inv) ⊗ₘ ((ρ_ X).hom ≫ (λ_ X).inv))) ≫
            tensorμ σ (𝟙_ M) (𝟙_ M) X) ▷ L' ≫ (α_ (σ ⊗ 𝟙_ M) (𝟙_ M ⊗ X) L').hom ≫
        (σ ⊗ 𝟙_ M) ◁ ((λ_ X).hom ▷ L' ≫ s.hom ≫ L ◁ (ρ_ X).inv) ≫
          (α_ (σ ⊗ 𝟙_ M) L (X ⊗ 𝟙_ M)).inv) ≫
        ((ρ_ σ).hom ▷ L ≫ p.hom ≫ (λ_ σ).inv ≫ (λ_ (𝟙_ M ⊗ σ)).inv) ▷ (X ⊗ 𝟙_ M) := by
  rw [interchange_units, interchange_units_inv]
  rw [crossPair_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ p'.hom ≫ (β_ X σ).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [h, Iso.symm_hom]
      monoidal

end Interchange

/-- The numbers by which an object of charge one absorbs two lines. -/
theorem root_mul_root_mul_pairScalar (b b' : ZMod 2) :
    (root (lift b) * (root (lift b') * pairScalar 1 0 b b') : ℂ) = root (lift (b + b')) := by
  have h₀ : root (lift 0) = 1 := root_zero
  have h₁ : (root (lift 1) : ℂ) * root (lift 1) = Complex.I := by
    rw [← sq]
    exact congrArg Units.val ((congrArg (· ^ 2) (pow_one eighthRoot)).trans eighthRoot_sq)
  obtain rfl | rfl := bit_cases b <;> obtain rfl | rfl := bit_cases b' <;>
    simp [pairScalar, h₀, ← mul_assoc, h₁, CharTwo.add_self_eq_zero]

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} (P : LineCrossing F)

/-- An object of charge one crosses a line when it absorbs it. -/
theorem LineCrossing.hasCrossing_absorb {σ : M} (hσ : F.HasCharge 1 σ) (b : ZMod 2) :
    P.HasCrossing b (ρ_ σ) (λ_ σ) (Iso.refl (F.line b)) F.unit (whiskerRightIso (ρ_ σ) _ ≪≫
      P.absorb hσ b ≪≫ (λ_ σ).symm ≪≫ (λ_ (𝟙_ M ⊗ σ)).symm) (root (lift b)) := by
  refine ⟨hσ.carries (by ring), ?_⟩
  unfold Scales
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    LineCrossing.absorb, scaleIso_hom, Linear.comp_smul, Linear.smul_comp, smul_smul]
  have h₁ : (root (lift b) * root (-lift b) : ℂ) = 1 := by
    rw [← Units.val_mul, ← root_add, add_neg_cancel, root_zero, Units.val_one]
  have h₂ : (λ_ (𝟙_ M ⊗ σ)).inv ≫ 𝟙_ M ◁ (λ_ σ).hom = 𝟙 _ := by monoidal
  rw [h₁, one_smul, reassoc_of% h₂]
  simp

namespace FermionDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type w} [Group K]
  {c : CentralInvolution K} {x : AssociatorCochain c} {u : K} {b : K → ZMod 2} (hb : x.IsMark b)
  (hu : x.IsTrivialAt u) {σ : M} (hσ : F.HasCharge 1 σ)

/-- **The cells of a central object that absorbs lines are natural.** -/
theorem cellNatural_absorbCell (hP : P.IsCentral hσ) :
    CellNatural (strictCells P hu).squares (crossedCells P hb hu).squares
      (absorbCell P hb hu hσ) := by
  intro k l g
  have h := hP (carries_mark hb g)
  unfold Scales at h
  exact absorb_square (h.trans (one_smul _ _))

/-- **The cells of an object that absorbs lines are monoidal.** -/
theorem cellMonoidal_absorbCell :
    CellMonoidal (strictCells P hu).monoidality (crossedCells P hb hu).monoidality
      (absorbCell P hb hu hσ) := by
  intro k l
  by_cases hz : IsZero σ
  · exact (isZero_tensor_left (isZero_tensor_left (isZero_tensor_left hz _) _) _).eq_of_src
      (C := M) _ _
  let f : Hom (⟨u⟩ : FermionDelooping F c) ⟨c.elt * u⟩ := absorbHom (c := c) hσ u
  have h₁ : P.HasCrossing 0 (ρ_ _ ≪≫ ρ_ σ) ((Iso.refl σ ⊗ᵢ λ_ (𝟙_ M)) ≪≫ ρ_ σ) (Iso.refl _)
      (Iso.refl _) (assocSquare P x f (𝟙 k : k ⟶ k) (𝟙 l : l ⟶ l)) 1 := by
    rw [assocSquare_of_not_isZero]
    · exact .assoc_left hσ _ (by simpa using x.charge_shift 1 0 0 u k.elt l.elt)
    · exact fun h => hz (h.of_iso (ρ_ (σ ⊗ 𝟙_ M) ≪≫ ρ_ σ).symm)
  have h₂ : P.HasCrossing 0 (ρ_ _ ≪≫ λ_ σ) (λ_ _ ≪≫ ρ_ σ) (Iso.refl _) (Iso.refl _)
      (assocSquare P x (𝟙 k : k ⟶ k) f (𝟙 l : l ⟶ l)) 1 := by
    rw [assocSquare_of_not_isZero]
    · exact .assoc_middle hσ _ (by simpa using x.charge_shift 0 1 0 k.elt u l.elt)
    · exact fun h => hz (h.of_iso (ρ_ (𝟙_ M ⊗ σ) ≪≫ λ_ σ).symm)
  have h₃ : P.HasCrossing (x.twist k.elt l.elt) ((λ_ (𝟙_ M) ⊗ᵢ Iso.refl σ) ≪≫ λ_ σ)
      (λ_ _ ≪≫ λ_ σ) (Iso.refl _) (Iso.refl _)
      (assocSquare P x (𝟙 k : k ⟶ k) (𝟙 l : l ⟶ l) f) 1 := by
    rw [assocSquare_of_not_isZero]
    · exact .assoc_right _
    · exact fun h => hz (h.of_iso ((λ_ (𝟙_ M) ⊗ᵢ Iso.refl σ) ≪≫ λ_ σ).symm)
  have hL := (P.hasCrossing_absorb hσ (b k.elt)).tensor_unit.pair hσ
    (h₂.pair hσ (P.hasCrossing_absorb hσ (b l.elt)).unit_tensor)
  have hR := h₁.pair hσ (((P.hasCrossing_absorb hσ (b (k.elt * l.elt))).conj
    (.refl σ ⊗ᵢ λ_ (𝟙_ M)) ((λ_ (𝟙_ M)).symm ⊗ᵢ .refl σ)).pair hσ h₃)
  rw [show 0 + (b (k.elt * l.elt) + x.twist k.elt l.elt) = b k.elt + (0 + b l.elt) by
    rw [hb.mul, zero_add, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]] at hR
  refine hL.comm hR (value_crossed P hb hu k l) (value_monoidality hu k l) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (mul_ne_zero one_ne_zero
      (Units.ne_zero _)) (pairScalar_ne_zero _ _ _ _))) (pairScalar_ne_zero _ _ _ _)
  · have h₀ (b : ZMod 2) : pairScalar 1 0 0 b = 1 := by simp [pairScalar]
    have h₁ := root_mul_root_mul_pairScalar (b (k.elt * l.elt)) (x.twist k.elt l.elt)
    have h₂ := root_mul_root_mul_pairScalar (b k.elt) (b l.elt)
    simp only [hu.left, hu.middle, zero_add, h₀, mul_one, one_mul]
    rw [mul_left_comm, h₁, mul_assoc, h₂, hb.mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end FermionDelooping

end FurtherProofs.EmergentFermions
