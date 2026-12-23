import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Scales

/-!
# Crossings of words of lines

An object that crosses two lines of a fermion, one after the other, absorbs the fermions of both. We
compare this with its crossing of the product of the lines.

## Main definitions

* `FurtherProofs.EmergentFermions.squareTensor`: the tensor product of two crossings.
* `FurtherProofs.EmergentFermions.pairScalar`: the scalar between the two crossings.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

section Braided

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

theorem crossPair_conj {X Y Z V A A' B B' : M} (e : X ≅ Y) {s : Y ⊗ A' ≅ A ⊗ Y} (e' : Y ≅ Z)
    {s' : Z ⊗ A' ≅ A ⊗ Z} (t : Z ⊗ B' ≅ B ⊗ V) (h : Slides e'.hom e'.hom s s') :
    crossPair (whiskerRightIso e A' ≪≫ s) (whiskerRightIso e' B' ≪≫ t) =
      whiskerRightIso (e ≪≫ e') (A' ⊗ B') ≪≫ crossPair s' t := by
  unfold Slides at h
  ext
  simp only [crossPair_hom, Iso.trans_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ▷ A' ▷ B' ⊗≫ (s.hom ≫ A ◁ e'.hom) ▷ B' ⊗≫ A ◁ t.hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← h]
      monoidal

variable [BraidedCategory M]

/-- The tensor product of two crossings. -/
@[simps!]
def squareTensor {X X' A A' Y Y' B B' : M} (s : X ⊗ A' ≅ A ⊗ X') (t : Y ⊗ B' ≅ B ⊗ Y') :
    (X ⊗ Y) ⊗ (A' ⊗ B') ≅ (A ⊗ B) ⊗ (X' ⊗ Y') :=
  (interchange X A' Y B').symm ≪≫ (s ⊗ᵢ t) ≪≫ interchange A X' B Y'

theorem crossPair_braiding (X A B : M) : crossPair (β_ X A) (β_ X B) = β_ X (A ⊗ B) := by
  ext
  simp [BraidedCategory.braiding_tensor_right_hom]

end Braided

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

namespace Scales

variable {X X' L L' W T : M} {z : ℂ}

theorem braiding (X : M) (γ : W ⟶ T) : Scales 1 γ γ (β_ X W) (β_ X T) := by
  unfold Scales
  rw [one_smul]
  exact BraidedCategory.braiding_naturality_right X γ

theorem squareTensor_right (s : X ⊗ L' ≅ L ⊗ X') (k : M) :
    Scales 1 (ρ_ L').hom (ρ_ L).hom (squareTensor s (ρ_ k ≪≫ (λ_ k).symm))
      (crossTensor s (β_ L' k).symm) := by
  unfold Scales
  simp only [one_smul, squareTensor_hom, crossTensor_hom, tensorμ, tensorδ,
    braiding_tensorUnit_right, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorHom_def]
  monoidal

theorem squareTensor_left (s : X ⊗ L' ≅ L ⊗ X') (f : M) :
    Scales 1 (λ_ L').hom (λ_ L).hom (squareTensor (ρ_ f ≪≫ (λ_ f).symm) s)
      (crossTensor (β_ f L) s) := by
  unfold Scales
  simp only [one_smul, squareTensor_hom, crossTensor_hom, tensorμ, tensorδ,
    braiding_inv_tensorUnit_left, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorHom_def']
  monoidal

end Scales

variable {F : FermionLines M}

theorem FermionLines.HasCharge.braiding_hom {X : M} {e : ZMod 2} (hX : F.HasCharge e X)
    (a : ZMod 2) : (β_ X (F.line a)).hom = sign (e * a) • (β_ (F.line a) X).inv := by
  rw [← cancel_mono (β_ (F.line a) X).hom, Linear.smul_comp, Iso.inv_hom_id]
  obtain rfl | rfl := bit_cases a
  · rw [mul_zero, sign_zero, one_smul, ← cancel_epi (X ◁ F.unit.hom),
      BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
      braiding_tensorUnit_right, braiding_tensorUnit_left]
    simp
  · rw [mul_one]
    exact hX

theorem Scales.inverse_braiding {X : M} {e : ZMod 2} (hX : F.HasCharge e X) (a : ZMod 2) :
    Scales (sign (e * a)) (𝟙 _) (𝟙 _) (β_ (F.line a) X).symm (β_ X (F.line a)) := by
  unfold Scales
  rw [hX.braiding_hom]
  simp

theorem FermionLines.HasCharge.carries {X : M} {e : ZMod 2} (hX : F.HasCharge e X) {b a' a : ZMod 2}
    (h : a' = a + b * e) : F.Carries b X a' a :=
  .inr ⟨e, hX, h⟩

/-- The scalar by which the crossings of a pair of lines differ from that of their product. -/
noncomputable def pairScalar (e a b b' : ZMod 2) : ℂ :=
  sign (e * a * b') * if e * b * b' = 0 then 1 else -Complex.I

theorem pairScalar_ne_zero (e a b b' : ZMod 2) : pairScalar e a b b' ≠ 0 := by
  refine mul_ne_zero (sign_ne_zero _) ?_
  split_ifs <;> simp

theorem LineCrossing.scales_pair (P : LineCrossing F) {b b' b₀ a' a c' c s' s e : ZMod 2} {X : M}
    (hX : F.HasCharge e X) (hb : b + b' = b₀) (ha : F.Carries b X a' a) (hc : F.Carries b' X c' c)
    (h : F.Carries b₀ X s' s) (h' : a' + c' = s') (h'' : a + c = s) :
    Scales (pairScalar e a b b') (F.mul h').hom (F.mul h'').hom
      (crossPair (P.cross b X ha) (P.cross b' X hc)) (P.cross b₀ X h) := by
  subst hb
  exact P.cross_mul hX ha hc h h' h''

end FurtherProofs.EmergentFermions
