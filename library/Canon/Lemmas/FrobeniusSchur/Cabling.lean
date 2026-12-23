import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The rotation of tensor powers as a braid, and its trace inside a loop

Let `θ` be a twist on a braided monoidal category with duals.  On `V^{⊗(n+1)} = V ⊗ V^{⊗n}`
the morphism `FrobeniusSchur.braidRotation θ V n` braids the first tensor factor across the
other `n`, applies `θ_V` to it, and reassociates; it is the braid form of the rotation
operator of the Frobenius–Schur indicators.  Encircling the `n + 1` strands by a loop
coloured `A` and taking the trace winds the closed strand `V` through the loop `n + 1` times:

* `FrobeniusSchur.loopTrace_braidRotation`: closing the last `n` strands gives the `(n+1)`-st
  power of `FrobeniusSchur.twistedMonodromy θ A V`, the double braiding of `A` and `V` after
  `θ_V`;
* `FrobeniusSchur.ribbonTrace_braidRotation_comp_monodromy`,
  `FrobeniusSchur.ribbonTrace_braidRotation_comp_encircle`: the resulting identities of traces;
* `FrobeniusSchur.twistedMonodromy_eq`: `twistedMonodromy θ A V = θ_{A ⊗ V} ∘ (θ_A⁻¹ ⊗ V)`.

For a simple object `A` this expresses the trace of the encircled rotation through the traces
of the powers of `θ_{A ⊗ V}`, the step that leads to the formula of Bantay, Ng and Schauenburg
`ν_n(V) = (dim C)⁻¹ ∑_{A,B} N_{A,V}^B d_A d_B (θ_B / θ_A)^n` in a modular category.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- One more winding, for the duals and pairings that a twist `θ` gives: the loop trace of
`Pivotal.cableStep V W f` over `V ⊗ W` is the loop trace of `f` over `W` followed by `θ_V` and
the double braiding of `A` and `V`. -/
theorem loopTrace_cableStep_twistedPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V W : C)
    (f : V ⊗ W ⟶ V ⊗ W) :
    @Pivotal.loopTrace C _ _ _ A V (V ⊗ W) (V ⊗ W)ᘁ _ (twistedPairing θ (V ⊗ W))
        (Pivotal.cableStep V W f) =
      @Pivotal.loopTrace C _ _ _ A V W Wᘁ _ (twistedPairing θ W) f ≫
        A ◁ θ.hom.app V ≫ Pivotal.monodromy A V := by
  let _ := twistedPairing θ V
  let _ := twistedPairing θ W
  have h := Pivotal.loopTrace_cableStep A V Vᘁ W Wᘁ f
  have hc : Pivotal.rightPartialTrace V Vᘁ (β_ V V).hom = θ.hom.app V :=
    Pivotal.rightPartialTrace_braiding_self V Vᘁ (θ.app V)
  rw [hc] at h
  rw [← h]
  exact @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (V ⊗ W) (V ⊗ W)ᘁ (Wᘁ ⊗ Vᘁ) _
    (twistedPairing θ (V ⊗ W)) _ _ (matesAgree_twistedPairing_tensor hθ V W) _ _ _

/-- No winding yet: when `W` is isomorphic to the unit object, the loop trace over `W` of an
endomorphism `g` of `V`, extended by the identity of `W`, is `g` followed by the double braiding
of `A` and `V`. -/
theorem loopTrace_whiskerRight_of_iso_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V W : C)
    (e : W ≅ 𝟙_ C) (g : V ⟶ V) :
    @Pivotal.loopTrace C _ _ _ A V W Wᘁ _ (twistedPairing θ W) (g ▷ W) =
      A ◁ g ≫ Pivotal.monodromy A V := by
  let _ := twistedPairing θ W
  have hW : Pivotal.monodromy A W = 𝟙 (A ⊗ W) :=
    Pivotal.monodromy_eq_id_of_iso_right A e (Pivotal.monodromy_unit_right A)
  have hm := Pivotal.monodromy_tensor A V W
  rw [hW] at hm
  have hin : (α_ A V W).hom ≫ A ◁ g ▷ W ≫ Pivotal.monodromy A (V ⊗ W) ≫ (α_ A V W).inv =
      (A ◁ g ≫ Pivotal.monodromy A V) ▷ W ≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ g) ▷ W ⊗≫ ((α_ A V W).hom ≫ Pivotal.monodromy A (V ⊗ W) ≫
            (α_ A V W).inv) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [hm]; dsimp only [Pivotal.monodromy]; monoidal
  have hd : Pivotal.rightTrace W Wᘁ (𝟙 W) = 𝟙 (𝟙_ C) := by
    rw [← ribbonTrace_eq_rightTrace]
    exact (ribbonDim_eq_of_iso θ e).trans (ribbonDim_unit θ hθ.app_unit)
  dsimp only [Pivotal.loopTrace]
  rw [hin, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_id, hd]
  simp

/-- Moving an endomorphism `g` of `Z` from the left to the right of a strand `X` does not
change the trace against the double braiding of `Z` and `X`. -/
theorem ribbonTrace_whiskerRight_comp_monodromy (θ : 𝟭 C ≅ 𝟭 C) {Z : C} (g : Z ⟶ Z) (X : C) :
    ribbonTrace θ (g ▷ X ≫ Pivotal.monodromy Z X) =
      ribbonTrace θ (X ◁ g ≫ Pivotal.monodromy X Z) := by
  have h : (β_ X Z).inv ≫ (X ◁ g ≫ Pivotal.monodromy X Z) ≫ (β_ X Z).hom =
      g ▷ X ≫ Pivotal.monodromy Z X := by
    simp [Pivotal.monodromy]
  rw [← h, ribbonTrace_conj]

end TensorCat

namespace FrobeniusSchur

open TensorCat BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The rotation of `V^{⊗(n+1)} = V ⊗ V^{⊗n}` as a braid with a twist: the first tensor factor
is braided across the other `n`, then `θ_V` is applied to it, then the result is reassociated
from `V^{⊗n} ⊗ V` to `V ⊗ V^{⊗n}`. -/
def braidRotation (θ : 𝟭 C ≅ 𝟭 C) (V : C) (n : ℕ) : V ⊗ tensorPow V n ⟶ V ⊗ tensorPow V n :=
  (β_ V (tensorPow V n)).hom ≫ tensorPow V n ◁ θ.hom.app V ≫ (tensorPowShift V n).hom

/-- On `V ⊗ 𝟙` the braid rotation is `θ_V`. -/
theorem braidRotation_zero (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    braidRotation θ V 0 = θ.hom.app V ▷ tensorPow V 0 := by
  have h : (θ.hom.app V : V ⟶ V) ▷ 𝟙_ C = (ρ_ V).hom ≫ θ.hom.app V ≫ (ρ_ V).inv := by simp
  have h' : 𝟙_ C ◁ (θ.hom.app V : V ⟶ V) = (λ_ V).hom ≫ θ.hom.app V ≫ (λ_ V).inv := by simp
  change (β_ V (𝟙_ C)).hom ≫ 𝟙_ C ◁ (θ.hom.app V : V ⟶ V) ≫ (λ_ V ≪≫ (ρ_ V).symm).hom =
    (θ.hom.app V : V ⟶ V) ▷ 𝟙_ C
  rw [h, h', braiding_tensorUnit_right]
  simp

/-- The braid rotation of `V^{⊗(n+2)}` is obtained from that of `V^{⊗(n+1)}` by adding a
strand: `Pivotal.cableStep`. -/
theorem braidRotation_succ (θ : 𝟭 C ≅ 𝟭 C) (V : C) (n : ℕ) :
    braidRotation θ V (n + 1) = Pivotal.cableStep V (tensorPow V n) (braidRotation θ V n) := by
  change (β_ V (V ⊗ tensorPow V n)).hom ≫ (V ⊗ tensorPow V n) ◁ (θ.hom.app V : V ⟶ V) ≫
      (α_ V (tensorPow V n) V ≪≫ whiskerLeftIso V (tensorPowShift V n)).hom =
    Pivotal.cableStep V (tensorPow V n) (braidRotation θ V n)
  dsimp only [Pivotal.cableStep, braidRotation]
  rw [braiding_tensor_right_hom]
  simp

/-- The endomorphism `θ_V` of the second factor of `A ⊗ V` followed by the double braiding of
`A` and `V`. -/
def twistedMonodromy (θ : 𝟭 C ≅ 𝟭 C) (A V : C) : End (A ⊗ V) :=
  A ◁ θ.hom.app V ≫ Pivotal.monodromy A V

/-- For a twist `θ`, the twisted double braiding of `A` and `V` is `θ_{A ⊗ V}` followed by the
inverse of `θ_A` on the first factor. -/
theorem twistedMonodromy_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V : C) :
    twistedMonodromy θ A V = θ.hom.app (A ⊗ V) ≫ θ.inv.app A ▷ V := by
  have h2 : (θ.hom.app A ⊗ₘ θ.hom.app V) ≫ θ.inv.app A ▷ V = A ◁ θ.hom.app V := by
    simp [tensorHom_def', ← comp_whiskerRight]
  calc
    twistedMonodromy θ A V = Pivotal.monodromy A V ≫ A ◁ θ.hom.app V :=
      Pivotal.monodromy_naturality_right A (θ.hom.app V)
    _ = _ := by
      rw [hθ A V, Category.assoc, Category.assoc, h2, Pivotal.monodromy, Category.assoc]

variable [RightRigidCategory C]

/-- Closing the last `n` strands of the braid rotation of `V^{⊗(n+1)}` inside a loop coloured
`A` gives the `(n+1)`-st power of the twisted double braiding of `A` and `V`. -/
theorem loopTrace_braidRotation {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V : C) (n : ℕ) :
    @Pivotal.loopTrace C _ _ _ A V (tensorPow V n) (tensorPow V n)ᘁ _
        (twistedPairing θ (tensorPow V n)) (braidRotation θ V n) =
      twistedMonodromy θ A V ^ (n + 1) := by
  induction n with
  | zero =>
    rw [braidRotation_zero, zero_add, pow_one]
    exact loopTrace_whiskerRight_of_iso_unit hθ A V (tensorPow V 0) (Iso.refl _) _
  | succ n ih =>
    rw [braidRotation_succ, pow_succ', ← ih, End.mul_def]
    exact loopTrace_cableStep_twistedPairing hθ A V (tensorPow V n) (braidRotation θ V n)

/-- The trace of the braid rotation of `V^{⊗(n+1)}` against the double braiding with `A` is the
trace of the `(n+1)`-st power of the twisted double braiding of `A` and `V`. -/
theorem ribbonTrace_braidRotation_comp_monodromy {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V : C)
    (n : ℕ) :
    ribbonTrace θ (A ◁ braidRotation θ V n ≫ Pivotal.monodromy A (V ⊗ tensorPow V n)) =
      ribbonTrace θ (twistedMonodromy θ A V ^ (n + 1)) := by
  rw [← loopTrace_braidRotation hθ A V n]
  have h := ribbonTrace_conj θ (α_ A V (tensorPow V n)).symm
    (A ◁ braidRotation θ V n ≫ Pivotal.monodromy A (V ⊗ tensorPow V n))
  rw [← h, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ]
  simp [Pivotal.loopTrace]

/-- The trace of the braid rotation of `V^{⊗(n+1)}` followed by a loop coloured `X` around all
`n + 1` strands is the trace of the `(n+1)`-st power of the twisted double braiding of `X` and
`V`. -/
theorem ribbonTrace_braidRotation_comp_encircle {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X V : C)
    (n : ℕ) :
    ribbonTrace θ (braidRotation θ V n ≫
        @Pivotal.encircle C _ _ _ X Xᘁ _ (twistedPairing θ X) (V ⊗ tensorPow V n)) =
      ribbonTrace θ (twistedMonodromy θ X V ^ (n + 1)) := by
  let _ := twistedPairing θ X
  rw [← ribbonTrace_braidRotation_comp_monodromy hθ, ← ribbonTrace_whiskerRight_comp_monodromy,
    ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ
      (braidRotation θ V n ▷ X ≫ Pivotal.monodromy (V ⊗ tensorPow V n) X),
    Pivotal.rightPartialTrace_comp_left]
  rfl

end FrobeniusSchur
