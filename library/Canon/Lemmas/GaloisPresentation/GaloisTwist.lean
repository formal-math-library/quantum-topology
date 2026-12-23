import Canon.Lemmas.GaloisPresentation.Character
import Canon.Lemmas.Bimod.TwistedRegular
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.TensorCat.Invertible

/-!
# The twisted regular bimodules of a grading by the cyclic group

Let `γ` be a grading of a linear monoidal category by the cyclic group with `p` elements, `ζ` a
`p`-th root of unity and `𝔅` an algebra. For `j : ZMod p` the bimodule
`BimodCatB.galoisTwist hζ γ 𝔅 j` is the regular bimodule whose left action is twisted by the
character `d ↦ ζ ^ (j * d)` of the grading group.

* `TensorCat.BimodCatB.nonempty_tensorPow_galoisTwist_iso`: the `n`-th power of the first of them
  is the `n`-th of them;
* `TensorCat.BimodCatB.nonempty_galoisTwist_zero_iso`: the one with index `0` is the unit object;
* `TensorCat.BimodCatB.isInvertible_galoisTwist`: they are invertible;
* `TensorCat.BimodCatB.isEmpty_galoisTwist_iso_unit`: over a connected algebra the one with index
  `j` is not the unit object when the twist by the character with index `j` is not the identity
  of the algebra.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

attribute [local instance] Grading.isMonHom_twistAt

variable {k : Type w} [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {p : ℕ} [NeZero p] {ζ : k} (hζ : ζ ^ p = 1) (γ : Grading (Multiplicative (ZMod p)) 𝔇)
  (𝔅 : Mon 𝔇)

/-- The regular bimodule with its left action twisted by the character `d ↦ ζ ^ (j * d)` of the
grading group. -/
noncomputable def BimodCatB.galoisTwist (j : ZMod p) : BimodCatB 𝔅 :=
  BimodCatB.twisted (γ.twistAt (gradingChar hζ j) 𝔅.X) (𝟙_ (BimodCatB 𝔅))

omit [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The twists of an object by two characters compose to the twist by the character whose
index is the sum of the indices. -/
theorem Grading.twistAt_gradingChar_comp (i j : ZMod p) (X : 𝔇) :
    γ.twistAt (gradingChar hζ i) X ≫ γ.twistAt (gradingChar hζ j) X =
      γ.twistAt (gradingChar hζ (i + j)) X := by
  rw [gradingChar_add, Grading.twistAt_mul]

omit [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The twist by the character with index `0` is the identity. -/
theorem Grading.twistAt_gradingChar_zero (X : 𝔇) : γ.twistAt (gradingChar hζ 0) X = 𝟙 X := by
  rw [gradingChar_zero, Grading.twistAt_one]

/-- The regular bimodule twisted by the trivial character is the unit object. -/
theorem BimodCatB.nonempty_galoisTwist_zero_iso :
    Nonempty (BimodCatB.galoisTwist hζ γ 𝔅 0 ≅ 𝟙_ (BimodCatB 𝔅)) :=
  ⟨BimodCatB.twistedCongr (γ.twistAt_gradingChar_zero hζ 𝔅.X) _ ≪≫ BimodCatB.twistedIdIso _⟩

/-- The powers of the first twisted regular bimodule are the twisted regular bimodules. -/
theorem BimodCatB.nonempty_tensorPow_galoisTwist_iso (n : ℕ) :
    Nonempty (BraidRep.tensorPow (BimodCatB.galoisTwist hζ γ 𝔅 1) n ≅
      BimodCatB.galoisTwist hζ γ 𝔅 (n : ZMod p)) := by
  have h := BimodCatB.nonempty_tensorPow_twisted_iso (A := 𝔅)
    (fun m : ℕ => γ.twistAt (gradingChar hζ (m : ZMod p)) 𝔅.X)
    (by rw [Nat.cast_zero, γ.twistAt_gradingChar_zero hζ])
    (fun m => by rw [γ.twistAt_gradingChar_comp hζ, Nat.cast_succ, Nat.cast_one, add_comm]) n
  simpa only [BimodCatB.galoisTwist, Nat.cast_one] using h

/-- The twisted regular bimodules are invertible. -/
theorem BimodCatB.isInvertible_galoisTwist (j : ZMod p) :
    IsInvertible (BimodCatB.galoisTwist hζ γ 𝔅 j) := by
  have key : ∀ i i' : ZMod p, i + i' = 0 → Nonempty
      (BimodCatB.galoisTwist hζ γ 𝔅 i ⊗ BimodCatB.galoisTwist hζ γ 𝔅 i' ≅ 𝟙_ (BimodCatB 𝔅)) := by
    intro i i' hii
    obtain ⟨e1⟩ := BimodCatB.nonempty_twisted_unit_tensor_iso
      (γ.twistAt (gradingChar hζ i) 𝔅.X) (BimodCatB.galoisTwist hζ γ 𝔅 i')
    obtain ⟨e2⟩ := BimodCatB.nonempty_galoisTwist_zero_iso hζ γ 𝔅
    have h : γ.twistAt (gradingChar hζ i) 𝔅.X ≫ γ.twistAt (gradingChar hζ i') 𝔅.X =
        γ.twistAt (gradingChar hζ 0) 𝔅.X := by
      rw [γ.twistAt_gradingChar_comp hζ, hii]
    exact ⟨e1 ≪≫ eqToIso (BimodCatB.twisted_twisted _ _ _) ≪≫ BimodCatB.twistedCongr h _ ≪≫ e2⟩
  exact (exists_exactPairing_isIso_iff _).2
    ⟨BimodCatB.galoisTwist hζ γ 𝔅 (-j), key j (-j) (add_neg_cancel j),
      key (-j) j (neg_add_cancel j)⟩

/-- Over a connected algebra a regular bimodule twisted by a character whose twist is not the
identity of the algebra is not the unit object. -/
theorem BimodCatB.isEmpty_galoisTwist_iso_unit
    (hconn : ∀ f : 𝟙_ 𝔇 ⟶ 𝔅.X, ∃ t : k, f = t • η[𝔅.X]) (hη : η[𝔅.X] ≠ 0)
    {j : ZMod p} (hj : γ.twistAt (gradingChar hζ j) 𝔅.X ≠ 𝟙 𝔅.X) :
    IsEmpty (BimodCatB.galoisTwist hζ γ 𝔅 j ≅ 𝟙_ (BimodCatB 𝔅)) := by
  refine ⟨fun e => hη ?_⟩
  have hf := BimodCatB.twisted_unit_hom_eq_zero hconn (γ.twistAt (gradingChar hζ j) 𝔅.X)
    (𝟙 𝔅.X) hj (e.hom ≫ (BimodCatB.twistedIdIso (𝟙_ (BimodCatB 𝔅))).inv)
  have he : e.hom = 0 :=
    calc e.hom = (e.hom ≫ (BimodCatB.twistedIdIso (𝟙_ (BimodCatB 𝔅))).inv) ≫
          (BimodCatB.twistedIdIso (𝟙_ (BimodCatB 𝔅))).hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = 0 ≫ (BimodCatB.twistedIdIso (𝟙_ (BimodCatB 𝔅))).hom :=
          congrArg (· ≫ (BimodCatB.twistedIdIso (𝟙_ (BimodCatB 𝔅))).hom) hf
      _ = 0 := zero_comp
  have hid : 𝟙 (BimodCatB.galoisTwist hζ γ 𝔅 j) = 0 := by rw [← e.hom_inv_id, he, zero_comp]
  have hX : 𝟙 𝔅.X = 0 := congrArg Bimod.Hom.hom hid
  rw [← Category.comp_id η[𝔅.X], hX, comp_zero]

end TensorCat
