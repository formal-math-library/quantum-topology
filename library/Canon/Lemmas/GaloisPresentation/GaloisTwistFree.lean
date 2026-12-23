import Canon.Lemmas.GaloisPresentation.GaloisTwist
import Canon.Lemmas.Bimod.TwistedFree
import Canon.Lemmas.Bimod.GradedCopairing
import Canon.Lemmas.TensorCat.HomTensor

/-!
# The free bimodule on the unit object as the sum of the powers of a twisted regular bimodule

Let `γ` be a grading of a linear monoidal category by the cyclic group with `p` elements, `p` a
prime, `ζ` a primitive `p`-th root of unity, and `𝔅` a connected algebra with a central
copairing `b` such that `μ(b) = η`, whose part of degree `1` is the unit object and which has a
non-zero part in some other degree. Then the free `𝔅`-`𝔅`-bimodule on the unit object is the
sum of the powers `Z^j`, `j < p`, of the regular bimodule `Z` twisted by the character
`d ↦ ζ ^ d` of the grading group: `TensorCat.BimodCatB.exists_bicone_tensorPow_galoisTwist`.

The twists of the algebra by the characters are orthogonal and complete for the copairing
(`TensorCat.Grading.copairing_twistAt_gradingChar_mul`,
`TensorCat.Grading.sum_twistAt_gradingChar`), so the statement follows from
`TensorCat.BimodCatB.exists_bicone_twisted_free_unit`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

attribute [local instance] Grading.isMonHom_twistAt

section Characters

variable {k : Type w} [Field k] {p : ℕ} [NeZero p] {ζ : k} (hζ : ζ ^ p = 1)

/-- Orthogonality in the other variable: the values of a character with non-zero index add up
to `0`. -/
theorem sum_gradingChar_apply (hprim : IsPrimitiveRoot ζ p) {m : ZMod p} (hm : m ≠ 0) :
    ∑ a : Multiplicative (ZMod p), (gradingChar hζ m a : k) = 0 := by
  have h := sum_gradingChar hζ hprim (Multiplicative.ofAdd m)
  rw [if_neg (fun h0 => hm (by rw [← toAdd_ofAdd m, h0, toAdd_one]))] at h
  rw [← h]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun a => ?_
  rw [gradingChar_apply, gradingChar_apply, toAdd_ofAdd, mul_comm]

/-- The residues of the numbers below `p` are distinct. -/
theorem natCast_fin_injective (p : ℕ) [NeZero p] :
    Function.Injective fun j : Fin p => ((j : ℕ) : ZMod p) := by
  intro i j h
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h'
  exact Fin.ext h'

/-- The negatives of the residues of the numbers below `p` are all the residues. -/
theorem neg_natCast_fin_bijective (p : ℕ) [NeZero p] :
    Function.Bijective fun j : Fin p => -((j : ℕ) : ZMod p) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, ?_⟩
  · exact natCast_fin_injective p (neg_injective h)
  · rw [Fintype.card_fin, ZMod.card]

end Characters

section GaloisTwistFree

variable {k : Type w} [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {p : ℕ} [NeZero p] {ζ : k} (hζ : ζ ^ p = 1) (γ : Grading (Multiplicative (ZMod p)) 𝔇)
  (𝔅 : Mon 𝔇)

omit [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The sum of the twists of an object by all the characters is `p` times the projection onto
its part of degree `1`. -/
theorem Grading.sum_twistAt_gradingChar (hprim : IsPrimitiveRoot ζ p) (X : 𝔇) :
    ∑ m : ZMod p, γ.twistAt (gradingChar hζ m) X = (p : k) • γ.proj 1 X := by
  rw [γ.smul_proj_eq_sum_twist hζ hprim 1 X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_one, inv_one, one_smul]

omit [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For a central copairing `b` with `μ(b) = η` of a connected algebra whose degrees generate
the grading group: the twist by a character with non-zero index, applied to the first factor of
`b`, has product `0`. -/
theorem Grading.copairing_twistAt_gradingChar_mul (hprim : IsPrimitiveRoot ζ p)
    (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1) (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (hd : b ≫ μ[𝔅.X] = η[𝔅.X])
    (hS : Subgroup.closure {i : Multiplicative (ZMod p) | γ.proj i 𝔅.X ≠ 0} = ⊤)
    {m : ZMod p} (hm : m ≠ 0) :
    b ≫ γ.twistAt (gradingChar hζ m) 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = 0 := by
  rw [Grading.twistAt_eq, γ.copairing_sum_smul_proj_mul hconn hc hd hS,
    sum_gradingChar_apply hζ hprim hm, zero_mul, zero_smul]

/-- The free bimodule on the unit object is the sum of the powers `Z^j`, `j < p`, of the
first twisted regular bimodule. -/
theorem BimodCatB.exists_bicone_tensorPow_galoisTwist (hprim : IsPrimitiveRoot ζ p)
    (hp : p.Prime) (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1) (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (hd : b ≫ μ[𝔅.X] = η[𝔅.X]) (ε₀ : 𝔅.X ⟶ 𝟙_ 𝔇) (h1 : η[𝔅.X] ≫ ε₀ = 𝟙 (𝟙_ 𝔇))
    (h2 : ε₀ ≫ η[𝔅.X] = γ.proj 1 𝔅.X) {i : Multiplicative (ZMod p)} (hi1 : i ≠ 1)
    (hi : γ.proj i 𝔅.X ≠ 0) :
    ∃ c : Bicone fun j : Fin p => BraidRep.tensorPow (BimodCatB.galoisTwist hζ γ 𝔅 1) j,
      Nonempty c.IsBilimit ∧ Nonempty (c.pt ≅ (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇) : BimodCatB 𝔅)) := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hS : Subgroup.closure {i : Multiplicative (ZMod p) | γ.proj i 𝔅.X ≠ 0} = ⊤ :=
    γ.closure_setOf_proj_ne_zero_of_prime (by rw [hcard]; exact hp) hi1 hi
  have hp0 : (p : k) ≠ 0 := by
    have h := γ.card_ne_zero_of_copairing hconn hc hd hS
    rwa [hcard] at h
  -- the sum of the inverse twists of the copairing is `1 ⊗ 1`
  have hsum : ∑ j : Fin p, b ≫ γ.twistAt (gradingChar hζ (-((j : ℕ) : ZMod p))) 𝔅.X ▷ 𝔅.X =
      (λ_ (𝟙_ 𝔇)).inv ≫ (η[𝔅.X] ⊗ₘ η[𝔅.X]) := by
    rw [← Preadditive.comp_sum, ← sum_whiskerRight,
      (neg_natCast_fin_bijective p).sum_comp fun m : ZMod p => γ.twistAt (gradingChar hζ m) 𝔅.X,
      γ.sum_twistAt_gradingChar hζ hprim, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      γ.copairing_proj_one hconn hc hd hS h1 h2.symm, smul_smul, hcard, mul_inv_cancel₀ hp0,
      one_smul]
  obtain ⟨c₀, hpt, ⟨hc₀⟩⟩ := BimodCatB.exists_bicone_twisted_free_unit (A := 𝔅) b hc hd
    (fun j : Fin p => γ.twistAt (gradingChar hζ ((j : ℕ) : ZMod p)) 𝔅.X)
    (fun j : Fin p => γ.twistAt (gradingChar hζ (-((j : ℕ) : ZMod p))) 𝔅.X)
    (fun j => by rw [γ.twistAt_gradingChar_comp hζ, add_neg_cancel, γ.twistAt_gradingChar_zero hζ])
    (fun j => by rw [γ.twistAt_gradingChar_comp hζ, neg_add_cancel, γ.twistAt_gradingChar_zero hζ])
    (fun i j hij => by
      rw [γ.twistAt_gradingChar_comp hζ]
      refine γ.copairing_twistAt_gradingChar_mul hζ 𝔅 hprim hconn b hc hd hS fun h0 => hij ?_
      exact natCast_fin_injective p (neg_add_eq_zero.1 h0).symm)
    hsum
  obtain ⟨c, hc', hpt'⟩ := exists_bicone_of_iso
    (fun j : Fin p => (BimodCatB.nonempty_tensorPow_galoisTwist_iso hζ γ 𝔅 j).some.symm) c₀ hc₀
  exact ⟨c, hc', ⟨eqToIso (hpt'.trans hpt)⟩⟩

end GaloisTwistFree

end TensorCat
