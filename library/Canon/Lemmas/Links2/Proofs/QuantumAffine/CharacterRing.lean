/-
Characters and q-characters in category O, written as elements of a ring of series.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.LCharacter
import Canon.Lemmas.GarsideBaxter.Borel.Weights
import Canon.Lemmas.Links2.Proofs.QuantumAffine.LWeightDimension
import Canon.Lemmas.QuantumAffine.CategoryO.CharacterRing

/-!
# Characters as series in the inverse simple roots

The proofs write characters and q-characters in category `O` with power series in the inverse simple
roots.  A series with the coefficients `P_β` stands for the sum `∑_β P_β [q^{-β}]` of weights, and a
finite sum of terms `L P`, with invertible ℓ-weights `L`, for an element of the official ring of
q-characters.

## Main results

* `Published2.Links.CharacterRing.rootSeries_eq`: the ℓ-weight `q^{-β}`.
* `Published2.Links.CharacterRing.coeff_weightDims`: dimensions of weight spaces are the values of
  the official character.
* `Published2.Links.CharacterRing.hasCharacter_iff`: a sum of terms records the dimensions of the
  ℓ-weight spaces exactly when it is the official q-character.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (character lCharacterMul lClass ofCharacter qCharacter)

noncomputable section

namespace Published2.Links.CharacterRing

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The weight `q^{-β}`, the product of the powers `β i` of the inverse simple roots. -/
def lowering (β : I →₀ ℕ) : I → ℂˣ :=
  ∏ i, (Borel.weightCharacter C q (fun j => C.cartan j i) ^ β i)⁻¹

/-- The proofs have their own form of the weight `q^{-β}`. -/
theorem rootShift_neg (β : I →₀ ℕ) :
    CategoryO.rootShift C q (-fun j => (β j : ℤ)) = lowering C q β := by
  rw [lowering, Finset.prod_inv_distrib, ← GarsideBaxter.Borel.rootWeight_natCast,
    ← GarsideBaxter.Borel.rootWeight_neg]
  rfl

/-- **The ℓ-weight `q^{-β}`** of the proofs is the official constant ℓ-weight of the weight
`q^{-β}`. -/
theorem rootSeries_eq (β : I →₀ ℕ) :
    (fun i => (CategoryO.rootSeries C q β i : PowerSeries ℂ)) =
      Borel.constantLWeight (lowering C q β) := by
  rw [← rootShift_neg]
  rfl

/-- **Dimensions of weight spaces.**  The coefficient at `β` of the series of the proofs is the
value of the official character at the weight `ω q^{-β}`. -/
theorem coeff_weightDims (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
    [IsScalarTower ℂ (borel C q) M] (ω : I → ℂˣ) (β : I →₀ ℕ) :
    ((MvPowerSeries.coeff β (CategoryO.weightDims C q M ω) : ℕ) : ℤ) =
      character C q M (ω * lowering C q β) := by
  rw [← rootShift_neg]
  rfl

open Classical in
/-- The sum `∑_β P_β [q^{-β}]` of weights, for a series `P` with the coefficients `P_β`. -/
def loweringSum (P : MvPowerSeries I ℕ) (ω : I → ℂˣ) : ℤ :=
  ∑ᶠ β : I →₀ ℕ, if ω = lowering C q β then ((MvPowerSeries.coeff β P : ℕ) : ℤ) else 0

/-- The element of the official ring that a finite sum of terms `L P` stands for: the sum of the
products of the classes `[L]` with the sums `∑_β P_β [q^{-β}]`. -/
def element (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → PowerSeries ℂ) : ℤ :=
  f.coeff.sum fun L P =>
    lCharacterMul (lClass fun i => (L i : PowerSeries ℂ)) (ofCharacter (loweringSum C q P)) Φ

variable {C q}

omit [Fintype I] [DecidableEq I] in
/-- The constant terms of an invertible ℓ-weight are not zero. -/
theorem constantCoeff_ne_zero (L : I → (PowerSeries ℂ)ˣ) (i : I) :
    PowerSeries.constantCoeff (L i : PowerSeries ℂ) ≠ 0 :=
  ((L i).isUnit.map PowerSeries.constantCoeff).ne_zero

omit [DecidableEq I] in
/-- The product of the class of an invertible ℓ-weight `L` with a sum of weights has the coefficient
of `[ω]` at the ℓ-weight `L [ω]`. -/
theorem lCharacterMul_ofCharacter (L : I → (PowerSeries ℂ)ˣ) (c : (I → ℂˣ) → ℤ) (ω : I → ℂˣ) :
    lCharacterMul (lClass fun i => (L i : PowerSeries ℂ)) (ofCharacter c)
      ((fun i => (L i : PowerSeries ℂ)) * Borel.constantLWeight ω) = c ω := by
  classical
  rw [GarsideBaxter.Baxter.lCharacterMul_lClass (constantCoeff_ne_zero L)]
  beta_reduce
  rw [← mul_assoc, GarsideBaxter.Baxter.inv_mul_self_of_constantCoeff_ne_zero
    (constantCoeff_ne_zero L), one_mul, ofCharacter, finsum_eq_single _ ω fun μ hμ => ?_,
    if_pos rfl]
  exact if_neg fun h => hμ (funext fun i => Units.ext (PowerSeries.C_injective (congrFun h i).symm))

omit [DecidableEq I] in
/-- It vanishes at the other families of series. -/
theorem lCharacterMul_ofCharacter_eq_zero {L : I → (PowerSeries ℂ)ˣ} {c : (I → ℂˣ) → ℤ}
    {Φ : I → PowerSeries ℂ}
    (h : ∀ ω, (fun i => (L i : PowerSeries ℂ)) * Borel.constantLWeight ω ≠ Φ) :
    lCharacterMul (lClass fun i => (L i : PowerSeries ℂ)) (ofCharacter c) Φ = 0 := by
  classical
  rw [GarsideBaxter.Baxter.lCharacterMul_lClass (constantCoeff_ne_zero L)]
  refine finsum_eq_zero_of_forall_eq_zero fun ω => if_neg fun e => h ω ?_
  rw [← e, ← mul_assoc, mul_comm (fun i => (L i : PowerSeries ℂ)),
    GarsideBaxter.Baxter.inv_mul_self_of_constantCoeff_ne_zero (constantCoeff_ne_zero L), one_mul]

/-- The ℓ-weight `L q^{-β}`. -/
theorem mul_rootSeries_eq (L : I → (PowerSeries ℂ)ˣ) (β : I →₀ ℕ) :
    (fun i => ((L * CategoryO.rootSeries C q β) i : PowerSeries ℂ)) =
      (fun i => (L i : PowerSeries ℂ)) * Borel.constantLWeight (lowering C q β) := by
  rw [← rootSeries_eq]
  rfl

variable (hC : C.IsFiniteType) (hq : ∀ i, ¬IsOfFinOrder (qPow C q i))
include hC hq

/-- The weights `q^{-β}` are distinct. -/
theorem lowering_injective : Function.Injective (lowering C q) := fun β γ h => by
  refine CategoryO.rootSeries_injective hC hq (funext fun i => Units.ext ?_)
  exact congrFun ((rootSeries_eq C q β).trans (h ▸ (rootSeries_eq C q γ).symm)) i

/-- The coefficient of `[q^{-β}]` in `∑_β P_β [q^{-β}]`. -/
theorem loweringSum_lowering (P : MvPowerSeries I ℕ) (β : I →₀ ℕ) :
    loweringSum C q P (lowering C q β) = (MvPowerSeries.coeff β P : ℕ) := by
  rw [loweringSum, finsum_eq_single _ β fun γ hγ => if_neg fun h =>
    hγ (lowering_injective hC hq h).symm, if_pos rfl]

/-- The value of a finite sum of terms `L P` at an invertible ℓ-weight is the coefficient of the
official element that the sum stands for. -/
theorem charValue_eq (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))
    (Φ : I → (PowerSeries ℂ)ˣ) :
    (CategoryO.charValue C q f Φ : ℤ) = element C q f fun i => Φ i := by
  rw [CategoryO.charValue, element, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : ∃ β, L * CategoryO.rootSeries C q β = Φ
  · obtain ⟨β, rfl⟩ := h
    rw [CategoryO.termValue_apply hC hq, mul_rootSeries_eq, lCharacterMul_ofCharacter,
      loweringSum_lowering hC hq]
  · rw [CategoryO.termValue_eq_zero _ (not_exists.1 h), Nat.cast_zero, eq_comm]
    by_cases hω : ∃ ω, (fun i => (L i : PowerSeries ℂ)) * Borel.constantLWeight ω =
        fun i => (Φ i : PowerSeries ℂ)
    · obtain ⟨ω, hω⟩ := hω
      rw [← hω, lCharacterMul_ofCharacter]
      refine finsum_eq_zero_of_forall_eq_zero fun β => if_neg ?_
      rintro rfl
      exact h ⟨β, funext fun i => Units.ext (congrFun ((mul_rootSeries_eq L β).trans hω) i)⟩
    · exact lCharacterMul_ofCharacter_eq_zero (not_exists.1 hω)

/-- **q-characters.**  For a Cartan matrix of finite type and `q` not a root of unity, a finite sum
of terms `L P` records the dimensions of the ℓ-weight spaces of a module in category `O` exactly
when the official q-character of the module is the element that the sum stands for. -/
theorem hasCharacter_iff {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
    [IsScalarTower ℂ (borel C q) M] (hB : CategoryO.BorelModes C q) (hM : Borel.IsCategoryO C q M)
    (f : MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ)) :
    CategoryO.HasCharacter hB M f ↔ qCharacter C q M = element C q f := by
  constructor
  · refine fun h => funext fun Φ => ?_
    by_cases hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0
    · obtain ⟨Φ, rfl⟩ : ∃ Φ' : I → (PowerSeries ℂ)ˣ, (fun i => (Φ' i : PowerSeries ℂ)) = Φ :=
        ⟨fun i => (PowerSeries.isUnit_iff_constantCoeff.2 (hΦ i).isUnit).unit, rfl⟩
      rw [← charValue_eq hC hq, ← h, LWeightSpace.lWeightDim_eq hB hM]
    · have h1 : GarsideBaxter.Borel.lWeightSpace C q M Φ = ⊥ := by
        by_contra hne
        obtain ⟨ω, hω, -⟩ :=
          GarsideBaxter.QChar.exists_weight_of_lWeightSpace_ne_bot hB.phi_mem hM hne
        exact hΦ fun i => (hω i).symm ▸ (ω i).ne_zero
      rw [qCharacter, h1, finrank_bot, Nat.cast_zero, element, Finsupp.sum, Finset.sum_eq_zero]
      refine fun L _ => lCharacterMul_ofCharacter_eq_zero fun ω hω => hΦ fun i => ?_
      rw [← hω, Pi.mul_apply, map_mul, Borel.constantLWeight, PowerSeries.constantCoeff_C]
      exact mul_ne_zero (constantCoeff_ne_zero L i) (ω i).ne_zero
  · intro h Φ
    rw [← Nat.cast_inj (R := ℤ), charValue_eq hC hq, ← h, LWeightSpace.lWeightDim_eq hB hM]

end Published2.Links.CharacterRing
