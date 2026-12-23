import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensional
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalSimple
import Canon.Lemmas.GarsideBaxter.Baxter.Relation
import Canon.Lemmas.GarsideBaxter.Baxter.RestrictCharacter
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwo
import Canon.Lemmas.GarsideBaxter.Borel.Finiteness
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The relation of `V_a` with prefundamental modules of `sl₂`

The TQ relation holds in the Grothendieck ring of category `O` of the Borel algebra of `sl₂` once
the q-character of a positive prefundamental module is its top ℓ-weight times a character
independent of the point.

## Main statements

* `GarsideBaxter.Baxter.threeTerm_slTwo`
-/

open Module PowerSeries QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass lCharacterMul grothendieckMul
  grothendieckClass ofCharacter)

/-- The constant ℓ-weights of a weight have nonzero constant terms. -/
theorem constantCoeff_constantLWeight_ne_zero {I : Type} (ω : I → ℂˣ) (i : I) :
    constantCoeff (constantLWeight ω i) ≠ 0 := by
  simp [constantLWeight]

/-- A prefundamental ℓ-weight has nonzero constant terms. -/
theorem constantCoeff_prefundamentalLWeight_ne_zero {I : Type} [DecidableEq I] (i j : I) (a : ℂˣ) :
    constantCoeff (prefundamentalLWeight i a 1 j) ≠ 0 := by
  rw [prefundamentalLWeight_apply]
  exact ((Units.map (constantCoeff (R := ℂ)).toMonoidHom) _).ne_zero

/-- A constant ℓ-weight is rational. -/
theorem isRationalLWeight_constantLWeight {I : Type} (ω : I → ℂˣ) :
    IsRationalLWeight (constantLWeight ω) := fun i =>
  ⟨constantCoeff_constantLWeight_ne_zero ω i, Polynomial.C (ω i : ℂ), 1, by simp,
    by simp [constantLWeight]⟩

/-- A positive prefundamental ℓ-weight is rational. -/
theorem isRationalLWeight_prefundamentalLWeight {I : Type} [DecidableEq I] (i : I) (a : ℂˣ) :
    IsRationalLWeight (prefundamentalLWeight i a 1) := fun j => by
  refine ⟨constantCoeff_prefundamentalLWeight_ne_zero i j a,
    if i = j then 1 - Polynomial.C (a : ℂ) * Polynomial.X else 1, 1, by simp, ?_⟩
  rw [prefundamentalLWeight_apply]
  split_ifs <;> simp

/-- The ℓ-weight of a monomial has nonzero constant terms. -/
theorem constantCoeff_monomialLWeight_ne_zero {I : Type} (C : CartanDatum I) (q : ℂˣ)
    (m : I × ℂˣ →₀ ℤ) (i : I) : constantCoeff (monomialLWeight C q m i) ≠ 0 :=
  ((Units.map (constantCoeff (R := ℂ)).toMonoidHom) _).ne_zero

variable {q : ℂˣ}

/-- The datum of `sl₂` is indecomposable. -/
theorem isIndecomposable_slTwo : CartanDatum.slTwo.IsIndecomposable :=
  ⟨⟨0⟩, fun _ hS _ => Finset.eq_univ_iff_forall.2 fun i => by
    obtain ⟨j, hj⟩ := hS
    rwa [Subsingleton.elim i j]⟩

/-- **The TQ relation of `sl₂`, from the q-characters of prefundamental modules.** -/
theorem threeTerm_slTwo (hq : ¬ IsOfFinOrder q)
    (hpre : ∀ (b : ℂˣ) (L : ModuleCat.{0} (borel CartanDatum.slTwo q)),
      IsCategoryO CartanDatum.slTwo q L →
      IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 b 1) →
        Borel.qCharacter CartanDatum.slTwo q L =
            lCharacterMul (lClass (prefundamentalLWeight 0 b 1))
              (ofCharacter (Borel.character CartanDatum.slTwo q L)) ∧
          ∀ (c : ℂˣ) (L' : ModuleCat.{0} (borel CartanDatum.slTwo q)),
            IsCategoryO CartanDatum.slTwo q L' →
            IsSimpleOfLWeight CartanDatum.slTwo q L' (prefundamentalLWeight 0 c 1) →
              Borel.character CartanDatum.slTwo q L' = Borel.character CartanDatum.slTwo q L)
    (a : ℂˣ) (V : TypeOneModule CartanDatum.slTwo q)
    [IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V]
    (hV : IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
      (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1)))
    {L L₁ L₂ P N : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hL : IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 a 1))
    (hL₁ : IsSimpleOfLWeight CartanDatum.slTwo q L₁
      (prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1))
    (hL₂ : IsSimpleOfLWeight CartanDatum.slTwo q L₂ (prefundamentalLWeight 0 (a * q ^ 2) 1))
    (hP : IsSimpleOfLWeight CartanDatum.slTwo q P
      (constantLWeight (weightCharacter CartanDatum.slTwo q 1)))
    (hN : IsSimpleOfLWeight CartanDatum.slTwo q N
      (constantLWeight (weightCharacter CartanDatum.slTwo q (-1)))) :
    grothendieckMul CartanDatum.slTwo q
        (grothendieckClass CartanDatum.slTwo q (restrict CartanDatum.slTwo q V))
        (grothendieckClass CartanDatum.slTwo q L) =
      grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q P)
          (grothendieckClass CartanDatum.slTwo q L₁) +
        grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q N)
          (grothendieckClass CartanDatum.slTwo q L₂) := by
  have hfin : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hind := isIndecomposable_slTwo
  have hO : ∀ {Ψ : Fin 1 → PowerSeries ℂ} {M : ModuleCat.{0} (borel CartanDatum.slTwo q)},
      IsRationalLWeight Ψ → IsSimpleOfLWeight CartanDatum.slTwo q M Ψ →
        IsCategoryO CartanDatum.slTwo q M :=
    fun hΨ hM => Borel.IsSimpleOfLWeight.isCategoryO hfin hind hq hΨ hM
  have hone : ∀ {ω : Fin 1 → ℂˣ} {M : ModuleCat.{0} (borel CartanDatum.slTwo q)},
      IsSimpleOfLWeight CartanDatum.slTwo q M (constantLWeight ω) →
        IsCategoryO CartanDatum.slTwo q M ∧
          Borel.qCharacter CartanDatum.slTwo q M = lClass (constantLWeight ω) := by
    intro ω M hM
    exact ⟨hO (isRationalLWeight_constantLWeight ω) hM,
      qCharacter_of_finrank_eq_one (finrank_eq_one_of_constant hfin hind hq hM) hM.2⟩
  obtain ⟨hPO, hPχ⟩ := hone hP
  obtain ⟨hNO, hNχ⟩ := hone hN
  have hLO := hO (isRationalLWeight_prefundamentalLWeight 0 _) hL
  have hL₁O := hO (isRationalLWeight_prefundamentalLWeight 0 _) hL₁
  have hL₂O := hO (isRationalLWeight_prefundamentalLWeight 0 _) hL₂
  obtain ⟨hLχ, hindep⟩ := hpre a L hLO hL
  refine grothendieckMul_three_term hfin hind hq (isCategoryO_restrict V) hLO hPO hL₁O
    hNO hL₂O ?_
  rw [qCharacter_restrict V (fun i m => Borel.phi_mem_borel hfin hind hq i m) hfin hq,
    hLχ, hPχ, hNχ, (hpre _ L₁ hL₁O hL₁).1, (hpre _ L₂ hL₂O hL₂).1, hindep _ L₁ hL₁O hL₁,
    hindep _ L₂ hL₂O hL₂, qCharacter_twoDimensional_slTwo hq a V hV]
  set mA : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q⁻¹) 1
  set mB : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q) (-1)
  rw [show ∀ X : QCharacterRing (Fin 1),
      ∑ m ∈ X.coeff.support, X.coeff m • lClass (monomialLWeight CartanDatum.slTwo q m) =
        X.coeff.sum fun m c => c • lClass (monomialLWeight CartanDatum.slTwo q m) from fun X => rfl,
    AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun m => by simp)
      (fun m c d => add_smul c d _), AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  simp only [Finsupp.sum_single_index, zero_smul, one_smul]
  refine lCharacterMul_three_term (constantCoeff_monomialLWeight_ne_zero CartanDatum.slTwo q mA)
    (constantCoeff_monomialLWeight_ne_zero CartanDatum.slTwo q mB)
    (constantCoeff_prefundamentalLWeight_ne_zero 0 · a) (constantCoeff_constantLWeight_ne_zero _)
    (constantCoeff_prefundamentalLWeight_ne_zero 0 · _) (constantCoeff_constantLWeight_ne_zero _)
    (constantCoeff_prefundamentalLWeight_ne_zero 0 · _) ?_ ?_ _
  · linear_combination (norm := ring)
      prefundamentalLWeight 0 a 1 * (topLWeight_slTwo (q := q) a).symm +
      constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 *
        prefundamentalLWeight_mul_neg (0 : Fin 1) a
  · have hsum : monomialLWeight CartanDatum.slTwo q mB *
        monomialLWeight CartanDatum.slTwo q (Finsupp.single (0, a * q) 1) = 1 := by
      rw [← monomialLWeight_add, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero,
        monomialLWeight_zero]
    have h1 : (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by funext i; simp [Fin.eq_zero i]
    rw [monomialLWeight_single, qPow_slTwo_zero, h1, mul_inv_cancel_right,
      show a * q * q = a * q ^ 2 by rw [pow_two, mul_assoc]] at hsum
    have hc : constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
        constantLWeight (weightCharacter CartanDatum.slTwo q (-1)) = 1 := by
      funext i
      simp [constantLWeight, weightCharacter, ← map_mul]
    linear_combination (norm := ring) constantLWeight (weightCharacter CartanDatum.slTwo q (-1)) *
        prefundamentalLWeight 0 (a * q ^ 2) 1 * hsum -
      monomialLWeight CartanDatum.slTwo q mB * prefundamentalLWeight 0 a 1 *
        prefundamentalLWeight 0 (a * q ^ 2) 1 *
        prefundamentalLWeight 0 (a * q ^ 2) (-1) * hc -
      monomialLWeight CartanDatum.slTwo q mB * prefundamentalLWeight 0 a 1 *
        prefundamentalLWeight_mul_neg (0 : Fin 1) (a * q ^ 2)

end GarsideBaxter.Baxter
