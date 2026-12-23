/-
The coloured superpolynomials at `t = -1` are the coloured HOMFLY-PT invariants.
-/
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.FurtherTheory.KRSSEuler.CableValue
import Canon.Lemmas.FurtherTheory.KRSSEuler.EvalNegOne
import Canon.Lemmas.FurtherTheory.KRSSInvariance.Uniqueness
import Canon.Lemmas.Homfly.SymmetricColoured.KnotValue
import Canon.Lemmas.Homfly.SymmetricColoured.Reduced

/-!
# Reduced coloured homology at `t = -1`

For every knot and every colour `r`, the Poincaré polynomial of the reduced homology coloured by
the `r`-th symmetric power is, at `t = -1`, the reduced HOMFLY-PT invariant coloured by it.  On a
word of writhe zero both are, up to one factor that the unknot fixes, the skein trace of the
cable with the symmetriser on its first block.

## Main results

* `FurtherTheory.KRSSEuler.eval_neg_one_eq_reducedHomfly`: this equality.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel KnotsQuivers Homfly QuiverSeries.SkeinModel Homfly.ColumnColoured
open LaurentPolynomial (T)
open scoped Manifold

variable {F : Type*} [Field F] {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} {A Q : Fˣ} {r : ℕ}

/-- The trace of the empty cable. -/
theorem symTrace_nil (hι : Function.Injective ι) (hQ : (Q : F) = ι (HahnSeries.single 1 1))
    {N : ℕ} (hN : N = r) :
    symTrace A⁻¹ (-Q⁻¹) r N (Braid.BraidGroup.mk N (FreeGroup.mk [])) =
      skeinTrace 1 A⁻¹ (-Q⁻¹) r (rowSym (-Q⁻¹) r) := by
  subst hN
  rw [symTrace_block (neg_inv_sq_pow_ne_one hι hQ), wordExp_nil, zpow_zero, one_mul]

/-- **The coloured superpolynomial at `t = -1` is the reduced coloured HOMFLY-PT invariant.**
For every knot and every colour `r`, the value of `P r` at `t = -1` is `PH r`. -/
theorem eval_neg_one_eq_reducedHomfly {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : ℕ → AQTField} {PH : ℕ → AQField} (hP : IsReducedSymmetricSuperpolynomial L P)
    (hPH : IsReducedSymmetricColouredHomfly L PH) (r : ℕ) :
    RatFunc.eval (RingHom.id AQField) (-1) (P r) = PH r := by
  obtain rfl | hr := r.eq_zero_or_pos
  · rw [hP.1, SymColour.reduced_zero hPH, RatFunc.eval_one]
  -- the field of the series
  let F := FractionRing (LaurentSeries (LaurentPolynomial ℤ))
  let ι : LaurentSeries (LaurentPolynomial ℤ) →+* F := algebraMap _ F
  have hι : Function.Injective ι := IsFractionRing.injective _ F
  let A : Fˣ := Units.mk0 (ι (HahnSeries.C (T 1))) <| (map_ne_zero_iff ι hι).2 <|
    HahnSeries.C_ne_zero (LaurentPolynomial.isUnit_T 1).ne_zero
  let Q : Fˣ := Units.mk0 (ι (HahnSeries.single 1 1)) <| (map_ne_zero_iff ι hι).2 <|
    HahnSeries.single_ne_zero one_ne_zero
  have hA : (A : F) = ι (HahnSeries.C (T 1)) := rfl
  have hQ : (Q : F) = ι (HahnSeries.single 1 1) := rfl
  have hC : Function.Injective (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) := fun a b h => by
    simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  have : CharZero F := charZero_of_injective_ringHom
    (f := ι.comp (HahnSeries.C.comp LaurentPolynomial.C))
    (hι.comp (HahnSeries.C_injective.comp hC))
  obtain ⟨Ψ, hΨa, hΨq⟩ := exists_ringHom_aqField hι hA hQ
  set Θ := Ψ.comp SymColour.flipQ
  have hΘa : Θ AQField.a = A := by rw [RingHom.comp_apply, SymColour.flipQ_a, hΨa]
  have hΘq : Θ AQField.q = ((-Q⁻¹ : Fˣ) : F) := by
    rw [RingHom.comp_apply, SymColour.flipQ_q, map_neg, map_units_inv Ψ, hΨq, Units.val_neg,
      Units.val_inv_eq_inv_val]
  -- the common factor, fixed by the unknot
  obtain ⟨c, hc⟩ := map_satelliteValue_eq hι hQ hΘa hΘq
    (fun p hp => SymColour.fst_eq_zero_of_mem hp) (card_symmetricColour r)
  obtain ⟨L₀, hL₀, hsl₀, hv₀⟩ := SymColour.isSymmetricColouredHomfly_unknot r
  have hU := hc Braid.isFramedClosure_nil_unknot (fun i j => by rw [Subsingleton.elim i j])
    hL₀ (hsl₀ 0 L₀ rfl rfl) hv₀
  rw [show cableWord r ([] : List (Fin (1 - 1) × Bool)) = [] from rfl,
    symTrace_nil hι hQ (one_mul r)] at hU
  -- a word of writhe zero
  obtain ⟨n, u, e, hn, hfc, hcyc, hw⟩ :=
    SymColour.exists_word_of_framing_eq_zero ⟨L.toSphere, fun _ => 0⟩ rfl
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) L := by
    obtain ⟨f, L₁, hf, hiso, -⟩ := id hfc
    exact ⟨u, L₁, rfl, ⟨f, hf⟩, (Knot.Link.isotopic_toSphere_iff.1 hiso).symm⟩
  have hodd : Even ((n : ℤ) - 1) := by
    have h := ColoredJones.even_of_isCycleOn hn u (ColoredJones.isCycleOn_of_isClosure u L hcl).2
    have hwe : ColoredJones.wordExponent u = 0 := by
      rw [← hw, QuantumInvariant.wordWrithe, Braid.BraidGroup.toAdd_exponentSum_mk]
      clear * - u
      induction u with
      | nil => rfl
      | cons x u ih =>
        obtain ⟨i, _ | _⟩ := x <;> simp [ColoredJones.wordExponent] at ih ⊢ <;> omega
    rwa [hwe, sub_zero] at h
  obtain ⟨K, hK, -⟩ := FoamCat.exists_isSymmetrizerFamily ℚ
  rw [((isReducedSymmetricSuperpolynomial_iff_of_isClosure hK hcl P).1 hP).2 r hr]
  have hE := map_eval_colouredValue_mul hK hr hn hι hA hQ hΘa hΘq hw hodd
    (FoamCat.finite_colouredHomology_of_isClosure hK hr u hcl).2
  obtain ⟨L', hL', hsl, hy⟩ := hPH r
  have hy' := hc hfc hcyc hL' (hsl 0 L' rfl rfl) hy
  rw [← hE, map_mul, hU] at hy'
  refine Θ.injective ?_
  have hcU : c * skeinTrace 1 A⁻¹ (-Q⁻¹) r (rowSym (-Q⁻¹) r) ≠ 0 := by
    rw [← hU, map_ne_zero]
    exact SymColour.symmetricUnknotValue_ne_zero r
  refine mul_right_cancel₀ hcU ?_
  rw [hy']
  ring

end FurtherTheory.KRSSEuler
